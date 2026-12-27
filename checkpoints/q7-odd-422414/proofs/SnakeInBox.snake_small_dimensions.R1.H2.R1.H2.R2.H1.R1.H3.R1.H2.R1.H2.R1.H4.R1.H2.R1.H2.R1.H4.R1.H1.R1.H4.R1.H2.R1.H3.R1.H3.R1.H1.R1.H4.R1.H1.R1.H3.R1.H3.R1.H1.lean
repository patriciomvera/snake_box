import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136355548954736) (lf 155655) (lf 155655)) (lf 1859747) (lf 13758980235) (lf 136905641238745)) (node (lf 113810124972175) (lf 12685025453) (lf 16443449557) (lf 3359035)) (node (lf 100615985504407) (lf 7852171315) (lf 1585320401054597152) (lf 15369109520)) (node (lf 86322065875085) (lf 103366643761306) (lf 1974509) (lf 16241680498))) (node (node (lf 11208302727) (lf 96218610196615) (lf 8781650092566125297806) (lf 1949918)) (node (lf 82209907429036952849072136) (lf 8781442908838841073806) (lf 53332287348761) (lf 3277139)) (node (lf 1253401) (lf 1396146674501828630) (lf 2007269) (lf 10201374744)) (node (lf 8191075032088930599054) (lf 12684992669) (lf 16040911023) (lf 131953610063926))) (node (node (lf 1812062219) (lf 12416524455) (lf 123709085573265) (lf 3490073)) (node (lf 5570224147) (lf 97318524526737) (lf 136904298930377) (lf 3424615)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 66528037642313) (lf 133051376877596)) (node (lf 18143888220177) (lf 1876181) (lf 1990771) (lf 15033172032))) (node (node (lf 112710479093899) (lf 102815948431499) (lf 14430150867) (lf 3326245)) (node (lf 117108525703317) (lf 92487031301390908245950482) (lf 53332555767837) (lf 3187075)) (node (lf 12550643867) (lf 1116994424628740264) (lf 16040960203) (lf 136350046027806)) (node (lf 88521223381137) (lf 5436416071) (lf 13724904574675183108148) (lf 123159664394326)))) (node (node (node (lf 1335431) (lf 1482915) (lf 1663115) (lf 136905574121656)) (node (lf 113811198697611) (lf 15906349229) (lf 1540279456911474758) (lf 3440961)) (node (lf 118209782161559) (lf 12685058227) (lf 1013431976446263456) (lf 136349106503696)) (node (lf 720662262378037388) (lf 35738222026805) (lf 1941677) (lf 13825851438))) (node (node (lf 13355835527) (lf 127004935774343) (lf 62128917192781) (lf 3293443)) (node (lf 97316510998665) (lf 1450033) (lf 123709622509781) (lf 3490135)) (node (lf 101715631349911) (lf 100617327796375) (lf 1612345298024710182) (lf 133051108442136)) (node (lf 999886538786652302) (lf 1441187618913452064) (lf 1657386792527921200) (lf 12482797626))) (node (node (lf 10403029131) (lf 11879653513) (lf 132506252353737) (lf 3391773)) (node (lf 12013707411) (lf 132503030849681) (lf 9150593986187843240136) (lf 3375473)) (node (lf 32437673631771) (lf 35737953443865) (lf 132506789404841) (lf 95668115193886)) (node (lf 53328528777233) (lf 127007486189767) (lf 7718199347) (lf 16107044928))) (node (node (lf 918828892453707914) (lf 12550791339) (lf 16309215443) (lf 3440943)) (node (lf 17044108140563) (lf 133602945179827) (lf 15101321431) (lf 3416479)) (node (lf 10671579275) (lf 4094124075) (lf 15906463915) (lf 12483584058)) (node (lf 725166411895472272) (lf 14564270279) (lf 16443662549) (lf 136353804124246)))) (node (node (node (lf 89070240874630) (lf 1482925) (lf 14027432139) (lf 25368084538)) (node (lf 113811198828687) (lf 26941189316623) (lf 122609976533143) (lf 3547567)) (node (lf 100615985488007) (lf 12416622741) (lf 16309346531) (lf 10939990040)) (node (lf 846764701413179532) (lf 35738221912093) (lf 1974511) (lf 12214337590))) (node (node (lf 9740205152083657170950) (lf 127005875298439) (lf 62128917192721) (lf 3482023)) (node (lf 7674566190327676371080) (lf 35737416622097) (lf 136904298930391) (lf 3375457)) (node (lf 119307817394325) (lf 828762948696850582) (lf 1071984270166999238) (lf 100066027552796)) (node (lf 35736342749213) (lf 680003) (lf 132507057856689) (lf 12483076154))) (node (node (lf 11476787339) (lf 15637749897) (lf 8855446076609906966728) (lf 3473695)) (node (lf 12013756563) (lf 1080961229026328744) (lf 14967005339) (lf 3539313)) (node (lf 87421711769747) (lf 94300641405253634983526424) (lf 136905372803241) (lf 13825720350)) (node (lf 53330676293657) (lf 118211393151111) (lf 133605898215603) (lf 14362984534))) (node (node (lf 25840603750407) (lf 1417261) (lf 1089988771796639890) (lf 3309875)) (node (lf 30238650327059) (lf 102816619585683) (lf 1827023) (lf 86871082516496)) (node (lf 6862900449933387776138) (lf 3959775259) (lf 15235375275) (lf 1687587)) (node (lf 1335331) (lf 14027399305) (lf 16443416757) (lf 133055940280416)))) (node (node (node (lf 2617368583) (lf 1368103) (lf 14027432077) (lf 1999036)) (node (lf 1187857) (lf 1360113478899384334) (lf 999917328870719638) (lf 3260741)) (node (lf 6715326495144419672198) (lf 16443154581) (lf 958565) (lf 10201096216)) (node (lf 1288047087694594062) (lf 103916399599773) (lf 1958119) (lf 123157516910646))) (node (node (lf 110511187370119) (lf 3825541159) (lf 123709085573321) (lf 3211529)) (node (lf 1812111379) (lf 62126769446957) (lf 136903762043033) (lf 3539297)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 53328528793625) (lf 1745097) (lf 1085498367919587504) (lf 136351925076026))) (node (node (lf 13624500363) (lf 10994520700901422022666) (lf 8855446076609906933904) (lf 3195173)) (node (lf 46731190542357) (lf 1466419) (lf 14899888282) (lf 3375481)) (node (lf 102814874558611) (lf 136901614297257) (lf 8855486620552901755048) (lf 15369224222)) (node (lf 123705863954589) (lf 1035941177416278150) (lf 1099011914909499570) (lf 15436726374))) (node (node (lf 87420906365063) (lf 11879686315) (lf 7852433429) (lf 3473719)) (node (lf 87421443301523) (lf 6863008549520194945170) (lf 14966972575) (lf 102264245534736)) (node (lf 51131384569883) (lf 103916399583387) (lf 129757540335786) (lf 1335397)) (node (lf 811043) (lf 13893214411) (lf 1693419988130267224) (lf 131956831289446))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355683172466) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 1695947) (lf 136905641107641)) (node (lf 113811198713999) (lf 11879686285) (lf 14564368533) (lf 3277117)) (node (lf 118208171548823) (lf 4094107701) (lf 123709958062288) (lf 126453501706256)) (node (lf 103914386186389) (lf 846779546229620890) (lf 16175177933) (lf 16644333688))) (node (node (lf 13355786375) (lf 127005338443943) (lf 8781650092566125265038) (lf 3162371)) (node (lf 114908697059469) (lf 1071953480082866318) (lf 66526426882073) (lf 3342675)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 1892455) (lf 15369175064)) (node (lf 999887088878043286) (lf 851282596235411612) (lf 16040714415) (lf 133053121708086))) (node (node (lf 2885804043) (lf 11342766217) (lf 132506252353741) (lf 3522841)) (node (lf 5570256915) (lf 132503030849709) (lf 123709622395033) (lf 3539303)) (node (lf 1269787) (lf 66524279136281) (lf 66528037642281) (lf 136349911810076)) (node (lf 35736342732825) (lf 125358554317000) (lf 7852679267) (lf 827456))) (node (node (lf 95118293082253) (lf 12550774955) (lf 133605092925651) (lf 3162407)) (node (lf 954862087250813074) (lf 92487031319405306755432466) (lf 53332555702301) (lf 3219847)) (node (lf 102815008776339) (lf 1116994424494424216) (lf 16040960171) (lf 12214255651)) (node (lf 123705863938201) (lf 5436416009) (lf 16712114419) (lf 15369683030)))) (node (node (node (lf 1204363) (lf 1417385) (lf 6241787981) (lf 136905573990584)) (node (lf 96217938911367) (lf 15906218125) (lf 1540279456911474710) (lf 3473729)) (node (lf 100615985488019) (lf 12148170901) (lf 123709555343520) (lf 85772107743256)) (node (lf 846764701413228692) (lf 35738222026797) (lf 16175177933) (lf 131953073193006))) (node (node (lf 11208417415) (lf 100617059360903) (lf 53331750395921) (lf 3326211)) (node (lf 97317584773261) (lf 26941189365777) (lf 136903762043093) (lf 3539287)) (node (lf 119307817394327) (lf 828762948696850582) (lf 128108608643271) (lf 136349643374616)) (node (lf 1318945) (lf 1441187618913386528) (lf 1657386792527724592) (lf 13825949754))) (node (node (lf 11476770955) (lf 15637815465) (lf 123709085524113) (lf 3359007)) (node (lf 10403111059) (lf 132503030833297) (lf 8265118743802991411352) (lf 3457393)) (node (lf 32437673615379) (lf 66524816023593) (lf 136904835915977) (lf 100066161770526)) (node (lf 53330676293661) (lf 127008023060679) (lf 134706483716307) (lf 16241279040))) (node (node (lf 1171471) (lf 11745452171) (lf 14430134419) (lf 3457327)) (node (lf 30238650343447) (lf 102816485367955) (lf 15101321423) (lf 3383707)) (node (lf 12550660251) (lf 4094124059) (lf 16040878283) (lf 524323)) (node (lf 1008894837821505688) (lf 15638012103) (lf 16443662517) (lf 15369764960)))) (node (node (node (lf 1105927) (lf 1876141) (lf 15906480331) (lf 16443613373)) (node (lf 7600770206283894702214) (lf 11142049619144025096206) (lf 999917878962176198) (lf 3178821)) (node (lf 118208171532423) (lf 16443187381) (lf 1089997568963535010) (lf 100065759117336)) (node (lf 1302559) (lf 11658617006051033448476) (lf 16175194343) (lf 12214362166))) (node (node (lf 84122371432583) (lf 6715398561535624495238) (lf 123709085573325) (lf 3514795)) (node (lf 7674638247921714299016) (lf 62126769446959) (lf 123709622509721) (lf 3440993)) (node (lf 119309428007061) (lf 101167352037526) (lf 1071984270166999206) (lf 102265050841116)) (node (lf 53328528793629) (lf 811075) (lf 132507057660081) (lf 15369453626))) (node (node (lf 13624270987) (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 3490079)) (node (lf 14161240211) (lf 1080961229026328720) (lf 14966939803) (lf 3309941)) (node (lf 87421711769739) (lf 101717107974297) (lf 132506789159081) (lf 117658348077086)) (node (lf 53330676293649) (lf 127007486173319) (lf 134156727894226) (lf 15034073184))) (node (node (lf 87420906365067) (lf 4094009387) (lf 6241820755) (lf 3326259)) (node (lf 47830836371475) (lf 133603213631667) (lf 1826975) (lf 10939924496)) (node (lf 1286173) (lf 11584825526706189451290) (lf 130857723248842) (lf 1687715)) (node (lf 319523) (lf 15638143177) (lf 9150688575524852891828) (lf 136354475212896)))) (node (node (node (lf 2617434119) (lf 56628540203047) (lf 15906480269) (lf 1933500)) (node (lf 44533509398541) (lf 1360112928808026126) (lf 1777753) (lf 3293509)) (node (lf 7895918115861830975622) (lf 1499191) (lf 1876195) (lf 13825671192)) (node (lf 1288047087694561294) (lf 12685107373) (lf 1958095) (lf 12214640694))) (node (node (lf 92919001391241) (lf 3825606697) (lf 132505178595529) (lf 3457297)) (node (lf 3422724115) (lf 35737416572945) (lf 136904298930389) (lf 3228003)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 1071983720075411622) (lf 15369207836)) (node (lf 35736342749201) (lf 1876169) (lf 1085498367919390896) (lf 548928))) (node (node (lf 7453250302387237781643) (lf 102816082665643) (lf 1728595) (lf 3227941)) (node (lf 86321931657363) (lf 63225610018867) (lf 14899822746) (lf 3424633)) (node (lf 10537361555) (lf 136901614297241) (lf 9150634525732254580904) (lf 126454441230366)) (node (lf 88521357598865) (lf 1035945575462789254) (lf 133605831098546) (lf 16107815024))) (node (node (lf 96216999387271) (lf 12684992683) (lf 14564368595) (lf 3506487)) (node (lf 100615582834835) (lf 8929043885775664726162) (lf 1843297) (lf 9664200720)) (node (lf 51131384569877) (lf 102816351084699) (lf 130857051963562) (lf 1876131)) (node (lf 1368227) (lf 13893214411) (lf 1693419988130267192) (lf 133056342933606))))) (node (node (node (node (lf 1138823) (lf 1384611) (lf 13893197963) (lf 136904835801273)) (node (lf 96217938911371) (lf 15906250925) (lf 16443416725) (lf 3350935)) (node (lf 100615582834823) (lf 7852204085) (lf 123709958062240) (lf 131951059927056)) (node (lf 103914386186381) (lf 102816283967642) (lf 16175177901) (lf 100067235512366))) (node (node (lf 10134610055) (lf 100616656707719) (lf 8781650092016033906830) (lf 3195139)) (node (lf 88520417992841) (lf 1071953480082833550) (lf 66526426865689) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 1612345848116297798) (lf 126454038577176)) (node (lf 999887088878043278) (lf 35738222010417) (lf 62129454063665) (lf 136351656640566))) (node (node (lf 2885902347) (lf 15637749927) (lf 123709085556881) (lf 3244315)) (node (lf 10134659219) (lf 97318524493969) (lf 136904298930329) (lf 3244397)) (node (lf 17044376608787) (lf 35737953542169) (lf 136905372803303) (lf 10603487262)) (node (lf 53328528777241) (lf 1630279) (lf 7852679251) (lf 1876032))) (node (node (lf 112710479126669) (lf 11611234443) (lf 118211795902611) (lf 3244331)) (node (lf 954862087519248530) (lf 102816619602099) (lf 1567303803253391388) (lf 3244411)) (node (lf 10671579283) (lf 1531963) (lf 15906660555) (lf 12215148598)) (node (lf 123705863938193) (lf 5973286921) (lf 136905641320661) (lf 126458199326806)))) (node (node (node (lf 1335435) (lf 1482921) (lf 7315529805) (lf 136904768684216)) (node (lf 113810124955783) (lf 8707709976289488486540) (lf 1540279456911376406) (lf 3506497)) (node (lf 118208171532435) (lf 16443154611) (lf 1859683) (lf 86871619387416)) (node (lf 846764701413228684) (lf 35738222026781) (lf 16175177901) (lf 136351119769646))) (node (node (lf 13355901063) (lf 127005875364007) (lf 62128917192777) (lf 3350935)) (node (lf 114910844559501) (lf 62125695688749) (lf 119311441764505) (lf 3244381)) (node (lf 101715094462601) (lf 101167352135846) (lf 128108608643239) (lf 86871887822876)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 1657386792259289136) (lf 117660227125306))) (node (node (lf 13624254603) (lf 12416524425) (lf 132505178546321) (lf 3408159)) (node (lf 12013723795) (lf 132503030800529) (lf 9150562459341049888920) (lf 3482023)) (node (lf 32437673615371) (lf 66524816023577) (lf 136904835915945) (lf 102265185058846)) (node (lf 35736342700049) (lf 118210990497927) (lf 134706483716275) (lf 16643981376))) (node (node (lf 25840603766799) (lf 12550758539) (lf 133605092909203) (lf 3506479)) (node (lf 47830836387863) (lf 133603213615283) (lf 15101321375) (lf 83572547584016)) (node (lf 12550627475) (lf 3959840811) (lf 16040878251) (lf 1335360)) (node (lf 1008894837821505680) (lf 14564335817) (lf 16712114389) (lf 126458870415456)))) (node (node (node (lf 1006706695) (lf 1876149) (lf 13758980237) (lf 1999084)) (node (lf 7600842263877932630150) (lf 1360113478899417126) (lf 999917878962176150) (lf 3195205)) (node (lf 118209782210711) (lf 12685058197) (lf 827491) (lf 102264782405656)) (node (lf 17044242358287) (lf 103916399665309) (lf 16175194319) (lf 13825916982))) (node (node (lf 110510650499207) (lf 8486285992611741450374) (lf 132505178595533) (lf 3547567)) (node (lf 7674638256168252850316) (lf 62125695688721) (lf 136903762043081) (lf 3490145)) (node (lf 119309428072601) (lf 100617260679318) (lf 8781695141208057757862) (lf 10469507100)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 132506789224625) (lf 126456320278586))) (node (node (lf 11476885643) (lf 1400875) (lf 8855378520966094717072) (lf 3522847)) (node (lf 14161436819) (lf 1080961229026295952) (lf 14161633435) (lf 3342709)) (node (lf 102815008792731) (lf 136901614297269) (lf 136904835670185) (lf 123155906297886)) (node (lf 88521357631641) (lf 127008023044231) (lf 134156727894194) (lf 1687653))) (node (node (lf 96216999387275) (lf 4094009357) (lf 7852499029) (lf 3359031)) (node (lf 47830836371463) (lf 133602945163411) (lf 14967038159) (lf 95667175669776)) (node (lf 33537051025429) (lf 103916399648939) (lf 130857723248810) (lf 14362632278)) (node (lf 352291) (lf 15638012041) (lf 2039929) (lf 16108003440)))) (node (node (node (lf 9597689991) (lf 88859811120682653817520134) (lf 1062963875027697804) (lf 16376496316)) (node (lf 82208726765350394861289480) (lf 792729753094504590) (lf 53332287348821) (lf 3342661)) (node (lf 7896026202252887867526) (lf 31339772698647) (lf 1908965) (lf 117657945423896)) (node (lf 122606218076311) (lf 12685107357) (lf 1958063) (lf 15369420854))) (node (node (lf 110511187435657) (lf 3825541129) (lf 114912858284177) (lf 3490065)) (node (lf 1812127763) (lf 62126769446953) (lf 123709622493337) (lf 3342691)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 1908841) (lf 126454307012636)) (node (lf 53328528793617) (lf 1745101) (lf 1085498367650955440) (lf 1687616))) (node (node (lf 86321394720907) (lf 96218878664843) (lf 47834460741651) (lf 3260709)) (node (lf 117108257235091) (lf 63225878470707) (lf 14094516378) (lf 3449251)) (node (lf 102814874558603) (lf 136901614280857) (lf 9150666052578913616040) (lf 131951999451166)) (node (lf 123705863954585) (lf 1035945575865442438) (lf 2007157) (lf 16242032754))) (node (node (lf 113809185431687) (lf 11611234445) (lf 16443416787) (lf 3522871)) (node (lf 118207768879251) (lf 8929061900174174208146) (lf 1585320401323098144) (lf 13825605648)) (node (lf 85835946946058649289785356) (lf 103366643826858) (lf 1941613) (lf 15436374118)) (node (lf 1400995) (lf 1679563) (lf 1693419988130136120) (lf 136354877866086))))) (node (node (node (node (lf 1204359) (lf 1417379) (lf 13893197963) (lf 136905574121688)) (node (lf 113810124955787) (lf 12684992653) (lf 1761367) (lf 3375425)) (node (lf 118207768879239) (lf 12416622771) (lf 123709957996704) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 1548349) (lf 1941709) (lf 11677466670))) (node (node (lf 11208351879) (lf 127005875314855) (lf 1712209) (lf 3227907)) (node (lf 114908697059465) (lf 1071952929991475342) (lf 66526963769369) (lf 3424599)) (node (lf 119307280507029) (lf 101717107957911) (lf 1612345848116297766) (lf 131951596797976)) (node (lf 999887088878010510) (lf 1441187618913452080) (lf 1657386792527921232) (lf 12482773050))) (node (node (lf 9597722763) (lf 12416589993) (lf 132505178579089) (lf 3326235)) (node (lf 10403094675) (lf 132503030849705) (lf 136903761928345) (lf 3285391)) (node (lf 17044376608779) (lf 66524816023605) (lf 132506789404873) (lf 10940039198)) (node (lf 35736342732817) (lf 12027736542807803314182) (lf 64329148424243) (lf 15435874368))) (node (node (lf 918828891648401546) (lf 102816082649227) (lf 16309199059) (lf 3359023)) (node (lf 1237015) (lf 100617462112403) (lf 1843423) (lf 3277179)) (node (lf 102815008776331) (lf 4094124083) (lf 15906660523) (lf 12482723875)) (node (lf 123705863905425) (lf 14027399367) (lf 136905641320629) (lf 133055269191766)))) (node (node (node (lf 1335443) (lf 1876137) (lf 6241755149) (lf 942139)) (node (lf 113811198697607) (lf 1433647) (lf 1540278906820018198) (lf 3522881)) (node (lf 118209782145171) (lf 12685090997) (lf 13060808269526108487714) (lf 10200834072)) (node (lf 846763051944411276) (lf 35738221977629) (lf 15906480301) (lf 102266795671606))) (node (node (lf 13356032135) (lf 127005338427527) (lf 53331750363153) (lf 3449251)) (node (lf 6493974569610265067656) (lf 62125695688745) (lf 123709622509769) (lf 3318163)) (node (lf 119307280507017) (lf 101167352135830) (lf 131407143526567) (lf 10940022812)) (node (lf 18144022470673) (lf 581699) (lf 132507057856721) (lf 123157785346106))) (node (node (lf 10403045515) (lf 15637881001) (lf 132506252353681) (lf 3440927)) (node (lf 14161207443) (lf 797232803100295312) (lf 14967005387) (lf 3506545)) (node (lf 10404224881745549475850) (lf 94298575369917379513745432) (lf 136905372803273) (lf 10603724830)) (node (lf 53328528744465) (lf 127008023109831) (lf 134706483585203) (lf 1687619))) (node (node (lf 25840603750411) (lf 6862972516324592599178) (lf 16309182611) (lf 3522863)) (node (lf 47832447000599) (lf 133602810945683) (lf 1827031) (lf 85771570872336)) (node (lf 12550627467) (lf 3959840795) (lf 16040681643) (lf 1335363)) (node (lf 1008894837687255184) (lf 15638077641) (lf 16712114357) (lf 131956428636256)))) (node (node (node (lf 1543626759) (lf 1026919682631073954) (lf 15906513101) (lf 16376496316)) (node (lf 7600842271574514024582) (lf 1360113478899417102) (lf 999917878962077846) (lf 3227973)) (node (lf 118209782145159) (lf 16443220149) (lf 860261) (lf 10201071640)) (node (lf 1288047087694594070) (lf 12685107381) (lf 16175194287) (lf 117659958689846))) (node (node (lf 92919001325703) (lf 8486322021408760414342) (lf 114912858316945) (lf 3383707)) (node (lf 7674638256168252850312) (lf 35737416605713) (lf 119311441666201) (lf 3514795)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1044962122311188646) (lf 13825703964)) (node (lf 35736342749209) (lf 1679561) (lf 1085498367919587536) (lf 131953878499386))) (node (node (lf 13624369291) (lf 32438747504683) (lf 8855446076609906966672) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1080961228892078224) (lf 14899888330) (lf 3252619)) (node (lf 10671595675) (lf 101717107875993) (lf 9150666052579048063144) (lf 10604027934)) (node (lf 88521357631633) (lf 963883583378350214) (lf 134156727763122) (lf 1876174))) (node (node (lf 113809185431691) (lf 7315365933) (lf 6241820693) (lf 3424567)) (node (lf 47832447049751) (lf 133603213598867) (lf 14967038111) (lf 100065222246416)) (node (lf 33537051025421) (lf 103916399648923) (lf 130857723052202) (lf 15033720928)) (node (lf 417827) (lf 8560262142083443769480) (lf 66527500640313) (lf 16242221170)))) (node (node (node (lf 10134560903) (lf 100617059377319) (lf 8781650092566125297862) (lf 1958111)) (node (lf 82209907429036952849072140) (lf 1071953480082866342) (lf 66526963769431) (lf 3211591)) (node (lf 7896026205551422750854) (lf 1396146674501828646) (lf 1941733) (lf 123155503644696)) (node (lf 720663361889681550) (lf 12685058205) (lf 16040911055) (lf 126456051843126))) (node (node (lf 900812294115631238) (lf 11879653543) (lf 132506252353743) (lf 3424537)) (node (lf 3422740499) (lf 62126769446929) (lf 136903762026649) (lf 3359079)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 66528037642343) (lf 131951865233436)) (node (lf 53330676293663) (lf 1876173) (lf 1085497268139327664) (lf 14362001472))) (node (node (lf 112709673787531) (lf 11745468587) (lf 12470512450370236071954) (lf 3309861)) (node (lf 99516339658901) (lf 63225610002451) (lf 122059885199514) (lf 3539321)) (node (lf 10537361547) (lf 136901614182553) (lf 16040960227) (lf 133051511095326)) (node (lf 123705863954577) (lf 1646665) (lf 66528306159701) (lf 16644685944))) (node (node (lf 96217938927759) (lf 15906218155) (lf 14295916693) (lf 3211577)) (node (lf 87421443301511) (lf 1482805) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 103914654638235) (lf 103366643826842) (lf 1639370194458083372) (lf 16107462768)) (node (lf 1466531) (lf 13758980235) (lf 1693419987324829752) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1a402c4690925 0x1bea403c2b5057e 0x1bd640386f50566 0x1082403c3ed0785) (w 0x1afa404c42507ce 0x1bac32546bf8dd6 0x65c406c6871017 0x20463758686901f)) (q (w 0x1a3a409c0cb06fd 0x18cc346468f8c6a 0x135a40ac653075a 0xdfa40bc5730b96) (w 0x1b7436d48198286 0x17ec40ec6891037 0x20862888530903f 0x199a25bc4b70785))) (q (q (w 0x1b7435948238dd6 0x209628086db8db6 0x6fc28048278bfa 0x20ae29f85f89053) (w 0x66c416c80b0d61 0x20c637586d8905f 0x20ac29286bf0db1 0x1bac34045258a7e)) (q (w 0x1fe421887028d03 0x1a6c357865e8ff3 0x199a419c3b50406 0x20c433a48119022) (w 0x20d620184d69063 0x135a41bc2450ab9 0x94211483988d2 0x201e20888069077)))) (q (q (q (w 0x10de21b843d0785 0x195221ec2f5065d 0x1b5c36246558c6a 0x15fe101857f0cb6) (w 0xa9a31ec6b70c79 0x86c14a465b84d2 0x20f612a83808d8b 0x199c0cc82970286)) (q (w 0xcca31bc6370c96 0x15ca325c1050456 0x208c36446678b96 0x210615983ac907f) (w 0x210e33586cd0ca1 0x21163a482690e99 0x1bfa423c107092d 0x16b2424c1bf0376))) (q (q (w 0x1b241d685010bee 0x422fbc6870d62 0x6a2364c1ff05ee 0xd0418f484b822a) (w 0xabc2a185a8909b 0xf9c1f684968a87 0xa8c0298576909f 0x214612f82c30b0a)) (q (w 0x2062429c8430331 0x3ac0cd4819870e 0xc1c17c48558372 0x9ec13f861690af) (w 0x1a06340868690b3 0x201a42dc5810b6d 0x1364282850708f6 0x175a42ec4e709b6))))) (q (q (q (q (w 0x16042b9485f8bc6 0xeac406819a90c3 0x21961ce87a690c7 0x1ad23bac7750021) (w 0x21a634688678d6e 0x19da435c4490a11 0x57c008462f8c5e 0x19de0b0876902b6)) (q (w 0x423b6c76d0021 0x1da400847778eee 0x21b61e7841e8ed3 0x12f41e184330a0d) (w 0x13ac437c5050986 0x12de25684b690e3 0x19aa439c22d053d 0x1a2c14c866b8c62))) (q (q (w 0x21de21983c290eb 0xf0c3bdc77b0021 0x19d6375867490f3 0x1a1a43dc81d0bf9) (w 0x21fe191887d8cea 0x1852440c6330cf5 0x201c441c51f0a42 0x141c443c4d7110b)) (q (w 0x1b74353488989ce 0x1234445c64f0d4f 0x1a9637586a4911b 0x47a375c62f0c9d) (w 0x1d94008488f8196 0x18d631a866e8ecb 0x1e92337c22d0669 0x22463cc8797093e)))) (q (q (q (w 0x194a449c6a50d61 0xd043f946338c66 0x1962329c7990f82 0x2256101867f0dc6) (w 0x225e0b380870349 0x226628f85210c2d 0x18b6101862d0cc1 0x692330c40509b5)) (q (w 0x3e40d1489b810a 0x182a44fc163113b 0x14842ea48a18bc6 0xdfc02a837c9147) (w 0x229e43483aa914b 0x1252454c16b0351 0x21c3b648ab88d6 0x7ec0ff8334915b))) (q (q (w 0x22b645687bc915f 0x1752458c2690aed 0x14442ba48b38bc6 0x22de2758620916b) (w 0x4245cc1650345 0x178c30348bb82ca 0x8b42d08538917b 0x230611682a6917f)) (q (w 0xd42461c8150335 0x22bc0084351912a 0x1dce3b98010912b 0xa8a457c30b01c9) (w 0x210c0cd48c584ce 0x119424a48c78532 0x7ec11a48c9895a 0x16e41f7855a846b)))))) (q (q (q (q (q (w 0x148430448cb8b76 0xbc419748cd8a3a 0x18c436548cf81f6 0x9ec144857691a3) (w 0x235615883ac91a7 0x235e0258051015d 0x40c46cc1d50345 0x95416c837c91b7)) (q (w 0xf4421248dd870e 0x238612783f691bf 0x238e183830f06fd 0x195c311c6e10c45) (w 0x17ea472c2030006 0x177c2fe48e78a7a 0x23a625385fc8bbf 0x23ae14b88110755))) (q (q (w 0x1dda476c3e707b5 0x20c42ff48ef82ca 0x23b421048318646 0xd0439548ed884a) (w 0x5ac26c48f1867e 0x20f61c3883c91e7 0x17f247ac43b0785 0x23c43de48f78686)) (q (w 0x23a61a188e891f3 0x144a294c21b0a51 0x69a289c2010a36 0x15c2bd48fb811a) (w 0x100c21248fd80aa 0x144029857a91ff 0xeb443e884c9203 0x24161a083ac9207)))) (q (q (q (w 0x1ef2483c38d0f79 0x14fc2ff4909857e 0x24362c085749217 0x18c636586310d15) (w 0x1b2e2ee83870c31 0x1d3a487c5810c29 0x11ac26f49118682 0x12042f9491382da)) (q (w 0x245e43e8320922b 0x177430c49198752 0x24760b684d89237 0x247e30d83170c29) (w 0x248613d82810545 0x135a491c23f0545 0x11f4238492588ce 0x24a62be861a924f))) (q (q (w 0xe122a3c5470b6d 0xac4382492b82d6 0xa3c159878b8f16 0x1e2e37a878a925b) (w 0xf62497c3430f99 0x24c624c849507d2 0x1b02499c46909bd 0xf3c21246c18dba)) (q (w 0x167c43649358b3e 0xac017849890db 0x1ef404688ac926f 0x24e610882d6915b) (w 0x16dc2dd824b0ab5 0x12a425783c28ab7 0x24f614083a29277 0x144a49fc4c10785))))) (q (q (q (q (w 0x250e2bc89418b32 0xb4a4a2c4a30bf9 0xe12169c2d50416 0x93c2ac42d585b2) (w 0x21da4a3c6070c16 0x19ac14b44398872 0x2526120823490ef 0x253619a894b865e)) (q (w 0x253e08581a301a2 0xc82388c7110021 0x188c34949518c5e 0x1f72311c3b50006) (w 0x81400846938bae 0x112622483c2840b 0x17524a9c0730349 0xbcc19a49558a1a))) (q (q (w 0x2566179838492af 0x256e28383ed0a09 0x18524aec3870c35 0x25861e1895f8902) (w 0x13f24b1c3e907ad 0x10c428048a7914e 0x1b3e35b86ce92cb 0x136a4b3c4690929)) (q (w 0x12dc423496987fa 0x25ae23384d8908f 0x25b62cd8403083d 0x181a4b7c4a109f9) (w 0x182a4b8c555096a 0x12524b9c607049e 0x1ffa4bac49907d2 0x22d24bbc60f08d2)))) (q (q (q (w 0x222c24548b58b32 0x3b40cb4979832e 0x25f617985da92f7 0x14e2173c2e7065d) (w 0x174a4bfc3ef07ce 0x1bac0cd49818a22 0x173c2f949838642 0x21ec1d445cf861a)) (q (w 0x14140f2845490f7 0x26161de83b90a06 0xf0a4c3c5450b79 0x24fa4c4c4c3097a) (w 0x110c224493f8976 0xc3418b837c8893 0x20b641685009317 0x5240cb498d8332))) (q (q (w 0x129c41285fe931f 0x248c15348258a7e 0x10824c8c5a31247 0x15ca4c9c057009e) (w 0x1b3c35a49958b0e 0x1b3e0ab81a48d6b 0x67a4cbc4090af5 0x1aa24ccc07303b6)) (q (w 0x66a354c3211102 0x65a440c48b1116 0x22340cb482d905a 0x266e1368958911b) (w 0xcca4cec23f0469 0xed24cfc22506ae 0x16bc303469d8d3a 0x19f6348867c9343))))))) (q (q (q (q (q (q (w 0x268e249802d0929 0x26962108029083d 0x269e4d183d90925 0xf6e20f89a507b5) (w 0x140a20fc4b1128d 0xac11a49a98962 0xf0a4d5c32d065e 0x3dc0cb49ad8b0e)) (q (w 0x14cc120860c935f 0x89c29949b18a9a 0xba42ea49b38a9a 0x1a5c1da49b58bce) (w 0x14cc01783d68d2f 0x20dc29d49b78a62 0x151430348378a62 0x26ee2f186149373))) (q (q (w 0x15624dec3fd09ad 0x1a6c1da49bf848a 0x270636d85f88d37 0xea24e1c5910ab5) (w 0x18524e2c5ff103a 0xf3c24949c78bd2 0x272e2a285b69393 0xeb24e6c34d10f5)) (q (w 0xac19649cf867e 0x9ec30d49d1865e 0x32606488ae93a7 0x8ca17ec1ff05f9) (w 0x14842f9423383f6 0xbee0ff82fa8be7 0x8da137c1fd04dd 0x7fc17c423783f6)))) (q (q (q (w 0x155e28e855685f3 0x15722acc51d0ab1 0x7fc42b455d8a3a 0x22be277893290af) (w 0x2452436c4f510d9 0x14842e749158a42 0x24ce27489a88b9f 0x9622f0c5190bc1)) (q (w 0x7dc171425983ea 0x7de0fb82e085c7 0x872170c3b108bd 0xebc1e3421d83e6) (w 0xec60fc850e875f 0x267a1e3c0fd1191 0x13c441a445f820a 0x20d62cb88508a1f))) (q (q (w 0xa428c7831175 0x18ac00146298c52 0x189631280028c57 0x80a001c6270005) (w 0x196410146278cae 0x196632e82028caf 0xed2101c65f0405 0x1a641da465d8d2a)) (q (w 0x197e3728610876b 0x1922308c6e70c21 0x1b7431f46498dd2 0x18ee366863a8c7f) (w 0x190a320c6b70c81 0x1b8433146438d22 0x189637186248cc7 0x197232bc6e30cad))))) (q (q (q (q (w 0x1b5c35d465d8dc6 0xe36b80028d23 0x196234ac6d70d2d 0x1b1c1da46598d8e) (w 0x18a63578628876b 0x191a34bc6af0d35 0x1a1433946478d0a 0x18ae342862a8ce7)) (q (w 0x420fdc1fb0021 0x80400842098412 0x7c60f880108403 0x420fec1fd0021) (w 0x81c00841ff83fe 0x1a163b78010840f 0x4234cc7790021 0x1df4008469b8e8e))) (q (q (w 0x1ade3c080108d5f 0x4235dc77f0021 0x1e0c00846c78e5e 0x4637980108d9b) (w 0x85a004c009042d 0x3c10b400d801a 0x14541d983b0801f 0xec623e85ce842f)) (q (w 0xbe21d9c3fd0ae5 0x8411a45158462 0x1b5e01383348b9f 0x1b76006800903fd) (w 0x2532370c38d0751 0xeaa371c007019e 0x18c42d546e58d1e 0xfe41ed46e78756)))) (q (q (q (w 0x1ba62c5855a87b7 0x1bce2ea847d0bb5 0x18aa397c5930c41 0x1d1e0cd80f501e6) (w 0x1dbe22281e50a0d 0xeb43bcc81d0bfd 0x16dc154853d0efb 0xb644aa477f8b76)) (q (w 0xbd4085832e8f03 0x22ee22d84d88f07 0xea2464c0ed12f1 0x11f430c4955901a) (w 0x26a601381fa933f 0x1b641d486cb0bf9 0x1b2e35586a50d1e 0x136a4eac079034d))) (q (q (w 0x1b2c24549d782d6 0x276620184da8d97 0x18824edc4e70a09 0x277e27589dd8b36) (w 0x16b24f0c5ed0c29 0x1b8a318c3ad0c62 0xc5c30d46e381aa 0x279618b85f293c7)) (q (w 0x279e0d181270311 0x186a4f4c0290931 0x229a4f2c61513ca 0x40c24a49eb8396) (w 0x257c4f249ed89ee 0x27c60e883a893df 0x27ce1f583e70b6d 0x27d62dd83ef0b71)))))) (q (q (q (q (q (w 0x20824fbc103092d 0x14442b948218b32 0xc142f049f98b32 0x17524fdc5f90bfe) (w 0x30417049fd8bd6 0x1362060c489091a 0x1ab427249ff82ae 0x160c1d944e58d2a)) (q (w 0x1a5620a80b08767 0x13f2356c59110b5 0x22ba42dc3a910d2 0x4244b34a0182be) (w 0x28162cc86209407 0x5bc503c40909b5 0x282e2c886209413 0x28360b7840909b9))) (q (q (w 0x136a2e2c5c50915 0x14ca507c40902d2 0x27aa508c53b07d6 0x199c48749eb871a) (w 0xbea333c5910b02 0x28561c08a138612 0xf3424b4a17870a 0x27ce4f984929433)) (q (w 0x286e1f683f30d59 0x164450ec4ef0c41 0x160450d89f2943f 0x102445749f38b22) (w 0x207e40f83a89443 0x288e2f582ed0ba9 0x9b4512c15d0701 0x136c0698470944f)))) (q (q (q (w 0xef41fe89bd1453 0x3441974a2b89ce 0x28be2248506945b 0xe02518c4e71415) (w 0x12a42824a3384c6 0x21aa51ac4e9145e 0x161c4f2486b9436 0x28e6179832c946f)) (q (w 0x4fc0a080c501c9 0xccc18382fc818b 0x4441188141866a 0x28f619b86089477) (w 0xf0a51fc5830ae5 0x9ba255c4b50956 0x152c29844b580aa 0x14c41f489b69483))) (q (q (w 0x131c25f83c29487 0x160e2c185b6948b 0x186a514ca2909ad 0x1362523c58911a6) (w 0xd543044a4982b6 0xff44ca4a4b8bde 0x16241cd861a932b 0x17bc1cb8618949b)) (q (w 0x186c1bc8578949f 0x29461fe89690b0e 0xdf41c080d105f5 0x265430f8a5094a7) (w 0x29444a0862094a3 0x295608481e89283 0x182a52bc2f10669 0xe8430d4a5986aa))))) (q (q (q (q (w 0xd643064a5b8b12 0x183252fc54d14bb 0x15442dc8a61848e 0x1ab2531c5810b22) (w 0x11242c14a658892 0x299e23785da8b07 0x65a534c2890c31 0x104c26b4a6b81d6)) (q (w 0x29b623484ef0956 0x175a537c2f306fd 0x26ea538c5e705da 0x5ac1c04a6d94da) (w 0x29d603180ae94e7 0x26ea53bc4f30349 0x29ee1e18a798b16 0x1e2253ec47b0a1d))) (q (q (w 0xfe45144a7f93ba 0x2a0e1fd83c29503 0x125a542c27f04dd 0x251a41dc3d11076) (w 0xe8a4a3c3b90bda 0x17b41e14a87861e 0x2a2e23e850e9513 0xf0a540c3bd1501)) (q (w 0x51c3a349e193c2 0x28dc1e147478332 0x286c4af84c8946f 0xfec51f44c98b02) (w 0x37406b4a3f8b36 0x1b6e36d84fc81bb 0x66a2e3c5c70641 0x109c3564a8d81ee)))) (q (q (q (w 0x2a460b7899a951f 0x11b6236810f0929 0x258247ac43511e9 0x12324b0c5811436) (w 0xddc26c4a93878a 0x17a423386190bb2 0x1b4e34b86d2952b 0x29fe3c484f114fd)) (q (w 0x140254bc6b50a01 0x11bc5244a99893e 0x125c06789c89493 0x272254dc3cf09ea) (w 0x20da54ec47d0902 0x140241bc53107e6 0x162c4f249c19382 0xd7c30649e5877a))) (q (q (w 0xf245204a9f8a9a 0x105c1e14a418b3e 0x259435a85ac9543 0xa241d146b58862) (w 0x27de25b89f692cb 0x182a551c10b0345 0x18042db4aa58bde 0x69a553c58b0c2a)) (q (w 0x10540334aa98202 0xac06781fa882b 0x2ab608981a89557 0x1d92557c2670701) (w 0x95414b4ab182a2 0x100c23784de9567 0x2ade1a687a4956b 0x15ea55cc2690709)))))))) (q (q (q (q (q (q (q (w 0x54c5584abb8a22 0x1cc40e387909563 0x2afe1368384957b 0x216a560c4030841) (w 0xea242dc4a7069a 0x137a561c389068a 0xc241c24ac582d6 0x343b24ac78702)) (q (w 0xe02564c79d001e 0x245644acb82c2 0x120423d85d29593 0x2b3e1ce861a959b) (w 0xe02568c07b0549 0x14445664ad384d2 0x59407c81a895ab 0x264411b82a695af))) (q (q (w 0x1b9637286aa95b3 0x20a256dc3090c31 0xbc15348939126 0x136c06984d695bb) (w 0x2b86111853295bf 0x2b22369c6d313f5 0x110428349fb8f3a 0xacc29f877c9593)) (q (w 0x290c1f983c28efb 0x290e288859915aa 0xdf2571c223053d 0x16ea572c38101a2) (w 0x7243964ae78502 0x2bae10c829895d3 0x125a576c30d05f5 0x20c2577c4931556)))) (q (q (q (w 0x14c429d853d0432 0x33401281fe95e3 0x82c16188ca95e7 0x2bde208845295eb) (w 0xeb257cc3290709 0x3340ff487f90fe 0x174c18682f895f7 0x43445c4afd8bb6)) (q (w 0x174c18685da9173 0x9cc4724aff88d2 0x2bfc17c85da91cb 0x8b41994aff88d2) (w 0x7f40fd82a69603 0x2c1609a81ee9607 0x8ca43fc33f10fd 0x8ce298853b048a))) (q (q (w 0x2c1e1c681c70755 0x15ca477c16911dd 0x68a542c57b150a 0xe143d54b09821a) (w 0x1c4216ec2d905ba 0x14ea585c71d021a 0x100c2bd4b0d879e 0x90417e832e961f)) (q (w 0x2c460a08235041a 0xa54192825505a9 0x273a16ac8230cea 0x204414a49cf8566) (w 0xfcc1f584969023 0x1a1c33a831e9627 0x2c5e05986fc962b 0x2c6601380290a75))))) (q (q (q (q (w 0x6a258dc38711d5 0x136a58ec165019e 0x42c3ba4b1f82ae 0x109c2d54b218222) (w 0x14005811c9647 0xcb40888afa823b 0x86c3f64b258666 0x25ae4b583c2964f)) (q (w 0x14ca594c99f09b1 0x86414a4b2b8a8a 0x2cbe03581a8965b 0x16da598c58f0c35) (w 0x2cd62ca8b338a9e 0x136a59bc5870c29 0x188259cc57b0c3e 0x2ce259dc561099e))) (q (q (w 0x186259cc61906ee 0x185459d8b3906ea 0xf0c1f9860910ae 0x17542e980d5166e) (w 0x185259ccacd0bc6 0x2ce62f18b390a3e 0x2cee2c4839b0c2d 0x215c183851d0dba)) (q (w 0x2ce430589730c0e 0x178c2ea85d301aa 0x15d4209857a9673 0x1d4403686fc967b) (w 0x2c9e5938798967f 0x1bea5a0c0f70915 0x2d0e3e0874f037a 0x1cda5a2c4e712d1)))) (q (q (q (w 0x2d1e3d587510292 0x2d262c885850ae9 0x1ef24c1c0f71305 0x2d362d48b4b8566) (w 0x1ada5a7c1cb0e59 0x2d463fb800d0012 0x1ecc00680090ed1 0x3fc04581a696a7)) (q (w 0x22760b2889c96ab 0xa8c14f804f1351 0x2d4e0078b529353 0x26a247dc4f911f5) (w 0x1a6a5abc38115ca 0x3c3ac8009001a 0x3c3b64b598eb2 0x2d6e3e28009001a))) (q (q (w 0x2d7611581050669 0xa7a5afc08b0ed9 0x2145af4b618b2e 0x27b409a81a696bf) (w 0x1b6c2fe4b6389ee 0x58c0b3876c8db7 0xe1413d837e96cb 0x2da650883d696cf)) (q (w 0x14ca5b5c5110a75 0xc3c1be4b6d8a22 0x91c120829e96df 0x2dce0ed89d496e3) (w 0x18525bac39b14a5 0x34419a4a6994d2 0x16342cb8af496ef 0x2de62c4857495eb)))))) (q (q (q (q (q (w 0xe025bdc59d04be 0x14e2490c25b1242 0xc1c5b74b7d8b32 0x2dfe21887da96df) (w 0x1ebc0b381630eed 0x2d8e0808b629703 0x20960e784311049 0x2c225c1c5810b71)) (q (w 0x58c5844b8582a2 0x2140084b0989ee 0xcd25c3c08b00fe 0xa40d44b898456) (w 0x2e3617d837e9717 0x2e2e27b81131715 0xe025c6c8e31719 0x2e3e0b381a500a2))) (q (q (w 0x2bce0d28af306fd 0x2bca5c8c5e30c2d 0x167432d4af3971e 0x2e3e134857a8cb7) (w 0x2e4e1dd851d136d 0xa925cac26916e1 0x2b425cbcb19045e 0x112c1e14ad18442)) (q (w 0x16bc2284445888a 0xa92225c41707de 0x187c2d7c0250056 0x2e66199832d15f6) (w 0x26fa5cdc25f1691 0x26fe304860b07e6 0x2e76204815f09b5 0x115e22b83b708b1)))) (q (q (q (w 0xc5c4c5805506fd 0x14fc2d44459861a 0xb2c1668b58973f 0x2e8e01e81389743) (w 0x2a72565c39d1595 0x243a54ec8f509ea 0x151a4f1c58113c6 0x164c2dc45478b26)) (q (w 0x16444fa4ba58a8a 0x2ea62c6861a974f 0x16345d48281174d 0x2bdc2c88a469757) (w 0x183c3af4a479756 0x112430a85e9175b 0x186c1cd874d148e 0x2702523c7590b1a))) (q (q (w 0x177454e8753093e 0x278430a87611196 0x1d543ac8435084e 0x16542dc853d087e) (w 0x82c37881c7148e 0x1d3c1d0872d0502 0x291e2c68bab0c36 0x135c26c805702e1)) (q (w 0x1d4c38684ef078e 0x14f44e0849f094e 0x11f42ee87610b72 0x72c4f085910c2a) (w 0x113c22387550786 0xa04396874f148e 0x2eac30d839b0742 0xf1e2c68759084e))))) (q (q (q (q (w 0x291e2f783970c2d 0x11242814a9d8b02 0x219c54785009757 0x16442dc4a8f8d1a) (w 0x1cb40e583ab0552 0x2ebe30d8387073a 0x2ebc1ce8b4f151d 0x154424d85810c36)) (q (w 0x7a42834a8f8e9e 0x186c5d0861f073a 0x110c2c585bf154e 0x2a3c3aa893f098a) (w 0x2d6453185510eb2 0x178c5d645bf953a 0x2a3e4b985bf0e9a 0x17bc54ec30f0c31))) (q (q (w 0x2d3e2c08616954f 0x17bc553caa70c15 0x2a3e5478b591743 0x2ebe5478601121d) (w 0x1d342d989bb1759 0x28f41d445b38d5a 0x74428086b90d1e 0x17b430c83870e9e)) (q (w 0x24fc1e1870d0eaa 0x16cc2dc858b148a 0xfb4213849b0eb2 0x2a3c2df85910d5a) (w 0x11341e145b3975e 0x28f60b084d88b7f 0x1572547c39f0c31 0xfa44104baf87e6)))) (q (q (q (w 0x161c4fc4bb187e6 0x119c28743fb87f6 0x1d641e483fb0786 0xfee27784d88793) (w 0x1a6a1e4c3c90ea1 0x27f24fcc46f0812 0x34426e49fd85d2 0x162442c88b49767)) (q (w 0x175417489b316b2 0x14442cc85e31672 0x8cc4fe8b5890b3 0x914002826b04ca) (w 0x208428885990a76 0x8bc13742658792 0x175406a82ed0d36 0x2d644d9c5eb0ba6))) (q (q (w 0x166429d824504fe 0x9941e488210a22 0x206c48885fa976b 0x14ec10889b2976f) (w 0x166413283c90a22 0x145628a869a9367 0x145400382f50465 0x97c53385158a76)) (q (w 0x26cc5ac826304ca 0x14442cc853b048a 0x16ea533c3c91042 0x2edc33443c7878e) (w 0x1d2c37882b5052a 0x1a6c58c82310166 0x157453383ef07ea 0x178c3b083c70eba))))))) (q (q (q (q (q (q (w 0x1d2428a85d50bba 0x9e413e825f04c6 0x9945da89b316b2 0x91410c853d04aa) (w 0x208428885990a76 0x1b542f042658792 0x17ec156862d094a 0x1b642d485430bfe)) (q (w 0xc7c33c867511a2 0xac09e870d0686 0x1d5c3a2828f0466 0x9f63a5853b0432) (w 0x9f43a4822f13f1 0xb6417483070616 0xbfc2f585d30baa 0x157441b8b5907ea))) (q (q (w 0x16042c487610eba 0x14f42e0875910b2 0xf24410853b048a 0x9942ba857d0af6) (w 0x1c4a132c5990a22 0x157213ec7a50946 0x128c38f42ff87de 0x12843f9430b893e)) (q (w 0x1c721e4c30b0e56 0x2a8a252c7e1094e 0x115228ac10b16ee 0x1fa22a1c3b9077a) (w 0x269a334c3c9094a 0xa7a33cc49307d6 0x33417e474580a2 0x18823a4c333065a)))) (q (q (q (w 0xfc401f47578b3a 0x1d163a282a48fc3 0x1d7a3f4c41b00cd 0x914152426584ca) (w 0x58c44a48378496 0x212e08a884b02ce 0x2bea42cc1ad14d5 0x26ce1bf838104ce)) (q (w 0x212437881d30ea9 0x27e6134898a9093 0x1d92533c93b0a11 0x132a535c0f901fe) (w 0x10525bbc3b7077a 0x13bc402404d809a 0xece2c883b2882b 0x272a402c59d1161))) (q (q (w 0x45459048b18b26 0x24d627a89349397 0x2c7a424c8491685 0xc2c2524b1f89e6) (w 0x12960808a6a8617 0x2b5a4e4c4f51391 0x13cc3674a6b89e6 0x22e627b88b88d9f)) (q (w 0x2c7236ec00f0db9 0x13c44ee4ad789e6 0x10ee21d8b34963b 0x2dca571c5a115c5) (w 0x13cc44e4b2181fe 0x2bd61098af4913b 0x2c3259ac5911705 0x45c5c4459f8b3e))))) (q (q (q (q (w 0x20ee27a883a961b 0x28ea4a3c3c1128d 0x168c56c4a3b800e 0x27de27b89f695b3) (w 0xf6a4dfc8cd137d 0x16442c143db876e 0x2d0e27884da8b07 0x25b25b9c4e71379)) (q (w 0x13dc425496d89e2 0xf6e27883da9097 0x2d4a42dc1d110b5 0x944f44b538f66) (w 0x14003817093d3 0x23062d088c09707 0x2d0a22ec45d0d2d 0x147c2dc4b898806))) (q (q (w 0x5445514bb58a3a 0x2d6c12e8206976f 0x1cd212ec2e905ea 0x28442ae4bb9838a) (w 0x28b4551455d8a66 0x13cc3104a118216 0xef422a8502945b 0x4040d14bbb8772)) (q (w 0x15cc02c826e977b 0x36441940598aea 0x2efe18b860881b3 0x14ea5e0c00f1605) (w 0x101c4764b6996d2 0x16341e34bc3800a 0x2f1623e8494878f 0x2d825e3c0cb0231)))) (q (q (q (w 0x139c26d4b6184be 0x2f2e20d80689793 0xdf25e6c5670b71 0x3c1004bcf84fe) (w 0x2f4628d8009001a 0x7ea5e9c2e50db9 0x19643414bd5801e 0x9f613e87968d07)) (q (w 0x22da5ebc53f0bf5 0x16745ab48b78b46 0x13c426f4bd984d2 0x2f7623489a297b7) (w 0xa8a5efc16109b5 0xe645e94be18592 0xa9a5f1c3850702 0x250c2bb4be580f6))) (q (q (w 0x2f9e179837c9287 0xbcc51c802b065d 0x8945e9832e97d3 0x941994beb8056) (w 0xfb43064bed804e 0x131408d4bef87de 0x8ac1534bf18962 0x2fd6116832c97e7)) (q (w 0xcbc199822717a5 0x2fe629f852697ef 0x26a25fdc1170665 0x3bc41849a982da) (w 0x2f42418c3430946 0x2f425fecb6f16e2 0xdfa5ffc35506b2 0x44c5854c01872e)))))) (q (q (q (q (q (w 0x4443884b0b890e 0x21d41d34c038216 0x301630f8b9690eb 0x8f41f2849d1065) (w 0x20a427f840f04ea 0x27c05083ab075a 0x202c31d86870d62 0x87c19940a18ca2)) (q (w 0x96c572427586ae 0x3c00481fc87cb 0x340048772881f 0x114a27fc7d7001e) (w 0x114e2dc85bd0b16 0x18ee3ec821b0f29 0x17b41e1858b0c35 0x301e2f186089067))) (q (q (w 0x2432604c4470785 0x3ac38e490d8b22 0x243bb471d81ee 0x1e5a605c00d001e) (w 0x1c7638e871301da 0x2d423cbc7eb1815 0x11a426c47eb801e 0xfb420a4b5189de)) (q (w 0x3dc1914c0b87ce 0xa5402188e4981b 0x170c2934c0f8532 0x17743c045c38bf6) (w 0x1b042fd884d0a4e 0x2de22fdc81b0c5e 0x98c5f3478184c6 0x304601281a296f3)))) (q (q (q (w 0xea2609c2b30755 0xcca60ac33f036e 0x204c0fd4c1797d6 0xcbc015831708b2) (w 0x204e1868313065a 0x230a60cc60f0fe1 0x1b52461c2b100da 0x29c01f46738ce6)) (q (w 0x1474303403f87e2 0x1bd43e440a78a42 0x91c16843f1925a 0x2c412482d08dab) (w 0xd7c27f40b5816a 0x167425a424986ba 0x12d62b9857914a2 0x273a37ac2f30bad))) (q (q (w 0x133248bc33f122e 0x1fc5f044818902 0x166c2788ac0925b 0x2f8634789f09583) (w 0x2b2a4f8c34d13e1 0x2bcc0d14c1b84d2 0x10c12c4af382aa 0xcca12cc2950532)) (q (w 0x1d2260ec231020a 0x6410e4c1f8b82 0x157200cc295052e 0x6210ec533106e) (w 0x149a00cc6270cc6 0x1fc0d245278436 0x198e13582a28c4f 0x23123f3c60f0fcd))))) (q (q (q (q (w 0x100c56f48c580ea 0x308e58c8b689843 0x2692612c15312a5 0x11bc2eb4c278806) (w 0x30ae2a286089853 0x15da616c4c50c15 0x26242824c2f87fa 0x10cc1ed4c318ede)) (q (w 0x10ce2a48b3487b7 0x1a2c46889290b55 0x30ce2f186189253 0x186a473c5dd11cd) (w 0x178c4874c358b02 0x30e64058198986f 0x30ee405836f032d 0x65c327836712a1))) (q (q (w 0x30f620b898892a3 0x140a61dcc3b0641 0x1f9c3d64c3f8872 0x1544522860c9883) (w 0x1362621c35f0b16 0x16745164c4589ce 0x312606d818a988f 0x1112625c5dd121d)) (q (w 0x31362828507097a 0x2cd2627c5970c41 0xc740cd4c51849e 0x314e58e87d0863b) (w 0x2ce262ac5ed11e9 0x25fc2a34c578a22 0x271c60445478b26 0x30262dd89f512ff)))) (q (q (q (w 0x3166038806f0c51 0x186262dc0d505f1 0x16442dd4c5d8bd2 0x1c743a94c5f8b02) (w 0x141461e89ee8ea7 0x210c14b4c3d8a0e 0x31862888b689087 0x2d0e2bd80551685)) (q (w 0x15da631c25f0aed 0x16fa632c279050a 0x2bac1994447888e 0x218c34380e71046) (w 0x16bc57d45bf8756 0x8b4580832d0e8a 0x2bae1638c508b5f 0x2e6254ec3131539))) (q (q (w 0xecc4f04b998e8a 0x1dd607d877498a3 0x182a633c5891375 0x292c2f7855907e6) (w 0x31a6140861a9497 0x27f2635c27b1751 0x16246344c6d8a22 0x16a42be89ba98d3)) (q (w 0x1832637cc070a7a 0x31c61ad854b098e 0x14122a9c5530785 0x79c6264c73927e) (w 0x17b42b08a2883cf 0x31d61a083a8989b 0x241263bc3410e61 0x20f414b49058562))))))))) (q (q (q (q (q (q (q (q (w 0x2a343a8483d8756 0xa4a63cc6871016 0xe0419982550432 0x66c1c3814301ce) (w 0x18d432a83ab0332 0x99c51242938d1e 0x2f8e0ae8be2944b 0xcd2375c6eb1819)) (q (w 0x3c004800d03f6 0x127c3ef4c7b97a6 0xea263fc4fd18fb 0x1a1c4d784fd02f2) (w 0x19ec33a863310ce 0xc322814e8cf7 0x32060b783848c8b 0x7ea37ac45b0de9))) (q (q (w 0x1b44634c8382de 0x53c32386a2990b 0x29fa061c0c305c2 0x864148814f854a) (w 0x2cfa323c2a900d6 0x1a0c1c94c8789e2 0x1a0e04489908727 0x2f924c8c06d10c5)) (q (w 0x174459c4be584d2 0x32262aa860c8ba3 0x2e92645c4f30e95 0x2b42646c2890502) (w 0x23c1534c8f858a 0x264615889909923 0x1bf2649c49f09f9 0x11640064b7f96fe)))) (q (q (q (w 0x191e3238a8c88b3 0x246264ac4f118fd 0xf0a64bc33f01de 0xb041514c998aaa) (w 0x1c4a64ec25b1937 0x1c5a55bc8f1156e 0x1c32478c8f1125e 0x24be243871d01de)) (q (w 0xa925a4c2631691 0x103a64fc2c5043e 0xd74305440f801a 0x1fa40c74ca18bde) (w 0xbec13f800b01b6 0x4f23f4cc330c36 0x17b417d80c9019a 0xec1af89731142))) (q (q (w 0x29c65086dd1942 0xec1af813c814f 0x26b454185729947 0x206c48d85fc935b) (w 0xe44101491b8d12 0x21041d5834b068e 0xcdc46a4a838566 0xa4e158868f0526)) (q (w 0x1a3c32a86470759 0xd4c63d46478c3e 0xe6c5e74ca586ae 0x3296652832e979f) (w 0x58452787e906fd 0x1fa60f68acb073a 0x1a3c1d583871865 0x182429e85a90da2))))) (q (q (q (q (w 0x16a615985e30afa 0x16242c38a45014d 0x28ca653c1e10a3e 0xff426e4ca98736) (w 0x29c09a88cd148a 0xbec0b680d51952 0x7846538a471376 0x92430440a78fd2)) (q (w 0x1a2c4688b4d0a7a 0x2ca5a6c2b30756 0x223c012844b0496 0xd7c01d8ca30c1a) (w 0x103c2f680e5148a 0x5b45e58a4f0c32 0x121c1be837f114a 0x22962c38bcf0a3e))) (q (q (w 0xe1c3098b4d0fb5 0x15f45e78581114a 0x29fc3f481e10356 0x16e2651c0a709e2) (w 0x329e30f8551059a 0x2a4a3f5c7f70fd5 0x2a7c2a685390936 0xa5410c821b0fb2)) (q (w 0x26bc0a1838504aa 0x187c3ca84ff01ee 0x1a1c40588230d4a 0x1f6a549c2b30756) (w 0x15d2655c4ff194e 0x32b630f8bd1081e 0x2a4c6554caf9106 0x291c30d83870736)))) (q (q (q (w 0x1fa40d580a71946 0x13c43de84f114fe 0x29e27984f10ea2 0x329a3f4c39b1751) (w 0xd0437b4a939886 0x15a426e4c438e12 0xdfc30d83b11947 0xec61ce81610c32)) (q (w 0x17743494ca79596 0x2d042fe845b0b92 0x191c16c86ab0dbe 0x127c33d83230642) (w 0x1f7c39b80f70682 0x13cc323c7510f2a 0x19ee3de8ca70356 0x1f4a349c3871869))) (q (q (w 0x29e27880a70cf6 0x30cc30d89271945 0x2b2c1ce81610c32 0xf0c2aa84fe8cf7) (w 0x182c2f685870b12 0x328e4668ca10c1a 0x8940fd816f09b9 0x163c20982e50dba)) (q (w 0x2914197833308e2 0x16a4651812b097e 0x233c46684870356 0x16043ed44bf86b6) (w 0x12fe53f84bf1947 0x15da655c92709b9 0x1dcc1368cb18812 0x233c30f84ff08be)))))) (q (q (q (q (q (w 0x32c2659ca4706b6 0x7ec1964cb58c3e 0x32e6004800d196f 0x12fc30d839b1965) (w 0x12fe27880a70f7a 0x22641bf8a330db9 0x2ca659c39b1467 0x11440ff803317da)) (q (w 0xa145f385f30772 0x1fa45e7828b0b1e 0x1864467821104fe 0x2fac1024bcf8c36) (w 0xcbc19982e50dba 0x32ec08287729977 0x2264467816f179e 0x32ee1368772979f))) (q (q (w 0xdfc1728a3308be 0x28ce4678bcf0702 0xddc4e882010af5 0x187c0b784d306f2) (w 0x32f665d8384979f 0x32fe46782f317d2 0x187c5fb8513132d 0x1b942454cc18fae)) (q (w 0x28343ed845b0566 0x33040738cb50b02 0x13fc24f845f0ee6 0xe6c1c388cf0fbe) (w 0x6ac1ba86e5872e 0x28344e88cbc941b 0x29fc5198bcf197e 0x7b427887bd119e)))) (q (q (q (w 0x29c27984bf194e 0x31ea25fc4f10fa6 0x31ea44cc899149a 0xd4c44c839b1106) (w 0x29c25f812906ae 0x12fe1058cb2814f 0x283636e840f0709 0x195446a831d0531)) (q (w 0xc76158868f0c6a 0x1a1a139c2730725 0x13bc3e843938c6e 0xe4e1c983ac8c6f) (w 0x1a7627184e10d39 0x29c31bc4f10c6d 0x23565e98ca4814f 0x21de328836910ed))) (q (q (w 0x149e286853d0a4d 0xa5a5e7c4f30e99 0x1bf4158899106d2 0x3dc54686510cd6) (w 0x1e82652c193167e 0x243c1c3857d169a 0x296c2f18c331376 0x1e8e652860f0f46)) (q (w 0x6ac0c981ed0f56 0x2d343ae4cb398a6 0x26ec2d983870afa 0x1d7c52d85e31866) (w 0x6ac27981ed0c1e 0x29fc2788cb3179e 0x149c3ec4b4d814e 0x315c59c83370c12))))) (q (q (q (q (w 0x1a1c3ee83a90bc6 0x193c405860f0d82 0x3dc39b838d131e 0x1d741e385b28a4f) (w 0x16ce30f82a90566 0x1eac3ca85270ea1 0x78453f81ab0a4f 0x314c2788b4d03b6)) (q (w 0x32943ca46c1814e 0x2d3662981ab0f56 0x1d843788c791209 0x322c0d584f3167e) (w 0x314c53f84f1169a 0x1f4a482c6c1014e 0x76c2788c530c8e 0x6ac360890503c2))) (q (q (w 0x241627887bc8d83 0x13c43d546c18d82 0x8e41a84b4d814e 0xeb414c838f0722) (w 0xd46336868d0756 0x26ac41983a10db9 0x32842a785510a8a 0xd6c466860d0c16)) (q (w 0xe1c61987dc8cdb 0x64c59f85bf0c1e 0x29a41cf86dc9067 0x114c2a886010c32) (w 0x19b409584c7065e 0x7b441982a90f16 0xd6c46681ab0c3e 0x2d342788a7f0326)))) (q (q (q (w 0x29e43ed44538d82 0x1f744508c6f148a 0xeac34588d10c1e 0xd6c4668737071a) (w 0x180661b87dc898f 0x19b615987db0c1e 0x9141748a690db9 0x301c0958333065e)) (q (w 0x23343ff88a10bc6 0xacc307860106b6 0x13c422981e1098e 0x2d343608a7f0356) (w 0x126c29e86b48257 0x1d72229c8a1180e 0x1d7c2f18453121e 0x13cc0d586f10b66))) (q (q (w 0x2d34095835b0c1e 0x1d42229ca7f0d82 0x4ac278845303b6 0x114e27887d28257) (w 0x92c167412b8256 0x1a1c1b88c388b67 0x302300c3ab11d6 0x18ac351869d07c2)) (q (w 0x39c41784fc8183 0x86431683330d3a 0xe3c1c883370696 0xf861d583ad0532) (w 0x1a8e43b836b0331 0x6ac3008193167e 0x2702360c193167e 0x317c2ee853d084e))))))) (q (q (q (q (q (q (w 0x1c2424f890f166a 0x1b0415482b10f16 0x13c43d58c530356 0x1b060538a7f0256) (w 0x3023c5c38d0e6d 0x20a427080f30c1e 0x1cdc24f89eb131e 0x1f7c3e787710faa)) (q (w 0x219c300807100de 0x1a1c346880b0d4a 0x3022060c78b0756 0x1f6c30787dd0b02) (w 0x1806154861f0fae 0x17e23c5cc5f0fb5 0x180228bc5190a2e 0x1b040f080c10566))) (q (q (w 0x314c53f81ab0f56 0x1f4c278812b014e 0x13cc3a840a789e2 0x29c28cc4f10257) (w 0x1604226897e814f 0x13bc0538904889b 0x18062a2860c814f 0x1b415881bf0b7d)) (q (w 0x19ac55983808b7f 0x2a344c88651070e 0x2cfc0df879501ee 0x1b0637e82b10326) (w 0x329c1ad88cf0cf5 0x13c43e881610d82 0x127427e46c194fe 0x10ac217869d0d2e)))) (q (q (q (w 0xcf4050862d0406 0x230c35c838f0722 0xac407b831d1322 0x1bf439b8795151a) (w 0x1f3c3b887d5167e 0x13c40df81930fa2 0xc2050c6c114fe 0x27431c842f047a)) (q (w 0x51c07a8625013e 0x66c1c9814502ee 0x18f431983870332 0xf82018c3510b7e) (w 0x1944405866b0d0e 0x20a4217869d0e8e 0xc204ecc95093e 0xc6c09085f506b6))) (q (q (w 0x1f543b887cf0fa2 0xc60df8a7f0562 0x1ae4018809d0fbd 0x1bf439b82b10526) (w 0x1f3c3b887d5167e 0x1b0405084f10fa2 0xc60df8a7f0326 0x210404ec87d1819)) (q (w 0xd745e8409f837e 0xa5446e83aa8143 0x18bc3358687064a 0x3d632786511016) (w 0xe441d582d50d0d 0x50c0a28c590406 0xce419e80f5135e 0xacc07b81bf013e))))) (q (q (q (q (w 0x6fc04e83ac813f 0xe74624867a81eb 0xbec452414582c2 0xeac1c38c330c36) (w 0x5b44d7880b0d0e 0x1e540df81930286 0x1c4934147949e 0x14e41fe896309ba)) (q (w 0x2a7c2a68a450c12 0x86410d87d918ae 0x13fc54987db013e 0x1dc43e7861f1952) (w 0x293c3e887950faa 0x105c05a409f8fae 0x26ec2c7841b0b16 0x1f6a05ac8a1148a))) (q (q (w 0x293415984ff1526 0x1f5c527809f028e 0x29c01881450e6e 0x27e53f84f10fa2) (w 0x1f6c15981471951 0x51404f82490fd2 0x13c43e880a714fe 0x2a4c27f409f8062)) (q (w 0x5de3eb8a4f0fd2 0x1f6c15981471079 0x202c335868702ee 0x51404f8a8d0ca2) (w 0x13c43ca87d1037e 0x27e0538a7f0062 0x1f4404f8ca70c8d 0x27e0df819309e2)))) (q (q (q (w 0x5161cd82610701 0x3220a3c0630319 0x274409f81370906 0x300211ec033020a) (w 0x19ea149c00d17a6 0xe74653837f05e2 0xe6c44c42d582c2 0x117c11e88d506a6)) (q (w 0x1dca11ec7d7020a 0x2ba18ec16f02da 0x26ac615812f05a2 0x144106860b11aa) (w 0xb9440983850096 0x16a44dd404b8422 0x18241ff8caa80a3 0x2bc5f7824b08a2))) (q (q (w 0x39c5fb412f8162 0x18cc480819b0a26 0x6fc30f806b06a2 0x1f543b887d70636) (w 0x297c4a380c486a3 0xd44097805f148a 0x13fc159803b00a2 0x12c0bb81450fb6)) (q (w 0x1cdc3eb81210bea 0x8f44678773063a 0x6fc018809f05aa 0x12e27880a714fe) (w 0x28e41c2823f11ad 0x32ec372405185e6 0xe5c27f803b00a2 0x1dcc0258a33028a)))))) (q (q (q (q (q (w 0xb5411e831d119e 0x6fc018809f0fa2 0x12e27880a714fe 0xd5c1a984bf09fd) (w 0xb5411e831d0096 0x29c018809f09e2 0xe5c1cd8a0c8063 0x14618686dc8097)) (q (w 0x2a3a02fc3870519 0x2408f409f8bde 0xf0c01e8555027e 0x2914306860b0bda) (w 0x1adc3078768818b 0x4be2f6860a823f 0x217c0a2c60f0fb9 0x1eac0ad84d105f2))) (q (q (w 0x51e1d0814682ef 0x183c03580b50fb9 0x2d63eb81bf10c6 0x63406d80650189) (w 0xacc05a83870316 0x92427f8a930fb6 0x27c07b8177028e 0x1eac3eb87950f46)) (q (w 0x29fc0c980a709e2 0x2d60188c53037e 0x187c2dd85b30b6d 0x155436e89aa818b) (w 0x5de1ad88cd18e2 0x4fa11ec0df026d 0x31c41fa89ab0652 0x183430585ed0786)))) (q (q (q (w 0xa361ad88cd148a 0x1d2216ac3a11661 0xe8416a8c33051a 0xa361ad82110416) (w 0x183430581771511 0xd6c4668a451942 0x2284122874882ef 0x240fd42d58c1a)) (q (w 0x228416a8749001a 0x1b7465c42d5919a 0xbf41228c0686a3 0x624093832f0666) (w 0xd4422f820500c2 0x1861ad88cd05aa 0x3c1998243026d 0x18603080db01f6))) (q (q (w 0x49e06f839f0315 0xccc00480210479 0x32da010c10508be 0x57c0ad82d583fe) (w 0xd6c46680608727 0x5dc0108393013e 0x2d41ad88cd051a 0x149a010c031014e)) (q (w 0x29fc27881bf0326 0x186010803118a6 0x13c43d5866d098d 0x6fc53f802100c2) (w 0x246c1d640218062 0x27e02e80ae80c3 0x10a4216845d18b1 0x25e40cb882d10ee))))) (q (q (q (q (w 0x1a8a053c36b037e 0x29c65140b5837e 0x1dc43e78c5901e6 0xd2c10180b50faa) (w 0xe2c1c4895d00c2 0x1dc424f81bf070e 0x20843ec40618faa 0x17e441583c50a7a)) (q (w 0x139423984750912 0x1f543e7849f085a 0xb3406240a78816 0x1e2c2c089e3195a) (w 0x20a421380a70fb6 0x1a9440d886714b6 0x1a1c344868d0fba 0x1841d588a70c1e))) (q (q (w 0x3040b9849f0fae 0x1e2a030c1bf14fe 0x1bf430787dd089a 0xacc15487d70fb6) (w 0x1eac3ef80610562 0xc4629802109e2 0x8622984ef14fe 0x1462018c61f1845)) (q (w 0x74c37740218042 0x3ec34d40618396 0xd0424f85fe814f 0xe641ca8b58816b) (w 0x31663b87428183 0x5de3ca83410fbd 0xa361d0839f16a5 0x1aea1c4c1531331)))) (q (q (q (w 0xe4e0068009001e 0x173a1f0c1cb0e6d 0x316c2ea43f58486 0x84482441b8ba6) (w 0x113622d84dc8043 0x1e9a22ec1b30e69 0x5743b644838c1e 0x127613c840e8913)) (q (w 0x1ed43db8bd70f71 0x6cc0de86ee897f 0xc2418b85d4837b 0xd460078350862f) (w 0x6f60de8ae90de1 0x7ea263c1af0e71 0xcbc19689d101f6 0x163e20482048a4f))) (q (q (w 0x16a60df81b90e2d 0x16ce0df81d10e19 0x89c2a68c070e91 0xe4e3fa83928b7f) (w 0x173e38d84a70fbd 0x2a922fcc4a70f71 0x14fc3e3462586aa 0x17e62fc87148c5b)) (q (w 0x18ce38d8b4712f5 0x1bf43ed88250fb1 0x22ca31cc71b0fbe 0x1554265463d8dba) (w 0x191e60388a1159a 0x1662c8858100b1 0x24c2336c42712d9 0x19ee1998499005e)))))))) (q (q (q (q (q (q (q (w 0x2c4234ecb47032d 0x5063718141005e 0x2f52351c3cf092d 0x1eda360c00d0012) (w 0x2f142f946e592ee 0x3ec1734747922a 0x1d26017823485cf 0x15ea15ac2b50d69)) (q (w 0x214c14b478b83fa 0x1fd620282d48f47 0x204e03981690349 0x208616a82311649) (w 0x2d42412c11113a9 0x594551482f82d2 0xa2e1458bca9067 0x2f7201fc01d007d))) (q (q (w 0xa3c1f8483d89de 0x214e0818b0a87e3 0x2aea43bc1011805 0xc6c49748998b32) (w 0xa361ce828c914b 0x24b2453c4f111fd 0x148422c48b38b2e 0x235e2d18c9088b3)) (q (w 0x309246ec193190d 0x13cc40948ff83ae 0x160e1df85829027 0x2ff2480c59b1785) (w 0x16842d749158b3a 0x246e30f8b988b5f 0x2eea465cbb51195 0x784618492d88f6)))) (q (q (q (w 0x258e0dd8990925f 0x16fa461c1bb1185 0x139c61e45bf86b2 0x145e28b86d292ef) (w 0x2f92369c59b114d 0x8342df48a78b3a 0x12d62c384b48b7f 0x7f24bfc05309b5)) (q (w 0xe124c8c1110216 0x9fc207499983fe 0x26ae29f86b484ff 0x25b23fac7f509b5) (w 0x183c37c49d1878a 0x183c38a46f98e0e 0x28444104a0d8e52 0x28ce47f87769043))) (q (q (w 0x28be28284bd145d 0x3400781fb16d1 0xbc40ff4a398012 0x1eb424f87ae94f3) (w 0x1bfc26387549513 0x16742ba41bd837a 0x5160a287aa898f 0x1d32319c6330ea1)) (q (w 0x183c3f54a93975a 0x183c3da47eb96a6 0x2ace60c87ae954b 0x1d843aa89ab0de1) (w 0x2aee30787b69357 0x183c3dc4acd8ffe 0x2a22401c80315d3 0x2acc401849f0fce))))) (q (q (q (q (w 0x2a2640d85168fcf 0x11a4585c40909ad 0x198e03a86629623 0x1df2455c10f1155) (w 0x1aec3888b25869a 0x1c42598c6af0eda 0x1d3a5a6c76d069a 0x7aa5ccc5a90b66)) (q (w 0x2eb605b80b300ba 0x1bea5dac2430469 0x18b42ff41cf839e 0x1acc347881b1082) (w 0x2e1a316c5010d72 0x255a5ddcb5f03a6 0x2a8a4abc2f31296 0x43c4a64bc383ae))) (q (q (w 0x252452b4bc585e2 0x227a467c0fb119e 0x1dc480489f83b6 0x2f3e47f86ba9797) (w 0xa4a4a5c94b14ad 0x32025eac3810736 0x28243b64bdd84ce 0x2f9461087bc97cb)) (q (w 0x2f54130829297cb 0xbc451381fe8527 0x1222513c39d06fe 0x1d3c0d9873502b2) (w 0xd34376448996ca 0x2d9629f877d056a 0x1c943fc834d0c59 0x33c48e472596ca)))) (q (q (q (w 0xd8c12680b68ff3 0x6a419581eb0daa 0x140410c84270ff2 0x1ac4118867052a) (w 0xeac47586870d1a 0x9541c3839d0e4a 0xe14600837f04c6 0x13ec5048b3105e2)) (q (w 0x98e53f8be50566 0x98c0b7816d1661 0x19842e7426394fe 0x19a45e2871102de) (w 0x98e27d8263094e 0x2e64385839d15e5 0x98c0d581cb03a2 0x95458d426397ca))) (q (q (w 0x1c961c2837f0cc3 0xe041bf82f103f9 0xcdc46782d48ff3 0x100c3ec48cf8efa) (w 0x2f9450484db119e 0x5bc467c26314fe 0x13f423a869695e7 0x1a1c358882b1506)) (q (w 0x202c214842d1036 0x11d60cb882d0c9e 0x1b1c23a80e71129 0x1a640f886850d36) (w 0x5b40b581610d5e 0x2f94467814315e6 0x4243ba41f194fe 0xcac4118b2c8d0b)))))) (q (q (q (q (q (w 0x103c1d583570d0e 0x1f8c1c3839b04aa 0x2f143fc83851802 0x281c342889505e2) (w 0x98c53f8be50566 0x2252195c1f1093e 0xcac0b7868502da 0x7c613181f1093e)) (q (w 0x98c5de8a270e59 0x7c40df81cb0356 0x574396426397ca 0x404053432b82ce) (w 0x58c0aa86c6814f 0x1cb40ac869a82c7 0x6fc131832b02c6 0x7c65f281f10396))) (q (q (w 0xeaa131c6e309b1 0x98c35d432b9022 0x1aea131c1f11412 0x98c34cc16f02da) (w 0x2f2c3a841f183e2 0x16b2131c4fb1356 0x166c21046e3952e 0x1f2a03bc077080e)) (q (w 0x11a40a044078c1e 0x1c5a0a0c495092e 0x2ad43e541cf839e 0x1db43d387bd0c1e) (w 0x22523baca0703e2 0x127c62989cb08da 0x1e0c37c446d8936 0x76c38d47838022)))) (q (q (q (w 0x68c0d487830102 0xad419b834d10ee 0x27b23c1c53f0efa 0x272c44a8a0d08d6) (w 0x127c253846d18a6 0x4da236c7830936 0x28323c1c0db03c2 0x1f8e5a6871b156a)) (q (w 0x204607d89d90ee5 0x20ae0ff81fb0661 0x233e201859b1509 0x10f621e89d98a26) (w 0x26741fb8131016d 0x35c01e8235048a 0x11bc4b5833107ba 0x1f744b48b5105ea))) (q (q (w 0x1eac3eb86fd0c1e 0x2044415843d012e 0xcdc1a684270fc6 0xacc3be82b50dc6) (w 0xf653f846d0a7e 0x81c1048b510fd5 0x127c62988ab040a 0x136201ec03d0936)) (q (w 0x183c3fd809788de 0x7c401e87b50d5e 0x68a01ec775140e 0x29e388869b014e) (w 0x1cb45518a491525 0x6fc0e880a71546 0x1dd401e81ab0396 0x1ef201ec1f1140e))))) (q (q (q (q (w 0xd3a03bc42700ee 0x66462c867f01d2 0xab432a82030cae 0x20b435c8305055e) (w 0x14044e0862d0dc6 0x1eec15a86fb00ee 0x1f1c29f876b0f86 0x314c501871680ef)) (q (w 0x1dc24d849f094e 0x183c3e581690e9e 0x1e9c0a18a7f0636 0x127c24a8c5280ef) (w 0x25b43de40a78936 0x27042928427078a 0x176c2eb850d0bba 0x34c053860f0f96))) (q (q (w 0x1dc3b680d10196 0x1de3e3853f0f4e 0x1cd408081c50e2d 0x13c0d58153034e) (w 0x6cc0af873481af 0x35e03b80d70e9e 0x56c098c45d0e9d 0x1dc06b876d02ca)) (q (w 0x1c3423a870a80ef 0xd34390870f0e32 0x116c26b40d78efa 0x424629826312f2) (w 0x35e15980e701ae 0x2ca0d9cac10df9 0x6cc199899d176a 0x1b8c19b842701ae)))) (q (q (q (w 0x50c29f877d056a 0x5a402480570566 0x7c403b804f02be 0x1f62024c03d14fe) (w 0x135c3fd84691202 0x15c02487b50c1e 0x12601e81f1009e 0x5040848b111419)) (q (w 0x126c24f84a718a6 0x143a024c1f10092 0x1a6c342897908b6 0x32c43b87110ee6) (w 0x20aa06bc14301ce 0x2744292414182ca 0x176c2eb850d0bba 0x2a2434441b393b2))) (q (q (w 0xe344f583ab09c2 0x1eac3e787370c1e 0x5c406880d30366 0x56c41541718a7e) (w 0x10b406b814102e2 0xcdc1a684270852 0xacc29f877d0dc6 0x34c28787d881af)) (q (w 0x35e53f80d70d5e 0x5060b289cb1129 0x5c606586850e21 0x29c0698469023d) (w 0x127c2538c5302e2 0xf403b804901ae 0x404385404983e2 0x57c39640d782a6))))))) (q (q (q (q (q (q (w 0x13c06b81a6823f 0x59436340d7823e 0x56c396411f82ae 0x74406b811f0d36) (w 0x1240d581cb037e 0xf60f8803d00ee 0x1f6c48086e509ad 0xf45038057009e)) (q (w 0x15ac310404983e2 0xbd423785db09be 0x1aec3db860f0ffe 0x21ec19b832e80ef) (w 0x175c39f85dd071a 0x29c30787ff02b6 0x1dc06880cb01a6 0x1edc3e480490d76))) (q (q (w 0x2f3a024c03d03e2 0x1cfc382875d176e 0x6ac0e581d3037e 0xf601e87c90092) (w 0x1262ce826b132d 0x109201ec7570079 0xbc41c240778b46 0x183c3d540a784d2)) (q (w 0x72c0df872c81af 0x6fc3a8411f8262 0xe743fc41318f7a 0x5c60df869a82bf) (w 0x6ce08f848902b2 0x198a0b8c1710ed9 0x166c47641c58b3a 0x7c603587df0806)))) (q (q (q (w 0x29c3c682b30e4a 0x1f3450386cd05e2 0x200a11ac03d1002 0x281c3668235012e) (w 0x28844014235807a 0x29c5e242639412 0xab45a88802855b 0xf411a82630d9a)) (q (w 0x5b40b786cc846b 0x1f7a131c235007a 0x15c02788391202 0x202c0f8819880af) (w 0x7c615983ab0d0e 0x1f340f887570f19 0x7c4287893083e3 0x56c3b08743071a))) (q (q (w 0x1b3442880cb01a6 0x98c3dc880300ae 0x1f3440082350286 0x23fc3664057807a) (w 0x1d0c3848761176e 0x6ac0e581d3037e 0xf601e87cd00ae 0x266202bc2f11295)) (q (w 0xf0a053c0a704d2 0x31ac48641f18dd2 0x9ec02c423580b2 0x2abc3fc4059921a) (w 0xab61868ada84c7 0x50624381690281 0x34606880d30bb5 0x1bb2157ca0b0079))))) (q (q (q (q (w 0x2d6a15ac1d303a2 0x72c0b14305837e 0x6ca0b1c48902ce 0x1b1a0d9c11f02ba) (w 0x101c3d3430d8396 0x1cd40e486fa8663 0xe8c30c406180c2 0xf4c28941c994d2)) (q (w 0x100c2cd86d3150a 0x6dc38d434f800a 0x101e0b0818e87a7 0x107a21ec55514b9) (w 0x5bc26d441f8bca 0xef42098a2888bb 0xcd408083628827 0x8140fd81ff05aa))) (q (q (w 0x147c2db42098412 0xffc22e43638a3a 0xf661f583d887ff 0x1176202899309b5) (w 0x2a6c57782010b3d 0x11ac48e446d879e 0xfe61fc893a88eb 0x1d4a244c2bf0c61)) (q (w 0x71c37644a7914a 0x147608989d48a1b 0x28dc49d846916e5 0x1bba292c4a91106) (w 0x1c2a2cfc1c3039a 0x3fc47d450d8a1a 0xa0e14180688b6f 0x124a316c0b1016e)))) (q (q (q (w 0xc44072465787ce 0x15e2072c139027e 0x167c286457984f6 0x1c540e187328a1b) (w 0x198e47887908b3f 0x19fe0148025092d 0x1a160dd81b10ddd 0x1bf2098c1310fa5)) (q (w 0x1b963e987bd03a6 0x1cd438b81ad0e9d 0x1ba60db870a835b 0x203a377c34315e1) (w 0x1bfa38acc1501d6 0xad615a871f039a 0x29723a9c1d10eed 0x6c437447758aa2))) (q (q (w 0x1e361e688468dd3 0x1f0439c81b10ea9 0x3f409c47b5823e 0x16045d347bb81b6) (w 0x7c62c881f08fc7 0xe9a3fdc1171431 0x25544c747ff8566 0x73c3e04811871a)) (q (w 0xf843de41cf856a 0x20ae55b83ac87c3 0x1ba438681c30e59 0x9543d141ad835a) (w 0xbb412d86dc908f 0x236a428c38106fe 0x1c420aac15509ee 0xe1c5ab487791fe)))))) (q (q (q (q (q (w 0x17ea452c3a90552 0x71c37845fb8682 0x22941d6472d8e5a 0xf861f087d2914b) (w 0x22ae39f81cb0fdd 0x236e3cc81bf0e95 0x18f231cc6390fa5 0x2034609463d97a2)) (q (w 0x1f6c47dc19711e3 0x218a480c7bd0ea2 0xe6c5bc494b870e 0x1a16342872c92ab) (w 0xcd4586810f03f9 0x2f4c5b7832e821f 0x2dc4199472d98f6 0x1cb630f872d043e))) (q (q (w 0x116622c8a590019 0x87c52e824b0e89 0xa9a22cc61f08b2 0xbc419481ff004a) (w 0x263e0128bf292d7 0x1d2a4c9c88314f5 0x123a253c71d094e 0x260c3a8471d9116)) (q (w 0x8da445c7d10f2a 0x2be414e4983804e 0xeb24cbc26702de 0x5240cc49299252) (w 0x1b4421819a9333 0x14005811a9087 0x270611c8294933b 0x11de23b80b90c45)))) (q (q (q (w 0x11400d823911c9 0x66414c8297017a 0xc0c32a86350336 0x1162c989868037) (w 0x26e205ec58d15cd 0xa1402242398bda 0x16145d243039162 0x1a8e27a86a28c47)) (q (w 0xeaa00cc9c10031 0x6e34783ad0036 0x3a409180b9032d 0x68c0a886b68173) (w 0x74c38383891642 0x74439481cb0e82 0xe260df875f0356 0x3e407f88ff0d6d))) (q (q (w 0x1ca43a087070712 0x7440e581d30ebe 0x2afa07cc7cb037e 0x1fdc0f3438982ce) (w 0x279a35bc0f90fe2 0x1d040dd875f0832 0x262435b8707038e 0x1fc40d585050fee)) (q (w 0x6ac28387cb01f2 0x1d040ab80f90fe2 0x1c1c0dd81c70ebe 0x27fa35bc7cb0d6e) (w 0x1414283844508f6 0x70c3af87070e82 0x1adc39481b7039a 0x6ac07c87f10f96))))) (q (q (q (q (w 0x100c3ee40f98fee 0x1c1e0eb80668d6f 0x1ca62ce82691245 0x1c1e0c787070315) (w 0xb8a2f8c5f10c29 0x25b2171c5e10ce6 0x2b4a1f4c3ed07d2 0x13cc50345e182c2)) (q (w 0x1b5e36b894c8ce7 0x32723a0c6a50915 0x2240ff475f80ea 0x32c1c2408991ae) (w 0x6d438b47cb85e2 0x1bd62ee86f48fe3 0x7c23fbc353065d 0xef422185830a92))) (q (q (w 0x154c53241f1876e 0x340048bc08aa7 0x182c187840e8b07 0xfcc30448d792e6) (w 0x198e55b866291cb 0x14124c3c1e50a09 0x19e430349c183b2 0x27462c08c508cf3)) (q (w 0x13fc2c68c8d0c35 0x27564dc85ef14c6 0x242c58a4110f1 0x22c45e8800f001a) (w 0x17bc4ea88f50606 0x26e411c8a630a42 0x2f44207890c801b 0x1654356855106c6)))) (q (q (q (w 0x2e44289890c8473 0x16ec11c8279017a 0x8e65d085950b02 0x8e213cc43b13c1) (w 0x148462a4239801a 0x10d44d082788607 0x8e611c88830606 0x189427f858d0c29)) (q (w 0x2d243d542798eea 0x178c28987dd0c1e 0x1dd431284ff04f2 0xc0e3eb89d084f3) (w 0x9e6006823904f1 0x1e2431d895d0655 0x111c3d586e504d2 0x2ccc3078a650552))) (q (q (w 0x9541dc854f0fc6 0x2ce448683030fba 0x16442c087bd0fae 0xc0c4dd85128607) (w 0x3411c82790b02 0x93c53484fe801b 0x22f42f18b3906aa 0x25741d342399142)) (q (w 0xacc14a88230d0e 0x95413487890c76 0xb7213cc60f0f56 0x3ac18f875102d6) (w 0x70c343887f0cea 0xacc1c38737074e 0x1e245298acb0c76 0x92438d8279098e)))))))))) (q (q (q (q (q (q (w 0x183c3d58a47066e 0x297430687950fba 0x1f6c3de84ff0aaa 0x1f5c4f08a47001a) (w 0x1f7430787ab14a2 0x183c3d58a4d0472 0xf0a124c2390fba 0x17b457684ff087a)) (q (w 0xdf45728619149e 0x9e62c48a510fae 0xb7607581b710fd 0x1f7430782790f55) (w 0x25cc27f42798472 0x1eac13c8613072e 0x162411c87dd0c1e 0x184c46b42798492))) (q (q (w 0x8416e871a8607 0x18ec31084e70a32 0xf0c2aa8a5d0f2a 0x186452785ed04fe) (w 0x1f7430787ab0fae 0x1e2415983030f12 0x162413c856304d2 0x183c3d58a510492)) (q (w 0x1f5c3de82390fba 0x30ca124c00d0fb6 0x26ec2c48bd1061e 0x144c45088bd049e) (w 0x144411c42498492 0x2d5c571804a8473 0x182a025c5a11352 0xb762f7827996de)))) (q (q (q (w 0xb7427f854d14c1 0x1eac1348a4d0096 0x1f5c11c87dd0c1e 0x183c52687aa8097) (w 0xb7612482390fba 0xc0e30d856714a5 0x1a9448b85c9091d 0xe9c39b86870386)) (q (w 0x3bc1818387073a 0x1ef43ed82b30fa2 0x1e543ee860f0f56 0x25041e143038e36) (w 0xf1418184ef0796 0x17b419b82410a72 0x26c454f89730c1a 0xb7427f854d14be))) (q (q (w 0x1f7430787ab149e 0x12c3c485990472 0x12e3eb800d0492 0x246a11cc1b70e29) (w 0xb761ac8249843e 0xc0e4db83e70a61 0x1ef2195cb4b0fb5 0x3b4245417782ee)) (q (w 0x20dc29943cb8946 0xc630f855d0062 0x25ea21ac25f1935 0xea440c843b836e) (w 0x10f60db868f0caa 0xa7a247c40317b5 0xe02298c5b50a5a 0xc4c1b04533870e))))) (q (q (q (q (w 0x20540cc45398c06 0x15242c985bc8a9f 0xeb42d285008aa3 0x206c34386b10bfe) (w 0x6222c5c64f1016 0xc3c5df459581b6 0x16f601483d68b6b 0xc5c1bf84d10bb5)) (q (w 0xa145ec42ed85da 0x260c14f42898512 0x77443846038546 0x1c560f185068c4b) (w 0xbea3bac16b10b9 0x1674452478981aa 0xff440247d784d2 0x13c454048058b0e))) (q (q (w 0x206627381e6902b 0x185e1cb898b0c2d 0x16f243cc2691219 0x1544152853507ce) (w 0xf9e2cb85490446 0x243a29ac1e3145d 0x1e7a2a8c8f51516 0x14022cbc7a51216)) (q (w 0x248c11b45bd8942 0x2296307878e90ff 0x1492458c0a90321 0x1d416b4525895e) (w 0xea23a2c745054e 0x13c4b5480f901e 0x1e9a45ec329054e 0xb4246bc7b90682)))) (q (q (q (w 0x1f02103c207040a 0x9b450a42d18b52 0x163446545a98712 0xacc14a48f58416) (w 0x245e1638ae2852b 0x23aa006c9610019 0x81248dc7a306d6 0x100c22e802915be)) (q (w 0x2d0a22ec96d1582 0xda447849238806 0x2576159891b0332 0x1f7234ac4110d29) (w 0x2814289857b0b36 0x296c3ab826e92d7 0xe409e496b92d6 0x1ade35b896a9307))) (q (q (w 0x25ae0ad846b09b1 0x11424c5c1e11745 0x92c3564985930a 0x143c3d549a198be) (w 0x186a4cfc99f1363 0x1ecc1e189b78b0e 0x267e35b860f133e 0x136c4eac4030f55)) (q (w 0x39c01b813893b3 0x6fc4648979141a 0x25cc62087e71566 0x116c23d84610a0a) (w 0x5fc54989d509ae 0x50c33b81570306 0xa34432861313b2 0x26c423e8614806f)))))) (q (q (w 0x1adc307899f006e 0x93c0838136806f 0xf545be8a0d04a2 0x26543c785130472) (w 0x9bc2ce8b0d0442 0x28a44a18a9305fa 0x55c0ad818302fe 0x25a41fe81430cee)) (w 0xa3401b83c30b0e 0xe1c1cf83a110ca 0x1adc30787b3133e 0x6f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,136905372762316),(7,1026919682631073939),(8,657604719695413264),(12,411078048925822023393198867443441444667426),(13,71946493676246668789299004826024402958),(16,123160269013145),(24,5030631862748276263157399928823974),(27,8929224040756345544842),(30,74962256289212361784475745),(31,114910240563337),(34,1121528813870252208),(36,15168037003),(37,16711876814),(38,111611974123661),(40,1103507265045233832),(43,69520134534379144305860742),(44,1085491767695327406),(47,8707655931444491026493),(48,85771571437601),(59,8191286724913870004366),(68,62568515887658852229988495),(75,133605562204307),(78,11843201539279130247199),(79,53198639728292136364368008),(80,9187500967539139477657),(83,6899906538516784431238),(90,113643491624268673533354039),(92,708186330525489717430808944659),(94,1085498366040187053),(96,6973711525362110013470),(97,34457485285851971472023562),(98,9150404801458388541468),(100,116560246309013),(104,133605830647955),(107,13825949811),(108,136125575894832257351907518491613175422997),(110,64383048328715367900954771),(114,534854175943384603354314457224),(122,240186664156269352916145717279),(124,133055806062625),(135,64986515114354248252702858),(142,963870386017198219),(143,86871888371745),(147,815239504021635225),(149,14966964254),(151,136903694917816),(152,123159128031265),(160,968374535870177414),(162,16242032826),(163,779210707002671249),(167,1071953479478657070),(170,968376734893449369),(175,6899906528621179781254),(177,6899798441129268748321),(184,5829828728713110102049),(187,136353267761209),(214,86871888822305),(217,6899793937529641377825),(222,1008893188419747873),(226,96768768483467),(228,134152902312092),(231,123155504037921),(243,1026944424998019217),(248,9150670553429560631465),(251,11289920813158069854226),(253,91819019944070),(254,94018043199622),(255,98416089710726),(256,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,8855234388181939994758),(260,9150409306712719835270),(267,23757471843),(270,614090803816416128956676489358),(281,71939609680754869359984774),(282,132506319274158),(283,1035927981128999046),(284,2398346975798534291481),(286,55617266144289887205113992),(292,8228076619823022727337),(300,91284893901607603404111910),(302,601694174053664785228046057536),(305,6936818045462168944774),(306,127004197142558),(311,837765199746654346),(313,247606446115881701447854997532),(314,824254950418882710),(316,9187577545776241746090),(318,9150548930945954291766),(319,1067478468093370536),(321,918831641232777354),(324,130304678682797),(325,130302598029450),(326,103915124400186),(329,8412557571358463312011),(330,11142342363015744405542),(342,1482931),(343,9150621010532305518689),(346,1008889889078911009),(360,1008889883709939743),(361,131953275027600),(362,828762946549137542),(366,9187482952041386860713),(368,1522279351851835410),(369,35365286459710967164330002),(371,828762948898070675),(374,1094498969231777973),(380,837769598330101906),(381,1089971177462849682),(382,1089973376486105234),(383,1117024664621293736),(385,71939646596776410226499790),(386,6641602578036832870431),(389,1008923974476701785),(390,47153494035810483368894497),(395,133605830926517),(398,113262248288390),(405,131955220160559),(408,16241868864),(423,8929156479064548163719),(424,8412544060560386654376),(433,132507124932816),(452,102816283877515),(457,1080962878159519856),(471,1468229558448218118),(472,136351992602781),(473,16175087821),(474,14794739153262386675778),(483,8892402597007952429086),(484,1117015863091470423),(485,12618117929806504124441),(489,927825090484379679),(492,1049465170840576134),(493,8781686130709462900941),(496,123159128014881),(498,846779546028318867),(499,596756922740528242234702028969),(500,14564319433),(504,131951059410991),(506,126455515504777),(508,8412728726839155613899),(509,14430126234),(511,122059549532299),(515,846779544820154508),(519,1026919682631098536),(521,1090001416851472589),(522,133605160050886),(525,9003105606937009897652),(527,5050921702712394336472547949453512),(537,132506654736553),(538,1071952930192629902),(539,1026937277300465809),(540,1026944424327389391),(541,10551929459065653248025),(542,1072112597870639041122626953241),(546,1026944424327389329),(547,1085492868750647441),(548,1085492869623087313),(549,1067481219825541326),(550,13557252179),(553,15034212448),(555,1080987069898670224),(556,5050884559372764348197385964716171),(558,1071978771065200809),(559,100616656593031),(566,69823657410009292784877702),(570,122060220620947),(571,16617236399593237087901235419493253126),(576,9150688561780017922200),(577,12483190848),(580,34155991687204313848086545),(583,14094557338),(590,1026919682966642856),(594,716156463526002742),(595,963870386419859479),(597,1121521666105204940),(602,1017926229284978843),(603,1026940026482163865),(607,931005871798895159290219675704),(611,129757540114602),(612,1117025213773193430),(626,30226576963107594317611036),(639,113261778665640),(646,702645114417717281),(647,1720527),(649,16242229475),(650,8191178618729053544595),(651,7626485626920758319577906935300162),(652,1826846),(654,8191322730618527293575),(658,136354543116503),(659,828762948696744074),(660,13208332681418425950255),(664,596759038619043557608443469994),(665,102815746965565),(666,8892357587953001930905),(668,1103501218134016168),(673,1080981022584717456),(675,1085497268072161446),(679,19647110820264355939172366),(680,132506453680335),(681,8892357587952331227305),(683,1117024664621465768),(684,1080992019110232232),(685,614091106047893552814687387848),(686,74962256325246109491724454),(700,1062973770430914733),(703,32946918275615548856664098),(705,71939498793112199188775054),(709,710614156725252678529719926816),(711,111611772813446),(714,5903665253401217884300),(715,931005871429744064899861381174),(719,6862891440529069260833),(724,73146911988711186133827723),(727,1040432681274704047),(729,711652310518341665),(730,136904768463029),(731,932333094467477639),(734,12986944724889504055321),(735,1121523313292009641),(737,931039112868091513011654033446),(738,12618099930801560543254),(739,93696068076206599713513494),(743,1117005967486885977),(744,1121529912039489715),(751,13872496542212319518776),(752,103366643802269),(760,15839436981),(761,1117027414004367540),(763,1020099166546597742856454406176),(764,9150422813660022513722),(765,1042418959786412277015595376678),(768,1121528813870317752),(769,71939572589096243238879400),(776,26844479546),(779,129754922918058),(785,1121528813869990061),(786,1026944423991435417),(787,8191142586633432547473),(788,14942159955973048975366),(789,15089733908562725388294),(790,515044717463179285298995609736),(791,3449143),(792,34155991687204313848217632),(793,708163969013848120577982390304),(794,3547439),(795,1826902),(796,614090803521236687583272108088),(797,1035941176207073319),(798,9187573048773214306472),(799,3449113),(800,3514649),(801,3547417),(802,163425615864559321056148537350),(803,616567590146598210915469172888),(804,3416349),(805,828762948495417479),(809,1117015865104793657),(810,3547423),(811,8191327264458147504329),(812,14794739135668052885538),(813,102816082608270),(814,14499591248083033849922),(815,26576044090),(816,57128054056024804384047118),(817,136351656902713),(819,133606837739722),(820,1117015867252736089),(821,3481903),(822,13893156945),(823,1040432131183337622),(825,10671571083),(826,3383607),(827,86322065752122),(828,616567892525618061064776859854),(829,569519521387309359251695526038),(830,3547447),(831,999917878961627271),(832,2629947),(833,932341341543014539),(834,711654512695713825),(839,3547457),(840,3252579),(841,1974333),(842,7564079388915934544008),(843,14942313105852063088706),(844,1080966725309087856),(845,711649014735487006),(846,708163969013848120569928867862),(849,1040450275608486038),(850,3383639),(851,3449175),(852,1544765462205054998),(854,16175136976),(855,1035908187906162790),(858,34155991763778151360233489),(859,8929224033057817837682),(861,1080944184179867760),(863,3383655),(864,1026919682631073959),(866,11142297321521979711530),(867,702641815480746012),(868,1094477525801844870),(869,299608089085196348100224221206),(870,1116972981198831736),(871,87971601817742),(873,13893157006),(874,1080965627274182828),(875,8486326530506415587471),(877,36574286124867380446691360),(878,1026919683100868776),(880,11806208973589243494429),(881,34155991763778153507848224),(882,123159127916577),(883,34156139261156903793066016),(884,702645109115854879),(885,10588822942266880737311),(887,4827785482278861670450123669446678),(889,133605831123122),(890,1094477526070108243),(892,133053390389264),(899,505136361888353159748890296458),(904,684627416971264024),(906,1013431975908974745),(910,1292580927314640918),(914,463043377573595008880301309966),(916,102816082632846),(918,564568062428483459448483168406),(919,16175128798),(928,1860035030454779926),(930,594283156400384740791489446027),(931,74962440810696296556298390),(932,1035937327380496551),(937,67705232969259177191153689),(939,1818799),(943,8781492448434943303819),(946,819735405792378934),(948,837749804301860922),(950,80273610948672),(951,1013431975707648145),(953,113259496685702),(954,1026944422649266335),(955,1008886590141939808),(956,1445722007819452472),(957,125903880405126),(958,299615645461891771489036132384),(959,4888650045273050160963861810184224),(960,130857051840685),(961,55616380669045303061651592),(964,1089987120515678387),(965,8781668103662005731462),(966,68916963040788673559994503),(971,1008905284121591904),(977,14508844018487257410519054),(986,123155906789409),(989,65289927079803932852248712),(997,842273747041968275),(1003,11806758476516061282336),(1008,941344690761965702),(1009,16174882992),(1011,9150675054829426393177),(1012,16174768301),(1013,1089973376486047912),(1016,684582329947250705),(1018,67103020769421382036635782),(1019,824258249557745814),(1020,6936818045460759527558),(1021,8191327264457543311495),(1023,11806425149670160793647),(1025,136355683713144),(1026,13758849199),(1027,1026940026280878283),(1028,8781650092016033931406),(1029,3383583),(1030,2629919),(1031,19647258430245742634549270),(1032,19647221536757595215470614),(1033,87971601719435),(1034,133055269953741),(1035,9039999101684854538442),(1036,125359426314385),(1037,3449209),(1038,3088705),(1039,36574286156377732552261664),(1040,69823657265876509369032842),(1041,3383599),(1042,8191178615430451437703),(1043,36574286124865180886564896),(1044,12986944725439260139551),(1045,96723215973969593341706272),(1046,29319698112917294823981078),(1047,133605092483211),(1048,4464580488031405129753),(1049,999899733328912531),(1050,132502896615563),(1051,1071984816164249742),(1052,133605562704074),(1053,8781623074816718921863),(1054,133605160050823),(1055,3023151),(1056,11806425149669892284448),(1057,14508844018487257410486289),(1058,770202401591640094),(1059,51683349887643250088689678),(1060,123155906691105),(1061,7932942225441410891910),(1062,11437526296992653131814),(1063,999917328803635350),(1064,73450656103665879947215002),(1065,968361341193633816),(1066,10551974489564368805902),(1067,837771247731761298),(1068,10551785325185745502233),(1069,4464548965583463874585),(1070,125359426371738),(1071,136905506832562),(1072,132507124908234),(1073,19647258394216945615552526),(1074,103914385440826),(1075,3514721),(1076,2892097),(1077,1085491220154228896),(1078,1040449725382910154),(1079,8412728729587397427353),(1080,1026944423991443609),(1081,8781690611216795689130),(1082,19647258430254539801411598),(1083,549693438037000790127145959448),(1084,132506319282351),(1085,36574286084320138514333728),(1086,2629943),(1087,589328978649871918264292065414),(1088,26599578134303431016497166),(1089,229),(1090,119311240405195),(1091,999918428516663505),(1092,1013429227398774944),(1093,529900603209179353420405145614),(1094,26599578080260235488083990),(1095,7896026205551691227270),(1096,9150593984536427307062),(1097,12654903332112488210463),(1098,824241204979908742),(1099,8191286716664982528139),(1100,133606166577322),(1101,8191142586633432547467),(1102,87971601784979),(1103,8191196629278802469009),(1104,136905506881720),(1105,133606032556210),(1106,102266796138550),(1107,842269348726972551),(1108,999901932284985486),(1109,8855446047466539458593),(1110,87420973473856),(1111,133605092835482),(1112,56826044389951926367821961),(1113,1085463728873529489),(1114,133606502359210),(1115,15101190319),(1116,118208238706835),(1117,14899429459),(1118,589315982734222566295573061783),(1119,1044962120432017583),(1120,1040432130981970062),(1121,2398328957001978265617),(1122,8781492448984833335435),(1123,14508844000472858901004302),(1124,26599578134303431016529945),(1125,74962293218737005958398120),(1126,16711983288),(1127,1017927327722881162),(1128,3481969),(1129,130855441244333),(1130,68915671624570731414888598),(1131,1116994966062047287),(1132,8191070527389791625366),(1133,8264961087019841667105),(1134,1004381884895191055),(1135,71939277589826895831220359),(1136,65289669010057027776749704),(1137,102816753819802),(1138,1121530462198112440),(1139,1693488165703065656),(1140,13872496542762679066649),(1141,19647258394225192691040270),(1142,589328980125787104889837568134),(1143,1008893738108371040),(1144,10588940040805330313248),(1145,122059885076639),(1146,9150670558927454077101),(1147,13872496542762075086873),(1148,1117005967486558263),(1149,279794096136885655473190289430),(1150,130857051578507),(1151,999886538987937931),(1152,594273484366134054464608485398),(1153,299601136617913825975664427040),(1154,1826880),(1155,113253791784989),(1156,113257281363985),(1157,13872496541113814548536),(1158,16175087786),(1159,1999089),(1160,711635265403674654),(1161,999917328333758611),(1162,8375664084311025746090),(1163,1085494515534741673),(1164,19647258430258388293386262),(1165,160950038534037874867708354574),(1166,122059885076627),(1167,1933493),(1168,8781492448434943377550),(1169,130857052004491),(1170,133605562687690),(1171,1103514963975757970),(1172,56823682846371937645887520),(1173,102816283967647),(1174,72543851211627149206864016),(1175,8412728729584041926801),(1176,69521425950599287017750662),(1177,136904298914000),(1178,1040449725315760270),(1179,999917328870465671),(1180,1080963428250878096),(1181,1026944424662982860),(1182,851282596235452572),(1183,1121521666642092236),(1184,133055806808251),(1185,133056746307754),(1186,13872496542762007986201),(1187,1121528264047395029),(1188,1035929630799093894),(1189,57124143269711187126960142),(1190,8486326530506415587462),(1191,569519520206555583657253429382),(1192,151046518514938761147261861910),(1193,8191075032088930558091),(1194,133603213631661),(1195,73450729886136376067539078),(1196,1094477526070542490),(1197,123709957939360),(1198,279794096099992167325771186190),(1199,15839469781),(1200,132506453745868),(1201,2398346971400487747601),(1202,1067457028019355804),(1203,1094496769738989718),(1204,14899847322),(1205,122060220375187),(1206,13960339654),(1207,12986944727638752886809),(1208,1121530462063894697),(1209,136905573990569),(1210,999917328870744214),(1211,9150675057029187633305),(1212,26599578134303431016529942),(1213,10551929440923711389721),(1214,1094498968359362743),(1215,122056126619787),(1216,134156727935186),(1217,65289410679054060817121415),(1218,4868328015543697124120356732862621),(1219,1013431976445845649),(1220,1026944424662892697),(1221,65289410557456870878118033),(1222,29319698112917294823981070),(1223,8781474434036232544391),(1224,824252750724522122),(1225,1121529914053001416),(1226,15973761229),(1227,56524034368044643432644747),(1228,10551803340134145040398),(1229,1094477526070411403),(1230,963857191877664907),(1232,16174940329),(1233,999917878962176135),(1234,8781650092566125297799),(1235,69521425955105635693084872),(1236,8781492448984833540251),(1237,41210611520316187947307356373102362654),(1238,8781677124059829756104),(1239,10551929453568162258970),(1241,6936818041062713122950),(1242,1121529913046130869),(1243,1679548),(1244,1121530463808970968),(1245,16712098028),(1246,14899888333),(1247,9187577558973266985127),(1248,1013431976445862045),(1249,74962293209726508034818248),(1250,36573843362462369485094944),(1251,16309387477),(1252,1040450275608510671),(1253,824246153117778006),(1254,36574286084320138514137113),(1255,96718234826095207838384153),(1256,1121528813669073096),(1257,15839109291),(1258,13624623162),(1259,122059348205727),(1260,122058274193466),(1261,15101264032),(1262,1818831),(1263,1843407),(1264,1121526064889823432),(1265,1974453),(1266,136355684163789),(1268,999917328870269063),(1271,136355684122841),(1272,11806461196059701379097),(1273,1085489570417098953),(1274,1085498367919333552),(1275,8412683683694915084441),(1276,134702725243055),(1277,819754099772031030),(1278,133605830877365),(1280,1094492920508293259),(1282,1892574),(1284,14899699851),(1285,1974494),(1286,133053390454808),(1287,14899470475),(1288,8191183131674529751187),(1289,1089975025887764626),(1291,8929066404872709161106),(1293,16175014089),(1294,1949911),(1295,1974487),(1296,133605092442251),(1297,133605830910133),(1298,846779546028187787),(1300,1089993169977376970),(1301,133056008208589),(1302,1949855),(1304,1974497),(1305,554664238849610735929219137632),(1306,1085492869623111840),(1307,1117025763797401800),(1308,4827785482884358016825210912997544),(1309,8929264565456209174663),(1310,122059885076637),(1311,132506319446221),(1313,73450766964290802591318220),(1314,1121521666105114777),(1316,133605562228883),(1317,75264487744095128357609640),(1318,1532077),(1319,16711639221),(1322,64986515037783707731812496),(1323,842273746773524627),(1325,1417373),(1326,1121523865061089449),(1331,68917073752784360993030304),(1332,1999021),(1333,87421443268750),(1334,1121529913180627159),(1335,1094478076094898330),(1336,1121529911972421813),(1337,103366643761311),(1338,53199119357155448965939336),(1339,87971601793166),(1340,842273747645841542),(1342,14564368591),(1343,1425454),(1345,67132504457827065467285634022837059613),(1347,851282596570955932),(1350,10551929453568162258958),(1351,16376045725),(1352,133603213631627),(1353,133053390503966),(1354,1094498969164882107),(1356,12987052816778589241376),(1357,1040450275608486035),(1358,1515701),(1359,1121523315305160857),(1360,1067478470241165512),(1361,8191178615430451511443),(1362,126456320385126),(1363,136905573990581),(1364,8191178615430451503246),(1365,116009685147786),(1366,8191322730068435910791),(1368,6715331001493094449206),(1369,133055940870240),(1371,1116992773347090489),(1372,102816284008602),(1373,131953878524016),(1374,819740897712545809),(1376,13960339598),(1377,11806208973589042167833),(1378,999914579554689183),(1379,102816485294234),(1380,1013431975841890449),(1381,12550750365),(1382,133057014612080),(1383,15839223965),(1384,8781442908838773792903),(1386,133606166700245),(1387,116009148244110),(1388,69520872399639044158505094),(1390,8781546491630270398599),(1392,8781695141208057569449),(1393,1040428282691272873),(1394,103366643761299),(1396,136351925076083),(1397,132503567720617),(1399,8191327264457341853834),(1400,4827785482278861670450123736801302),(1402,1117025214175502509),(1403,8265082710607321956496),(1405,98416425255046),(1406,8966135548799832473746),(1407,8966135551548611543186),(1408,1040432681274695830),(1409,8781438389294415822982),(1410,8265118727856649896080),(1411,11806208973588706598929),(1412,968376734960574611),(1413,14899888267),(1414,968374537145409671),(1415,130857052004522),(1417,1049460773398061206),(1418,1445686270402904102),(1419,62871743471230694559121424),(1420,1071983720074961031),(1422,207),(1423,13557293213),(1424,999886538719502471),(1425,1657439569421631536),(1426,299615645461891771488432029721),(1427,8486511180284925698087),(1428,122060086411418),(1429,9187564047074940698790),(1431,999886538786652175),(1434,16175136944),(1435,1999053),(1436,136905506963638),(1437,16376094893),(1438,130857051988138),(1439,927828394320977935),(1440,12617969311018801094687),(1442,15101173914),(1443,927843788424183835),(1447,16376537276),(1448,16309215386),(1449,837768498281513018),(1450,8191142586633432539271),(1452,810742502202261534),(1453,98967590600768),(1454,824256600088977543),(1455,788217355763310656),(1456,1085464278965002406),(1457,64987511270063823201181838),(1459,102816283992218),(1460,71939609680763667063554182),(1461,1094505566838505638),(1462,1094505566905884838),(1463,102816753819818),(1464,1071958427885191337),(1465,15101214925),(1466,8929066404873380405418),(1467,1008925627905581208),(1468,1094478076094898349),(1469,15168037037),(1470,127558852591782),(1471,1080977169931051089),(1472,8264857502583775559738),(1473,837756402579759239),(1474,8191322730618527391891),(1475,788217355763310608),(1476,1695898),(1477,968383331963191431),(1478,73146948904731627220058258),(1479,1071980969685639343),(1481,8781690636508918890702),(1482,1071959528067948713),(1483,8781690634856295686279),(1484,86871619936289),(1485,132506319184045),(1486,14899454091),(1487,13577348635934797389872),(1488,16711876789),(1492,16174776493),(1493,8892357587953002414292),(1494,4543774787472882811956385713053832),(1495,1117024664621359272),(1496,133606166700233),(1497,115462278373523),(1499,8191178615430451536019),(1500,702614872478982169),(1501,6457076578413041164321),(1502,8191178615430451511449),(1505,67102135213101559642742929),(1506,69521167570066619963170950),(1507,6715326496793754263686),(1508,15101149338),(1510,8892402627797902033067),(1512,124806650757288),(1513,8412557571359201657000),(1515,13872496542763753201720),(1516,103366643810479),(1518,102816284008587),(1519,122059348205725),(1520,15975317252734481530905),(1521,68915671624569631903293579),(1523,1094478076094898346),(1524,1094477526137757831),(1525,68915671629080378624761991),(1526,101167351849095),(1527,136903225057464),(1528,75263934283211826116313222),(1530,1040432681274720431),(1531,69823878640316744065187990),(1532,13208413754460270772262),(1533,968375087236694151),(1535,1121521114201645228),(1536,102816485359770),(1538,8523413698176957669511),(1539,136905507012792),(1541,133605092892873),(1542,11437373169657520111647),(1543,3367548648892260790728930442054176270729756678),(1544,8191075032088930541703),(1545,11806425149670160719904),(1547,68915671629080378624622727),(1549,12550791325),(1550,1040432681274515591),(1551,6863017558368784269427),(1553,71939609680763667063554191),(1555,1071978771065200775),(1556,134156727500947),(1558,1121530462734844057),(1559,130857723076778),(1561,16712097980),(1562,1974460),(1565,1022632166377712273343293677590),(1567,8412728729588001833167),(1569,9150404794861318774800),(1570,15101214874),(1571,1433759),(1573,1974389),(1574,75264672265609301175550166),(1575,16175055023),(1577,1753174),(1579,136905507004598),(1580,122406174417886809864421391),(1582,16309199036),(1583,16174940336),(1584,73451025232216983602512006),(1585,1071986467243679917),(1586,130855441146029),(1587,16712097965),(1588,1450157),(1590,133606166421685),(1593,9187505493132355141792),(1594,11806461178467179749408),(1598,1117005963795832919),(1599,106394622638942783038742560),(1601,842264949942272134),(1602,14508844000472858901004305),(1604,1121515067961442473),(1607,1071952929924194439),(1609,12987052816778924843040),(1611,26296534923593984359268377),(1612,9187528012779088347305),(1614,8781492448434943303822),(1615,8781474434036165386382),(1619,16644530333),(1623,1062972119686938792),(1624,130857722790027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126413784d51285 0x8e43c78117161a 0x1ecc3c683cd141a 0x29fa26ac143076e) (w 0x2754514499f8eae 0x2a4c1dc84d51363 0x19dc0ab815b05fa 0xe7c1c3803714b6)) (q (w 0xbf635b860f10ca 0x17e44f888691051 0x276226ac803141a 0xbf635b860f05fa) (w 0x186a383c1570e0d 0x41c09e42fd85fa 0x2692414c49b0fce 0x260c201859b07da))) (q (q (w 0x279e41680e70f56 0x1eac201859b1349 0xe441489e7084e 0x6fc4ec81430cee) (w 0xedc3838a9309f6 0x13ee0f1895a8073 0x13ec55980390f4d 0x184c35b860f14b6)) (q (w 0x17cc18c831305fa 0x202201cc0370772 0x1eac03584030b36 0xd340a1858b0332) (w 0x6e42fc880313b2 0xedc3838a93141a 0x183c2c087b70f4e 0x184c2f983190d6e)))) (q (q (q (w 0xdc1dc8a5b05fa 0x126c35141b98072 0x12fc3d587ad01ce 0x206c4bd81970bfa) (w 0x50c34386891016 0xafc0c7834d075a 0x6ac37c80670f4e 0x6e4559895b03ca)) (q (w 0x1c1c5498039141a 0xedc40185f30632 0x1edc01b83b914b6 0x177435b860f0b02) (w 0x19fa01cc2fd0c26 0x28a440486770956 0xedc201859b09b6 0x1ecc01c87ab0772))) (q (q (w 0xe635b860f006e 0x26c4033c3b70f19 0x27641dc87b30cee 0x6e635b860f006e) (w 0x13542ef840b09c9 0x1ea43d885f910b6 0xea4344881b0c1e 0x28340db8803069a)) (q (w 0x140c15f8b228633 0x256c0f284af0df2 0x1a2c46883191566 0x25c4401834d0752) (w 0x28340db83df02e6 0xe1c432828d1362 0x1edc2be80370772 0x1adc30782fd0b02))))) (q (q (q (q (w 0xe430c81b90072 0x2a4c4ea8b1e806f 0xde35b860f006e 0x4ea01cc3411205) (w 0x211a052c13d014a 0x6e6392837d0286 0x6620c3c159030d 0x6e40a1838711e2)) (q (w 0x28da0dcc2b30e4a 0x2512146c4bd0986 0xcfc19142fd8b8a 0x12be2cd89ac8633) (w 0x170a25fc6d10b59 0x250a261c6c30dbe 0xa2e145806907fa 0x13562588c2d0235))) (q (q (w 0x196a272c59d171d 0xc9c53c8bed0652 0xe740b0818a89f7 0x101a141c0b10506) (w 0xa0c0f580ab073a 0x2ac35682d28157 0x2fbc1db8bed04a6 0x1e0400440ab87e6)) (q (w 0xfcc5be85130156 0x7c088832905e6 0x13ec466861f005a 0x4141dc80e3064e) (w 0x2ae17282f114f2 0x152c00485130f01 0xbcc055860d0aaa 0x29e419388cd0c3e)))) (q (q (q (w 0xb42055c4e705ca 0x2e6438f8755036e 0x258c1458b1684a7 0xe1c1ba839d0496) (w 0x17b430c8609120a 0x274436e83c308a2 0x13c428c8781132a 0x7c5f680e705ca)) (q (w 0x233427380ab0c3e 0x29e41798513064e 0x2f42055c4fb14fe 0x14ec5be854d149a) (w 0xca4172861f0156 0x1852055ca79005a 0x136426d89270ac2 0x186c62686188507))) (q (q (w 0xbcc310828306ee 0x29e4055811705e2 0x1dbc0f28c728157 0xa2e2c98b2a8507) (w 0x144c20089610c01 0x9b448685811286 0xc9c46680ab05e6 0x12ac522811a85a3)) (q (w 0x101e27988f285a7 0x13ee05581670ce5 0x2ac0b784ef12fd 0x18341ff82d28a77) (w 0x265c14086dd0496 0x5bc27782630a76 0x2ac00282e505e2 0x46c19388cd09f6)))))) (q (q (q (q (q (w 0xbc427d80ab000a 0x5bc13143ff94fe 0x98e53f80ab000a 0x99c153861f09b1) (w 0x14ee19480ab06ee 0x14ec02980470839 0x115c16989270c26 0x92c162860d0c12)) (q (w 0xb4400282f105e6 0xddc14983ff0212 0x98c0558327119a 0xa72023c4fb14fe) (w 0xa4c02382dd12fe 0x2334194826306ee 0x29fc0558267064e 0xe6c22c84d8808f))) (q (q (w 0x29fc46680ab06ee 0xbc40848c2d124e 0xffc02384c505e6 0xb4a023c263064e) (w 0x46a131c005136e 0x1b72133c02109de 0x186c52685871932 0x98c30585ed0c1a)) (q (w 0x2ac27d88cd05ca 0x2822131c32705e2 0x11c147800504ce 0x11e17880ab09f6) (w 0x4ba14ec4011285 0x1354305412f8976 0x155414e83c285a3 0xb443098bf10c1a)))) (q (q (q (w 0xddc0238293025e 0xbcc466826306ea 0x2ac002832705e2 0x2dfc3e9404789f6) (w 0x2fc40978c3e853b 0x4be466800509d6 0xb4601084f50235 0xb4e002816f0fe9)) (q (w 0xb4a16ec4170c35 0xddc149868305a2 0x2334002826306ea 0x2ac27d8047025e) (w 0x131a023c2f1064e 0xba43fb40ab84d2 0x904471840e825f 0x1284077848c84c7))) (q (q (w 0xb4e023833285a3 0x228a172c3d30ea1 0x256413d826317a2 0x98e187824105e6) (w 0xea43e689450e2d 0x193c405881b0d0e 0x33c2b6897c864f 0x98c53743298f96)) (q (w 0x98e179832f066a 0x3442ce852f12ad 0x1c194833504c6 0x4d4577432985e6) (w 0x3a4079871b0fa2 0x2cfc0d88197015e 0x19940b580030ea2 0x208c14a82590086))))) (q (q (q (q (w 0xa0434387371016 0xe9c1388399050e 0xacc1c38bd110ea 0x1f6c3de8be716de) (w 0x27742b687cf0ee2 0x1d2436b80050026 0x14bc53f894907ea 0x188450583650b3a)) (q (w 0xcbc12083370432 0x98c0a182f3066a 0x14841cd80088007 0xcbc12085d50626) (w 0x186a074c2f3066a 0x9040748be704fe 0x17541898521066a 0xca464182f3065e))) (q (q (w 0xc19a82630c42 0x266c0fe400385e6 0x4440b580e992b2 0x4d631080030652) (w 0x440358437016d 0x4a409681b110c6 0xb5436382b312c6 0x168c0b08a7f040e)) (q (w 0x1a6c10087730de6 0xbcc3b686bb0ef6 0x5bc194811b01ce 0x4d45058003070e) (w 0x277448041298c42 0x5740d6859d14fe 0x4d4505838701ce 0x4a408481430c42)))) (q (q (q (w 0x23ec53f412d8006 0x1dcc38885a3036e 0x4b43b686bb0d36 0x282c0a181290212) (w 0xc07386210652 0xca40748135070e 0x1bd41e540e98c42 0x1a1c25186a510f6)) (q (w 0xd640db83a70fbe 0x1d4438d87d10566 0xcdc3ed87bd09fe 0x1c5c46487be8213) (w 0x166c08441298e9e 0xc3c2ce8be914fe 0x3a45f48105022e 0x282c1c3839b026a))) (q (q (w 0x186a001c0030c42 0x18840018be70ac6 0x3a61088b748007 0x1862084cb151081) (w 0xb4c196412d8bda 0x81e35285c4826b 0x1362046c08d0351 0xaa4431425988c2)) (q (w 0xf0c25587fa84e3 0x8941ac8134852b 0x13cc2738266844b 0x136c279826685a7) (w 0x147c13f42679792 0x13cc0ee850484ff 0x1d9c3d4864486eb 0xdac020801502ea))))))) (q (q (q (q (q (q (w 0x66c05c81250246 0x1a3c32a86430752 0x6dc4bc848b0d56 0x119c2eb401581da) (w 0x210453f40b98bd2 0x1d3c0d786fa82eb 0x20ca0d7c6850e6a 0x13bc41c437789e6)) (q (w 0xf4e27989d6874f 0x11d21fac59916d9 0xd4c17343ff89de 0x10060038bc485cf) (w 0x141a0a8c1511785 0x13cc562440f89ce 0x23627c808c883b 0x15a22bc5a115c1))) (q (q (w 0xa240554057800e 0xa261b1855a8157 0x1a721b1c3fd0969 0xee420f44598326) (w 0x11d6003894e883f 0x154a236c4f508d9 0xefc0f844b5841e 0xefe2748a6683e3)) (q (w 0x248a1bdc37b1179 0x164c29844c78b36 0xa36262828c89ab 0x26121f3c2c707cd) (w 0x2c2d444f58772 0x147e27689c089f7 0x19a297c5f5055d 0x13bc12c40678776)))) (q (q (q (w 0xeee1e0841e84b3 0x25fa1e0c3551495 0x12c4292441f82de 0x13d61de84f48a4b) (w 0xb8a298c2b11085 0xc8418084790176 0x3bc1a188f70246 0x1aac33e86430946)) (q (w 0x236205dc6a50db2 0x1d02171c4f302ae 0x1b6a180c6870936 0x128c00a4479893e) (w 0x14ee488874a802b 0x152e4048aa10841 0x103c441844312c1 0x115c1258ae28887))) (q (q (w 0x154e12f860288af 0x1556003800b0125 0x1e3a29dc53b0ec1 0xb040e2455b91ae) (w 0x1d7415f86f08b53 0xb1430f8ad08b87 0x177e25b87ba8b8b 0x1c6c3ef85cf1649)) (q (w 0x2a3a2e7c7d90fb6 0xbdc61445f58bd6 0x17e61a0891885ef 0x2092044c089054d) (w 0x249421c460983ae 0x15ea21cc96d0806 0xb5213fc57304fe 0x15ee1a982e70c96))))) (q (q (q (q (w 0x85410782130fd5 0x9ec01b83a2841f 0x250c30d891f00aa 0x1561fe858712d2) (w 0xf0a01bcb9d006d 0x13c453e83e900aa 0x15210ac20f028a 0xa94137464389e2)) (q (w 0x2df41eb80050052 0x15343068241048e 0x187c27789950a26 0x9ec3f5864300aa) (w 0x161c30d8943123e 0x90610a83b707fa 0x2a9a137c4f10289 0x4b21ebc5ef042a))) (q (q (w 0x83c1e189e112ca 0xf5c13780370482 0xfac4b681448a9b 0x274a1f5c54d07de) (w 0xf5c3f5854d8b12 0x250c20181448bdf 0xf5c3f585890bde 0x109c2cd845c8bdf)) (q (w 0x29fc1598929028a 0x183c2cf41458eae 0x2b3207cc03701f2 0x82c5438337028a) (w 0xd7c19880f9006e 0xfac306826f0bde 0x24f430d40f9842a 0x16442c089e113ea)))) (q (q (q (w 0x9bc01b83d701f2 0x315a07cc20f0482 0x8342da855918da 0x83e2ce8a7e828b) (w 0x1ce43e081c70dfd 0xfcc450406180c2 0x9062048a00842b 0x176a137c87f054d)) (q (w 0x136457d80cb0402 0x11a44d18409092a 0x4e21ebc4ef074e 0x5121f5c03303b6) (w 0x2e842da83f30b02 0xbe222ecc331376 0x1b9c3ed42f99766 0x94059829d07e2))) (q (q (w 0xb4c2258253030a 0xe8c27884f309ba 0xbe417a89050666 0x159c42f829f14fe) (w 0x132c323847b0aca 0x1814125824504a2 0x30cc1c3857d07e6 0x29142c084ef0c3e)) (q (w 0x25cc4dd8587127e 0x220c633845d0c7a 0x215a059c0f90bc6 0x2ce42b2885f1766) (w 0x2cc60389bb06b2 0x220c633845d0c7a 0xea43de425181f2 0x129c24586ab0d1e)))))) (q (q (q (q (q (w 0x116c27884f304a6 0x301c19b835904a2 0x161c522893f0166 0x314c61983871376) (w 0x18f44b9849b09de 0x178c4418c6708ba 0x2f843aa40b381f2 0x25e409486ab0e1a)) (q (w 0x129c0a1845b0916 0x2c7c26d84d704a6 0xd641d18b390aca 0x30cc1c38c67066e) (w 0x291424d820d0166 0x25cc2558c53127e 0x3e42f189bb0b0e 0x11ec26b41299106))) (q (q (w 0x191c1f985650786 0x12ac49f8129180e 0x178c4418973148a 0x3e44dd85870166) (w 0x16d410a81448167 0x1604059863d061e 0x319c4dd8c331106 0x2d043ca40b381f2)) (q (w 0x2e7c3ef40f98ea2 0x9ac3a241298fb2 0x8561638248828b 0x126c24f883d18a5) (w 0x2dc21b87508493 0x2a4c2f487590356 0x1d42128cb990076 0x296c5ac82510106)))) (q (q (q (w 0x20e54985eb023e 0x47e16082c516b1 0x20e54985eb0106 0x11bc3c180cd0bae) (w 0x15c42e940cd9526 0x33426e8b710106 0x2b4434d846f02b6 0xec2ce8a93038a)) (q (w 0x1d5408f82530f6a 0x33627387568107 0xe740d640838106 0xb4e08f8bd904a3) (w 0x2f641ce88190f69 0xb4c041811f0eb2 0x58442e40838106 0x20e106808285a7))) (q (q (w 0xbe60d682510bc1 0x1ed4273875903cd 0x36c0c341e785f2 0x4dc01588a6830f) (w 0x21145728b6f0d36 0x28944588365051e 0x3045ec80df0182 0x1ec0198a74861f)) (q (w 0x47c5ac83e50d36 0x79c0608a25061e 0x20e0d582f90106 0x1104222844f09e9) (w 0x3063b783bf1276 0x1d6439d81b10f89 0x4fc188813883cf 0xc3e2f1897285f3))))) (q (q (q (q (w 0x1cda0bac7d702e9 0x88c0184311920e 0x16044e384b4877f 0x1e440dd86f687cb) (w 0xc3e187863c87e7 0x10ca225c2270269 0xbfc2844433858e 0x14c23642ff975e)) (q (w 0x108e41d886d0846 0x15d2172c2e50f79 0x187c2dc85bb09aa 0x11b627887de88bb) (w 0x122a25ac27511a9 0x135635286750b8e 0x12521bac98906e9 0x118e2778463095a))) (q (q (w 0x1c2c38f81cb0e2d 0x15660e1873889eb 0xf0a2dac9e512c1 0x11da1f4ca7d07d2) (w 0x15f456743e387c6 0x11bc0b2848e88ef 0x2daa2f0c7bd115a 0x25c3b645ef8b32)) (q (w 0x26340a18b88812f 0x18164b684270936 0x143c0f6846701c9 0x1f3438b80b317be) (w 0x50c4c6849f0942 0x181420a87bf1712 0x1f44b687c1084e 0x1ac20184f10872)))) (q (q (q (w 0x7401280070f8a 0x39601485e10e9e 0x7b6277846913d1 0x1ef2072c0e50f79) (w 0x10563e284e70872 0x1054424807d0f79 0x39601485e101ca 0x25a20ac6c91571)) (q (w 0x1ef204bc0e512fe 0x13c3b6846f0a1e 0x25e48280e5012e 0x396220843f07e1) (w 0x1fc21f9c3f30e95 0x10e63e286fb0a6a 0x6ec37687010a69 0xf0a21cc439036e))) (q (q (w 0x135a2f0cad51762 0x1816605846915ee 0x18f603c80ff0341 0x17407183150319) (w 0x304436740e38016 0x6a321c15709e6 0x1fb2158c2b100da 0x19163f287fd1532)) (q (w 0xeb41d482a900bd 0x191e15986e280bf 0x19962cd84f1184d 0xd3425187791081) (w 0xc2e18589cc8947 0x123a339c59b161d 0x29fa33bc0cf0196 0xf141684683810a)))))))) (q (q (q (q (q (q (q (w 0x1a8e10689388d0b 0x87658c822f0439 0x54e0a980730341 0xa2e3608bd10515) (w 0x54a32bc657134d 0x13b45db415383ae 0x7745de41d783b2 0x1ade27b8b848d5b)) (q (w 0x1e6438f88310fe5 0x3060f280c08d87 0x233a363c4e70041 0x2c743ee44c7898e) (w 0x1036206857e8daf 0x2ae22bfc5690c35 0x9432d46e795f6 0xd6c19746f38056))) (q (q (w 0x10602080c2865f 0xf9c48b85491799 0x19ba061c2c70c3e 0x8b42974307860e) (w 0x23c21243e78456 0x23e2ce840307a2 0x2fd41be82811229 0xdf62d0822d053e)) (q (w 0x168417880890f79 0x1db2044c269045a 0xdf4065898f11fa 0x9a4044866f1572) (w 0x12444ce40898b42 0x16c41a988bf189e 0x15dc63282d716b6 0x2dc4116829f0cde)))) (q (q (q (w 0x14c03a85a117ea 0x23045af876d1182 0xb0433b809285af 0x175c19842f18016) (w 0x33c1788b5b0626 0xa7c5b882d70216 0x2242d0822d1182 0x137216bc66f17ea)) (q (w 0x16842478b690ae2 0x32c067822d021e 0x19bc16b826b0eda 0xb42f78330821f) (w 0x224116866f021e 0x2e5c127825c821f 0x168411685af053e 0x2d6c14288b4849f))) (q (q (w 0xba4127824b093a 0x8b43e283f50a22 0x1e1c0448331021e 0x43e2cc8c608113) (w 0x13a421f83cf0845 0x32c388424b8b26 0x96458584951346 0x13a43918bab08c2)) (q (w 0x13a43ab424f8a4a 0x25454d840084bb 0xf4a142c67f112a 0x6a400380950806) (w 0x974429809902d6 0x19fc388409989d2 0x13a40b581a90132 0x1c4204cc8530a4a))))) (q (q (q (q (w 0x1bb40ef851d1612 0x285a04cc4e90132 0x21c38d425d915e 0x976005825c810f) (w 0x9b412e84050e35 0x140b380871096 0x288450640878132 0x283204cc169010e)) (q (w 0x21c04c885312ce 0x1412043c52509d2 0x14941eb40998356 0x110438d4167941a) (w 0x97629284e90a06 0x16ac36882b1133d 0x7a42138477057e 0x26428185050dda))) (q (q (w 0x1c8438c870f04ba 0x59c043870d0e2e 0x13a4292824f0e4e 0x286c4af84cc810f) (w 0xecc52140998b02 0x17bc36b41678a22 0x1c7c27985b283d3 0x147435b8710849f)) (q (w 0x4740a9425d91fe 0x20945db887682a7 0xac659c86d684db 0x190c38880cf09b1) (w 0x68c15a826d02a6 0x1c7c2d981570356 0x93c12e84f5049e 0x6ac15a85b309ea)))) (q (q (q (w 0x93e38b81538e3e 0x1fb43f7853f0d85 0x141212ec7f3164e 0x142136c4e70886) (w 0x176c36b40518a42 0xb5e42f86d6856b 0x1f7a178c1691135 0x79c40c4331963a)) (q (w 0x79e3da81ad035e 0x47a1becb1d0f79 0x47e16082c5060a 0x187c16282c10b05) (w 0xece30f8872860b 0xf3e37881b70dd9 0xf3c0e681bb0e19 0xf2c37a8944879f))) (q (q (w 0xbcc21e86ab0dbe 0xe545e843cb8dae 0xf461618b60872b 0x1b5a10ac3570429) (w 0x11a436b43d3916a 0xba617486d6880b 0x1b5a177c2ef0dad 0x17ac36b44238bce)) (q (w 0x10f62ea86d6884b 0x1b5a220c5d30dad 0x176436b44438bae 0x11de28886d688d3) (w 0x1b5a247c5c10be5 0x173436b44918d92 0x13d62e586d6899b 0x1b5a17dc5c105f5)))))) (q (q (q (q (q (w 0x17a436b45118bc6 0x119e23386d68a43 0x1b5a238c5c108e1 0xbcc36b446f88de) (w 0x15262f286d685e7 0x249a17ac2f50dad 0x170428945778b82 0x16be4be86d68a27)) (q (w 0x1b5a2d8c9bb0dad 0x170451d45b3938e 0x173653686d68b97 0x25022e9c6670dad) (w 0x170451545d58b82 0x17662e08a368baf 0x27922edc5c113dd 0x2b5436b45e38b82))) (q (q (w 0x179e54a86d68bcb 0x1b5a2f4ca490dad 0x17045c645eb95fe 0x17ce41e86d68bdf) (w 0x1b5a333cbe90dad 0x29c436b4677980e 0x1b2657e86d68d87 0x1b5a368cb790dad)) (q (w 0x2d4436b46ed9816 0x1bd651186d68de3 0x1b5a37cc5c112ed 0x27f436b46ff9142) (w 0x1c1e4da86d68e03 0x1b5a385cc570dad 0x106c36b470d9132 0xc5e18b86d68837)))) (q (q (q (w 0x1b5a387c5c10e8d 0x20bc36b47119302 0x1c864ab86d68e33 0x104a1ddc3bb0dad) (w 0x17041a744138b82 0x1c8e2e087e6869f 0x1b5a068c0d10dad 0x214436b43a7874e)) (q (w 0x1cee4aa86d68e4b 0x1b5a3a0c5c11425 0x174436b45fb8bf6 0x1d164ac86d68ba3) (w 0x1b5a3a3c9930dad 0xfd436b42ed85da 0x13ee2e084fa87eb 0x1b5a3a4c5c11029))) (q (q (w 0x98c36b40038006 0x1d662e08a1684c7 0x1b5a146c5c10519 0x2e436b43298652) (w 0x3a62e080e88173 0x1b5a02ac5c100a9 0xc3c36b476798ce 0xf5e1eb86d6861f)) (q (w 0x1b5a1f2c3e50dad 0x205c36b45f58bea 0xde2e080368ef3 0x1b5a124c2490dad) (w 0xbdc36b42418482 0x1dee62e86d685ef 0x1b5a2f0c5e10dad 0x105436b4097812e))))) (q (q (q (q (w 0x1e0e54886d6882b 0x1b5a3c3c9670dad 0x181436b446388c6 0x1e262e087888c0b) (w 0x1b5a2dac5c10b69 0x43c36b41ed83da 0x59e0b386d6821f 0xfea097c12f0dad)) (q (w 0x9ba1fdc16508d6 0x1674002808504d6 0xf0610683c084df 0x1e422e0c51d1465) (w 0xfa43ca46d78396 0x17523c6c79d100a 0x1e74255878f89de 0x9542c38c2e8f53))) (q (q (w 0xe444158019096e 0x304c1598841071e 0x16642da87a10f22 0x13f435c868f0c6a) (w 0x126c3ce87630f36 0x1ea43c68a7f0e62 0x10b437140198a46 0x19b4280438f8a82)) (q (w 0x2a0c34688670f2a 0xf54159838f0d2e 0x16d43b287a10f22 0x1e4c3b1879b1412) (w 0x13bc3d2849b0f3a 0x6427184e107fe 0x1ea43c68a7f0e62 0x1e4200cc7310dae)))) (q (q (q (w 0x1e3c49d41c38386 0x663ce80190f32 0x126c59285e30f41 0x1ea43d2878d14fe) (w 0x21c0e180190f3e 0x1cc43ce893b0966 0x25843d0438f8f22 0x1e7425b8713164a)) (q (w 0xe463c887a50936 0xedc1de84af0f29 0x1e643c881cb0722 0x643cf8513071e) (w 0x1e743c68a7f0f52 0xfa200cc8a50e62 0x643ce87950e92 0xe3e40c86f68033))) (q (q (w 0x2b3a1c8c1dd0cc5 0x12c449f80370826 0xede27380190f3a 0x2ca423880d50705) (w 0x2f7c2928a3d0ad2 0xdc2ed839d02c2 0x6600c83b709ce 0x3560ec815710b9)) (q (w 0xf5c254896108a1 0xe9c37684110786 0x70e0e18730876f 0x72c0e3838f0f31) (w 0x12920e3c7910f3a 0x6860d080b100ba 0x1e7440c88db0f21 0x2ac42ca8764871f))))))) (q (q (q (q (q (q (w 0x694051807300f2 0x28c5908ab08147 0x186412385388147 0x61425283eb026e) (w 0x68402e8ab10302 0x28e05180b70162 0x1e42528ab10345 0x27ea051c0a300e6)) (q (w 0xec5588147024e 0x27c25241478066 0x1fc093819f060a 0xc1453a89fa813f) (w 0x2a7411e41278f3a 0x2ac40ce85c5024e 0x28c010807f013e 0x20640d5838f028e))) (q (q (w 0x71c398407f8f3a 0x70c389407f80fe 0x3543cc409f80fe 0x1c4c3ce879103a2) (w 0x1e4204fc09f00fe 0x1c4c04f874b036e 0x27e1f9807f80fe 0x147c25e8807163d)) (q (w 0x1e6438984e70a0e 0x27c3c881d3039a 0x1fc37b81ab0f3a 0x1fe03f86f7157a) (w 0x198c1d4881d0b2d 0x1dec1c385e50f22 0x1fc22784450f42 0x304141892f04fa)))) (q (q (q (w 0x1e7427389870032 0x660f284e70a0e 0x2c7c22d80150e95 0x1e4433184030a1e) (w 0x27e62987130f4a 0xb4c0ec84a70d95 0x28f422d87910cc6 0x1e74629827d013e)) (q (w 0x30fa04fc7a500fe 0x28f45ef846107f2 0x49e29283d68147 0x27c3ce80a3114a) (w 0x1e7406a409f89d6 0x51e20187948147 0x60627388a517be 0xafc19b853d0c61))) (q (q (w 0x11f43d0860b0c0e 0x1e744e4824b187e 0x24cc21384e900fe 0x27c0f1886e830b) (w 0x2cc04fc4eb0f3a 0x12cc282419d8f2a 0xe7416e8714833f 0x1e7416941a189ce)) (q (w 0x27c3ca41a5833a 0x130425d8746836f 0x1e54275843f0a06 0x30fa0dbc181036e) (w 0x1e7425881850776 0xd14139418589d6 0x230c29889630692 0x22dc3c28185094e))))) (q (q (q (q (w 0x1fc3b1879b013e 0xd94051874b02e6 0x6437b8181033a 0x6940f187130f22) (w 0x23d200cc795036e 0x163430d82810b22 0x163430d827b07a6 0x50c226409f8ece)) (q (w 0x6063f480b28147 0xe6c2898af50469 0x61604f81811752 0x9b403088b30f69) (w 0x13cc627419d8356 0x4f43318326834b 0x2e0c4478c53151a 0x124c1e3806b007e))) (q (q (w 0x11740d282a109b2 0xc6c1088361033a 0xe841cd83870416 0x14b429585b5017a) (w 0x17742dc827b0aea 0x178c1e1847d090a 0x164c2c6890f13ea 0x2ea41408213030a)) (q (w 0xc9a01fc09f0302 0x3dc31084590d8e 0xe841cd8387078e 0x243c2ee80bd0aa2) (w 0xa0410981850b26 0x28b401f81811752 0xfe0c2859318a6 0x156a05ec4ef0925)))) (q (q (q (w 0x1ed20cec31b0c1e 0xfc0d5826d145a 0xf0c23e80bd033a 0x15d42da852b121e) (w 0x6142c989f50b72 0xe6c1d0828104f6 0x27c0c085e31752 0x1eba01fc58d0426)) (q (w 0x27e3d387330396 0x5dc3ef881f0f79 0x23fc28e876c8303 0x15620c2c4f70d6e) (w 0x2ee43e0419d83a2 0x1cf20cec24f033a 0x6de3f687c70396 0x17ac0e1c0d10de1))) (q (q (w 0x51e0a383a6838f 0x1dda0e5c8370b05 0x216042808b1776 0x1db20e6c30d0ed9) (w 0x84e008877703a6 0xa2a11ac51b1725 0xb0c30089b90626 0x2ffc51c423d858e)) (q (w 0x8d611a835906aa 0x92e0b281690ed1 0x28f2136c4270b4d 0x13cc454427389ce) (w 0xa0e441881884f7 0x122a0b8c1710eed 0x6ec3b6428b9126 0xa8627c88968377)))))) (q (q (q (q (q (w 0x21c2182c8830785 0x220c25b430d9106 0xc9e441885c8627 0x11221a2c8831275) (w 0x220c49f43499106 0x3e441800e86c3 0x2782004c8830011 0x220c255438f9106)) (q (w 0xeee44189608743 0x17321dec8831469 0x220c2ec43c39106 0xf4e4418a44878f) (w 0x1b721f5c88313ed 0x220c22243f39106 0xffe4418baa87f3 0x2faa208c88317a5))) (q (q (w 0x220c5fb44139106 0x10fe4418c16885b 0xd42222c8830df1 0x220c14943519106) (w 0x112644187248527 0x111a226c8831385 0x220c39644479106 0x1176441858288b3)) (q (w 0x189223ec8830a69 0x220c3ba44859106 0x1276441849c8927 0x3221bc883086d) (w 0x220c5f1400d9106 0x12ae44186c0894b 0x152a146c8830519 0x220c14a44af9106)))) (q (q (q (w 0xdd64418374852b 0xc3a258c8830969 0x220c169430f9106 0x30644180c085a7) (w 0x30fa25ac8830bc1 0x220c43744b79106 0xfa644183e88977 0xeda0b3c88302cd)) (q (w 0x220c06a43b79106 0x12f644185de81ab 0x8f20e5c8830395 0x3dc408423d9106) (w 0xf8c09244c18362 0xc8a092c40b0246 0x190434683ad0522 0x1bc038833f024a))) (q (q (w 0x1ef43e787d50ee2 0x202c0758855032e 0x1be27e85010cea 0x8441aa84130269) (w 0xa463498c74824b 0xd5623b8a3f0969 0xe9a1f1cb1d0f9d 0x167450e440b8806)) (q (w 0x115c255855c8827 0x9a438586f50f02 0x140a22bc4770b42 0x13cc50744e389ce) (w 0x146e08082e289f3 0x59a295c58518c5 0x5b40fd416786aa 0xd561158049014e))))) (q (q (q (q (w 0x29e024831d014d 0x29c37984590c41 0x35c2ce82690f02 0x1152053c5230a26) (w 0xc340d0850708fa 0x686273895b0506 0x1db21cac3950891 0x11560a8860911fe)) (q (w 0x302296c4470b75 0x89400440c189d2 0x1c6c21d87d0844b 0xeac1bd85328877) (w 0xcdc343832d0666 0xaa40cc854f1016 0x9a432d829f00d6 0x1674116828f0112))) (q (q (w 0x2a9458e80a6865b 0xc142f88cae86f7 0x1cbc2a384130186 0x2c741e885810bc6) (w 0x166c46f40c3845a 0x14c60b58aac89d3 0x44c299c0790351 0x13bc597453582d6)) (q (w 0x92c1a780d68a73 0x1ac30788a90a72 0x23c06b434f89de 0xd3c27788a909de) (w 0x183c45485390496 0x144a047c06b09de 0x1eac20184c7126a 0xd3e209806b0c1e)))) (q (q (q (w 0x185438783a10095 0x18842b785610c2e 0x100c1fe834f09de 0x2cfc0f5862c8827) (w 0x8bc289453980d6 0x167432d8b0309ca 0xc1423084d6845f 0xfdc1a285388a83)) (q (w 0x2c4c03383cd006a 0x17542a08b3f109e 0x8bc53f808f09d2 0x104c5ef806b1226) (w 0x1e2a01ac4ef069e 0xd410087730b36 0x13bc1a784131226 0x11ac06584d8806b))) (q (q (w 0x23e277860f0ed2 0x2bec489856f0709 0x28742cd8773063a 0x23e01a84ef011e) (w 0x1c3ac856f09b5 0x13bc01a808f022e 0x158c1bc861a845f 0x18342e74413845e)) (q (w 0x2bc1f783ed0daa 0x1f4c29c81eb08a2 0x1ef40348b3f00d6 0x11841fc4069835a) (w 0x1a429280bd0a06 0x8bc0b0841301d2 0x13bc2c885990baa 0x2cfc083801f022e))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c08986f314fe 0x1ac01a808f005a 0xb436980d7143a 0xb60358035011e) (w 0x13bc0168a09069d 0x2484563845c805b 0xd62ce82690e52 0x154a034c46501b9)) (q (w 0x187c5ca408f8416 0x1bec0da874e817b 0xb5a06ec3cf0e2e 0x122c190845b05b2) (w 0x10f2074c6a50cea 0x86423b83f511ce 0x206c190832305b2 0x265425a41b58c5e))) (q (q (w 0x166423b84ef0f0e 0xf542028498845f 0x49411242d789de 0x8961cd8380824b) (w 0x110a190c4250e21 0x144c17a83050a92 0x8ac0fd88cb13ea 0xb0c1fe84cf045a)) (q (w 0x20d42958b9b07a2 0x8ae30f85850416 0x142161c4e708a5 0x11bc22082b516f6) (w 0x874024855d03f6 0x1ad2028c61f08ee 0x1f6c24f853f1212 0x314c3ec86fd0fbe)))) (q (q (q (w 0x139c27981bd09de 0xefc02841fb89e2 0x13bc27881fb08ee 0x14616184e70042) (w 0x14602884f101ad 0x35c115812f09fd 0x39c07b879504ea 0x842778c5303f7)) (q (w 0x8ae278851909ce 0xd3e4d089e309fd 0x183c170438195ea 0xe0429183af0002) (w 0xed432e86a10d3e 0x1ac42458c9309c2 0x2234327880b0d4e 0x10ac217822b032e))) (q (q (w 0x139c01081bd084e 0x1eac28c87d500a2 0x1bf42798b470e6e 0xb0c27887df093e) (w 0x61f184ef18a6 0x127c00081fb1059 0x14428c8b470fbe 0x6f42778c5309e2)) (q (w 0xb0c273802109e6 0x3640be40018166 0x2b0c04d82b70576 0x1934324838d160e) (w 0x1ef41f1880b0d0e 0x13c42de87d280a3 0x314c27984e7037a 0x144319409b89de))))) (q (q (q (q (w 0x1f543b887ab168e 0x1f4c39b842b085e 0x6f462984f10136 0x13bc273800109e6) (w 0x1ae432a863280a3 0x13cc0de8c5309e2 0x26e27784e70002 0x13c404d80510e35)) (q (w 0x14627886fd0002 0x26bc03581430069 0x2c743ed409b951a 0xac1ea81e881b3) (w 0x93409d402b85ae 0x36c25981e30f76 0x6f63378a7e82fb 0x1f6a0fdc28f1299))) (q (q (w 0x1f6a069c0d30a1e 0xe1c63a422b89e2 0x1f6c0698b88849b 0xade194862081a7) (w 0x2b2215dc1e30975 0xf8c31442c389d6 0xb861f1862a85af 0x303a194c3e30a2d)) (q (w 0xf8c62c438187c6 0x6e1f1801a875f 0x13f21dac6990de1 0x18fc358812302f6) (w 0x8e442c864f1016 0x48e0df833f01d6 0x5ee17981170669 0x1c9c11cc9bd0625)))) (q (q (q (w 0x50c0b0873f0246 0x126c3f787c90de2 0x24dc0bd87a10be6 0x1d72091c4ef080a) (w 0x13bc0f681230a62 0x256a091c127076a 0x13bc3c3417b89ce 0xefe27686ac876b)) (q (w 0x10d21e7c4e710d5 0x13dc28e43d18b3a 0x58e0b181b287ab 0x23a0d9c4eb096d) (w 0x168410e408f8b3a 0xf8e2778604843b 0x6ba0a2c59d0289 0x310a209c8490872))) (q (q (w 0x26ba215c3a9057e 0xc92217c0f70e3a 0x101426c42df85be 0x10d60198694864b) (w 0x10e61a085c70bf9 0x1cda21ec92d08e1 0x11063d587511332 0x1a1c35288bb0915)) (q (w 0x1e9c0df874c88a3 0x9fe5e8827e88cb 0x2c0225bc26b1961 0xd642254307860e) (w 0xcc17c444b8b7e 0x13bc2e042f9820e 0x254c3bb44bb8d6e 0x13bc1b28b091702)))))) (q (q (q (q (q (w 0x13bc0cf43d587aa 0x18408982e289c3 0xb8e0d584e100f2 0x1f1c38181d30fd9) (w 0x2dc20c80ae89d7 0x44c17181a6815f 0x1412171c1ab09de 0x13b60d584ef0a4a)) (q (w 0xb8e1718079039e 0x143437d81c10e69 0x13bc17181a68383 0x372171c1130356) (w 0x17cc25980c18182 0xc4a27bc2e303ce 0x13dc1298849086a 0x17cc17181ab074e))) (q (q (w 0x6ac20743a783da 0x13bc0b08036886b 0xb8c21a87b5074e 0xb8c1ce87b489ef) (w 0x19427b818d006e 0xe9c0d584ef0626 0x10d412988490f6a 0xf3447043a785c6)) (q (w 0x19403183050012 0xf3433f80b0879b 0xbe409c813f01c2 0x21240838033074e) (w 0x13bc21a82530f6a 0x1eba058c2e30356 0x67c42443a788ca 0xb8c0d584ef01ba)))) (q (q (q (w 0xfe42548496833f 0x7c0cf803304a6 0x2c417184ef0046 0x12a423089a2803f) (w 0xb8c27780dd07f2 0x91c24e40238162 0x1412019c2a5054e 0x1384011419f89de)) (q (w 0xa0416e40238356 0xbe409f82470012 0x19fc0338305015e 0x7c083813901c2) (w 0x13bc05887b504a6 0xb8c01181ab1092 0xe7401b83b680cf 0x6ac27781330322))) (q (q (w 0xc4c20c84370f6a 0x19c0588849095a 0x2be01182e304a6 0x6ac09b818309b5) (w 0x1012070c2530f6a 0x37c070861d091e 0x6ac27780af026e 0x221408387b5003e)) (q (w 0x2c42568313082e 0xb8c12980670972 0x12b427788870046 0xb8c011825300ce) (w 0x13bc4b5401f8162 0x183c0e340238f6a 0x5a40a0824b0402 0x6ac45c801f188a))))) (q (q (q (q (w 0x7c307824a80cf 0x6ac1938067080a 0x55c0e688ee80cf 0x2c621b8420815f) (w 0x37e27789750609 0x38639981b10e99 0x3f43dd817d0fc1 0x41e259801f0356)) (q (w 0x4634d81bb0021 0x6b2071c0e30311 0x4ce12980c18182 0xdc192413780ce) (w 0x4cc09b819d02ae 0x1c64057413389de 0x7c0d588b90de2 0xdc307809e815f))) (q (q (w 0x19e03384ef015e 0x4cc25981ab033d 0x183c0708482813f 0x9040b840af806e) (w 0x2bc0f3809f0046 0x8e00f84ef00ce 0x1ed427781610649 0xbec1c140678046)) (q (w 0x5c40ae8261094a 0x82c0318399030e 0x8c00f81ab0422 0x19c42487b504a6) (w 0xe740d5818c80c7 0x19e01187b502ba 0x19c0b881590b29 0x94c011801f0356)))) (q (q (q (w 0xbac03440678f6a 0x262c01d8305001e 0x12f40ac80fd01b6 0x17403281710626) (w 0x1ed4424806300ce 0x8c00f81ab04a6 0x142201dc283001f 0xec0d78011020e)) (q (w 0x7c0d584ef0966 0x4600780c1001e 0xee02e84a901c5 0x142c0c4847f07f1) (w 0x57402e803b04e6 0x6ac09081ad01ba 0x46008800f0046 0x3c0088283010d))) (q (q (w 0xec0d081ae8077 0x8c0d58011010e 0x58c0d1400f801e 0x674030810307aa) (w 0x3c00f81ab09de 0x612008c4ed0046 0x93c0e784bb03a2 0x3c276801102aa)) (q (w 0x16c2007c1ab0046 0x43424a40118b0e 0x219c2de401f88d6 0x93430c4023884e) (w 0x209c35c85dd0d1e 0x2934059403b8a02 0x2f4644830480bb 0x13c438d4063900a))))))) (q (q (q (q (q (q (w 0x134c46986d080cb 0x238c305406796ce 0x1a6361842309a2 0x314a043c16f0525) (w 0x114c27780650942 0x2f62798252813f 0x30613489f904f1 0x1ac204fc4e7013d)) (q (w 0x3864b78479040e 0x38e40d86a705f9 0x329c07081790e6d 0xea43e985190876) (w 0x35c07186890c9e 0x27c482846d069a 0x1462070c4f109de 0x94c31b80e101da))) (q (q (w 0x109c3bf40e189e6 0x1dfc011868c81c7 0x8e30f85810522 0x10207ec34d0795) (w 0x25ec0cd836b02f2 0x1b6c36f84730caa 0x1c442ee85fd0616 0x3b41a6801508b6)) (q (w 0x13bc4828265002b 0x312c4134041813e 0x187c2c0877f084e 0x327c2fa84fe820f) (w 0x173c0358a5b14fe 0x162c0cd86330c72 0x10430f80ed0456 0xd3408384f109e6)))) (q (q (q (w 0x27c070846d0c6e 0x241427884f30ea2 0x13c407e87508083 0x384020890509e6) (w 0x2f4229863708da 0xb441b786a88083 0x1bbc32783c5135e 0x3bc30f8477036a)) (q (w 0x19f461d40fd8686 0x2bc2083c6df0db2 0x26a086c61f08ee 0x1e52090c7d7101a) (w 0x242a099c4f10082 0x8ac3d587d9020e 0x8c27884ef002a 0x2adc2368751013e))) (q (q (w 0x129c2788c5301c2 0x4cc02084ef09e6 0x43405d8684802b 0x241205dc34301fa) (w 0x2ec3ef4015802a 0x173c53f40bb89e2 0x8c3ed858b0136 0x27c55b80bb0fbe)) (q (w 0x129c2788c5301c2 0x5402084ef09e6 0x1d4427887bd0266 0x112200ac4f309e2) (w 0x114a011c3950732 0x5627380bd002a 0x8b413489150061 0x10652684ef0186))))) (q (q (q (q (w 0x18bc35384390915 0x30e32780bb9036 0x2cc00ac01500c9 0xb540658c0081c3) (w 0x8d41a88411085a 0x112c277861f024a 0x3f6278844b010e 0x2dc5d6815f03d5)) (q (w 0x1ac46e830507da 0x8fc12188c70bda 0x4d41598219137e 0x13fc053835914fe) (w 0xf043ed831d0fb2 0x2ddc1dd812501fa 0x543de804b00ba 0x18dc07684f10326))) (q (q (w 0x29e27380e109de 0x220205bca4f0029 0x3f60c9888b0b92 0x1a1c346886700dd) (w 0x1ac3948a7f139e 0x343ed84ff01fa 0x1e54025833f16ee 0x3b404f84ef0f7a)) (q (w 0x5402e84e709e2 0x38427887d3016e 0x1be31b80a709ce 0x108c38382f70401) (w 0x2cc09284ff0f06 0x19da053c4f1002a 0xd640598135048a 0x29e0378015014e)))) (q (q (q (w 0x29c07082f300cd 0x2cea033c06f0c3e 0x2392053c0150a22 0x11ec26884cb11c6) (w 0x13bc21180690d86 0x5d2034c4e7002a 0xcfc3ed80e90d0e 0x2ddc3de8795001a)) (q (w 0x2cc03484ef061e 0x19c27884e7013e 0x1bc00a863701da 0x1bc00a80b3014e) (w 0x139c05e400d8a32 0x252a006c065001a 0x1ac07389b30552 0x11641d98143183a))) (q (q (w 0x241419680411182 0x2934006802104d2 0x1a1c32987d6802b 0x54448809b1016) (w 0x13bc391800d0042 0xcc424f87550f82 0x10627984f10c6e 0x56278801501ad)) (q (w 0x1e5406b80c30135 0x19627887df0f7a 0x194033c0f70f29 0x34010801509e2) (w 0x13c43a886370082 0xc0c022401589e6 0x13bc30f8545047a 0x10431180a08083)))))) (q (q (q (q (q (w 0x3454f823d0c02 0x2f442558c228083 0xf4c54f80c108ba 0x2cc278805d100a) (w 0x84277861f002a 0x306c1d34015801a 0x8400a87b50c1e 0xa2a00ac4f3001a)) (q (w 0x247a022c82d0146 0xd5c5a9405d8b0e 0x2d4c10f800d183e 0x263c049865a80cb) (w 0x19413483550962 0x124006861f0af6 0xd42aa875880cb 0x1eac13484e509a6))) (q (q (w 0x64c03281930a26 0x340108b7b0a26 0x19600a860f0a26 0x12c426988a70dcd) (w 0x3405584e506aa 0x34010837b0092 0x5dc44540698a26 0x2ae4035806f85b2)) (q (w 0x1eac27284d3006a 0x64c289800d0042 0x13bc00a806500d2 0x144c43c40358c1e) (w 0x3401080350166 0x323c35d4065802a 0x1a630f80d30726 0xfca04dc0b30069)))) (q (q (q (w 0xf4c55c894700c6 0x139459e84d3149e 0x19404d82690156 0x34010861f006a) (w 0x13c409580150a26 0xe9c60d87b4802b 0x34010860f09e6 0x7cc14d4015802a)) (q (w 0x139c00a403583ea 0x242558b68802b 0x1ce2031c4ef0c3e 0x1963cc86530982) (w 0x2c0204dc2150019 0x109430c40338066 0x28600a809f862e 0x28e212839f169d))) (q (q (w 0x29e30f82c90a59 0x54106802305d9 0x8741648c048047 0x133c237870d03fa) (w 0x5423b83210092 0x34000800d0042 0x2dec03140498166 0x13c4010801508ee)) (q (w 0x16cc05340b7801a 0x88c2e2810e814f 0x34010801509de 0x3400080b709e2) (w 0x542fa40498092 0xc2024c0b70092 0x5427784770866 0x34010822309e2))))) (q (q (q (q (w 0x12605980490063 0x187c2c082c91195 0xfdc18083aa816f 0xc1405680a9070e) (w 0x161c154805b0c32 0x714135845b09a2 0xf7420484b700ea 0x80407380b90886)) (q (w 0xba438084250c96 0x187c1a982e7025e 0x34010801509de 0x133c15a405b89e2) (w 0x187c5e883f304fe 0x202c2204075802a 0xa1c19b805f0d0e 0x80417a861b0a4e))) (q (q (w 0xf442d4806b00f6 0x1d412f8b7b0b12 0x241405b855700b6 0x8400a800103ce) (w 0x314c27984f1001a 0x1d2000c04909de 0x5400085f514b6 0x7140fe829e8003)) (q (w 0x34010861f058a 0x17e63e804480b7 0x1d742e1849f1355 0xa7402f87610eb6) (w 0x1f4c02fc8490f7a 0x39c07d858f00b6 0x9d422f809b043e 0x13c400680210002)))) (q (q (q (w 0x1242778c5309e6 0x5fc0c1813a8003 0x174c04984dd004a 0x30d425b8af70396) (w 0x16044d087e3166a 0x187c26482c715d6 0x13c4006802109de 0x17d452d807509e6)) (q (w 0xeaa02dc01500a2 0x2a643ef40938856 0x2a634688670137 0xe1c05480930f79) (w 0x13406980db031e 0x19c02f84d30b1e 0x1242778c53001a 0x14427988490002))) (q (q (w 0xea026c4f1053a 0x1d843a5853b093e 0x9c404b403b8e9e 0xa9c14f838700d6) (w 0x1b242b285710c36 0x17c0038221099e 0x187c01d8067009a 0x13bc629800d0042)) (q (w 0x13cc42480010092 0x1442fa8a5b00ea 0x13c402d829d002a 0x29a01dc4f10fa6) (w 0x3401080150b02 0x11bc1778442809b 0x109405081450402 0x3401080150422)))))))) (q (q (q (q (q (q (q (w 0x84634808e80a3 0x8dc028405b801a 0x3e2028c05b00ea 0xeac24d86870d4a) (w 0x116c55582a91306 0xc5430182a7060a 0x159c05c8443070e 0x17454e82ad0c32)) (q (w 0x34010861f123e 0x5421284f309e2 0x1402d80750142 0x314c27981e7120a) (w 0x134028807b09de 0x3401080490002 0x5403a85f50076 0x146024800100b6))) (q (q (w 0x13cc27880670d39 0x1ae432a84ef18a6 0x1d6c29f80b480bb 0x206c02e87610e96) (w 0x13bc62984f30d66 0x159c06884dc80bb 0x17e00a846f0ad2 0x169423983290fbd)) (q (w 0x126c02280f90852 0x137406380cb014a 0x5423784f3001a 0x1a9c40d84f118fe) (w 0x116035819b0c9e 0x1142b2806f0569 0x66c32888d10252 0x13bc62984f100ce)))) (q (q (q (w 0x79c482805d08de 0x1ac2be801509e6 0x17c5b882a30ea2 0x14842c3830507be) (w 0x13c430f81c90c36 0x714102804d00d2 0x8401d85c5058a 0xe8c2798015001a)) (q (w 0x402d8051041a 0x1943aa40458092 0x13cc48280450f5e 0x11600084ef18a6) (w 0x1f643ef853f0301 0x184c2b2841a80bb 0x13c402e405f802a 0x134024805b00d2))) (q (q (w 0x17c30a85dd070e 0x7840c5846f09ba 0x714102815b01b6 0xec2e28015058a) (w 0x144106800d0042 0x13c409880450002 0x441e9400189e6 0x4600a800d0dfe)) (q (w 0x441af835d00e9 0x2008c00d00b6 0x13443a240018166 0x5410081fd0b5e) (w 0x3ec0b682628077 0xbcc5ee8b5d0076 0xee0068021002a 0xc405582ed00c5))))) (q (q (q (q (w 0x34010801508ee 0x102018c00109e2 0x54277845702ce 0xec278800d0042) (w 0x26a42488b668083 0x1d7c64e82c100f6 0x8400a861f04b6 0x1040184045801a)) (q (w 0x5dc09040318002 0x3401087bd0f2a 0xec2778c5309e2 0xc400885190002) (w 0x1052008c0010076 0x2d6c018c8c50b8a 0x20c30f81bf023e 0x5840118849008a))) (q (q (w 0x84000801503ce 0xee2798011001a 0xec3cb82c50061 0x21240b080450046) (w 0x187c000801103ce 0x13cc0068021002a 0x363758a8c8003 0x4610b82e10d79)) (q (w 0xca000c4e70001 0x1d5a00ac22d060e 0x10c42fb40218002 0x168400a4023857e) (w 0xc60108a7e802b 0xda019c0011409 0xfbc18140378002 0x265425a83050a06)))) (q (q (q (w 0xee00084770b32 0x64c209844f081d 0x1882020c0010356 0x1bc462940458002) (w 0xaec16180dc8093 0x1eaa026c0010356 0x16e3078051963a 0x2e7c2d682770819)) (q (w 0x14fc1a3834b074a 0x17e2be826c80bb 0x30d449e88f50745 0x140a031c9e30b22) (w 0x177424d861500be 0x206c4688bd70bfe 0x14fc1d486890d16 0x423e405f8002))) (q (q (w 0x1a60f883e480cb 0x40f283f90a0d 0x1d60008c4e80df 0xcca03dc00109b1) (w 0x14ba041c00107ce 0x1142047c001022e 0x50c1d588eb032a 0x13d402c40938002)) (q (w 0x1662c0890f0c36 0x2860a1807500f6 0xd3404181050e35 0xae40494083866e) (w 0xd2c041820314fe 0x14fc16b89c5068e 0x1f6c3ec87d50ee2 0x1bc4124801318a6)))))) (q (q (q (q (q (w 0x52c0a681430a5e 0x78c38d40138002 0x14fc1938a7f0946 0x1f6439b87d30eae) (w 0x1ec2028c530fb6 0x5240a183310026 0x458e837106d6 0x14402d80330142)) (q (w 0x246407b80488027 0x1f7a024c0c50e62 0x31d43ca40838806 0x127c07c86ab0d1e) (w 0x643cc40938806 0x24c20180670bf2 0xc9422d8c530106 0x4c02484d909b6))) (q (q (w 0x1440a4836f06d6 0x402d81930286 0x1a1c02e83aa8027 0x12621884888033) (w 0x113202ec951101d 0x20e000858113e6 0xd2457b805909ad 0x16443f18c5f0a5a)) (q (w 0x16600085810b66 0x24e48d83690755 0x1a1c04982a900b1 0x29fc58e81991016) (w 0xd3a049c05b00ea 0x1642d982cb088e 0x29fc0498b3f0b02 0x1440c98b1d00ea)))) (q (q (q (w 0x37a03ac05b0026 0x173c0478463137a 0x8453f87d30fbe 0x458e8405024e) (w 0x1f6c4ae899e811f 0x62049c001163a 0x66328880b11a2 0x95c609868106e5)) (q (w 0x19c410181f70716 0x640cb80f3075e 0x9243be83470696 0x1c6c14187d3007a) (w 0x29fc1598b3f0946 0x1f543b8853f0042 0x24c3ef87db0fb2 0x2c7418d808f18a6))) (q (q (w 0x1d400080510326 0x6602d80130066 0x1c6a010c3e30105 0x39c07583b50472) (w 0x102c1a087ab00ba 0x1d60008405028e 0x1eac0bb806700b9 0x1d46298b1d0f2a)) (q (w 0x16c00c80130662 0x662d983fe8027 0x1ef2010c4050041 0x1ba2009cb1d0026) (w 0x6ac0c9830d009a 0x1760d58326809b 0x2c7400981bf0fa5 0x2cdc27a836280cf))))) (q (q (q (q (w 0x150c182888900eb 0x5ec02e850514b6 0x2bc0f381ab081e 0xa0c172405d8002) (w 0x64c033804100ba 0x4c033804d0026 0x2dca009cb1d0f7a 0xd400d404180ea)) (q (w 0xaf41d6401b8c6a 0x2cc0094035867a 0x14441e18678809b 0x2b6202ec001080a) (w 0x42d1807715ba 0x460fc801080cf 0x6203ac513098d 0x6600085810132))) (q (q (w 0xbc203bc3db07d1 0x1354474408f8002 0x24e38d88f901de 0x1262050c001092d) (w 0x442740a58002 0x2a600084da814f 0x135a055c00109bd 0x40d340ad8002)) (q (w 0x2de00081a8815f 0x25a205cc0010345 0x43b740bd8002 0x30e0008a088183) (w 0x2a8a062c0011415 0x42f340c78002 0x346000891c8197 0x2d5206fc0010bd1)))) (q (q (q (w 0x449840e18002 0x3ae0008b2081d3 0x2842076c0010a29 0x447640f38002) (w 0x3ee000882081f3 0x107a07ec0010cf5 0x447f41078002 0x45e0008824821b)) (q (w 0xf208fc0010a5d 0x423a403d8002 0x4a60008bbc8243 0x227a095c00102a1) (w 0x433f412f8002 0x4d600086268267 0xa09bc001055d 0x425740038002))) (q (q (w 0x4ee00082948273 0xbfa02ac00100a9 0x43bc413f8002 0x51600086568283) (w 0x2aa20a4c0010c79 0x4142414b8002 0x5460008454829b 0x14d20aac00109d1)) (q (w 0x45ef41598002 0x576000853282b7 0x10f20afc001056d 0x405841678002) (w 0x6000801e8163 0x29fa00fc12700ed 0x22c53f407784be 0x25614780948117))))))) (q (q (q (q (w 0x29fa0b4c28f059d 0x24453f4171845a 0x5d65818a7e8123 0x29fa0bcc28f0465) (w 0x2e1c53f40e181c2 0x5fe147872082fb 0x4820c0c28f0801 0xa3c2634121851e)) (q (w 0x15e14780568307 0x29fa0c2c1a514fd 0x4d453f4187988e 0x6261478266826b) (w 0x29fa0a6c28f0299 0x21453f418d84de 0x3360668a7e810b 0x1d202cc28f00b1))) (q (q (w 0x5453f4075851e 0x19e0338a7e802b 0x314a047c08f14fd 0x59403d418f801e) (w 0x119c0d9416588de 0x64e58e87508323 0x60c0c341958026 0xaa40a741838a26)) (q (w 0x60c0ca41978432 0x17ec34440d781ae 0xc6c2ad87a71082 0x60e10d87b90a7e) (w 0x1a8c0a083a30c39 0x119c0a784370272 0x3e40568077005e 0x2b043698b1f00ce)))) (q (q (q (w 0x2442cd840b0806 0x21340cb83ac805f 0x1b7c1b3868f0cfa 0x314c24f80b5138a) (w 0x5f2033c341143a 0x14fc024806702ca 0x2c743ec40498682 0x35c3de87ab0092)) (q (w 0x1f4c0ca8b1d041e 0x12658e87db163a 0x2bc0ce80ff0399 0x1f0404b86cf02ca) (w 0x2140ba40678356 0x7440a980e1113a 0x12403387d30356 0xc6c0c68b1d01ae))) (w 0x126198820f032a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118761685508243),(1,12550856818),(4,98967590600839),(6,26296202859673312393682958),(7,1761313),(8,513464784553852934),(9,16644522015),(10,1040432129304018990),(12,9150670551779554558066),(13,1072086299564922611997035716622),(15,8781686130709664227442),(16,614091105752691596191991988338),(17,124523824041332731275378705),(21,127008022519922),(22,14429347855),(23,594280739729400189241799884846),(24,46),(25,231),(26,11806425149669825126432),(27,12483534963),(28,36572404367797585294180384),(29,8523409189631944147058),(30,9150666050926625734753),(31,16174653495),(32,1013422627644203122),(34,238),(35,1121499123834839191),(36,74962256289213461496782894),(37,16711876814),(38,1523743),(40,1523770),(42,13758840947),(43,8486344547652093501487),(44,8892258487317635678255),(45,1523827),(46,1121522765482541170),(47,557109591853892533395273482272),(48,123155772473377),(49,1117025214175592604),(50,132506251927705),(52,1117025213839908978),(55,123709286490257),(58,1035941726231879727),(61,1720474),(63,12214255649),(65,9150670554528401211600),(67,102816619495563),(68,127005874454574),(69,87420772081710),(70,932332544376094855),(71,87971601670190),(73,562208948899739891632966947610326737805367),(74,7600707155339020124207),(76,1117025213303406744),(77,106394622638942782703140896),(78,11843201539279130247199),(79,15168086130),(80,118761685827734),(81,132503299137650),(82,118211594469526),(83,118211527385238),(84,1654938),(85,14094516378),(86,1720522),(88,8781605056019759767694),(89,2039994),(90,113643491624268673533354039),(91,87421510402190),(92,87971601793174),(93,1042382087327481035551121268758),(94,1679514),(96,123708816728209),(97,1532043),(98,241),(99,824246703410593939),(100,116560246309013),(101,124259109658738),(102,1843246),(104,14094393491),(105,16107331696),(106,15100797085),(107,136354878406771),(108,1966192),(110,86871620321313),(111,10537295986),(113,4888650045269840278872400354279456),(114,1013424829015400495),(116,8486470663288824971398),(117,87421443252359),(118,824250002012627091),(121,828762947488833683),(122,240186664156269352916145717279),(125,8523224525001301680266),(126,69521167673662056447795350),(131,12550529163),(132,279794095989347741577211330592),(134,87421711687819),(135,8523359645634908962930),(139,824246703410520199),(142,963870386017198219),(143,1035928528602734689),(144,8486326520609804279855),(145,1080982120619196528),(146,1121499123834781831),(147,15101255794),(148,824246703410593945),(149,824246153520504977),(150,16711852220),(151,842260551761551505),(152,123159128031265),(153,118761685377159),(154,720663361889640494),(155,1117019163707097185),(157,9187446939189165613191),(159,9150666052578712027296),(162,8486475169637500330190),(163,118209714733110),(164,5903674260600472608903),(165,824246703410585742),(166,4381532845129687776024823055073327),(168,824246153520488512),(169,1008889883777048600),(170,968387732895285383),(172,968376734893351047),(173,13557522589),(174,716157013214765191),(175,102816619323506),(177,842258351462817825),(179,594279228830492691171216851059),(180,797231703320035375),(184,127005875298350),(187,136353267761209),(188,71939609680754869359657007),(189,15101141152),(191,69520134534365949092315183),(192,8486470650642897723439),(193,5030498129858783713681421778673696),(194,16174538798),(195,1302574),(196,7453178243144200798255),(199,704545),(200,1013428677575827570),(201,1294366),(202,16644522142),(206,123155772538913),(208,1013412731234263193),(214,86871888822305),(219,1035951070067343393),(220,463043376060961994285355622414),(222,1040432131183132718),(224,702645114417455129),(225,124259243548786),(228,134152902312092),(231,123155504037921),(235,1013410532143898771),(243,10604478497),(244,127006881923186),(246,118207097659506),(253,8486326530504804843567),(254,94018043199622),(255,98416089710726),(260,9150409306712719835270),(265,8264798949741574537249),(267,23757471843),(274,102815948423322),(279,127008022642802),(295,123155503128600),(296,851283144514666529),(297,123155906756641),(300,14430150810),(302,5030631862445970836595770831593519),(305,842273745968218226),(306,127004197142558),(317,102815008735374),(318,9150548930945954291766),(321,15100747921),(324,74962293218737005958660296),(326,123709622001779),(328,11807001641209125330976),(334,1080987069696835665),(336,932347937941610635),(342,1482931),(344,136904365752434),(361,123707608793245),(362,828762946549137542),(367,11437499269896189689875),(377,102816619585650),(386,14228750536),(392,113260167143483),(393,119311441690777),(396,11437274089914821189654),(403,15100805274),(405,131955220160559),(407,1121496924475826326),(408,2031736),(418,123709622509772),(420,132506252378321),(432,136904298930380),(442,123708749635737),(443,100616052662419),(446,64),(448,411077715827796721407849408258558233034758),(452,102816283877515),(455,136905037021384),(456,9150598470542459920441),(464,136903762043084),(472,136351992602781),(478,132506252402848),(479,1013410532143874201),(483,136353670561907),(484,1117015863091470423),(487,132506252288160),(491,14497276018),(492,1049465170840576134),(496,123159128014881),(501,968386083359547545),(504,131951059410991),(506,127558852329586),(508,123709286916241),(509,14429708435),(514,14430134386),(515,14094393503),(520,842273747646120104),(526,115462278439071),(535,26297162157928485549760538),(543,6899911046515666370695),(546,1117016413384679539),(547,132505379938449),(559,100616656593031),(564,1099002567986659442),(568,963886882650996851),(571,15504007282),(576,9150688561780017922200),(577,12483190848),(578,123708950962329),(585,123707608793247),(593,299615645498780756036223762457),(595,963870386419859479),(597,98967590600871),(607,1945617168411000880),(609,130568453148416927244681254),(614,134705409581170),(625,15101264080),(629,1035951069262037025),(634,134705409843314),(636,1302667),(637,6899902026121064046707),(639,113261778665640),(646,702645114417717281),(647,1720527),(649,15436898419),(653,100615985537177),(655,123709554942109),(658,15101272279),(660,13208332681418425950255),(669,1116992773749678110),(678,1417387),(699,1103499570611110003),(700,1062973770430914733),(703,13624639659),(719,6862891440529069260833),(728,16712040562),(729,15839436914),(731,932333094467477639),(741,8523233532200489115763),(743,5030631862445306618670889816154144),(744,1121512317907263602),(747,123709421101171),(759,56826413437437135541125235),(776,26844479546),(791,3449143),(794,3547439),(797,1035941176207073319),(801,87971601817735),(802,871584749544235018415329902624),(803,279805884528870633537433624608),(812,14794739135668052885538),(815,26576044090),(816,57128054056024804384047118),(817,136351656902713),(818,13960339591),(819,842274297670066290),(820,1117015867252736089),(821,3481903),(825,15168299178),(826,3383607),(830,3547447),(833,87420772114478),(839,3547457),(840,3252579),(841,1974333),(845,711649014735487006),(850,3383639),(855,1035908187906162790),(861,1080944184179867760),(863,3383655),(866,11142297321521979711530),(870,1116972981198831736),(871,87971601817742),(873,13893157006),(880,11806208973589243494429),(882,123159127916577),(888,14429667442),(925,102816619536498),(928,851280397144834163),(937,67705232969259177191153689),(940,6899902032168378056819),(953,113259496685702),(955,1008886590141939808),(957,14295728242),(958,299615645461891771489036132384),(959,4888650045273050160963861810184224),(960,130857051840685),(961,102816619257970),(964,950359589014364275),(967,118211258835059),(977,14508844018487257410519054),(986,123155906789409),(1020,6936818045460759527558),(1023,11806425149670160793647),(1029,3383583),(1033,87971601719435),(1037,3449209),(1041,3383599),(1045,96723215973969593341706272),(1048,4464580488031405129753),(1055,3023151),(1056,11806425149669892284448),(1062,11437526296992653131814),(1072,132507124908234),(1075,3514721),(1076,2892097),(1086,2629943),(1098,824241204979908742),(1102,87971601784979),(1109,8855446047466539458593),(1110,87420973473856),(1121,2398328957001978265617),(1125,74962293218737005958398120),(1143,1008893738108371040),(1150,130857051578507),(1158,16175087786),(1167,1933493),(1173,102816283967647),(1187,1121528264047395029),(1199,15839469781),(1224,824252750724522122),(1239,10551929453568162258970),(1253,824246153117778006),(1261,15101264032),(1263,1843407),(1295,1974487),(1304,1974497),(1318,1532077),(1322,64986515037783707731812496),(1323,842273746773524627),(1326,1121523865061089449),(1332,1999021),(1333,87421443268750),(1337,103366643761311),(1339,87971601793166),(1340,842273747645841542),(1356,12987052816778589241376),(1373,131953878524016),(1381,12550750365),(1387,116009148244110),(1396,136351925076083),(1405,98416425255046),(1410,8265118727856649896080),(1422,207),(1435,1999053),(1439,927828394320977935),(1442,15101173914),(1457,64987511270063823201181838),(1465,15101214925),(1476,1695898),(1477,968383331963191431),(1507,6715326496793754263686),(1532,13208413754460270772262),(1533,968375087236694151),(1536,102816485359770),(1542,11437373169657520111647),(1545,11806425149670160719904),(1570,15101214874),(1577,1753174),(1602,14508844000472858901004305),(1611,26296534923593984359268377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x60c362836d0211 0x1a1c41182b30436 0x2c7406b87d91082 0x1ef41a087db0092) (w 0xd9c4264067963a 0x1a3c33e87ab0ffe 0x14fc10d80b50dbe 0x52435740778682)) (q (w 0x6dc0ab84f901be 0x1aea042c1ab09d6 0x1c140ab84f90292 0x21403b80d31156) (w 0x6540e981d102a6 0x19c0c787bd0356 0x1f4c06b8b1d0092 0x12658e87df163a))) (q (q (w 0x19e24f80e31531 0x1de02481850329 0x8420284470105 0x292010c5810b66) (w 0x82041c3c501ce 0x1f4a042c04901ae 0x2c740428c5300ce 0xa441a0868d10ce)) (q (w 0xdf402485810b22 0xb3427f40858662 0xfc1f086e50146 0x1dc06b8b1d00b2) (w 0x14a201fc0850092 0x19d435f83230106 0x6ac4ed40498436 0xef4032809880b3)))) (q (q (q (w 0x1ef2032c51f03b2 0x33401f4077890a 0x20c403b87168107 0x86c29f812718a6) (w 0x1de3e387c90906 0x7e03a859b003d 0x2fc3db801117f1 0xc8c1b680170086)) (q (w 0x86c36280390532 0x1a1c35f86751046 0x143a008c341075a 0x5e03a801f0322) (w 0x14fc420868f0985 0xacc3ed401f9576 0xd0410d801f0022 0x5c3ec801700ee))) (q (q (w 0x4601f81950106 0x4400bc06500c5 0x167a008c195007e 0x154307803706ea) (w 0x186c27a8578803f 0x161c5b983fd0082 0x15942344037966e 0x18640e480ad0612)) (q (w 0xc14240847b0b66 0x276c0bd803706ea 0x6ac01bc0d5064e 0x1dc00f8039801e) (w 0xfc0ca80110106 0x257c1a482888083 0x16442c083cf13b6 0x440d5803f0082))))) (q (q (q (q (w 0x1b1401787de8023 0xafc343836d1046 0x1c241c686e1192e 0x77c1c887430e56) (w 0x35462981ab03ba 0x20045748127006e 0x1f343dc803f0636 0x443fe80130ec2)) (q (w 0xfc0088761002e 0x3040d640118026 0x164262836101ba 0x5e22d842e8027) (w 0x4601980b30021 0x19a017c1dd0e35 0x2ea01fc29110d2 0x76c08e404181de))) (q (q (w 0x11fc06d84708087 0x1ce202ac07b0316 0x1660e78777021a 0x64a031c14b0339) (w 0x1960c3804d809a 0x7fa033c09514d5 0x540de808b0d06 0x1d60088146802b)) (q (w 0x7b407e8b630b9d 0xdf401e8115080a 0x194026805b00ea 0x1e5203ac0b3163a) (w 0x191a03bcb1d0022 0x127c29f80eb053a 0xdf43ef85cf0fb2 0x314c58e8065007a)))) (q (q (q (w 0x2cc026807700ea 0x1f4a032c0d90066 0x822032c065163a 0x7640eb808f0c86) (w 0x204c08b820880eb 0xba03bc1df06ee 0x49c02f8037069a 0x1f7c3ec80d50622)) (q (w 0xdf402d8051163a 0x252017c065009a 0x190c05c818900a6 0xde0ec81570d9e) (w 0x2cc58e802f0fb5 0x52c02780fa805f 0xba026c1dd077e 0x23bc09a402f8066))) (q (q (w 0x1cc086806280a3 0xf402881210412 0x1fc0ca81ab022e 0x1b92028c011005e) (w 0x146028802f163a 0x654028801f0905 0xe4017401f805e 0x7e0ca8051003e)) (q (w 0xe6095810d0411 0x52c02783770411 0x45c01c819d0252 0xbc03f81950356) (w 0x89c25540398022 0x65403b803880a3 0xe6008802f00fe 0x1fc030851b039d)))))) (q (q (q (q (q (w 0xe40ca8011005e 0x1434080801480a7 0x5c4044807501da 0x133453440158356) (w 0x2419a813f0a6e 0xd4c2e582310052 0x134027809506ae 0x6ac08083bf0296)) (q (w 0x7c0298015163a 0xbc008807f032a 0x75c01b40298072 0x2c7438b81c1006f) (w 0x136008802f00fe 0xa402680370a19 0x7c01c8053002a 0xbc03f8b1d032a))) (q (q (w 0xb52008c0b30022 0x4a40a580f3009e 0x74402c401586b6 0x6740b9812b02a2) (w 0x6ac08b8015049e 0x7e08f8776802b 0x93c08b810d0ea5 0x42014c1ab039e)) (q (w 0xbe1b28011818a 0x4201bc3b10021 0xe5c008403985d6 0x13e0b78010809b) (w 0x42029c16d0021 0x5ac008405982c2 0x17e1c1801080b7 0x42031c37f0021)))) (q (q (q (w 0xe140084065873a 0x1de179801080eb 0x42041c39b0021 0x30c008408586f2) (w 0x22e017865e8113 0x42017c02f0c21 0x32c008408f949a 0x25e06880108123)) (q (w 0x4204cca730021 0x2b2c00840a38bde 0x2be52b8010814b 0x42059c4110021) (w 0x300400840b5887e 0x2fe08380108177 0x42060c17f0021 0x15c00840c38302))) (q (q (w 0x32e097801080af 0x42066c7f90021 0x101c00840d18712 0x35e249801081ab) (w 0x4206dc4fb0021 0xc00840df883a 0x3863c080108007 0x42023c0470021)) (q (w 0x1d6400840e384c6 0x3b60dc801081cf 0x42079c2d30021 0x1e0c00840f984a2) (w 0x3f639d801081f7 0x42083c92b0021 0x199c008410982c6 0x4560a68010821b))))) (q (q (q (q (w 0x4208bc78f0021 0x29e4008411d8542 0x4860d08010823f 0x42092c1250021) (w 0x9ec008412b82b2 0x4d60ad8010825f 0x4209cc2250021 0x48c008413f82be)) (q (w 0x4604380108247 0x21e032857f0269 0x23ba00fc01f0d99 0xa40ce41098212) (w 0x21e04380a48053 0x303209ac991016d 0x35a0a0c67d02ee 0x2741d4414983ba))) (q (q (w 0x1142b780a8813b 0x1ec3c480748297 0xce418f407b8296 0x19402a414b85b6) (w 0x4c3da825300ab 0xb7a032c00f0356 0x15a402f40f181e2 0x2a402682ad123e)) (q (w 0x5540fe404d80f6 0x23f402984030ce6 0x86c322405f8b36 0x2c414d805f025a) (w 0x39433586b100fa 0x1e8c328880b07e2 0x100c43081430332 0x109c04282550b36)))) (q (q (q (w 0x14c33981fd0cca 0x2b202fc031009e 0x1b4c62983c5002e 0x100c02f806b005a) (w 0x186a00bc1430a26 0x17e4868581010a 0xd40a580f10701 0x1f543b88c130566)) (q (w 0x1c43ed87bd0c76 0x13400b87d8806b 0x86c195829880e3 0x5c018807180e2) (w 0x1944335851300be 0xd40268143135e 0x202c317866b0d0e 0xc44d7864f0ca2))) (q (q (w 0x13402f80170286 0x19ac03840358a26 0x314c01681990ca2 0xc400b805f006a) (w 0x5e02681430a26 0x15f4362883f0b55 0x19942b98255084e 0x1d442cd84030ce6)) (q (w 0x17c34d875d0566 0x1d6c3a78053009e 0x1342898031002e 0x5c58e8794802f) (w 0xdc05240178066 0x225452e8010806b 0x251c050813b07b2 0x45c07683a1008e))))))) (q (q (q (q (q (q (w 0xc4061802d01b2 0x5c01980118f7a 0x117c2e787d2806f 0x23c3de80ed0166) (w 0x30c044801f005a 0xcc00b80370062 0x11e2a68138806f 0x29a01bc03701b1)) (q (w 0x11841e383f914aa 0x149427189db028a 0x5c01b8011006a 0x33c04b40118066) (w 0x7ec00b81250ee6 0x2240478125023e 0xde01980170062 0x4143be83370169))) (q (q (w 0x1f442e7803d093e 0xc43ec87d30fbe 0x5c3ed87bd011e 0x5e01b80110066) (w 0x442eb83610095 0x6c25f4037802e 0xa0c2718b3f084e 0x14fc251871b051a)) (q (w 0x1f643ea87df0fa2 0xcc01887bd0566 0x1f6c00b80370022 0x1f02008c0c50ea2) (w 0x2c740084017826e 0x19402c87b48023 0x152009c0110026 0x3cc0d6401b80b2)))) (q (q (q (w 0xde00881ab088a 0xdc3da801b04a5 0x4c008800f0356 0x4e0fe80e68023) (w 0x314c09583a10002 0x2252000c01100b6 0x44e5815d00ae 0x6008805b0062)) (q (w 0x29dc05c80250129 0x2dc5c580948037 0x314c018810307d6 0xcc000801b03de) (w 0x16c04380bd0112 0x572000c0110062 0x33c06a401b8226 0x41c3308062806f))) (q (q (w 0x12e2b78044807b 0xacc01e878901a9 0x2dc035803d0072 0x34c3de82b3006e) (w 0x4406d80310026 0xee423880d4806f 0x39c0548569071e 0x4405e8037000e)) (q (w 0x4402d8001090e 0x47c2b780748003 0x49201bc0890152 0x11402d8037008e) (w 0x29da000c0110002 0xde03980b70086 0x37a000cb1d0001 0x2bec06781070096))))) (q (q (q (q (w 0x29dc01280bf0026 0xe600881ab0172 0x540e740438002 0x16c05c80430202) (w 0x600081ab0022 0x4e00880db0025 0x24a00ac3fb0021 0x1a243ef87951036)) (q (w 0xacc1e4882b0d0e 0x2c06580668087 0x1e64020871e8017 0x20ac02186890fe6) (w 0x43de82b30792 0xc4008800b01a6 0x10400a8c528083 0x28c09e40158026))) (q (q (w 0x7bc18987410192 0x2f412c803d003a 0xb405b80b9006a 0x4401881130036) (w 0x8c37e401b800e 0x1ac14b88230fbe 0x10c07580ff016e 0x314c3e987bd0566)) (q (w 0x1ef401882b30036 0x1c07382550002 0x2c743ed8011002a 0x14200ac01100b6) (w 0x42c05780bb0106 0x13e4104811f019a 0x5400080170022 0x41c0358134802f)))) (q (q (q (w 0xc427c811f007a 0x22435d401b8022 0xc400d82b301a6 0x2c1200bc017002a) (w 0x9c0998bfb006a 0x1f7c24f87d08037 0x26200ec6b90a02 0x304c14b838704aa)) (q (w 0x1f4a011c68f0c6a 0x23400d8023003a 0x2dc035815d0172 0x57414e83f10222) (w 0x44405b88ad011a 0x44404687db000e 0x40088031002e 0x6008805b002a))) (q (q (w 0x44000805b0071 0x4a401488ac802b 0x540d58a77018e 0x6000801100b6) (w 0x5631d83190e35 0x2272000c0c50001 0x1840e7821303aa 0x2e453b80250102)) (q (w 0x29da00bc1ab023a 0x77c05c401b80f2 0x2b5c067801d812a 0x40188013188a) (w 0x2da009c01109f2 0x47c03a8991003a 0x4401884f90026 0x6a009cb1d0002)))))) (q (q (q (q (q (w 0x59c622401b83be 0x18542bb8c44803b 0xd1200ec01d0b02 0x40188115168a) (w 0x1400e8011016e 0x444046801b000e 0x440008013009a 0x16c2000c01100b6)) (q (w 0x415880450abe 0x49408d80c0800b 0xcc07e813f00ba 0x1e00280010062) (w 0x462008c0010de1 0x4e23b822f0386 0x4c5e3840501d1 0x1f62008c0110002))) (q (q (w 0x22c34882170092 0x40188405028e 0xac3de88410d0e 0x198c00081230022) (w 0x460188253000e 0x123435581410f29 0x43c0bc8219078a 0xc42cc847704ca)) (q (w 0x97200dcc530002 0x94c3de801d8b9e 0x1b642ff87de804b 0x14f41e2848d0d4a) (w 0x2411483f503d2 0x11dc00d809f01c2 0x129c33480250b32 0x4018801118a6)))) (q (q (q (w 0x82008c0070cc6 0xac009401b8002 0x1dfa009c0010036 0x1bf43ef85b3088e) (w 0x19a43de87511186 0x16442c08013094e 0x401882530022 0xea008c0070cc6)) (q (w 0x423b8091024e 0x4400081268027 0x19d400a87948037 0x1ef43ed88410d0e) (w 0x1dec03740218cc6 0x40f380dd01f2 0x9400c8020804b 0x44009801b094e))) (q (q (w 0x1e00380010062 0x1e00380010005 0x1c008c05b0de1 0x16c07140198002) (w 0x41c4c880e28037 0x344000807700b6 0x41a010c077000e 0x15b402d80ab0ba2)) (q (w 0x9602282b10ad6 0x1a013c1d1049d 0xc2012c001004a 0xcc12e8027003a) (w 0x314c01287bd0062 0xc200cc0c50032 0x3bc38d4015802a 0x20ac43e8014803b))))) (q (q (q (q (w 0xc43de83f1003a 0x540ef80d6802b 0x4c000801118a6 0x28c40038019004a) (w 0x6ac06b40138032 0x4e00c80070026 0x9f43be80c50f41 0x1e9403f80310022)) (q (w 0x4c00080330f3e 0x1ef400380250cc6 0x1e58e80010042 0x1d2c3aa803f0ec1) (w 0x18ec07a40118b02 0x4fc08282d48027 0x1dc197835b01f6 0x560028001000e))) (q (q (w 0x2b200cc00107ad 0x101400c831307fa 0x4a00cc0070002 0x1f4c3de82b302ee) (w 0x1f6c3a88c530062 0x1e5400a80330032 0x1a4c04e4013963a 0xc43de81770c76)) (q (w 0x540098a1f18a6 0x14ec008401d8066 0x314c2c8801d0e9e 0x1e5400a8013143e) (w 0x3f40044011963a 0x7c086845f06a6 0x5400880fb027e 0x2600380010066)))) (q (q (q (w 0x1a1c33a863b0645 0x463ef83411082 0xaac017833b0cb1 0x1b4642800d0476) (w 0x1f1c37d80f70436 0x1dac3e187910f9a 0x232a006c0010062 0x16442c0806902d2)) (q (w 0x1c14180010062 0x443ed40138066 0x277c3ca80f70062 0x23c019800d0026) (w 0x4141812718a6 0x64c0028009000e 0x4c2001c0010006 0xc0f380591712))) (q (q (w 0xc0d581e70242 0x16dc0844003800e 0x1dca004c1ab002e 0x1c06580eb006e) (w 0xc00c805b001b 0x1c00587728023 0x1ae404d400b8062 0x3fc097806b0046)) (q (w 0x1c01884f90016 0x1ef414e83f10006 0x1400c8c530fa6 0x2c743ed80110062) (w 0x3ac084800c800b 0x1c0028009001e 0x1400486e50006 0x5240628003000e)))))))) (w 0x6a002c0070006 0x400180050202 0xe 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h59 h61 h95 h96 h97 h109 h110 h117 h123 h126 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4163,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z866 65) 82),(R u117 Z1888 117),Z3111⟩,⟨Z335,(R u82 Z1113 82),(R u98 Z2157 98),Z3589⟩,⟨Z544,(R u18 Z1297 18),(R (R Z2460 u47 47) u64 64),Z3911⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),(R u126 (R u117 Z2781 117) 126),Z4012⟩⟩,⟨⟨(R u65 Z117 65),Z949,Z2008,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z378,Z1178,Z2230,Z3703⟩,⟨Z565,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3932⟩,⟨Z772,(R u126 Z1546 126),(R u127 Z2850 127),Z4046⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z998 82),Z2046,Z3437⟩,⟨(R u1 Z421 1),Z1211,Z2266,Z3787⟩,⟨Z617,Z1401,Z2664,Z3958⟩,⟨Z788,(R u98 Z1742 98),Z2912,(R Z4070 u96 96)⟩⟩,⟨⟨Z282,Z1057,(R u109 Z2091 109),Z3496⟩,⟨Z498,Z1259,Z2342,Z3866⟩,⟨(R u109 Z654 109),(R Z1442 u96 96),(R u117 Z2729 117),Z3979⟩,⟨Z814,(R u34 Z1800 34),(R Z2990 u62 62),Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z903 82),(R u117 (R u109 Z1898 109) 117),(R (R Z3119 u123 123) u128 128)⟩,⟨Z342,(R u82 Z1120 82),(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨Z548,(R u82 Z1319 82),(R Z2486 u128 128),Z3916⟩,⟨(R Z719 u110 110),Z1501,(R u126 (R u117 Z2788 117) 126),(R Z4022 u39 39)⟩⟩,⟨⟨(R u65 Z127 65),Z953,Z2025,Z3325⟩,⟨Z391,Z1182,Z2250,Z3722⟩,⟨Z597,Z1381,(R (R Z2620 u55 55) u59 59),Z3937⟩,⟨(R Z776 u95 95),(R (R Z1629 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4051⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1008 82),Z2054,Z3452⟩,⟨(R u65 Z440 65),Z1218,Z2270,Z3826⟩,⟨Z621,Z1411,Z2680,Z3963⟩,⟨Z792,Z1778,(R u61 Z2931 61),(R Z4075 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u117 Z1064 117),(R u109 Z2102 109),Z3539⟩,⟨Z513,Z1265,(R u127 Z2414 127),Z3875⟩,⟨(R u109 Z659 109),(R u61 Z1456 61),(R u117 Z2736 117),Z3986⟩,⟨(R Z824 u96 96),(R u98 Z1827 98),(R u126 Z2997 126),Z4122⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z910 82),(R u98 Z1932 98),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨Z346,Z1135,Z2214,Z3620⟩,⟨Z555,(R u82 Z1328 82),(R u117 Z2525 117),Z3921⟩,⟨(R Z723 u110 110),Z1514,(R u127 (R u117 Z2834 117) 127),(R Z4035 u96 96)⟩⟩,⟨⟨(R Z165 u2 2),Z963,Z2031,Z3335⟩,⟨Z401,Z1190,Z2255,Z3758⟩,⟨Z604,(R Z1391 u123 123),(R Z2641 u123 123),Z3944⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),Z2898,Z4057⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1012 82),Z2058,Z3464⟩,⟨(R u65 Z449 65),(R Z1230 u96 96),(R u109 Z2315 109),Z3832⟩,⟨Z645,Z1418,Z2691,(R Z3969 u39 39)⟩,⟨Z796,Z1790,Z2958,(R Z4103 u39 39)⟩⟩,⟨⟨Z317,Z1076,(R Z2114 u97 97),Z3560⟩,⟨Z524,Z1273,(R u127 (R u109 Z2422 109) 127),Z3897⟩,⟨Z665,(R u61 Z1467 61),(R u117 Z2745 117),(R Z3993 u39 39)⟩,⟨Z830,(R u98 Z1838 98),(R u126 Z3010 126),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z917,(R u98 Z1944 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z353,(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3637⟩,⟨Z559,(R u82 Z1334 82),(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨(R (R Z748 u31 31) u47 47),Z1534,(R u127 (R u117 Z2843 117) 127),Z4041⟩⟩,⟨⟨Z176,(R u18 Z972 18),Z2042,Z3352⟩,⟨(R u1 Z411 1),Z1197,Z2259,Z3764⟩,⟨Z613,Z1395,(R Z2645 u123 123),Z3952⟩,⟨Z784,(R u98 Z1736 98),(R Z2907 u128 128),Z4063⟩⟩,⟨⟨(R u65 Z239 65),(R Z1048 u53 53),Z2062,Z3489⟩,⟨Z472,Z1235,(R (R (R u109 Z2325 109) u110 110) u125 125),Z3858⟩,⟨Z650,Z1429,Z2696,Z3974⟩,⟨Z807,(R Z1795 u97 97),(R Z2963 u125 125),(R Z4108 u39 39)⟩⟩,⟨⟨Z331,(R u82 Z1103 82),(R u34 Z2137 34),Z3577⟩,⟨Z539,Z1282,(R u127 Z2428 127),Z3902⟩,⟨Z681,Z1481,(R (R u117 Z2751 117) u125 125),Z4003⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),(R (R Z3092 u59 59) u64 64),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4165,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u117 (R u109 Z1892 109) 117),Z3113⟩,⟨Z336,(R u82 Z1114 82),(R u98 Z2158 98),Z3602⟩,⟨Z545,(R u18 Z1299 18),(R (R Z2482 u110 110) u128 128),Z3912⟩,⟨Z703,(R Z1498 u125 125),(R u117 Z2782 117),Z4014⟩⟩,⟨⟨(R u65 Z118 65),Z950,Z2009,Z3317⟩,⟨Z383,(R Z1179 u95 95),Z2233,Z3706⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),Z2594,Z3933⟩,⟨(R Z773 u95 95),(R Z1547 u96 96),(R u127 Z2852 127),Z4047⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z999 82),Z2051,Z3439⟩,⟨(R u1 Z424 1),Z1212,Z2267,Z3792⟩,⟨Z618,Z1404,Z2665,Z3959⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2917 61),(R Z4071 u96 96)⟩⟩,⟨⟨Z287,(R u117 Z1058 117),Z2093,Z3498⟩,⟨(R Z509 u66 66),Z1260,Z2344,Z3868⟩,⟨Z656,(R Z1446 u96 96),(R u117 Z2730 117),Z3983⟩,⟨Z816,(R u34 Z1812 34),(R u126 Z2992 126),Z4117⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z906 82),(R u34 Z1916 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z343,(R u82 Z1121 82),(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨Z550,(R u82 Z1322 82),(R (R Z2487 u110 110) u128 128),Z3918⟩,⟨(R Z720 u110 110),Z1502,(R u126 Z2793 126),Z4030⟩⟩,⟨⟨(R u65 Z128 65),Z960,Z2026,Z3327⟩,⟨Z393,Z1185,Z2252,Z3724⟩,⟨Z598,(R Z1388 u95 95),Z2623,Z3938⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),(R Z4053 u39 39)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1009 82),Z2055,Z3460⟩,⟨(R u65 Z443 65),Z1224,Z2271,Z3829⟩,⟨Z630,Z1412,Z2681,Z3964⟩,⟨Z793,Z1780,Z2946,(R Z4076 u96 96)⟩⟩,⟨⟨Z300,(R u117 Z1065 117),(R u109 Z2103 109),Z3540⟩,⟨Z518,Z1267,(R u127 Z2416 127),Z3881⟩,⟨(R u109 Z660 109),(R u61 Z1457 61),(R u117 Z2738 117),(R Z3987 u96 96)⟩,⟨(R Z826 u96 96),(R u98 Z1828 98),(R u126 Z2998 126),Z4134⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z912 82),(R u98 Z1937 98),(R u126 Z3221 126)⟩,⟨Z348,(R Z1150 u31 31),(R Z2217 u123 123),Z3632⟩,⟨Z556,(R u82 Z1329 82),(R Z2538 u97 97),Z3923⟩,⟨Z724,(R Z1525 u62 62),(R u127 Z2837 127),Z4036⟩⟩,⟨⟨Z172,Z964,Z2039,Z3337⟩,⟨Z402,Z1191,Z2256,Z3760⟩,⟨Z607,(R (R Z1392 u95 95) u123 123),(R Z2642 u123 123),Z3945⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z2901,Z4058⟩⟩,⟨⟨(R u65 Z233 65),Z1021,Z2059,Z3465⟩,⟨(R u65 Z450 65),(R Z1232 u96 96),(R u109 Z2317 109),Z3848⟩,⟨Z646,Z1423,Z2692,Z3970⟩,⟨Z797,Z1791,(R (R Z2959 u123 123) u125 125),(R Z4105 u39 39)⟩⟩,⟨⟨Z328,(R u18 Z1081 18),(R u34 Z2122 34),Z3561⟩,⟨Z525,Z1274,(R u127 (R u109 Z2424 109) 127),Z3899⟩,⟨Z671,(R Z1468 u31 31),(R (R u117 Z2747 117) u125 125),(R Z3994 u39 39)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z3015,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z935,(R u98 Z1950 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z369,(R (R Z1155 u31 31) u55 55),Z2223,Z3639⟩,⟨Z560,Z1341,(R u98 (R u82 Z2577 82) 98),(R Z3928 u39 39)⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 Z1535 126),(R u127 (R u117 Z2846 117) 127),Z4042⟩⟩,⟨⟨Z184,(R u18 Z981 18),Z2043,Z3395⟩,⟨(R u1 Z414 1),Z1199,Z2261,Z3769⟩,⟨Z614,Z1398,(R Z2646 u123 123),Z3954⟩,⟨Z785,(R u98 Z1737 98),(R Z2909 u128 128),(R Z4065 u96 96)⟩⟩,⟨⟨Z244,Z1051,Z2064,Z3491⟩,⟨Z486,Z1239,(R (R (R u109 Z2326 109) u110 110) u125 125),Z3860⟩,⟨(R u109 Z651 109),Z1430,Z2697,Z3975⟩,⟨Z808,(R Z1796 u97 97),(R (R Z2964 u123 123) u125 125),(R Z4110 u39 39)⟩⟩,⟨⟨Z332,(R u82 Z1107 82),(R u98 Z2145 98),Z3578⟩,⟨Z541,Z1285,Z2435,(R Z3903 u96 96)⟩,⟨Z690,Z1490,(R (R u117 Z2752 117) u125 125),Z4004⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1881 117),(R (R Z3093 u59 59) u64 64),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z901 82),(R u109 Z1893 109),Z3117⟩,⟨Z340,(R u82 Z1115 82),(R u98 Z2163 98),Z3613⟩,⟨Z546,(R u18 Z1303 18),(R (R Z2484 u110 110) u128 128),Z3914⟩,⟨Z705,(R (R Z1499 u95 95) u125 125),(R u117 Z2783 117),Z4017⟩⟩,⟨⟨(R u65 Z125 65),Z951,Z2010,Z3319⟩,⟨Z384,(R Z1180 u95 95),Z2239,Z3716⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3934⟩,⟨(R Z774 u95 95),Z1617,Z2878,Z4048⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1000 82),Z2052,Z3445⟩,⟨(R u65 Z434 65),Z1214,Z2268,Z3813⟩,⟨Z619,Z1406,Z2678,Z3961⟩,⟨Z790,Z1746,(R u61 Z2918 61),(R Z4072 u96 96)⟩⟩,⟨⟨Z288,(R u117 Z1059 117),Z2094,Z3521⟩,⟨(R Z510 u66 66),Z1262,(R (R Z2354 u45 45) u62 62),Z3869⟩,⟨(R u109 Z657 109),Z1447,(R u117 Z2732 117),Z3984⟩,⟨Z818,(R u34 Z1814 34),Z2994,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z907 82),(R u34 Z1917 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z344,Z1126,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨Z551,(R u82 Z1323 82),Z2488,Z3919⟩,⟨(R Z721 u110 110),Z1503,(R u126 Z2794 126),Z4032⟩⟩,⟨⟨(R u65 Z129 65),Z961,Z2028,Z3328⟩,⟨Z395,Z1186,Z2253,Z3745⟩,⟨Z599,(R (R Z1389 u95 95) u123 123),Z2624,Z3940⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1010 82),Z2056,Z3462⟩,⟨(R u65 Z446 65),Z1227,Z2273,Z3830⟩,⟨Z632,Z1413,Z2682,Z3965⟩,⟨Z794,Z1781,Z2947,(R Z4077 u96 96)⟩⟩,⟨⟨Z308,(R u117 Z1069 117),Z2106,Z3542⟩,⟨Z519,Z1268,(R u127 Z2418 127),Z3895⟩,⟨(R u109 Z663 109),(R u61 Z1465 61),(R u117 Z2739 117),(R Z3988 u96 96)⟩,⟨(R Z827 u96 96),(R u98 Z1836 98),(R u126 Z3003 126),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z914 82),(R u98 Z1938 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z349,(R (R Z1151 u31 31) u55 55),(R Z2219 u123 123),Z3633⟩,⟨Z557,(R u82 Z1331 82),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z735,Z1532,(R u127 Z2840 127),(R Z4038 u39 39)⟩⟩,⟨⟨Z174,Z966,Z2040,Z3339⟩,⟨Z403,Z1192,Z2257,Z3762⟩,⟨Z610,(R (R Z1393 u95 95) u123 123),Z2643,(R Z3946 u96 96)⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2904,Z4059⟩⟩,⟨⟨(R u65 Z237 65),Z1023,Z2060,Z3467⟩,⟨(R u65 Z452 65),(R Z1233 u96 96),(R u109 Z2320 109),Z3849⟩,⟨Z647,Z1424,Z2693,Z3972⟩,⟨Z804,Z1792,(R (R Z2960 u123 123) u125 125),(R Z4106 u39 39)⟩⟩,⟨⟨Z329,(R u18 Z1093 18),(R u34 Z2134 34),Z3572⟩,⟨Z530,Z1277,(R u127 Z2425 127),Z3900⟩,⟨Z677,Z1478,(R (R u117 Z2748 117) u125 125),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z3071,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z941,(R Z1955 u110 110),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z374,(R Z1176 u95 95),Z2224,Z3641⟩,⟨Z562,Z1349,(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨Z763,(R u126 Z1536 126),(R u127 (R u117 Z2847 117) 127),Z4043⟩⟩,⟨⟨Z185,(R u18 Z984 18),Z2044,Z3397⟩,⟨(R u1 Z417 1),Z1200,Z2262,Z3774⟩,⟨Z615,Z1399,Z2647,Z3955⟩,⟨Z786,(R u98 Z1739 98),(R Z2910 u128 128),(R (R Z4067 u39 39) u96 96)⟩⟩,⟨⟨Z275,Z1052,Z2068,Z3493⟩,⟨Z489,Z1248,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3861⟩,⟨Z652,Z1436,Z2699,Z3977⟩,⟨Z810,(R Z1798 u97 97),Z2965,(R Z4111 u39 39)⟩⟩,⟨⟨Z333,(R u82 Z1108 82),(R u98 Z2151 98),Z3579⟩,⟨Z542,Z1286,(R (R Z2458 u47 47) u64 64),(R Z3906 u39 39)⟩,⟨Z692,(R (R Z1495 u95 95) u125 125),Z2753,Z4006⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 (R u109 Z1886 109) 117),(R (R Z3094 u59 59) u64 64),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z902 82),(R u117 Z1894 117),(R (R Z3118 u123 123) u128 128)⟩,⟨Z341,(R u82 Z1119 82),Z2170,Z3614⟩,⟨Z547,(R u82 Z1316 82),(R (R Z2485 u110 110) u128 128),Z3915⟩,⟨Z718,Z1500,(R u126 (R u117 Z2787 117) 126),(R Z4019 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),Z952,Z2011,Z3321⟩,⟨Z386,(R Z1181 u95 95),Z2242,Z3719⟩,⟨Z595,Z1370,(R (R Z2616 u55 55) u59 59),Z3936⟩,⟨(R Z775 u95 95),(R (R Z1628 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1007 82),Z2053,Z3449⟩,⟨(R u65 Z437 65),Z1215,Z2269,Z3823⟩,⟨Z620,Z1407,Z2679,Z3962⟩,⟨Z791,(R Z1769 u39 39),Z2922,(R Z4073 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1063,(R u109 Z2096 109),Z3536⟩,⟨Z512,Z1264,(R u127 (R u109 Z2411 109) 127),Z3870⟩,⟨Z658,(R u61 Z1454 61),(R u117 Z2733 117),Z3985⟩,⟨Z821,(R u98 Z1826 98),Z2995,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z909 82),(R u34 Z1923 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z345,Z1129,(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨Z554,(R u82 Z1325 82),(R Z2513 u53 53),Z3920⟩,⟨(R Z722 u110 110),Z1512,(R u126 Z2799 126),Z4034⟩⟩,⟨⟨(R u65 Z130 65),Z962,Z2029,Z3333⟩,⟨Z400,Z1189,Z2254,Z3756⟩,⟨Z600,(R (R Z1390 u95 95) u123 123),Z2633,Z3942⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),Z2897,Z4056⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1011 82),Z2057,Z3463⟩,⟨(R u65 Z447 65),(R Z1229 u96 96),(R u109 Z2313 109),Z3831⟩,⟨(R Z643 u45 45),Z1415,Z2690,(R Z3966 u96 96)⟩,⟨Z795,Z1789,Z2948,(R Z4079 u39 39)⟩⟩,⟨⟨Z314,Z1070,(R u109 Z2109 109),Z3543⟩,⟨Z522,Z1271,(R u127 (R u109 Z2420 109) 127),Z3896⟩,⟨(R u109 Z664 109),(R u61 Z1466 61),(R u117 Z2742 117),Z3991⟩,⟨(R Z829 u96 96),(R u98 Z1837 98),(R u126 Z3004 126),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z352,(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3635⟩,⟨Z558,(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),(R Z3925 u96 96)⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 Z1533 126),(R u127 Z2841 127),Z4039⟩⟩,⟨⟨Z175,Z967,Z2041,Z3341⟩,⟨Z404,Z1196,Z2258,Z3763⟩,⟨Z612,Z1394,(R Z2644 u123 123),(R Z3949 u39 39)⟩,⟨Z783,(R u98 Z1735 98),(R Z2906 u128 128),Z4061⟩⟩,⟨⟨(R u65 Z238 65),Z1025,Z2061,Z3488⟩,⟨Z455,(R Z1234 u96 96),(R (R (R u109 Z2323 109) u110 110) u125 125),Z3854⟩,⟨(R u109 Z648 109),Z1428,Z2695,Z3973⟩,⟨Z805,(R Z1794 u97 97),(R (R Z2961 u123 123) u125 125),(R Z4107 u39 39)⟩⟩,⟨⟨Z330,(R u18 Z1094 18),(R u34 Z2135 34),Z3575⟩,⟨Z531,Z1280,(R u127 Z2427 127),Z3901⟩,⟨Z679,Z1479,(R (R u117 Z2750 117) u125 125),Z4000⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,Z3091,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z948,Z2005,(R u127 Z3260 127)⟩,⟨Z377,(R Z1177 u95 95),Z2229,Z3644⟩,⟨Z564,(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3931⟩,⟨(R Z771 u95 95),(R u126 Z1545 126),(R u127 Z2849 127),Z4044⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z997 82),Z2045,Z3434⟩,⟨(R u1 Z420 1),Z1202,Z2265,Z3784⟩,⟨Z616,Z1400,Z2652,Z3957⟩,⟨Z787,(R u98 Z1740 98),(R Z2911 u128 128),(R Z4068 u96 96)⟩⟩,⟨⟨Z277,(R u117 Z1053 117),(R Z2089 u45 45),Z3495⟩,⟨Z497,Z1251,(R (R u109 Z2328 109) u125 125),Z3864⟩,⟨(R u109 Z653 109),Z1440,(R u117 Z2727 117),Z3978⟩,⟨Z812,Z1799,Z2968,(R Z4112 u39 39)⟩⟩,⟨⟨Z334,(R u82 Z1109 82),(R u98 Z2152 98),Z3582⟩,⟨Z543,Z1288,(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨Z700,(R (R Z1496 u95 95) u125 125),(R (R Z2778 u53 53) u62 62),Z4010⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1887 109),(R (R Z3096 u59 59) u64 64),Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
