import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454038577176) (lf 90119) (lf 90119)) (lf 123705863954577) (lf 1876169) (lf 135805190037703)) (node (node (lf 87420906365067) (lf 117660629778496) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 14966988999) (lf 16577781943)) (node (lf 17044108140551) (lf 4094107701) (lf 119311441649815) (lf 3260709)) (node (lf 12550627475) (lf 9150418326558640242840) (lf 68725987057741) (lf 3473761))) (node (node (node (lf 2617434119) (lf 10604118046) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 127008023044231) (lf 1117020815994978472)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 12396716465226405969936) (lf 2072701)) (node (lf 118208171548823) (lf 1396146674501828646) (lf 66526963769431) (lf 3211577)) (node (lf 14832328853) (lf 102816283967642) (lf 15101305037) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 15435874339) (lf 110511187370119) (lf 110511187370119)) (lf 1026919682631073954) (lf 15638077641) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11812552846) (lf 120410953375891) (lf 3195139)) (node (lf 7896026205551422750854) (lf 66524279136309) (lf 119311441666201) (lf 3195205)) (node (lf 1288047087694594062) (lf 139100906021037) (lf 53332555800657) (lf 3375485))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 6241755211) (lf 203416228479026)) (node (node (lf 12013723795) (lf 16912449648) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 14832836821) (lf 3178773)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 1558296054712582170) (lf 3424599)) (node (lf 53328528793625) (lf 106115557171377) (lf 827491) (lf 15369109520)))) (node (node (node (node (lf 1335431) (lf 10603487262) (lf 1335431) (lf 1335431)) (lf 15100813465) (lf 125358554317000) (lf 1108013067185963206)) (node (node (lf 9731956871) (lf 15369502784) (lf 9731956871) (lf 9731956871)) (lf 102815948431499) (lf 122059750981830) (lf 66528305946681)) (node (lf 30238650327059) (lf 12416622771) (lf 122609976533143) (lf 3211559)) (node (lf 14698373275) (lf 1414163272303001642) (lf 123709890978005) (lf 3162467))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (lf 1859747) (lf 5973286983) (lf 15235375275)) (node (node (lf 82209907429036952849072140) (lf 14362214486) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685025453) (lf 14027399313) (lf 1711436585126035516)) (node (lf 100615985488019) (lf 101717107957927) (lf 66526426882073) (lf 3440955)) (node (lf 14832607393) (lf 68723839311931) (lf 9298167940976811344076) (lf 3539315))) (node (node (node (lf 900812294652502150) (lf 16643981347) (lf 900812294652502150) (lf 900812294652502150)) (lf 12282306727) (lf 15638012041) (lf 7584194665)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 119861130453138) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 31339772715033) (lf 136903762026649) (lf 3342661)) (node (lf 122606352326807) (lf 12953559213) (lf 1585320401323032608) (lf 3539325))) (node (node (node (lf 13624500363) (lf 105565599039546) (lf 13624500363) (lf 13624500363)) (lf 7046832169) (lf 14027432139) (lf 112434676557187076642734132)) (node (lf 14161436819) (lf 3691405331) (lf 14832803989) (lf 3490073)) (node (lf 32437673615379) (lf 136901614297257) (lf 999920078253867210) (lf 3359067)) (node (lf 35736342700049) (lf 106115490054320) (lf 1876195) (lf 138548129792016)))) (node (node (node (node (lf 89070240874630) (lf 105563719991326) (lf 89070240874630) (lf 89070240874630)) (lf 106113677861009) (lf 14430052551) (lf 1108012517094375590)) (node (node (lf 1187983) (lf 138551351017536) (lf 1187983) (lf 1187983)) (lf 1400971) (lf 122059750949006) (lf 1693419987324829752)) (node (lf 47830836371463) (lf 12685090997) (lf 9076798002144061571222) (lf 3326251)) (node (lf 120407194820747) (lf 103916399648939) (lf 139103053766869) (lf 3342691))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 5436416009) (lf 15839346858)) (node (node (lf 114908697059465) (lf 14630559834) (lf 114908697059465) (lf 114908697059465)) (lf 15906349229) (lf 1008921229187940496) (lf 139104597409980)) (node (lf 118208171532423) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 846764701211852940) (lf 11658900734477227950124) (lf 15101321375) (lf 3375481))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 127005875314855) (lf 14698520779) (lf 7584161841)) (node (node (lf 1812127763) (lf 16643981413) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 7852433491) (lf 3514795)) (node (lf 119307817394327) (lf 66524816023605) (lf 136903761928345) (lf 3342663)) (node (lf 8191075032088930599054) (lf 16980091053) (lf 1013431976714764496) (lf 10939924496))) (node (node (node (lf 11611021453) (lf 123157785346106) (lf 11611021453) (lf 11611021453)) (lf 15637749927) (lf 14832771277) (lf 139104664330421)) (node (lf 12147925139) (lf 102816485367955) (lf 1540279456911474758) (lf 3408159)) (node (lf 50031738740763) (lf 136901614280857) (lf 999919527894007962) (lf 3539291)) (node (lf 10805829785) (lf 581699) (lf 1892455) (lf 100065759117336)))) (node (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (lf 8265006124671624741008) (lf 118210990497927) (lf 136904835915977)) (node (node (lf 10671480967) (lf 15435874371) (lf 10671480967) (lf 10671480967)) (lf 7315234859) (lf 53331750395921) (lf 1121531563521933528)) (node (lf 100615582834835) (lf 16443220149) (lf 1777753) (lf 3408183)) (node (lf 12684894363) (lf 846779546229620890) (lf 16980353243) (lf 3244399))) (node (node (node (lf 9740205152083120300038) (lf 14630469667) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876137) (lf 14564270279) (lf 13429734148748914294828)) (node (node (lf 114910844559497) (lf 136354072559706) (lf 114910844559497) (lf 114910844559497)) (lf 11879669903) (lf 6107619411) (lf 2023647)) (node (lf 7895918115861830975622) (lf 1107986675685179542) (lf 123709622509769) (lf 3506497)) (node (lf 990895282450497676) (lf 139101174472891) (lf 1827031) (lf 3506553))) (node (node (node (lf 5033517067) (lf 119858981978166) (lf 5033517067) (lf 5033517067)) (lf 127005875298439) (lf 14698504331) (lf 7852417075)) (node (node (lf 10134659219) (lf 15435956326) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 14564368595) (lf 3260681)) (node (lf 119309428007049) (lf 94300641436780481642561560) (lf 1794139) (lf 3211601)) (node (lf 999886538786652302) (lf 1441187618913452080) (lf 1013430876934635680) (lf 9664225296))) (node (node (node (lf 1171471) (lf 12483166266) (lf 1171471) (lf 1171471)) (lf 12416524425) (lf 14832738445) (lf 16712130791)) (node (lf 954862087250813074) (lf 837768498751226002) (lf 135804250415315) (lf 3522847)) (node (lf 10671579283) (lf 136901614182553) (lf 68725987057755) (lf 3318163)) (node (lf 88521357598865) (lf 630857) (lf 6913024071) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201464856) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454623) (lf 1745101) (lf 135805190037671)) (node (node (lf 9731956875) (lf 119859653066816) (lf 9731956875) (lf 9731956875)) (lf 1342096881098178570) (lf 14966988943) (lf 16577650871)) (node (lf 30238650343447) (lf 7852204085) (lf 135804116164807) (lf 3309861)) (node (lf 14698111123) (lf 9150449853405433495704) (lf 12839366271999406669900) (lf 3490145))) (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 1035945575462789254) (lf 15906660555)) (node (node (lf 44533509398543) (lf 14362124374) (lf 44533509398543) (lf 44533509398543)) (lf 12684992683) (lf 15101206733) (lf 1711436585663037532)) (node (lf 100615582834823) (lf 1396146674501828630) (lf 53332287348761) (lf 3277113)) (node (lf 12684845197) (lf 1548349) (lf 16980386013) (lf 3391859))) (node (node (node (lf 92919001391241) (lf 15436374118) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 14027399305) (lf 1135037413527748780)) (node (node (lf 7674638256168252850316) (lf 15033303136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11812520078) (lf 119861130461395) (lf 3227907)) (node (lf 1253401) (lf 35737953558569) (lf 136903762043033) (lf 3227973)) (node (lf 1288047087694561294) (lf 16980091067) (lf 53332555800609) (lf 3391869))) (node (node (node (lf 13624270987) (lf 12214730806) (lf 13624270987) (lf 13624270987)) (lf 7046766631) (lf 6241787981) (lf 2007157)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 864788446778294416) (lf 16443449557) (lf 3277077)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 1558295504352788506) (lf 3490135)) (node (lf 35736342749201) (lf 106115557105825) (lf 860261) (lf 126453501706256)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 12953329809) (lf 1630279) (lf 1108013067185963174)) (node (node (lf 9731956871) (lf 126456722931776) (lf 9731956871) (lf 9731956871)) (lf 12550774955) (lf 999913480043151502) (lf 1693419988130267224)) (node (lf 47830836371475) (lf 12685058227) (lf 135804116066455) (lf 3309863)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 123709890977997) (lf 3195235))) (node (node (node (lf 10134610055) (lf 12482723875) (lf 10134610055) (lf 10134610055)) (lf 368681) (lf 7047028807) (lf 15839543498)) (node (node (lf 79724190736521) (lf 136353804124246) (lf 79724190736521) (lf 79724190736521)) (lf 11879686285) (lf 15101206673) (lf 139104664527069)) (node (lf 118208171532435) (lf 101717107957911) (lf 66526963769429) (lf 3506491)) (node (lf 12684796045) (lf 68723570860077) (lf 15101321435) (lf 3277173))) (node (node (node (lf 1138699) (lf 16644333688) (lf 1138699) (lf 1138699)) (lf 11342766215) (lf 8560262142083443769480) (lf 7584194641)) (node (node (lf 1812111379) (lf 15436914790) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 1744981) (lf 3416479)) (node (lf 84628054252200188107194376) (lf 66524279136297) (lf 136904298930377) (lf 3162439)) (node (lf 87421577519247) (lf 139101174472877) (lf 1585320401054597152) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 12482797626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 14832738507) (lf 139104933028053)) (node (lf 7748434236364146507923) (lf 92484965266054652776169490) (lf 16443416725) (lf 3522841)) (node (lf 50029859659795) (lf 136901614297241) (lf 999920078253867162) (lf 3391835)) (node (lf 53328528744465) (lf 106115490054304) (lf 1908965) (lf 86871619387416)))) (node (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 123705863905425) (lf 15503794375) (lf 1908841)) (node (node (lf 10671480971) (lf 14362001475) (lf 10671480971) (lf 10671480971)) (lf 12550758539) (lf 122059348295822) (lf 13872496542763149099064)) (node (lf 47832447049751) (lf 12416622741) (lf 9076770979996205891734) (lf 3211569)) (node (lf 120409073868947) (lf 103916399648923) (lf 14832853205) (lf 3244397))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 1482915) (lf 7047159881) (lf 15168258218)) (node (node (lf 97316510998665) (lf 15369715802) (lf 97316510998665) (lf 97316510998665)) (lf 15906218125) (lf 1728595) (lf 139104597278908)) (node (lf 118209782210711) (lf 828762948696850582) (lf 123709622509781) (lf 3375425)) (node (lf 990879889287708812) (lf 106115557187765) (lf 14967070935) (lf 3408249))) (node (node (node (lf 5033287691) (lf 105565330604086) (lf 5033287691) (lf 5033287691)) (lf 12282290311) (lf 1679563) (lf 7583965233)) (node (node (lf 3422773267) (lf 16644874360) (lf 3422773267) (lf 3422773267)) (lf 11216124826914660876304) (lf 6241853525) (lf 3547567)) (node (lf 101715094462601) (lf 35737953443865) (lf 9150593986187843240136) (lf 3162443)) (node (lf 999887088878043286) (lf 9298023808194401697964) (lf 1013431976714764448) (lf 100065222246416))) (node (node (node (lf 13758505101) (lf 12483076154) (lf 13758505101) (lf 13758505101)) (lf 12416589993) (lf 15906513101) (lf 1135043461982748852)) (node (lf 14295408787) (lf 102816619585683) (lf 1540279456911474710) (lf 3440927)) (node (lf 50031738707987) (lf 106115288604825) (lf 1810525) (lf 3244381)) (node (lf 10805829777) (lf 614467) (lf 7047274595) (lf 102264782405656)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 319523) (lf 15503909063) (lf 136904835915945)) (node (node (lf 10671480967) (lf 917571) (lf 10671480967) (lf 10671480967)) (lf 4094042157) (lf 62128917192777) (lf 1121531563521933496)) (node (lf 118207768879251) (lf 9002857885867424759956) (lf 53332287348821) (lf 3424567)) (node (lf 14832378011) (lf 103366643826858) (lf 139103322218709) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 14631067738) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482925) (lf 15638012103) (lf 16980484301)) (node (node (lf 114910844690577) (lf 138553095848026) (lf 114910844690577) (lf 114910844690577)) (lf 11476983951) (lf 102157552558725185994768402) (lf 2015454)) (node (lf 7896026205551489900690) (lf 1107986125593821334) (lf 136904298930391) (lf 3522881)) (node (lf 990895282853150860) (lf 12685107381) (lf 14967038111) (lf 3539321))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (lf 8486322021408760414342) (lf 1663115) (lf 203417436569682)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 11879653521) (lf 14832804051) (lf 3211535)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 51133398212635) (lf 3162451)) (node (lf 1318945) (lf 1441187618913452064) (lf 1859683) (lf 117657408552976))) (node (node (node (lf 17043571204107) (lf 136351925076026) (lf 17043571204107) (lf 17043571204107)) (lf 15637881001) (lf 15906480269) (lf 16712130775)) (node (lf 1237015) (lf 1482805) (lf 119311441748119) (lf 3178789)) (node (lf 10671579275) (lf 7084382990303170461848) (lf 68725718605909) (lf 3375457)) (node (lf 106113677910169) (lf 11953940565911115726914) (lf 6913024039) (lf 119856968712216))))) (node (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 10805780625) (lf 1876173) (lf 127008828350631)) (node (node (lf 9731956875) (lf 123158187999296) (lf 9731956875) (lf 9731956875)) (lf 12550774955) (lf 14966939791) (lf 1117028512710705334)) (node (lf 47830836387863) (lf 4094074901) (lf 118211661586583) (lf 3326245)) (node (lf 12550627467) (lf 9150449853405299277976) (lf 12839492372788973043788) (lf 3514795))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (lf 1400995) (lf 1646665) (lf 15906660523)) (node (node (lf 44533509398537) (lf 15369683030) (lf 44533509398537) (lf 44533509398537)) (lf 11611234445) (lf 14027432081) (lf 1711436585663037500)) (node (lf 118207768879239) (lf 1396146674501730326) (lf 66526426882121) (lf 3359035)) (node (lf 14832328845) (lf 35738222026805) (lf 16980353237) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 917539) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 15638143177) (lf 925799)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11409866894) (lf 117661972979858) (lf 3293443)) (node (lf 48932092911641) (lf 35737953558553) (lf 136904298930389) (lf 3260741)) (node (lf 1288046537603203086) (lf 12953559221) (lf 1585320401323098192) (lf 3416479))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 3825606697) (lf 7315529805) (lf 8389599349)) (node (lf 12013756563) (lf 1466419) (lf 14564368533) (lf 3375385)) (node (lf 7969822190145161560200) (lf 136902151184567) (lf 121510733439179) (lf 3539287)) (node (lf 53328528793617) (lf 106115288670369) (lf 893029) (lf 9664593936)))) (node (node (node (node (lf 1335435) (lf 100066161770526) (lf 1335435) (lf 1335435)) (lf 15100813457) (lf 56630687899719) (lf 1044962122311188646)) (node (node (lf 10671497359) (lf 12885819456) (lf 10671497359) (lf 10671497359)) (lf 12550758539) (lf 114362766901390) (lf 1693419988130267192)) (node (lf 47832446984211) (lf 12148170901) (lf 9076798002144061571270) (lf 3244331)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 139103322218715) (lf 3228003))) (node (node (node (lf 11208351879) (lf 12483584058) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370633250) (lf 5973352521) (lf 15839543466)) (node (node (lf 114908697059469) (lf 138552827412566) (lf 114908697059469) (lf 114908697059469)) (lf 15906250925) (lf 123709085556881) (lf 139104127525053)) (node (lf 118209782145171) (lf 135802102669491) (lf 66526963769417) (lf 3522875)) (node (lf 14832279693) (lf 68723839311925) (lf 15101321431) (lf 3342709))) (node (node (node (lf 2885787659) (lf 16912449571) (lf 2885787659) (lf 2885787659)) (lf 15503532199) (lf 1663051) (lf 7584194609)) (node (node (lf 3422724115) (lf 917605) (lf 3422724115) (lf 3422724115)) (lf 35737416572945) (lf 5973385299) (lf 3449251)) (node (lf 84122774184073) (lf 66524279136281) (lf 123709622395033) (lf 3211591)) (node (lf 122606218076311) (lf 16980123837) (lf 12986944727638820388896) (lf 83572547584016))) (node (node (node (lf 9731940491) (lf 117660227125306) (lf 9731940491) (lf 9731940491)) (lf 12416524455) (lf 15906480331) (lf 139104933028021)) (node (lf 1243039680132456466) (lf 102816619602099) (lf 1761367) (lf 3244315)) (node (lf 32437673615371) (lf 106115288703129) (lf 999920078253801626) (lf 3440987)) (node (lf 53330676293657) (lf 106115489988768) (lf 1941733) (lf 10200834072)))) (node (node (node (node (lf 1006706695) (lf 117658348077086) (lf 1006706695) (lf 1006706695)) (lf 123708011454617) (lf 13490512007) (lf 66528037642343)) (node (node (lf 10671480971) (lf 14630469699) (lf 10671480971) (lf 10671480971)) (lf 3288703019) (lf 1712209) (lf 136905641107641)) (node (lf 47832446984199) (lf 16443187381) (lf 9076798002144061472918) (lf 3309875)) (node (lf 120409073868939) (lf 103916399583387) (lf 139103053766861) (lf 3309933))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 1417385) (lf 7047028745) (lf 1941613)) (node (node (lf 114910844559501) (lf 126458467762266) (lf 114910844559501) (lf 114910844559501)) (lf 8707709976289488486540) (lf 5839167571) (lf 139104060407996)) (node (lf 118209782145159) (lf 1107986675685277862) (lf 136903762043093) (lf 3408193)) (node (lf 990895282853200020) (lf 106115557187757) (lf 1827035) (lf 3424633))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 15503646887) (lf 14698520779) (lf 62129722695729)) (node (node (lf 5570256915) (lf 16912449637) (lf 5570256915) (lf 5570256915)) (lf 12953460909) (lf 6241820693) (lf 3383707)) (node (lf 101715094446217) (lf 66524816023593) (lf 8265118743802991411352) (lf 3260747)) (node (lf 999887088878043278) (lf 1581121) (lf 1013431976714698912) (lf 102264245534736))) (node (node (node (lf 13758734477) (lf 15369453626) (lf 13758734477) (lf 13758734477)) (lf 11879653513) (lf 14027432077) (lf 1117027413064843444)) (node (lf 12147957909) (lf 6863008549520194945170) (lf 1540279456911376406) (lf 3473695)) (node (lf 50031738707979) (lf 136902151184553) (lf 53332555817045) (lf 3277149)) (node (lf 12953329823) (lf 680003) (lf 57731273482311) (lf 105563317338136)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 14430036103) (lf 136904835670185)) (node (node (lf 1171591) (lf 16643981379) (lf 1171591) (lf 1171591)) (lf 7315267629) (lf 53331750363153) (lf 1121531563521802424)) (node (lf 87421443301511) (lf 1499191) (lf 48934106603545) (lf 3506487)) (node (lf 10403094669) (lf 103366643826842) (lf 15101305045) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 13490512009) (lf 16980484269)) (node (node (lf 6493974569610265067656) (lf 15033213024) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96768433111182) (lf 118211795902611) (lf 3162371)) (node (lf 7896026202252887867526) (lf 1515577) (lf 123709622509721) (lf 3547567)) (node (lf 1302559) (lf 139100906021045) (lf 1826975) (lf 3187075))) (node (node (node (lf 10403029131) (lf 12214640694) (lf 10403029131) (lf 10403029131)) (lf 1384489) (lf 1679437) (lf 203417436569650)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 12953460881) (lf 16443416787) (lf 3244303)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 1558296054712647754) (lf 3359063)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 13060754226330580041762) (lf 119856431841296))) (node (node (node (lf 17043571204103) (lf 138550948364346) (lf 17043571204103) (lf 17043571204103)) (lf 15637749897) (lf 14966989003) (lf 16712130743)) (node (lf 17044108140563) (lf 4094074931) (lf 122610110881943) (lf 3195173)) (node (lf 12550660251) (lf 9150449853405433594024) (lf 68725718605901) (lf 3408225)) (node (lf 123705863954585) (lf 1679561) (lf 6912794663) (lf 123155503644696))))) (node (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 12953329817) (lf 1876181) (lf 135805189808295)) (node (node (lf 87420906365063) (lf 12885729344) (lf 87420906365063) (lf 87420906365063)) (lf 1417387) (lf 14966907023) (lf 2039929)) (node (lf 47832447000599) (lf 7852171285) (lf 135804116164759) (lf 3162407)) (node (lf 14698111115) (lf 1531963) (lf 12839492374438441812044) (lf 3539297))) (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 5436416071) (lf 15906463915)) (node (node (lf 82208726765350394861289480) (lf 126458199326806) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 15906218155) (lf 15101206729) (lf 1711436585662906428)) (node (lf 118209782161559) (lf 1396146124410372118) (lf 48934106505241) (lf 3391803)) (node (lf 14832607387) (lf 35738222026797) (lf 16980353229) (lf 3506547))) (node (node (node (lf 900812294115631238) (lf 1335408) (lf 900812294115631238) (lf 900812294115631238)) (lf 10847144904496058220550) (lf 14564270217) (lf 24562761830)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 119860996235410) (lf 3326211)) (node (lf 84628054252200188107210772) (lf 66524816023607) (lf 123709622493337) (lf 3293509)) (node (lf 88521357615255) (lf 139101174472885) (lf 1585320401323098144) (lf 3441021))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (lf 3288670217) (lf 7315628109) (lf 8121131093)) (node (lf 14161240211) (lf 3959873587) (lf 16443482325) (lf 3424537)) (node (lf 1269787) (lf 101717107875993) (lf 121510733439131) (lf 3293529)) (node (lf 53330676293663) (lf 869298094524989600) (lf 958565) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (lf 15101075617) (lf 12027736542807803314182) (lf 1108013067185733798)) (node (node (lf 10671497359) (lf 136352327729216) (lf 10671497359) (lf 10671497359)) (lf 1532075) (lf 122059750981774) (lf 1693419988130136120)) (node (lf 30238650327047) (lf 16443154611) (lf 8191327264458147414166) (lf 3309867)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 15101305051) (lf 3309923))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 1384611) (lf 7047094345) (lf 129757540335786)) (node (node (lf 97316511015049) (lf 123159932829786) (lf 97316511015049) (lf 97316511015049)) (lf 12684992653) (lf 123709085524113) (lf 139104597410012)) (node (lf 100615985488007) (lf 101717107859607) (lf 66526963769369) (lf 3277117)) (node (lf 14832607381) (lf 68723839311917) (lf 1843423) (lf 3252619))) (node (node (node (lf 1812062219) (lf 16912769148) (lf 1812062219) (lf 1812062219)) (lf 100616656707719) (lf 1486229663507824650) (lf 7584161873)) (node (node (lf 5570207763) (lf 1876080) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 6241820755) (lf 3482023)) (node (lf 101715094462613) (lf 35737953542169) (lf 136904298930329) (lf 3293511)) (node (lf 720663361889681550) (lf 16980091061) (lf 123709622460577) (lf 86871082516496))) (node (node (node (lf 13758472331) (lf 119859250413626) (lf 13758472331) (lf 13758472331)) (lf 11342766217) (lf 13758980237) (lf 136905641074869)) (node (lf 10268876947) (lf 100617462112403) (lf 48934106587159) (lf 3359007)) (node (lf 50029859659787) (lf 136902151184565) (lf 990912328639266970) (lf 3490139)) (node (lf 53330676293649) (lf 106115221553312) (lf 2007269) (lf 10939990040)))) (node (node (node (node (lf 2617319431) (lf 119857371365406) (lf 2617319431) (lf 2617319431)) (lf 123708011454609) (lf 127008023060679) (lf 66528037642313)) (node (node (lf 1171595) (lf 15033172035) (lf 1171595) (lf 1171595)) (lf 4094009387) (lf 62128917192781) (lf 136904835801273)) (node (lf 87421443301523) (lf 12685058197) (lf 9076798001593970114710) (lf 3359031)) (node (lf 8043618172539877081226) (lf 102816351084699) (lf 14832853197) (lf 3162479))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482921) (lf 14027399367) (lf 68726792233005)) (node (node (lf 114909770817673) (lf 14630649946) (lf 114909770817673) (lf 114909770817673)) (lf 11879669927) (lf 6107603027) (lf 1139544861982818492)) (node (lf 6715326495144419672198) (lf 1107986675685277846) (lf 119311441764505) (lf 3440961)) (node (lf 990895282853200012) (lf 12953559227) (lf 14967070879) (lf 3449251))) (node (node (node (lf 5033385995) (lf 117659958689846) (lf 5033385995) (lf 5033385995)) (lf 15503515783) (lf 1794251) (lf 13577312604388730732592)) (node (node (lf 5570453523) (lf 16913309820) (lf 5570453523) (lf 5570453523)) (lf 11879686289) (lf 7852433429) (lf 3211529)) (node (lf 119309428007061) (lf 66524816023577) (lf 9150562459341049888920) (lf 3342667)) (node (lf 999887088878010510) (lf 35738222010417) (lf 1013431976446263456) (lf 105562780467216))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637815465) (lf 15906611405) (lf 1135041811574325428)) (node (lf 14295441557) (lf 819754100241744018) (lf 1540278906820018198) (lf 3490079)) (node (lf 10404369013426299748362) (lf 136902151184537) (lf 53332555817037) (lf 3342685)) (node (lf 15100813471) (lf 811075) (lf 7047274535) (lf 10201096216)))) (node (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 15503777927) (lf 1049465172316979368)) (node (node (lf 1302671) (lf 119861129461846) (lf 1302671) (lf 1302671)) (lf 7315365933) (lf 62128917192721) (lf 1121531562716496056)) (node (lf 100615985504407) (lf 11437233557518980268054) (lf 53332287348809) (lf 3522871)) (node (lf 12684845205) (lf 103366643761306) (lf 139103322218701) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 15033720928) (lf 92919001325703) (lf 92919001325703)) (lf 1876149) (lf 14564335817) (lf 15906480301)) (node (node (lf 7674566190327676371080) (lf 15369764960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11812552870) (lf 120410819158163) (lf 3187075)) (node (lf 7896026205551489900678) (lf 35737953558581) (lf 136903762043081) (lf 3178821)) (node (lf 1288047087694594070) (lf 12685107373) (lf 1843297) (lf 3219847))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 5436448843) (lf 203417436438578)) (node (node (lf 10403111059) (lf 16643981424) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 14295916693) (lf 3457297)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 1558296054712647706) (lf 3408215)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 126459139874978) (lf 123154966773776))) (node (node (node (lf 1215980696489771014) (lf 12885450816) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 8560118009301034123400) (lf 14027415695) (lf 16577781975)) (node (lf 30238247673875) (lf 7852171315) (lf 135804250415303) (lf 3227941)) (node (lf 14698143899) (lf 9150449853405433594008) (lf 68725987057749) (lf 3440993)) (node (lf 106113677910161) (lf 1745097) (lf 128108608643239) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239632280910fc5 0x123a473c43f0811 0x1bba474c493086e 0x23ae39986ef8f96) (w 0x14bc40048ed837e 0x230c297880291df 0x5c40df48f191be 0x208c43d81e711e7)) (q (w 0x129424748f59172 0x1cea47cc09111ef 0x23bc460473b8da6 0x1b4439c48ef91b6) (w 0x1ed247dc6f707be 0x23fe39b88fd8f6e 0x1022480c17110e1 0x1edc3bf49038a82))) (q (q (w 0x172c3dac7b5120b 0x172a484c68f120f 0x1854345490b83ce 0x22d40b88876921b) (w 0x2446377877a921f 0x1c92489c7cb0ef5 0x127c3f147258f96 0x127c3e7491591b2)) (q (w 0x115c2b449179042 0x246e19e83369233 0x239a48ec2710c41 0x2486248891f88d2) (w 0x248e25284a90811 0xb1237cc6d30df1 0x94c19c4925851e 0x5e40ea49278246)))) (q (q (q (w 0x24ae08988f29253 0xcda496c28f101d 0x7ac2e5492f81f6 0x49428a4931893e) (w 0x24d60b881c09267 0x2484249493783ce 0x79c0f187de9243 0x14bc0f887f89273)) (q (w 0x24ee0ed85cb0a42 0x75a49ec4ab0921 0x4cc0ec493f8402 0x250e1a383209283) (w 0x70a4a2c3a907b1 0xbd24a3c1e10206 0x1c9439942f58612 0xf6c4a5c3891293))) (q (q (w 0x75a4a6c1e70752 0x22124a7c5b10406 0x247a4a8c2070412 0x174c2ea895389b2) (w 0x25562d5856d0ad6 0xfec3b987af0e85 0x256612a860a92af 0x70a4adc6830d75)) (q (w 0x21f24aec3dd11d6 0x175a4afc891076e 0xf0c43449618a9a 0x1df24afc95f079a) (w 0xe724b1c7c30f8a 0x19fc35d49658786 0x25a609081d692cf 0x424b5c09f03a9))))) (q (q (q (q (w 0x1b543e0496d906e 0x25c61b3815a92df 0x1ce44b9c7850f05 0x1c6a4bbc5c912eb) (w 0x24442e446cd8d9a 0x1f0c3e287348e37 0x1da63e5876892f3 0x1b44395497b8ef6)) (q (w 0x25fe3e2872692fb 0x25f43b749818de2 0x20ee41d801092fb 0x424c1c599118d) (w 0x20c40084985909e 0x20fe41f80109063 0x1d22416c82d0021 0x261e38283fb0d92))) (q (q (w 0x166c4c4c4a70811 0x262e2e985d70b3e 0x26224c6c41b0911 0x128c2ea49898b16) (w 0x151c204859f131f 0x26462d7898b0a9a 0x166e2cf859b0811 0x1ad42cfc2ad07d9)) (q (w 0x14dc48149938796 0x26564ba83dc9207 0x10224cbc8b31321 0x1f2c38b49998946) (w 0x267647f868e9337 0x1cca4cfc73b07b9 0x1a0c19b49a19336 0x2696172838a9347)))) (q (q (q (w 0x1aba4d3c6d10e39 0x1d824d4c5ed0bde 0x26b637989ab8f6e 0x1f2c3ae49af89ea) (w 0x1bca4d8c7b10ebb 0x20a400849b38d9a 0xd8c08f815a9053 0x26de16a83ec936b)) (q (w 0xd1c45549b98796 0xcea4ddc88110ae 0x165420449bd84aa 0x26fe17383268b2b) (w 0x216c42b852110c9 0x270e3ae877a9383 0x1bda4e2c7c50f85 0xd1c46246f78da2))) (q (q (w 0x1bf24e3c85b110a 0x1c8611687210f7e 0x1b4636887830b91 0x20dc1d982d90481) (w 0x1e0e154886d114a 0x9024e4c09503a9 0x27c16049cb85aa 0x229441b8240939b)) (q (w 0x273e39f83fa906f 0x27462f685ef0d61 0x213e46b884f0481 0x1b2611686c90e09) (w 0x1c1614680970589 0x444e9c05f0589 0xe7c1cd80e50652 0x45c0e949d5850a)))))) (q (q (q (q (q (w 0x1aea4ecc18b13af 0xb644e549db8b5a 0x27761dc839e9397 0x7624efc28f057d) (w 0xa3c31849e18126 0x27c2de81d893c7 0x279e4bf871893cb 0x27ae19389e98716)) (q (w 0x1aea4f6c2e70715 0x6340e949ef8b5e 0x27ce3e2876a93e3 0x27de2af89f58ebe) (w 0x17524fcc4b90abd 0x27c251848f08d6 0x88c113833493f7 0x27fe185833493fb))) (q (q (w 0x272a500c9af0385 0x272e4fe825513fe 0x47c4da819f03a5 0xd8c10a83eb0b62) (w 0x26d612a860e833f 0x22d24fec2550589 0x23ec0e149ff8972 0xa344e9839e9407)) (q (w 0x14dc25e851093a7 0x281e18782f8940b 0x28261d982ed0735 0x282e2f585ef0d35) (w 0x124c21f84690961 0x1b3c3ce4a0d8922 0xa8c15886308d9f 0x17b423986428f3b)))) (q (q (q (w 0xffc20184b0941f 0x284e20f84909423 0xdfe1c1823706fd 0xe0e11a823b0701) (w 0x1e92393c7270711 0x285639487a58f6e 0x1ccc3e5c7cb0f41 0x4840f881d2942f)) (q (w 0x8d411d837c9433 0x287633286a69437 0x1f0e39a86cb0f86 0x1a9c50fc97907b5) (w 0x288e3e287189443 0x25bc3d04a258f46 0x289e20e849292df 0x1242514c27b0895))) (q (q (w 0xc441ce4a2b892a 0x27143d94a2d8612 0xf6c4a4838a8f67 0x28c63de86bc945f) (w 0x28ce11680030df6 0x1a3a51ac6670d1d 0x19944114a378a5e 0x1e8e3e287a29473)) (q (w 0x229c33286791155 0x1e8432e4a3b915a 0x111c02347a18daa 0x236c33f88aa947b) (w 0x19e433d88a6947f 0x28e44124a3f947e 0x1afc35e80029473 0x1afe21b84228d7b))))) (q (q (q (q (w 0x12422e6c52f0b99 0x199432f4a418066 0xe244f383269487 0x124c35f848e948b) (w 0x291e17383228d7f 0xf6c39986d50e2e 0x89416246d58752 0xd1c4024a498446)) (q (w 0x25241c64a4b868a 0x1b4e369872c949b 0x177a396c34d146d 0x1f0251bc2290bd2) (w 0x26c0eb4a4f8e4a 0x194033863294a3 0x295622b849294a7 0x295e03080630c65))) (q (q (w 0x296612182810589 0xb0252dc0350585 0xe8c3594a5d851e 0x279c1904a5f8cc6) (w 0x29861a3881093cf 0x298e33e867b10ad 0x177a532c2e70cc1 0x1a042ef4a678cf2)) (q (w 0x16562c8859494d3 0x26841914a6b8ad2 0x240c08d850e94db 0x29c633186b294df) (w 0x124c2b484110b29 0xc643574a738d72 0xab41604a758d6a 0xaa41604a77854e)))) (q (q (q (w 0x9ac1604a798546 0x9ac018825a94f7 0x1fe253ec2c1058a 0xc744dd834d03f6) (w 0x2a0627386b494ff 0x1d6e39f87bd0eb5 0x2622541c6630d1d 0x27c0eb49898b12)) (q (w 0xee43594a858d72 0x2a261a6888e950f 0x144420885330811 0x104428a4a8b8a2e) (w 0x106c2494a8d8a72 0x2a462c58408951f 0x123a549c4e10811 0x1b2c3934a95813e))) (q (q (w 0xb8a365c7190502 0x254c28a47278476 0x2a5e271840892a7 0x2a6629985390811) (w 0x175254dc41d0a2d 0x152c2044a9d83ee 0x288e511876a953f 0x1a6434f83150ced)) (q (w 0x2a8e2c48a909543 0x1994552c5290d1d 0x2aa626d84c6954f 0x1a6434e827b0c3d) (w 0x2ab613b869e9557 0x2662557c2910589 0xac42cf4999894e 0x27c249459f941e))))))) (q (q (q (q (q (q (w 0x1fbe3f780109563 0x2ace1f7831107d9 0xfec0018a310e7d 0x8be11780109463) (w 0xfb41f582730701 0x1a642f78aa08703 0x2ade04081d4956b 0x155c2eb84710ba5)) (q (w 0x253a55cc3fd0806 0x8b255dc1d501be 0xaa41f54987930e 0x10fc2e94abd87de) (w 0x138c3574abf8baa 0x26564ca85c69583 0x75a561c49f0b95 0x240c4994ac5812a))) (q (q (w 0x2b1e22b84889267 0x1a72564c58d0d65 0x171a565c69904f6 0x4140df4acd9222) (w 0x2b463028a36959f 0x1bc2569c2ef066d 0x19fc2ef47c58f8a 0x157c51183228bbf)) (q (w 0xe32511c4b905ce 0x14ec28849819302 0xc8c4d981c295ab 0x26764ce83da95af) (w 0xa6014843d0091 0x2b6627a89c30b95 0x1daa56dc20707d5 0x1584479876b8f8a)))) (q (q (q (w 0x1d4c22747c582e2 0x1cfe1fd873f0f7a 0x10223a9c6790d35 0x2a7a56ec54d0a8e) (w 0xc641cd4a9f8a8a 0x24442e54adf861e 0x1a42571c1c115c3 0x185630a852f120e)) (q (w 0x145e2dc841b0a2d 0xb12483c5790ac1 0x25ec2e34a7b94f6 0x1e143d34ae58abe) (w 0x1d5a573c76f0cb6 0xc22786c70e62 0x2bae31d862a95d3 0x5fc0ea4aed88a6))) (q (q (w 0x2bc60ed83da95df 0xc8c4d3c9a70ec5 0x2bd61d1839e95e7 0x6fc4d9c9b30645) (w 0x1d8448285c695ef 0x13cc4d681c28ec3 0x2b8657081be920b 0x26be08989af037d)) (q (w 0xce257cc3cd07d5 0x2b6a57dc24f06ce 0x1d241fd4afd876e 0x2bfe1e68ada8e93) (w 0x1aa238bc9130e2d 0x8544c8491392f2 0x1d8e3c287629603 0x1c7a581c1db03a9))))) (q (q (q (q (w 0xcc288471f8e7a 0x12542444b058a1a 0xbc2444b078816 0x76c2ea4b09891e) (w 0x2c3638f83269617 0x108e2448b090845 0x2aaa587c9110381 0x44c0df4b118a76)) (q (w 0x11dc23985d09627 0x2c5e1398338962b 0x1dfc58cc9ab09e5 0x2c76128860a9637) (w 0x18423a1c74307f5 0x24743084b1f883e 0x114c211491d8c12 0x15a2590c4091332))) (q (q (w 0x187a591c4550b16 0x5c42b04b2584e2 0x1d1e3a383fa964f 0x1dba3adc75b07f5) (w 0x6542b8476f8f0a 0x2cae08983229653 0x175a596c3a307d1 0x172a597c5d509c2)) (q (w 0x106c2864b31892a 0x293e52786a69667 0x1a7259ac1670741 0x89c17c4b3786ca) (w 0x19d62f7867485f3 0xbda33bc5ef0ced 0x88c12d42f7844e 0x19ce2f7867284b7)))) (q (q (q (w 0x188230fc5eb0c3d 0x17b432146218bd6 0xbd611382f48c87 0x26d2503c227140d) (w 0x16f454a49b58d02 0x26362dc898c952b 0x29a2533c22914cd 0x16f45584a698452)) (q (w 0x177e11485de9563 0xa0a28bc67f0a2d 0xfcc2274283843a 0x19a62f38668889f) (w 0x18e210fc21f05d5 0xfd425d42eb8bca 0x91e10d82468977 0x1772207c3f1081d))) (q (q (w 0x46c50245dd8442 0x28162dc8a9a8c73 0x2b12546c5ad1519 0x24c5574a9b8b7a) (w 0x2bee0918afa9673 0x262a48cc5b51231 0x16ec0ec498b8b5e 0x29fe53f88aa9677)) (q (w 0x272a524ca4914f9 0xfcc57449cb87c2 0x275611889d494fb 0xa574c1dd11e5) (w 0x1b1c00146c58d8a 0x1b0636080028d8f 0x8b2001c6c30005 0x1bf411646c38df6)))))) (q (q (q (q (q (w 0x1bf637f822c8df7 0x8b237fc7010459 0x1d041fd422d8e06 0xfee3a283fa8e03) (w 0x191a381c7990c8d 0x1edc37346478f2e 0x1b7e3cf86de8dcf 0x1baa374c7850dd1)) (q (w 0x1ef43c446eb8e7a 0x1d063de874a8e7b 0x191a383c7bd0e0d 0x1efc3c546478f7a) (w 0x1b063df86c08e8b 0x1c0237dc7bf0df5 0x1ebc3c647018f7e 0xe3d780028e97))) (q (q (w 0x1d0a37ec7af0df9 0x1e6c36c47438f5e 0x1d563cd87548db3 0xfea37fc79b0dfd) (w 0x1de43a743fb8f36 0x1d9e3bc87668e9f 0x1d1a362c7790d89 0x1cc438847478ef2)) (q (w 0x1b1e39886c68e23 0x42111c2230021 0x8a400842338466 0x89611280108453) (w 0x42113c2270021 0x20cc00842318462 0x1de640580108e63 0x423c2c8430021)))) (q (q (q (w 0x212c0084789908e 0x463e880108f17 0x902004c0090481 0x3c120400d801a) (w 0x17841fb85dc801f 0x177634089ca8483 0x12223c6c5ad1515 0xd411147978816)) (q (w 0xbd619582f48f33 0x1e6e0068009044d 0x7023cfc171159d 0x26c427947af8ed6) (w 0x114421147b78d1e 0x1ef638f83228847 0x5ec0ea805b0365 0x1f461e483ec8f7f))) (q (q (w 0x202e1d4835707b5 0x6dc06c831701f1 0x175218bc1d30366 0x20ce2d084ad041a) (w 0x210e1ef88ff0d21 0x2c62423c2e51235 0x2cb2425c6f30a52 0xe8c1f648ff867a)) (q (w 0x272e4fa84f29237 0x14a40828a8b8abe 0x16742044b198972 0x1ede08387b6965b) (w 0x1aea59ec33d07d5 0x19ec5884b3f8cf2 0x2d063b5855e9623 0x13da5a1c07b14f9))))) (q (q (q (q (w 0x2bda5a2c4930816 0xf0c3594b4785ce 0x2d2e15386429693 0x212a5a6c62b0c66) (w 0x41c279484b820a 0x2d460168222969f 0x1eda497c2e5125d 0x77448247b7869a)) (q (w 0x13ca5a9c529020a 0x297c3474b55820a 0x1d7439d87b107b6 0x1a0435d4b578eca) (w 0xbac3a3879496b3 0x2d6e2fc865a8f2b 0x1a3a5aec08703ad 0x2b3a5afc3230cb2))) (q (q (w 0x136448c4b6183ba 0x2d960fe896896c7 0xcf435283a307d5 0x1f04345868f0c92) (w 0x115c5a64b678f62 0xcf4331869c969b 0xc6433a4b698d4e 0x2b9e573855c96d7)) (q (w 0x1ad25b6c36315b5 0x10225b5c6af16d6 0x2b025b7c5a50b4e 0x38c2634ac189c2) (w 0xbaa5b8c5150a1a 0x35c25d42eb8f26 0x90206bc65d0cb6 0x11bc05f44bb8f1e)))) (q (q (q (w 0x2dce4b185c68f27 0x25d61ed89750b8d 0x91a06bc75b01ad 0x10ec305475b8e16) (w 0x2c6c2e3443b8c22 0x19fc21085149637 0x2dde18582f696eb 0x6fa5bcc3a1073e)) (q (w 0x6141cf4b7b8e36 0x39c2624b7d8526 0x11545918b7f8ada 0x2e062d584030b16) (w 0x5925c1c0e5066d 0xe7a0d7c3eb035e 0x2e1e1da8b858516 0xffc33f841716e1))) (q (q (w 0x2e26259865e882f 0x2e2e2cb85930811 0x18ac31984771695 0x1bf438682829697) (w 0x2e361b283e88e1b 0x258e2e489630d51 0xcec19c830905f1 0x4bc5c8c259171f)) (q (w 0x2e5628c869c9727 0x14d629f85350811 0x2dd25cbc6190c11 0x15242044b75826a) (w 0x11c447345518aa2 0x2dfc2b448e789c2 0x18f43ce86b496ff 0x1ad431d84089733)))))))) (q (q (q (q (q (q (q (w 0x2e761d483da9737 0x2baa5cfc3a907b9 0xf0435a445588aa 0xef43594aeb8c7a) (w 0x91a5d1c66d1743 0x39417b47098e12 0x2b625d2c39b073e 0x1aea56cc1e1020a)) (q (w 0xf4435a4ba78cf6 0x10c0b14ba98c7a 0x187c11b86769757 0x2ebe2ff8338975b) (w 0x2eba4cac3a91329 0x157234bc6790d2e 0xac43594baf8ed2 0x2ece08181be9763))) (q (q (w 0x2f25dac4710811 0xed41f44bb780e2 0x1e5e22687969773 0x2eee04781f303a9) (w 0x1da427887970ab9 0x100c5bf47978eba 0x18225decb4d1696 0x11445bf4bbf8836)) (q (w 0x1d441fc840e88a3 0x15c06886c714fa 0x13c42ae855f0046 0x97c4c343f989e6) (w 0x2f0e02c838e9783 0xb4e16986fb0e25 0x19a2389ca370c55 0x2f1632d866105fe)))) (q (q (q (w 0x2f125e3c63d0d61 0x1eac3c78bc58482 0x24625e4c3fb0e8e 0x2d3a5e5c4e709ba) (w 0x100c2284b4f8a46 0x2ef622b8bbc88a3 0x2f3618783190739 0x103a5e7cb8b0ad9)) (q (w 0x8e27984f10046 0x199434586490d45 0x102431d8b6a97a3 0xfe625c83f897a7) (w 0x2dc61ff841116e1 0x1c4e22685f10e25 0x12225b1c4e116c5 0x154c4738bd58826))) (q (q (w 0x2f5e22b8b6316fe 0x1dfc4e288fd17a1 0xf7a5e8c5c50efa 0x171a5ecc6910ca2) (w 0xb3c36447b58f6a 0x2f6e1ef82cb8596 0x193c35187b30d15 0x1ece3328bd10c96)) (q (w 0x70a5e8c6590645 0x12e43cb4bdd8226 0xfe4389855c8f2f 0x1c4e3b4875d0972) (w 0xfaa5efc20b07d5 0xddc56d4be186ca 0x2f962358a9297c7 0x123a5f3c6130c1d))))) (q (q (q (q (w 0x114c47b4be988b6 0x2fae229848891ef 0x2fb636180d30d79 0x2fbe1fe84030aa5) (w 0x2fc6249806703a9 0xfe25f9c1f507d9 0x171c3bd875d0ed2 0x1ebe3d7855e87f3)) (q (w 0xfe25fac45f14f9 0x1c4c3bd4bf78c8a 0x14842e547138b8e 0x2fee2058a2a97f3) (w 0x2c7a5fec41f0925 0x107c3074b1f84b2 0x16e435d4bff84b2 0x14540718b329803))) (q (q (w 0x300e20d867f0b72 0x145a602c26b0c1d 0x2472603c0e701be 0x8a604c609088a) (w 0x1e9a605c9cf0e82 0x2f246058c0d8ec6 0x186c1bc869e9793 0x104c5cb4c0f8cf2)) (q (w 0x30462da86ba972f 0x1242609c4730811 0x12e42794c15882a 0x30660bc81d0982f) (w 0x267260dc4b909e1 0x12e44824c1d8cca 0x4a40e94c1f820a 0x15744fa84f69843)))) (q (q (q (w 0x3096229848e9847 0x70a613c97d0719 0x162c5bf4c29820a 0x2f4a2c5ca9f0a76) (w 0x19ec5b84bd38b36 0x30ae336869c96e3 0x307a616c66d0d65 0x152c2cd4c2f83ba)) (q (w 0x2b5a2a5c5d70baa 0xb9c4f54c318206 0x30ce2518a9e93d7 0x1ef261ac3750d3d) (w 0x138c33b47bd85ce 0x1aea61cc69b186f 0x55c0dd4c3b8cfa 0x30fe04781d6987b))) (q (q (w 0x88a620c67d0d3d 0x1452621c03101c6 0xf0c4334c45883a 0x15e44ca4c478af2) (w 0x31261488630932b 0xe7a625c57907f1 0x5e44144c4d851a 0x314629e8514989f)) (q (w 0xe82629c35710c9 0x25dc5cf4c55851e 0xa0416049778af2 0x145426c892098af) (w 0x313a62cca05083a 0x244c5cf4c4f82f6 0x14bc1ab89749227 0x5a40b686c692eb)))))) (q (q (q (q (q (w 0xd441d683da98b7 0xc0e18186a686a3 0xeb61d48a4d173d 0x31760b5816f0d89) (w 0x317e0f383cd10a5 0xf6a596c5a11659 0x23e2630c3a5069e 0xc2c1d048f988a6)) (q (w 0x344144c63873e 0x1242632c85f001e 0x16d45634c67813e 0x10e42bc885918d3) (w 0x270c6054c6b887e 0x12e42ba85771586 0x203442c87d303ca 0x319c42b8bd70122))) (q (q (w 0x1ae433c867f1242 0x146442e885510be 0x16fc21f842507fe 0x10e4431864510c2) (w 0x15dc3ae8c0a98db 0x21643bd84b90aea 0x16e42da8ac310ae 0x20343e986bb03ca)) (q (w 0x217442a809f0122 0x1a1c5e44c6f8c8a 0x2dac25c85750aee 0x16d4311885710b2) (w 0x31bc248848d0b72 0x19142b9885d10aa 0x2184636860910ce 0x146463588630c8a)))) (q (q (q (w 0x10e4222842507fe 0xfe442c4b6b887e 0x12244c685b510ae 0x2f26430882710aa) (w 0x7945e484850d75 0x27c40680910fa6 0x214c16e80c49793 0x76c0f281e70fa6)) (q (w 0x203442b88590e26 0x16f42dc85b50c46 0x21545e48491091a 0x111c21f8519104e) (w 0x10e4222860916d6 0x125c431462390c2 0x90457386671816 0x26ac011874d0e8a))) (q (q (w 0x1dec2ae85c50eda 0x2f5c42c87970972 0x12244328857089a 0x188c35c86790cfe) (w 0x217442a885f10c2 0x10fc21c84250a32 0x218a24bcb6b0b7e 0x125e24b86238c8a)) (q (w 0x20340488c2f0fa5 0x122422b8859013e 0x215c49080790b5e 0x153429c85af0fe2) (w 0x10e421f849710b6 0x125e28c885f07fe 0x18c2333c00918c9 0xf0c35a47138572))))) (q (q (q (q (w 0x219c49a863b10a2 0x1e1c2b985790df2 0x127c0f285cb17ee 0x215c42c885b0fa6) (w 0x16bc03c8091101a 0x1234558898d0b6a 0x209c42a84530912 0x21423a2c64510c2)) (q (w 0x219c49a86b3188e 0x1e5e3c385790df2 0x1f4c0f28ac317ee 0x209c42a80790122) (w 0x16bc42d85bd101a 0x199a5b5c5b910ae 0x2ea431383cf14f6 0x15e44338ac10d66))) (q (q (w 0x216427184e110be 0x5641f74bc996c6 0x1f4c3f882dd018a 0x79c0f281e110a6) (w 0x12345e48bf703b6 0x203442d885716d6 0x21542de85af0b72 0x216427184e1104e)) (q (w 0x14643a2840916c6 0x566431885f092e 0x7941fc87971585 0x2d4c3f88add10b6) (w 0x19fc43288570972 0x20343e986bb0cf2 0x124463380790122 0x138c5b1885902b2)))) (q (q (q (w 0x21543a2840909c2 0x19144308519104e 0x56642f849710c6 0xe7a3a2c0890585) (w 0x12e45d74797851e 0x19fc2e288570ef6 0x113428c86bb1792 0x12545a9cb6310b2)) (q (w 0x124c322886102b2 0x217c431809f1242 0x272c2b14b6b8b7a 0x75c25c816701f6) (w 0x2a642e7885703aa 0x113442c8b6b10b6 0x2484249840316c6 0x146442f85bd013e))) (q (q (w 0xefc03b49cb82b2 0x59c42881b50366 0x1be422d8acf15d2 0x13cc03c87650926) (w 0x77408284b9183e 0x14cc2a388570fe2 0x266425187d309ca 0x14642d785cf0956)) (q (w 0x203442f815911ce 0x11fc5a94b6b9396 0x2442584b53892a 0x56424b8b530926) (w 0x2d4e2018b6b10b6 0x21825d7ca370c65 0x2d4e5a98bc98c46 0x190c63283cf0d65))))))) (q (q (q (q (q (q (w 0x18cc1388257054e 0x239c30486110c56 0x138c201885f02b2 0x1e1c4cf885297af) (w 0xb042e582c705ba 0x1acc31283a318be 0x239c24a85191582 0x157a4cfc4e310be)) (q (w 0x12c24bdc5c512f6 0x25ec2bc8867133e 0x125424b817117ae 0x188c43084b90806) (w 0x2dac42d847d0906 0x14640ac89cb101a 0x2d4c2dc88570d72 0xb5c4cf864292f7))) (q (q (w 0x278c16086330962 0x125c4bd8851051e 0x2dac42d89cb101a 0x2d4c241847d0806) (w 0x29f42b1448382b2 0x215c085897b8972 0x1ec03e89210b72 0x24d4479817100f2)) (q (w 0x278c37c876910a2 0x79456187870ef6 0x11cc25288630fa6 0x217c204891f08ba) (w 0x56424b8519104e 0x216c24189cb101a 0x274414448396d6 0x15b4490805f01ce)))) (q (q (q (w 0x16d45b184571232 0x56642f815911ce 0x5660ac848310b1 0xb12241c0970925) (w 0xa4431981590c0a 0x25c431864510c2 0x29ec12d82c4923f 0x18ca4e5c291133f)) (q (w 0x1aca5a9c2c50c0a 0x116c48f4b6b8616 0x17162bc85c4923f 0x2d9c347835710a5) (w 0x218c43287f10cca 0x216c2e78c330a8e 0x146442f84950b8a 0x214a2e7c7b10ef6))) (q (q (w 0x202e43287f11016 0x15142a3820f03b6 0x1f4a5ebc4e10baa 0x1cfc406849d1776) (w 0x59c0b8817508be 0x15e42e2855f0aba 0x132c2e78bd710b6 0x1cec25c885d10aa)) (q (w 0x27cc3b2875d0ef6 0x102c28c8c1b0ebe 0x1adc43345cf82b2 0xe8c2b985790cc6) (w 0x1e8c1c6855f0cb6 0x1d943af86d313e6 0x216c0b88c1b0972 0x1aec2da85af10b2))))) (q (q (q (q (w 0x176c300828110a2 0x102c315863113c6 0x2a54406841b10ae 0x1aec24382c497af) (w 0x2fde30086250c0a 0x27de60d84b913ed 0x216442d81710af2 0x102c28c85b50b5e)) (q (w 0x302e0ac841b10ae 0x154c2ab82090ba9 0xa3c4288c0b167e 0x18ec4338bf70c66) (w 0x2a544068bd708ee 0x2f2420d84530806 0x2fde0ac8519092e 0x2fba4e1c9c31215))) (q (q (w 0x2fdc2408999167e 0x217c2018bc90836 0x11345eb448182b2 0x17142bc84950aba) (w 0x1c0c1078b668b8b 0x9041ab874b10a6 0x1fc4332865b0d1e 0x216c54f8add10ca)) (q (w 0x1e8c4f984b90b8a 0x1d743d8877b0ebe 0x14645b188591836 0x2b0443381590816) (w 0x217c24b84810812 0xb122e2cbc90be2 0x14c53e474b8c4e 0x704064857d0222)))) (q (q (q (w 0x20a44fb8563037e 0x6ec20f816703b6 0xacc15888610372 0x1a8443186430c8a) (w 0x1394270891f104e 0x27cc3b286f90972 0x2d8c42c8c1b0ebe 0x217c24b84810812)) (q (w 0x17140ac840b0a32 0x79c2c345c590ae 0x1d54088877511e6 0x118402c844f14fa) (w 0x5c44fb8563071a 0xf0c1e6885110a6 0x1b4c37c84b9104e 0x306c3af89f30eca))) (q (q (w 0x20a406483a310ce 0x218c3228861083e 0x215c2e288670d66 0x247c0ac840b0a32) (w 0x216427184e10996 0x125c240840916c6 0x13fc60044cb90be 0x1aea265c1590996)) (q (w 0x13fe2de815909fe 0x7540fb893b10b5 0x123c1c6849502ce 0x2b04359874b0746) (w 0xa3c42885cf10ce 0x219430382c50502 0x138404f8b3f0d76 0x1d9436985bd09c6)))))) (q (q (q (q (q (w 0x215c60d875d0ef6 0x2164265880d09fe 0x125c240840916c6 0x564205851910be) (w 0x138454841599792 0x15b407385688903 0x132e0828a00892f 0x307227fc1db07d9)) (q (w 0x7dc0ea45698752 0x173e2d8817d0b8b 0x13c23a5c6b918cd 0x199a3aac56313ea) (w 0x12ac2ea466790be 0x27de1b983ee923f 0xdb41f54a0185c2 0x1f42548c3c514fb))) (q (q (w 0x20cc56e47d185be 0x2f5e1e283ea96cf 0x2fc06182750051 0x148c53188648053) (w 0x2441614a638a5e 0xf241e2866697df 0xcc285813c97ef 0x22c04288288a17)) (q (w 0x30be0ff83ee9817 0xe6a62fc24d057d 0x1da632c39f01ca 0x31ae0d981b5055e) (w 0x31b63bd875d182d 0x31be1b683730ccd 0x122e20e808b0915 0x2aaa638c2e70cb9)))) (q (q (q (w 0xbda550caa1175a 0x28941924aab861e 0x1a7c331833d0cb6 0x310c28a4bad8d32) (w 0xac113450d8a1a 0x29341ee4c7381c2 0x31d6098883e949b 0x2ed263bc0e1044d)) (q (w 0x2ed62b8856d09b6 0x2ac44a9c9530921 0x27c263cc41d140a 0xa345bc49f18256) (w 0x31f612a833898f7 0x31fe11282230589 0x31e604f813118f1 0xc825f8c09517e1))) (q (q (w 0x7b43fd4c8185ce 0x281426c85149907 0x279c1c54a05883a 0x321e09581d2990b) (w 0x32263fc812b0fdd 0x2ed2645c41b0c21 0x3236249848f086e 0x1982647c4570c65)) (q (w 0xb9c32f4c918966 0x325650588d29927 0x12c2317ca370c5d 0x2efc4654c9788e2) (w 0x145a64cc5e90bd6 0x254e20d8a8f12a6 0x326e1fb85e11465 0x76264ec2b10c85))))) (q (q (q (q (w 0x25b264fc18d01c6 0x1312650c12f0252 0x2ca4651c56d09b6 0x14005813c9653) (w 0x328e6518570994b 0xce419a812f18ed 0x32a62ce8998994f 0x152a655c09b1425)) (q (w 0xc2c17c454b9866 0x32be0bd81d4995b 0x32c6316846d0c65 0x1f5a659c11309e5) (w 0x32d6442881103ca 0x175a65bc11315ad 0xe7a65cc5d10336 0x3276658862d193a))) (q (q (w 0x32ee16c82d50011 0x32f616c82d50f35 0x21d400680091059 0x32fe08e8a50905b) (w 0x241128223057d 0x17c5a84cc1801a 0x20b25a8c2c1057e 0xbdc1cc482d801e)) (q (w 0x33162de8a509987 0x3302663cc6516a1 0x331c1cf4cc1801e 0x159e2b38aa8998f) (w 0x2074004800d0ef1 0x19d2554c81d001e 0x1ad4664c6b109ce 0x333651b862c9997)))) (q (q (q (w 0x24006800f1061 0x2644184ccf9112 0x24c04c823299a3 0x33460498cd099a7) (w 0xe723dac7b50d1d 0x15c266ac3a10546 0x107c01b4cd781d2 0x336e188839a99b3)) (q (w 0x3376139826d057d 0xf0431e8cc915d5 0x337e0fc8b5c9993 0x2e92670c40b0c21) (w 0x2a0433a4ce38782 0x106020815c9503 0x18b2672c2870589 0xe7a673c2870c7a))) (q (q (w 0x336a674c28514f2 0x2a043394cdb8612 0x63c0c5883e8ce7 0x127c30a4a8190e2) (w 0x33ae1298b8e8c2b 0x6ea643c179190d 0x33b62d085d508ea 0x26404680930021)) (q (w 0x33c604c81d899df 0x94c19d4cf38262 0x12f42044cf58d06 0x33e633287e899ef) (w 0x63c0ea8061073d 0x754639839c99f7 0xe640708cc298e7 0x1d863b08c1699fb))))))))) (q (q (q (q (q (q (q (q (w 0xfaa639ccfb18e5 0xa3c66d4cfb8766 0xecc178839899ff 0xae416a82d9001e) (w 0x6d423c80769a03 0xa3c3194d038362 0x341e1ba83ee9a0b 0x1a3c2b985190ba5)) (q (w 0xecc67f83ea9a13 0x1d1612587449a17 0x12b625684af0811 0x343601580310585) (w 0xce419a8d0f98ee 0x11145924d118d72 0x1a7a689c69b0d3a 0x19dc27183ff164a))) (q (q (w 0x1941ce4d159a26 0x345e187831915be 0x346615382ad057d 0x314268dc04502b9) (w 0x17fc15f4c518b5a 0x347e1b48c409a3b 0x182a690c579102d 0x14a43db4d238c36)) (q (w 0x34962b986b48f6f 0x1de2693c457091d 0x25c04e8589092e 0x207456384931332) (w 0x123a2c4c4570b5e 0x2b1e2d784ab0122 0x34a65b783d10d6d 0x34ae35c82030bad)))) (q (q (q (w 0xda696c4410c41 0x34be04c812f04a6 0x34c629085290ff9 0x34c440285231189) (w 0x228429787f89a67 0xb641b083ee9a6b 0x34e625c85629a6f 0x34ee6998d351155)) (q (w 0x1a9269ec30f0669 0xf2c1f44d3f92de 0x18415f4d4185aa 0xcd407082f89a87) (w 0xf145544d458672 0x350c1614d478792 0x352623d80769a87 0x352e1ba836f1551))) (q (q (w 0x12e460b8c0d0cc1 0x9dc13882c29a9b 0x17ac2aa86989a9f 0x354620085ef080e) (w 0xe741cf828d18ed 0x1c4638887569aa7 0x20623abc43d008d 0x24e649c87cf03de)) (q (w 0x355616f82e10ccd 0x355e2ea85331331 0x5926acca990bad 0x356e2a8837101ea) (w 0x20a2240c5390901 0x299a6aec117023a 0x17a45344a678bd2 0x177e2f485de94d3))))) (q (q (q (q (w 0x2c922b3c0e70acd 0x19fc5df4b258bd6 0x2e5e33c8b96977f 0x2502650c1331941) (w 0x16e454749418b76 0x31be1b18c6e951f 0x2a4265ac9391969 0x8445004a91840e)) (q (w 0x32ae2de8caa9403 0x3572698cd311a69 0x16e45994d35823e 0x2d962dd8b649667) (w 0x2bba5ddc5bd1775 0x16ec4f84aef8b6e 0x122e2dc848a93e3 0x327a3cdc00f0f35))) (q (q (w 0x16e45024c9f8b6e 0x2cde33e8b36940b 0x33d266fc11d19bd 0x16e45b84cf5826a) (w 0x31e62dc8c7896e3 0x326a5f8c5bd17e1 0x8ec66442218442 0x2e4e0038b929937)) (q (w 0x1cfa56cc52315b1 0x16e44a9473f87e6 0x33265058d1292a7 0x356a689c23d1a51) (w 0x16bc5904d29847e 0x108e1fe84229643 0x162a646c5b51919 0x1c09f45458a8a)))) (q (q (q (w 0x16ac591413b8276 0x162e33f8b32827f 0x2dc2591c67f1915 0x1a045c9453f8a7e) (w 0x2dc60058c7a9667 0x25d2211c5b50845 0x16d45de497583da 0x2ef62dc8c589727)) (q (w 0x1fa2a2c5ab0a89 0x20b236ec0030dba 0xc40eb482d90ea 0x2aee2d88aba98b3) (w 0xf1407881791a05 0x115c64640f18016 0x322e1e383e898f7 0xd6c1f44d0386b6))) (q (q (w 0x33026aeccc11ab7 0x2b4a6afc36106b6 0x32b41994d618252 0x30826b1c0070056) (w 0x9546644d6582f2 0x3846564d678cfa 0xce2656c339066a 0x1d526b3c67d1ace)) (q (w 0x35a6247840b089a 0x10ee305843b0c41 0x32ba6b0cd61001d 0x9446a24d6b8126) (w 0x2be60fa8af89adb 0x88a6b7c1f517ad 0x31fa6b8cca704a6 0xcca6b9c129025e)))))) (q (q (q (q (q (w 0x23449f4d7585f2 0x27404b8778927f 0x290604e8a409aef 0xfaa63ec68118f9) (w 0x32c43214d799a8e 0x3c63f4d7b8c5a 0xb6465d800d1afb 0x3c3c24d7f85aa)) (q (w 0xb6416a8cbb001a 0x94c09783329b03 0x222c1ad8d809b07 0x3c3c54d859196) (w 0x361e4698009001a 0x1afa5c1c1291705 0x27926c4c00508b6 0x27c6b88d731706))) (q (q (w 0x22bc60b88a09707 0x363611b82f89b17 0x331a6c7c6651159 0xa1c15f4d91851e) (w 0x365622480489b27 0x33026cbc5ab0ad9 0xe726ccc3b50766 0x1a0c4ed4d9b81be)) (q (w 0x367625c865a93b7 0x357a6cfc5a11531 0x199446b4d5f8bd2 0x19944c24da191a6) (w 0x24006800f0f16 0x3c11449859b42 0x36862f48009001a 0x1e6a6d1c2550875)))) (q (q (q (w 0x3c1114da585da 0x2ee616a8bb89b4f 0x1cba6d4c66511c1 0x296c249472f8dfe) (w 0xb641f44a5b813a 0x305a6d6c3751b57 0x335c1ce4daf820a 0x2745fe4cd78326)) (q (w 0x12326d8c6b917fb 0x15c26d9ca0f0c0a 0x127c2e44db58b6a 0x36e622d86329b6f) (w 0xb126ddc9fd146d 0xcc19c4dbd8112 0x93c6d283369b7f 0x14a460b4dc18062))) (q (q (w 0x371666d8ba49b87 0xce26e3c49f1211 0x12326e4c02d0056 0xbb433b4dcb882a) (w 0xe8402f8a789b9b 0x374612982c49b9f 0x24926e7cdcf0735 0xab43164dd394ae)) (q (w 0x4b44d14dd59af6 0x375e12a83349347 0x9446d24dd98d02 0x376e34083370672) (w 0x317a4b7c96f1439 0x191440f4ddd85b2 0x1d4c61b869e9bbf 0x1d4e1ba86790c36))))) (q (q (q (q (w 0xfbc2e98275035d 0xa3c6ee41af842a 0x34fe69f865c986f 0x378666d8cdd1b41) (w 0xf726f1c3bd0739 0x4c464447c38f86 0x3c3f74c8989da 0x1ffc00487ff001a)) (q (w 0xd9c12483389bcb 0x241124de78d72 0xbbc19a4de9801e 0x37b61dc839a9bd7) (w 0x37be1218281057d 0x37c63fc8c3110ad 0x37ce08981030ff1 0x340078009107d))) (q (q (w 0x6d402e80769beb 0x5c45d94df78376 0x203c082886c9767 0x41442b4df98fe6) (w 0x1f7a6fdcdf30fe2 0x426fec1dd03c2 0x22fc6fa4dff801a 0x3c00487849beb)) (q (w 0xfaa700c8cb001a 0x44c1924e03878e 0x381e0ff83ec9c0b 0xf6a704c02b03a5) (w 0xa0a705c34503be 0x38361c4838b00aa 0x375a61ac61b1869 0x366c1114dd78d72)))) (q (q (q (w 0xcdc01883191a2e 0xc3c35c8315066a 0x324e25c8c929a2f 0x11a5cac6631729) (w 0x1a62058c4430162 0x2b726cdc5ef0bd6 0x14f44528e0f8b42 0x20040ef881e9c23)) (q (w 0x385616e83ec9c27 0x385e1cd8329057d 0x155a653cd43194d 0xb7c1f644e389c6) (w 0x1d2c21c8d2a8aaf 0x38660fe89609a57 0x16c44cc809b1829 0x309e61385609c37))) (q (q (w 0x28ca693c5b51a4d 0x13d434882690032 0x1d7447e83df0292 0x1dec3bf873b0dd6) (w 0x25d42e383a70f0e 0x172c373877e9c3b 0x16140768463028e 0x316c35e87770dc2)) (q (w 0x1dde0b6816902e2 0x5240e186ef0dc9 0x133c3bb8019003e 0x22ec5ab84f309ea) (w 0x20e40828e1d0ae6 0x5b40b888b1112a 0x77c2b481df02d2 0xc1c37381468eef))))))) (q (q (q (q (q (q (w 0xe94630899d0e6e 0x227c45781050eee 0x50c69881df02e2 0x3ec4d2833a860f) (w 0x9b43778725037e 0xe9463083850e66 0xdfc0ef86b905f6 0x52a1bfc3d50286)) (q (w 0x1d24370843101da 0x172c02886c70d7a 0x1b9c4b981c1071a 0x15dc2ba86ef0e4a) (w 0x25d439987370e72 0x40407e81df07b6 0x10bc12e89868297 0x198c18a8693070a))) (q (q (w 0x15cc2bb85750d66 0x23f44b985c70b96 0x1a1c19e87370e72 0x2a0c359469387aa) (w 0x1fa3bbc33d0ae6 0x1b0436186db059a 0x3f408080530d7a 0x1da40df81c1164e)) (q (w 0x171c3c3877b0df2 0x1e4161407f83be 0xe140e0826d0203 0x1acc3dd83150df2) (w 0xb1c03f85730eee 0xe9c456869307be 0x1a1c19e83a30752 0x224c0ef814307aa)))) (q (q (q (w 0x23b203fc8351146 0x227c03f83db0296 0x224c45188351142 0xdfc0a18d3103be) (w 0x1fe343833d060e 0xe441e849915c1 0x1b8c36c86ff07f6 0x33c1fa83a701da)) (q (w 0x9a426b84350032 0x13d41ed83df0bc6 0x1a3c0a4814709e6 0x1b9c4d587330d22) (w 0x2b3c37986ef11fa 0xc1c1bf807f020a 0x50c343833d1a62 0x37ec5a3401983be))) (q (q (w 0x95468c403990ae 0x33e12582c280ff 0x25b20a5c57f0e8d 0xdfe65f830782f6) (w 0x74a2bfc30703a9 0xb6c41b469398e6 0xa046bd46d985ae 0x1b9e2bc889e8db7)) (q (w 0xce20a5c5810295 0xe7237fc2590246 0x8ac123477785e2 0xb9c64080211c1a) (w 0x8ae392899b148e 0x26763058d4f0875 0xd061a583410d91 0x20da1a5c28d1b9d))))) (q (q (q (q (w 0x6044b649a5850e 0x31ce2268b269507 0x275a6e7c06d0361 0x2443ed49d782f2) (w 0x3876140838e9c1b 0x284a638cd8f18e1 0x2340ea4e1f8116 0x1b0c38382469c43)) (q (w 0x1722711c0210e0f 0x25c1604e258af2 0x38a622b84969c4f 0xb0a715c09712d9) (w 0x2ada716c09d04a6 0x11646214ab782f6 0x2c2622b8b089c5f 0x15e42c087cb01ad))) (q (q (w 0x2884399852b0a5a 0x22a206bc3db183a 0x1a7428c890b0ca6 0x79c4a683dd1376) (w 0x1c94399872b12e6 0x38c644083a90712 0x2872719c9ef1141 0x22ac4dd8d8f1a12)) (q (w 0x19144544d098d42 0xd1c71bca3f1c6b 0x38e642b8881129a 0xbaa691c24d1a45) (w 0xa7432685810dfa 0xf7433186a50d4e 0xcfc39987c11c62 0x2534392833d0686)))) (q (q (q (w 0x228c0f382e70712 0x22041d48857106a 0x2bc468442eb8502 0x38ca2c0c8811376) (w 0x229a175c81505d6 0x19e42c04af19c6a 0x1ae444083a915e2 0x160471c88a08b03)) (q (w 0x1c9447e87330f82 0xbac17383890e52 0x205444083a910ae 0x241a175c86d0502) (w 0x113422b889f02e2 0x90462d87908b03 0x291c1c58c710042 0x266c39287cb1286))) (q (q (w 0xea435088351126 0x19343ca4c7185ce 0xa74269843308ce 0x1a3c3468a1d0d4a) (w 0x1ccc3d887c1128a 0x22ac4dd8d8f18e2 0xea435088a31126 0x8aa14ec8571102)) (q (w 0x154362870b0e1e 0xe2c01081090457 0x266c3928321148e 0x79c4a683db0e66) (w 0x224c71982e70752 0x1c3e57885f1106a 0x227c2ed8c911b69 0x16040b381710c66)))))) (q (q (q (q (q (w 0x1c943b487cb0716 0x242c5ca86a48b03 0x1f041ee86530c9a 0x22a42c087330ef6) (w 0xcf471983a903ce 0x2bc42f8829d0e1e 0x160642b82e71102 0x1c3e2d784ab0bad)) (q (w 0xa722c0c5811029 0x160457885f10cf2 0x2d9c387429d902a 0x12b25b3c5af0b03) (w 0x2e562eb85d30b3a 0xa72638c5810fb5 0x228214ec86d05d6 0x76c0f381e318e2))) (q (q (w 0xbae0ef87f9114a 0x27922e2c1670b89 0xe2c07d8c7182ce 0xb9c4cd8725148e) (w 0x343406f82229923 0xb1c0eb81d50586 0x1ccc1ed894503b6 0x27c2de83a91922)) (q (w 0x344010822a9a13 0x291c640838b0712 0xf6c399899b0e4a 0x16f459f40d185ce) (w 0x224c068822b9376 0x22041d48857106a 0x180c5294e318be2 0x27c68481d51672)))) (q (q (q (w 0x8ac0ed85bd0d76 0x220442b8af11c62 0x7a44eb87f88457 0x26404987db12da) (w 0x25b2684c1db011a 0x5e40e74e3180ca 0x27a45234e33822e 0xa74115886c93d3)) (q (w 0xb046868e308457 0xdfc3fc429d81be 0x75c0ea80df03d2 0x1cca1bfcd0903b6) (w 0x20da648c3db1922 0xdb46bf4d098792 0x1e41038adb07da 0x229447989351bf6))) (q (q (w 0xe3403c8c569c63 0xdcc41b4c578382 0x38d61f683ef0792 0x59c2c7820f12a9) (w 0x2a4471a4955914a 0x9b441b4e35840e 0x2ae41898df69c73 0x128c2114ab997ae)) (q (w 0x1be43698c568847 0x2acc6838d089c77 0x2fd271ec20f07da 0x1724084810f00a6) (w 0x25cc4798935120e 0xe2c39586f70ede 0x1cfa5fac57902e2 0x16422f84b7085a))))) (q (q (q (q (w 0x241c2af85c70b92 0x25fc4f9877b071e 0xe8c71886f10dde 0x20d4451857917ea) (w 0x10b60b8885705ce 0x38d44528a911afd 0x23cc49a8dfb00f2 0xb9c1c5872b0dee)) (q (w 0x241e436817110ae 0xcf441b8a910071 0xfb41f582d905aa 0x228448383a3041e) (w 0x10b64368171085a 0x34fc24986350e25 0x30442ed86011476 0x229c5c984570b6a))) (q (q (w 0x180635088a90c8a 0x2294389c07918f5 0xe246f789be920f 0x1bc4379897f0d9a) (w 0xa041218a4497eb 0x251c03c82c10586 0x215c3fc8dfb17ea 0x291642b82e71c6a)) (q (w 0x1bdc0df8e351bf5 0x22844aa838b0e56 0x215c1738601148a 0x1806216889f10da) (w 0x28ec69d834d1211 0x16d46088b3f147e 0x127c54888a70ff2 0x22a43ed88370c8a)))) (q (q (q (w 0x228416c82dd05aa 0x37c40b389069213 0xfa471a833d0072 0x241e436885705ce) (w 0x83c5488b3d0071 0xb54484883712aa 0x18041d1890705b2 0x1a84436842d113e)) (q (w 0xb5441b442d90ae 0x180671a8a9105b2 0x3422216c42d1029 0xc4c0da4909878a) (w 0x10b4115495587d6 0x78430087f8885b 0x77454887f8948b 0xb7416a87db106e))) (q (q (w 0x1b2c5234b3d85b2 0x18044848dfb19ba 0xe8c436885705ce 0x2cf41f7833d07da) (w 0x8ac21681db102a 0x228469d8dc6885b 0x34b4314860c8d97 0x32ac5facdb1058a)) (q (w 0x253c09e850b0062 0xd3436582031576 0x28fc51d8a910ff2 0x1a8442b86bb167e) (w 0x27c2de8645114e 0x127c712494f9152 0x1f6c4a7842c9477 0xb6416a883705ba)))))))) (q (q (q (q (q (q (q (w 0x29e471c494f8456 0xfbc559809f0586 0x8ac0fa8cab87da 0x29024a7c94f085a) (w 0x4f4285803117ea 0x7540eb8a9101be 0x16f404f86bb167e 0x22a441b8645114e)) (q (w 0x8ac65582d905aa 0x8ae4a781db085a 0x382a216c5b11141 0x1fe46fd834514da) (w 0x43c35e494f90ae 0x2fd62518adc94db 0x32ae0b8857916f5 0xb6416a8309106d))) (q (q (w 0x20da684c3ed07d6 0x315a69fc3cf07a2 0x6c262bc6ef0e4a 0x2b742e94db18556) (w 0x37c61268af09b8f 0x1742712c645114d 0x2cfc4dd4e319332 0x191406888a70b6a)) (q (w 0x215c44088351126 0x3460b8889f1152 0xf7439987250716 0xb1c42b82e71102) (w 0x13443344e39902a 0xe8c35988ac89a3 0x17dc1318e228cd3 0x26ec3468943148e)))) (q (q (q (w 0xb9c41a88a31156 0x22041d283a710ae 0x9dc5d4883684c7 0x17ec4538a3f0c16) (w 0x17de34385db0486 0x5b41c780510381 0x886084810f0442 0x17dc64083270686)) (q (w 0x198c32e82630cda 0x1c943e588fd0cd2 0x1ccc39b86ef1336 0xe9c42b82e7115a) (w 0xc9a334c881074a 0x1f2c32e85f70442 0xb9c377899b0e4a 0x1f6c28c8ac28443))) (q (q (w 0x9dc16d88a90d3e 0x191451f45f79142 0x20dc71b85f69c47 0x19b4110877b1752) (w 0xd1c1a186b30cc6 0x19a41ef833d1376 0xe8c16388ad10ae 0x88644083a5074e)) (q (w 0x8842fbc2091321 0x38e440a88ad114a 0x3460688c568cd3 0x22a416182d11c19) (w 0x315e3598d3f1be2 0x1464706cc0f106d 0x194c453890b1752 0x315c33688a90c8a))))) (q (q (q (q (w 0x1dec1ed83dd1376 0x22b443680d10e66 0x2282068c8810456 0x22b445280d10bee) (w 0x2e5c5cd40d18456 0x19ac4548645114e 0x198c32e82630bb6 0x266c3e588fd0d66)) (q (w 0x22b445287330e6e 0x21b442b82e70456 0x9043d042638746 0xb2c34687910f62) (w 0x22ac4dd83df0ca2 0x191444088351146 0x15443368e0c8bef 0x1914453863b0bee))) (q (q (w 0x22b44528ba91152 0x21b442b82e70456 0x98c35986b50cc6 0xe941d1822b115a) (w 0x346436888101a2 0x291c010825f0e0d 0xe941d382e71286 0x21b433480d08043)) (q (w 0x902068c8150456 0x22a432282cb0f22 0x215c173886c84c7 0x19464a788148bef) (w 0x2b242b586631711 0x5c43d1889f0b56 0x291c01c871902ce 0x20546fd88ad0442)))) (q (q (q (w 0xe8c42b87f9068a 0xb02110c8810ca2 0x1e40b3856f0c4e 0x23cc44f8ad70072) (w 0x197c259871d0dee 0x291c38c87a30cc6 0x19a643688571bf6 0x1ad22b5c5ab0ad5)) (q (w 0xe8c11086b30cd2 0x3443fc83450ca2 0x8ac456885710da 0x3462fb88151102) (w 0x886266845f1461 0x1724084810f00a6 0x24d4593855f0b8e 0x1bdc3b7897311e6))) (q (q (w 0x22840b8838b0e56 0x2dbc2d1889f084a 0x229445188930b32 0x215c2b98815106a) (w 0x43c02882208ca3 0x157c2e385c90212 0x6fc0e0838f164e 0x1bbc392876912e6)) (q (w 0x8860b887330e72 0x14c1c7897d164d 0x42408786bd00a2 0x43e0b881bf0382) (w 0x157c2e384b70a61 0x1bc437789f30ef6 0x1b0c1168767021e 0x228c44983470686)))))) (q (q (q (q (q (w 0x10940a18857106a 0x22a225bc88102e2 0x224c08786c3059e 0x1282087c8351146) (w 0x8b41658759059a 0x117c3a387490e02 0x157c2e385c9099a 0x1bbc4f9877b164e)) (q (w 0x12dc1ef810f0de2 0x109445081710442 0x16645b785a3113e 0x224c32883a7074a) (w 0x215c41a88a51146 0x43e2b988151102 0x171c1d384cd1781 0xf7c22f855f063e))) (q (q (w 0x1b343bd8e0b18c2 0x1bbc1108b7b13e6 0x23cc3e286f10de6 0x227c21288a102e2) (w 0x224c2cc8b6f0b46 0x15cc41a88a51146 0x43c3fc8dfb068a 0x215c43685f701a2)) (q (w 0x2054440822b115a 0xbac2d788a081a3 0x220440a80d103ce 0x43e2de896a81a3) (w 0x1ccc392838b02ce 0x8860f882c707ba 0x25b469f80ef0369 0xafc04c80931be2)))) (q (q (q (w 0xe240b382810582 0x1972116c1f10716 0xf7462b866304c6 0x1ca439287a50e66) (w 0x228c648833f045a 0x17dc11088ad106a 0x21b4115888101a2 0x3244068422190ae)) (q (w 0x215c11087f9068a 0xdfa110c86d1102 0x3312116c1ef085a 0x32fc2bf4263823a) (w 0xc7e2de82cf9c66 0x24fc2e280fb13d1 0xd140f688a10b62 0x234173831f0ff2))) (q (q (w 0x8840ed822d0fb6 0x2204068885710da 0xb3e04f82ce8443 0xb3a18fc1f10b7a) (w 0xc7c06842cf83e2 0x10b60b38e1c86ff 0x90c04f89e5058a 0xb9c5238c8101f6)) (q (w 0xf7c399899b0e4a 0x117e3fc8345058e 0x1ccc1ef82d11151 0xb0c1218c811336) (w 0xd140f987db013e 0x3441bf845f0ff2 0x128643688571102 0xa760eb829d03a9))))) (q (q (q (q (w 0x117c2de84a1013e 0x344440837f10da 0xc540ad437f90ae 0x6ec35981cd0166) (w 0x20dc16780f5036a 0x6ea059c2d705b6 0x12b405a845f89ca 0x22842d885d30baa)) (q (w 0x229405987f903da 0x2ce11687db03b6 0x7b445085b10539 0x234059831f0ff2) (w 0xdfc0ed822d0fb6 0x8ac45682210746 0x27b2059c0d11102 0x151c256422182ce))) (q (q (w 0xa72116c5d30baa 0x127c3ed809f03f2 0x1fe439c89730b92 0x22ac4dd897507b6) (w 0x694014429d9102 0x27c24881f31776 0x1254454849f0fb6 0xf7c39c89730b92)) (q (w 0x22840f68573058e 0xdfe16787f90b46 0x1cec38f802107bd 0x34ec2e386450f0e) (w 0x20d445188ab053a 0x1fe41a288a103da 0x388a010c8571102 0x8414ec6bb0d0e)))) (q (q (q (w 0x1fe41a2837f1152 0x215c43685a3059e 0x344440822b115a 0x27b2010c0b30ae6) (w 0x2ce1ee87330e4a 0x8606885bd0041 0xd345618717148d 0x18043fc8dfb1a76)) (q (w 0x1f6c45488ab10ae 0x3464508b3d05ba 0x1fe46fd8ae9113d 0x123a167c6010b32) (w 0xb3a1bfc8e9192e 0xb3e2e487870df2 0xb74300820f1571 0x20dc1e3881501a2))) (q (q (w 0x3442d182d505b2 0x11ec0dd44a1902a 0xc5418986b71bee 0x12de1e38af903ea) (w 0x75c3c380fb0f79 0x1fe466981eb0b9a 0x7d430080f1067a 0x15cc3ed849f15f2)) (q (w 0xb6441b88a1096e 0x22ac45482dd05aa 0x1aec2538d2a899b 0xfac18a86b30b36) (w 0xf1c25084cd0406 0x229416c82d5106e 0x8ac456885710da 0xc5435944a18042))))))) (q (q (q (q (q (q (w 0x22a453886ca899b 0x82c19e85318fb6 0xf3430083ed07d2 0x2914455822b115a) (w 0x12842a3c0211142 0x171631e88368aff 0x822e6c1fb13ed 0x17de11588ad079a)) (q (w 0x76c0fd8a7f0a61 0x20542fb83ed1c0e 0x8ac45688570afe 0x7ee25088ab0042) (w 0x12842fb820f07d9 0x227a0fdc1fb0042 0x1e1c37c88f30b32 0x15cc6fd8d3b0b8e))) (q (q (w 0x171466545319142 0xfa4298836d06e6 0x22b44368a450bee 0x7ec25080210456) (w 0xf345f9457f9142 0x8ac456857f102a 0x7ec2d184a10042 0x20520fdc22b115a)) (q (w 0x20dc16e84b701a2 0xfac10782d505b2 0x20dc1e386b3062a 0x227a068c2d905aa) (w 0x3442a344a18b6a 0x21b411588ad0042 0x12de2de881481a3 0x7ec2d781fb01a2)))) (q (q (q (w 0x2914300853081a3 0x8ac456802101a2 0x7ec25b88a110da 0x8ac45680d10b46) (w 0x20dc1e38c2c81a3 0x227a0fdc2d905aa 0xddc01c8171120e 0x29142fb83e9067a)) (q (w 0x228443681fb102a 0x8411588ad01a2 0x16f414e88a88073 0x38f40688039053b) (w 0x8ac45680d103f6 0x127c16740398042 0x22a42b982dd0fb6 0x7ee40a88a1148a))) (q (q (w 0x1f6c0b8849f16f5 0x15cc2cc820b113e 0xfa41bb8dfb102a 0x29140fd85f707da) (w 0x344454886d1142 0x22b401c88150042 0x8ac45685a30456 0x86068829d0072)) (q (w 0xc1a01ccc110dcd 0x1f6c5dd8cdf02f2 0x16f40f681ef0ff2 0x7ee0848a6c81a3) (w 0x1a9a115c36f07d5 0x2a7c2eb429d8af2 0xb3e2ce85a11332 0x17542eb85a1153d))))) (q (q (q (q (w 0x14c639e8240860f 0x19822a3c94b07b1 0x1eb4120865d09a2 0x134636186c90e7a) (w 0x247a2bfcdfb1029 0x17cc1204217842e 0x23f40a5868d0f1e 0x307406b87370a5a)) (q (w 0x35e0f383db1442 0x1fe469d81ed1839 0x20520a5c8ab1142 0xea406b831f863e) (w 0x224c451886d1142 0x22b41d48d8f0296 0x323206bc8ab10da 0x52e3198a5700ca))) (q (q (w 0x1f0c3e482c71c75 0xea42bc8171143a 0x2d6457845c583ce 0x171425045f78042) (w 0x22ac43688a10bee 0x35c1ab87f9063e 0x20da06bc8ad1156 0x18c218fc35f06d2)) (q (w 0xab431844a1850e 0x5ec6b845c58542 0x227c22b86308ca3 0xb5c15687db1476) (w 0x3892334c2871142 0x19a415f86a784aa 0xf6c143873912e6 0x22b41d4833d063e)))) (q (q (q (w 0x22a401080d710da 0x227c07d88f28cd3 0x19144538c1118fa 0x1bbc365c02110da) (w 0xea41ee87330dcf 0x35c33e886d115a 0xe435447018042 0x1c0437387c10c9a)) (q (w 0x22b41d488a10cd2 0x8406b867d10da 0x16dc61d40399152 0xb5c03880c28cd3) (w 0x1f6c24a808d03e6 0x1ce44b98a3b0b92 0x8419e831f07b6 0x15e406b886d0752))) (q (q (w 0x2e0a373c8ad1142 0x25dc24a8a9508b6 0x19a444f867d10da 0x22b4450802101ae) (w 0xb1c3538ca68e03 0x19a444f86e70e02 0x35c33e8039102a 0x343a01cc8a90042)) (q (w 0x95463e83351a86 0xe601c88808cd3 0x2347198651039d 0xc3c68a4651823e) (w 0xdac32846a79992 0x7bc40a87f90fb6 0xe40ed81e703da 0x220401080d70cfa)))))) (q (q (q (q (q (w 0x24bc1c540399142 0x1ccc377872511e6 0x1ac206bc17107ba 0x3442328c3150622) (w 0x269416246e79a86 0x24d43fc807906ba 0x304412a889f0032 0x1bbc1398645114e)) (q (w 0xcf416383df0e66 0x12dc01086bb10da 0x1a0471247018d76 0x1c0601087010e0f) (w 0xa1c1ae8367106d 0x95400c82bf0ff2 0x21b432288a71822 0x1aec45587010042))) (q (q (w 0x8438386bb096e 0x12de08c896c8033 0x6645480191101 0xa044fe8dc91c55) (w 0x5c4378897f071e 0x227c17280e10d96 0x304463e8dd7102a 0x21b432288a70b7a)) (q (w 0x1c1c35d86cb8042 0x6645480190042 0x18c451b848513f9 0xc7c31e82870c5a) (w 0xc7e010867d0d76 0x1aec010867d0d95 0x6418f80210cfa 0x2c7200cc0391152)))) (q (q (q (w 0x205201cc68104f6 0x228400c81e701a2 0x9246a240199102 0xc2c188833481a3) (w 0x17dc2d78018863f 0x17de54f85d28033 0x572116c2130459 0x155c41b46cb8886)) (q (w 0x641ad83611212 0xb8448447018042 0x6438083eb07de 0x1c1e1a383da8e03) (w 0x22e238bc4b91485 0x199a3acc8e30af2 0x22e23b3c3bb077e 0x35240dc47a18b6a))) (q (q (w 0x1ef625c865e8f5b 0x22da3e1c6b9124d 0xcea3e4c6b91822 0x3c004800d0446) (w 0xb12483c6b91b4a 0x90c4924927813a 0x24fe0488a5c925f 0xe00186ed02ed)) (q (w 0xea0bbc5b5115d 0xee05380a90862 0x29e1f883f509ed 0xb1c03c82430585) (w 0x119623286a28153 0x1a8e1a182cd07bd 0x1bb608989b31625 0x29ea1d8c72f0761))))) (q (q (q (q (w 0x18fc318472f812e 0x252e0728aaa8c7f 0x2f724a7c28f1b79 0xa2c31f496b959a) (w 0x25d629085c68c7f 0x11a4d2c7b31041 0x186c30744498892 0x14644b581589367)) (q (w 0x1384222855492d7 0x1d824f4c69d0d36 0xb5c16049f78af2 0x1fc2521c2851477) (w 0x1fd2522ca4b18a6 0x1faa525ca4b1512 0x295e2768dfb020e 0x29b627984b91171))) (q (q (w 0x29c616d82490585 0x1a7253fc00d1bd1 0x2a2635c866d06e2 0x37d230ec61d0811) (w 0x237a555c3c1077a 0x1d342074ab9868e 0x2c9e22d8630963b 0x241a59ec40b17cd)) (q (w 0x2c9a5c1c36706ba 0x2e0c19b4b278526 0xf045c24b838d72 0x1f9c1a387d2970b) (w 0x2e6e11183349713 0x1f725e0c009001a 0x20925f3c7e90af2 0xa2c5d24c1d9a42)))) (q (q (q (w 0x2e0e6d28b8298a7 0x28564f68a151925 0x315e2f385e30d15 0x324644f811310b1) (w 0x1a72586cb0d0ec9 0xa241cf4c97979a 0x22c12c8cd8994f 0x2a0a665c03d0246)) (q (w 0x1c40db4a83830a 0x346d28de299a7 0x329e1df8ca699b3 0x343e004800f1bfd) (w 0x65a688c30f0f35 0x12320cbc005000e 0x5c44284d2188a6 0xf461e88cd29a57))) (q (q (w 0x164e2c980f70365 0x3512669c0f502b5 0x34fe35c8c4104e2 0x2f0635c879b1781) (w 0x352607a83cf0369 0x2f25cdc2271735 0xd9c5d54dbd80da 0x378e07a815e9757)) (q (w 0x37a60c28181107d 0x205a6e6cdcd0d39 0x1de26f8c5b50b7a 0x15e446e4dff8232) (w 0xd1c29086909c1b 0x389647381b29c3b 0x361a715c3bb106d 0x59271bc667068e)))))))))) (q (q (q (q (w 0x3dc0af4e3981ee 0x198c64945498a92 0x2400787889c77 0x12e43304e3d801a) (w 0x38ec34e4e3f85ce 0x20e444a89869c77 0x1f0450e49879162 0xabc0d94a1d8e4a)) (q (w 0xb9c64242af87a6 0x39060ba86c4990b 0x3902721c2b10c59 0x1c841ac417382e6) (w 0x39061218ce08e43 0x20c2722c6f90389 0xa8453f4e47830a 0x392e1d18ada9c93))) (q (q (w 0xe741d083b514fd 0x9dc135860a9c9b 0x393e35c837307de 0x394643e89351049) (w 0x2f0253ec3c714f9 0x19143c44bc1801e 0xedc1f64e538f0a 0x155e1da85569cab)) (q (w 0x19b44f4c9e90d65 0x223272cc3cf1caf 0x1fd272dc80303da 0x1faa72ec1e703c2) (w 0x20ea72fc1e703da 0x20ee007800d0012 0x38f2730c6b91ad9 0x22cc41d4e3d919e)))) (q (q (q (w 0x398e1af8c2a9077 0x37b2732c2df1c0d 0x7ac3ed4e6794fe 0x1f846874e698ff2) (w 0x39961e58e649cd7 0x1ef2736c763182d 0x16e441b4e6f8cc6 0x39ce2dc88ac9ce3)) (q (w 0x238a73ac5b910d9 0x370a73bc8070a5e 0x148c4564e79820a 0xb7c71e4e7b900e) (w 0x39fe0b38b869cfb 0x3a06170820b1a0d 0x1faa353cddb0d4d 0x1f32741c1e503d6))) (w 0x3a0e74187cf03c2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222849156487367540645478612998),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,117660630597718),(16,117660227911766),(17,103375185313602399407587400),(20,62871485144761566481203340),(28,1040455771153162409),(29,45199106531676837930013731261190864902),(32,65289410570967669760229511),(63,130307631538349),(83,188022327369750),(84,3288653839),(88,941344690694856838),(89,19647258443769187041280026),(103,96768365805703),(104,9076635854963142459561),(107,40877493286866794838342464823359701023),(120,58337349292467648046719120),(128,11812519951),(135,10738720922),(157,963870386419859607),(159,123709756686541),(165,1026944974552907915),(172,14564114486),(185,122407096840672632358789126),(187,123160268374106),(203,981886983952621703),(207,8301904128513366237320),(215,68010268680575252851663001),(253,117570471175457090184601610),(267,1013431976714576017),(271,11289668611578937106450),(272,1414215499172503607),(273,91819019944070),(274,94018043199622),(275,98416089710726),(276,124804368777350),(277,1121502422705283232),(278,8412728729588269785233),(279,92918531571846),(280,95117554827398),(281,99515601338502),(288,23757373539),(291,1324114368224616454),(301,1035927981128999046),(305,87971601784967),(321,163830185680906),(334,14020088509750865256508),(343,5111711971772919562686223011233940),(357,123616834470152191827386402),(359,9187505493132355281056),(361,277328793864097631546246447120),(373,8191318186330660544543),(378,837771247530205330),(379,100067639189650),(380,102266662445202),(385,14020088496554242416693),(387,9187505493132355174560),(395,549711876184927797274559578252),(399,1107989424464371878),(416,123617129618052973334986786),(421,102816283992203),(424,11806479223652350337056),(447,8265141265648747413646),(448,74960522106096258303393944),(449,1116994424628682904),(470,37781330205425513064038426),(472,307039355139028688265558687778),(488,9335043388333549109393),(508,2069045967748743301938436611784736),(509,14794739153262386675778),(519,1468229558448218118),(523,8523395681032353800393),(529,1035951624051933389),(534,1414224301640867890),(541,9150693073077031731366),(548,1049431081818857606),(551,181424519471114),(552,999920078253899981),(554,139103389311181),(559,8117544790661948244108),(562,14020088509750529630285),(576,8412728729038447386839),(577,122059348295819),(581,968388282651123847),(587,999920078253801619),(592,15839346861),(598,1026944424327389329),(603,64684283546847403920375894),(605,27112816739),(613,26599578080260235488075790),(614,1139531664621772981),(616,61479310120979652655408114430147624994),(625,9150688561780017922200),(639,106115489988641),(645,9113587888804125139090),(646,74357129233564151586283658),(651,127008023134358),(664,26106183779),(666,1121521666105204940),(671,136903829151945),(674,9187505493132153921738),(675,19647258443769736931442730),(676,9187437916593795047574),(677,76473745596118427655413920),(680,1121521666105114777),(683,869297544030847121),(691,14832787611),(692,37783396371375504717447200),(693,1013430877135978650),(703,7896026205551489368087),(704,8412728729584243253393),(708,1013430325970452510),(709,127008090284242),(713,8080633258976679764108),(714,1139536064883155144),(717,1139536065151606984),(719,1135037412252590240),(738,13557440685),(742,869291496448450713),(743,123707608785038),(750,8523422688884410474673),(751,16577749207),(763,75264044999740254395662496),(768,117660697436246),(778,299615645461932298936269348881),(782,9187528012779088347305),(783,128108541313192),(784,136355079848104),(785,12214657078),(791,129757808771242),(796,9076798001594171072659),(799,112713499369645),(801,138554371571884),(803,26106265702),(808,139104060121269),(819,819754099772031030),(820,1108012514275680432),(825,1117027413601517748),(826,136355885252788),(827,138554908508340),(841,8191201148272062488730),(843,75264229494205337832972438),(849,11806208971389213605905),(851,343046003067712096357922086042540075966614),(862,14351864145614343323654),(863,8486502190684971319430),(864,14499438098204019736582),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,65289705903524282327285908),(870,3449143),(871,3481969),(872,1932097572630560800),(873,3547451),(874,37781330205429911982964758),(876,963869288183242838),(877,138553633112107),(878,19948530483311984024567814),(879,3481873),(883,1004403884255740070),(884,3514649),(885,3547417),(886,26296202859679909463449626),(887,3383583),(891,3514655),(892,3547423),(893,14499591230488700059682),(894,14647165183078376472610),(895,9076838516946373910663),(896,963872585577275478),(897,26576027750),(898,12550717579),(899,11806461178467179749408),(900,1765467131706925062),(902,30225064149931420949954570),(903,123709554950289),(904,2711851),(905,125359023669263),(907,13651153631025050607666),(909,1292586425543950368),(911,3547447),(912,2434136759790973803798492227059736),(914,3383611),(915,864790646137094288),(918,13872496542762679066649),(919,11409891467),(920,80273610948675),(925,3547457),(926,3187043),(927,3689727158897085054986),(928,3187015),(929,14647165200672710262850),(930,96768365830279),(931,14942313105852063088706),(932,15052993570294320398402),(933,135803646296223),(935,3318087),(937,9298280536463375761577),(938,27506309415048039130251290),(939,896308694488260742),(940,9298276025712023183453),(941,1819510327235371014),(942,3383639),(944,29319845736440270485192726),(945,3514711),(947,851283146125410358),(948,3383643),(949,2842911),(951,3514715),(955,846779546430816403),(956,711649014735487006),(961,7896075762191498395706),(962,1035908187906162790),(964,80273610948720),(965,1116972981198831736),(966,74357350635025433552846998),(969,62871706699349633019265160),(970,277331515718236839119298248748),(971,12617998490),(972,109412615340170),(973,1026919683100868776),(974,13557538989),(975,86441553801713006451875865),(976,136354408104026),(977,3416435),(978,3449203),(982,586850076478099530429821485194),(983,27808651527870649867649038),(985,4612231016111217016920),(986,36574286124867380446691360),(987,4464634531228745654297),(990,1666395639909113906),(991,8191345248616664170635),(993,1004403884255551623),(994,27808651491856696322809878),(996,14966194266),(997,3383667),(1000,106114483224721),(1015,684627416971264024),(1029,6490985149463174725240367836741664),(1044,819735405792378934),(1046,837768498281513018),(1048,864771402066083904),(1049,123709957972113),(1051,963869287847886934),(1053,981883686357368922),(1055,1008886590141939808),(1057,36573843362462369216593952),(1059,1107986123713880115),(1061,10588976081698453446681),(1063,1135006073687965820),(1138,126453434687504),(1139,125359158403281),(1140,122059348320398),(1141,2629919),(1142,1445673074652561430),(1143,9150621011629736509529),(1144,1117015863091658841),(1145,10551947470165694996502),(1146,5801383230797183359292692140400662),(1147,122059549188238),(1148,14899847313),(1149,1292568830941724704),(1150,3449209),(1151,106114683740217),(1152,8264979067335235330075),(1153,1026940026482163865),(1154,26599578134303431016497166),(1155,564568062428483462197262221462),(1156,963876435814318166),(1157,12986944725439260139551),(1158,13872496542763753201752),(1159,8486484160886587252763),(1160,2892063),(1161,309517654212968340240143351840),(1162,1035907085978312785),(1163,711647912471961630),(1164,14765744338),(1165,106114684551229),(1166,74962477654648147347570886),(1167,1013431976714305681),(1168,8412715216040072102030),(1169,125358554357905),(1170,12550717582),(1171,11409866887),(1172,999887088877985934),(1173,86441553801713007995387935),(1174,94018847850526),(1175,12550520871),(1176,12987016787981636935697),(1177,609135416291447883923727786119),(1178,10551947470165694996494),(1179,86441775180659589822799886),(1180,1008893187613794337),(1181,106393368057717874364260432),(1182,1013431975237787790),(1183,12550799505),(1184,968374535870169230),(1185,11437526296992653131814),(1186,11806479192865622130736),(1187,10551974489564368805902),(1188,2629947),(1189,134702389682331),(1190,309514328670813196232205615135),(1191,102815478456455),(1192,88520954478656),(1193,9076838541137777180814),(1194,8117436690526526242970),(1195,12876277769596593307714),(1196,1108013067185963191),(1197,14899929271),(1198,19647258394216945615552526),(1199,103912170848314),(1200,8302034746649273958553),(1201,37782916796576829731733536),(1202,139100771729562),(1203,15503966423),(1204,8191322730618527359118),(1205,537320986753730234229943689230),(1206,963850593868234838),(1207,1670904189352116284),(1208,55314591967526261657600136),(1209,3514721),(1210,12987052816778924843040),(1211,309514329630138468605683433504),(1212,3121473),(1213,7017939054247568540749851177074694),(1214,2842939),(1215,3416379),(1216,1292566082363932698),(1217,1008927827263717472),(1218,9298276004824792498293),(1219,539769061058762446553242501160),(1220,1026944424931451089),(1221,1139536065151565984),(1222,127008023118026),(1223,1013431976714674336),(1224,1139536065151107225),(1225,1139531664957218976),(1226,309514329630174497402702397472),(1227,9335065931070697578586),(1228,125359426797777),(1229,3383607),(1230,9150693073077031714958),(1231,1035927981263011974),(1232,2629943),(1233,968375087236792467),(1234,47757182105785167189311518),(1235,2810167),(1236,16980418780),(1237,3449175),(1238,2810143),(1239,26599578080272879938953242),(1240,3088727),(1241,9187586561222571794598),(1242,127558852591799),(1243,106115489964192),(1244,139101174341792),(1245,9150548936445525671993),(1246,1108012514208530582),(1247,1396148323769171990),(1248,9150593984536427307062),(1249,12654903332112488210463),(1250,3416445),(1251,9150593972441799458873),(1252,999887088878043275),(1253,1035927979383939206),(1254,11812552863),(1255,14315123807345938333762),(1256,16980418748),(1257,103366643728523),(1258,6936818046562217599110),(1259,999887088878035091),(1260,8191196629828960985235),(1261,15101255863),(1262,1139516821147566234),(1263,12550799526),(1264,999886538786652299),(1265,15839346875),(1266,10671571094),(1267,1418664672638681126),(1268,5132066198221377662967195737981080),(1269,2213875031462281166870),(1270,1414163272303042586),(1271,2015457),(1272,986406526632845459),(1273,3416411),(1274,2842967),(1275,37782510941183411803652118),(1276,1558296054712688666),(1277,1013431975707672735),(1278,127005875323022),(1279,1035947767908458579),(1280,106114214731921),(1281,19647110820264355939139598),(1282,1108003720128544903),(1283,134702658117778),(1284,869297544702107818),(1285,136905708314808),(1286,8265141263449455722638),(1287,138554371612844),(1288,123159598211216),(1289,1040453573673074823),(1290,35062206468091818094813210),(1291,3039553),(1292,999917325447807129),(1293,1116998273120780461),(1294,1418702610219368508),(1295,1715907196183052320),(1296,37783211921949166198521888),(1297,227808473500905415388657041430),(1298,3039543),(1299,999917328333389959),(1300,65289669010057027776749704),(1301,122059079401553),(1302,102816753819802),(1303,19647258443769736931311642),(1304,2028448957264014187361744988487686),(1305,2028404384168011861222355525255174),(1306,1693419986251063352),(1307,1884387),(1308,1135043456143368222),(1309,95119165497486),(1310,977373487780929670),(1311,135797739929686),(1312,122059750563975),(1313,102815948218510),(1314,1116992773347090489),(1315,1396148323836420118),(1316,1035927981263085710),(1317,1116998270905163831),(1318,19647258443765338347929626),(1319,1418702609883824188),(1320,999887088878010503),(1321,15167873163),(1322,122060489146510),(1323,6715326495140123959319),(1324,9529810983),(1325,122059348115591),(1326,12550799502),(1327,139102985822269),(1328,7084261359569871495198),(1329,9113511280876987007001),(1330,1666385743700254775),(1331,16712130787),(1332,16577749175),(1333,76472970805842434749710536),(1334,103372308143962049745707030),(1335,564567761230167837053526679699),(1336,100616656527502),(1337,626472319460465326592039141518),(1338,139104060407989),(1339,15906218126),(1340,12684992654),(1341,11409891470),(1342,1139516820744831129),(1343,1026919682631098536),(1344,8264857502583775559738),(1345,963873134997454934),(1346,135800424751254),(1347,1139544860908855483),(1348,9335174020214291865753),(1349,27808651554922487624187926),(1350,1108009217821319318),(1351,127008023068814),(1352,12953493657),(1353,1026942225639637192),(1354,13960298655),(1355,1103507267595632840),(1356,1026944424662982860),(1357,87971601760395),(1358,1013431976714698911),(1359,1121521666642092236),(1360,623997044508936706753501495496),(1361,1026944424931451080),(1362,13872496542762007986201),(1363,13872514559909296537625),(1364,810742502202261534),(1365,9335061411529963667552),(1366,9187586552975295127721),(1367,11141234827),(1368,13557612703),(1369,106115020226720),(1370,9298280544712330510548),(1371,999887088877969547),(1372,1116954284601581623),(1373,8301904115868982468750),(1374,106115221528736),(1375,1013431976714641568),(1376,139104060383445),(1377,12987016787981636993041),(1378,999887088878010507),(1379,15101149329),(1380,1139544861244612796),(1381,1121531563521802409),(1382,1292586425544015904),(1383,10551929440923711389721),(1384,15235342503),(1385,9076626847213997441171),(1386,75264709082526907604025494),(1387,16926990841650492131688462),(1388,3579060207452397232153),(1389,106115490054297),(1390,1026944424662892697),(1391,134702725243050),(1392,29319698112917294823981078),(1393,29319698112917294823981070),(1394,29319845736440270149648410),(1395,4280086028447740739658),(1396,86441553675596823252877329),(1397,139102986395821),(1398,16980394189),(1399,120407261962382),(1400,15436791894),(1401,1544765462205054998),(1402,102815746965565),(1403,16926990841650492131721238),(1404,139101174431903),(1405,1107986124989735047),(1406,106115422945433),(1407,139101174431897),(1408,1139536065151377561),(1409,999886538786586657),(1410,9076798002144061571207),(1411,122059347337287),(1412,122060489228423),(1413,1013431976714698785),(1414,1544764912113598486),(1415,1589788262728417294),(1416,75264635318071910108684488),(1417,10551929453568162258970),(1418,1067476821644869837),(1419,9076622340315030012054),(1420,36573400654127492019470361),(1421,29319845722928921511723030),(1422,1765467133854670854),(1423,1108012517094252679),(1424,8486529218330855375048),(1425,127008761372838),(1426,128108541313191),(1427,15839223947),(1428,549711574027449036489616408715),(1429,11437373169657520209951),(1430,125359426871496),(1431,1013431976244936864),(1432,1585381974309797920),(1433,1040433780786192519),(1434,102816283967515),(1435,1121530462130938039),(1436,11141374091),(1437,968361341395058830),(1438,1108012513067081799),(1439,16711999710),(1440,1292583676697788442),(1441,188189554585013794579136241670),(1442,103371348841224717371850774),(1443,17833722122367609568706582),(1444,139104597278907),(1445,138553633513674),(1446,138553633497292),(1447,12618009843415447429145),(1448,96768433021074),(1449,1040442577953046670),(1450,12617969311018800898073),(1451,849303339624973870246088081440),(1452,15503966391),(1453,1666395640714379335),(1454,8191075032088662122631),(1455,931024605758134528723592339478),(1456,10551929440373620023313),(1457,14698619093),(1458,1013428124329910414),(1459,1026944420837269649),(1460,940909694565930950099722534969),(1461,1139544860908757171),(1462,106115490046105),(1463,139103523545288),(1464,102816552272011),(1465,1715924790516842528),(1466,8523395679932774801543),(1467,103916064104594),(1468,842273197286178962),(1469,29319845686869884500394006),(1470,12617998475),(1471,8191345281055948701898),(1472,123709756719309),(1473,564568062428483457798947152022),(1474,139100771688602),(1475,106115422855322),(1476,9150404794861318774800),(1477,125359158419656),(1478,1121502422705299632),(1479,9076635854412245549202),(1480,74357461139831894129655943),(1481,138553633497302),(1482,8412728729588001407121),(1483,136904701657289),(1484,139102986518701),(1485,9076626847211648532614),(1486,11806479192865622130720),(1487,11806479192865622065184),(1488,1139544860908806325),(1489,1139547609687875765),(1490,846779546498138282),(1491,16711925975),(1492,16980345005),(1493,65288746528717261354746001),(1494,5050929127934261315144297748938774),(1495,15436693674),(1496,1139544862049927341),(1497,86441553675610017862246425),(1498,68916963058805820916039834),(1499,6494033124651959435400),(1500,106115422945453),(1501,10671571089),(1502,9076825023187707347079),(1503,127558852821207),(1504,68916999794653686249390248),(1505,11584893080700599877643),(1506,921139227927490594241308688466),(1507,139104597016749),(1508,15436529718),(1509,16443465941),(1510,134702725243034),(1511,8412715217138912657562),(1512,11437508292489815449622),(1513,9335169519364047798472),(1514,1040453573673566409),(1515,106115221594272),(1516,931027628072796158036596424736),(1517,8296297843674519892463142905856032),(1518,10551929453568162258958),(1519,106115490054289),(1520,1121502422705299616),(1521,136902151209113),(1522,1026942225639629000),(1523,9298140877039728304144),(1524,122059750490251),(1525,122059751006406),(1526,16616688715106468934918845048620662790),(1527,11812520081),(1528,108862389870731),(1529,106115489988767),(1530,1026944424662933657),(1531,869298644146520118),(1532,12987052816778589241376),(1533,122055320805447),(1534,127008492830855),(1535,1108013067185610887),(1536,2015447),(1537,127008090284179),(1538,9076843046385531363497),(1539,127008022683795),(1540,74962477654648147347710150),(1541,819735406262214710),(1542,3039575),(1543,1121523315305160857),(1544,2015451),(1545,1067478470241165512),(1546,999913479975583879),(1547,1540281106246066198),(1548,8191075032088662139022),(1549,1540281106246066246),(1550,9298140884736309698590),(1551,27506309415020548453507086),(1552,8191178615430451511443),(1553,27808651550416138681237526),(1554,122059751006350),(1555,27808651491857247890653210),(1556,10551929440923711381518),(1557,9335174032858675609781),(1558,1139547609687883957),(1559,869295894964723857),(1560,16926990841650492131713038),(1561,1121521666642092241),(1562,9187586561223779950761),(1563,127006546550953),(1564,76171514222283411609288884),(1565,16711925943),(1566,66498926812511040064135308),(1567,999887088878010513),(1568,1121523865061097655),(1569,116009685147786),(1570,9076798002144061079687),(1571,57128644878783260614418486),(1572,15839346827),(1573,2535553769544281850010258850988064),(1574,103366643630219),(1575,819742553758810166),(1576,9076811512392046551190),(1577,846779546498138285),(1578,12550815898),(1579,206716307021912),(1580,8191106557836413485191),(1581,123615100291544634567647238),(1582,122407096840658888262115334),(1583,127005405561001),(1584,11806208973589042167833),(1585,102816485294234),(1586,103366643761299),(1587,122059750949023),(1588,14698545350),(1589,66498447071047290813808778),(1590,1589820702147141654),(1591,869296444452053046),(1592,10671538203),(1593,12766061180315008196639),(1594,67707778714526292569571424),(1595,98416425255046),(1596,1108010867088416903),(1597,125359023669390),(1598,127005942538390),(1599,80273879416966),(1600,1396148323836420134),(1601,8043465016613079097377),(1602,2213875032013177929754),(1603,999917325514956947),(1604,7932816107608877383704),(1605,1139516820946329776),(1606,1026941125120966798),(1607,15168397482),(1608,8043744286519219970071),(1609,13651113082135461191735),(1610,135255299653752),(1611,75264709041975267423592602),(1612,135255299907686),(1613,139104865444013),(1614,1135031363462054042),(1615,986404327542382734),(1616,824246153117778006),(1617,8191340774706736480402),(1618,963870386017198219),(1619,102815948292235),(1620,125359426871505),(1621,309514329630138465305336471574),(1622,9076649366861603332262),(1623,999887088877944971),(1624,15168282794),(1625,12617969311018801094687),(1626,1008911880251637793),(1627,26296202859679909463449614),(1628,1013431976446263451),(1629,1026926829993599111),(1630,8412584591307698479250),(1631,999887088878035079),(1632,1026919682899542184),(1633,56826413423925238221193362),(1634,87971601760391),(1635,103366643810474),(1636,9187586568371544981671),(1637,1040432129505370247),(1638,15839576234),(1639,864790096045736000),(1640,864778549428609088),(1641,6789217058628868161672),(1642,102816283992218),(1643,8191340768108727459987),(1644,626466575550026989830371754123),(1645,102816753819818),(1646,12416532649),(1647,999886538719502471),(1648,1108012517094113351),(1649,9334894774494990540970),(1650,11611193486),(1651,16980394157),(1652,102815948292238),(1653,9076635854411171774599),(1654,8302034744999134101652),(1655,87420973473808),(1656,999886538786652295),(1657,999917325447807111),(1658,118209782366343),(1659,8412683687543608770707),(1660,1134986279055695888),(1661,869297544769216672),(1662,56826413423925238221193367),(1663,12550873269),(1664,68915893003516762278486159),(1665,1139516820879220912),(1666,15168258235),(1667,1121502421899878560),(1668,7896075761641877405782),(1669,106115422920864),(1670,11812397191),(1671,8412526040113757683728),(1672,1103507265045233832),(1673,1139544861982654637),(1674,623997044508936706751353749671),(1675,1103504516803125429),(1676,15906218150),(1677,65289410570967669760229521),(1678,1049465722005487786),(1679,1121523865061089449),(1680,114362968227982),(1681,1121531562649469097),(1682,139104060145757),(1683,14698545294),(1684,9187397382547881271432),(1685,6863008500583537827867),(1686,136355079921832),(1687,891813342204723335),(1688,1008923974476701785),(1689,1117015863091470423),(1690,716156463526002742),(1691,106115154387104),(1692,1558295504688332826),(1693,1117015867252736089),(1694,9076901567341157327014),(1695,616561545148394103016823095465),(1696,139101174431917),(1697,11812520075),(1698,9076635854963142459558),(1699,869298643206914078),(1700,9335043392731595620505),(1701,9187347845151808798750),(1702,3615971714397513334806),(1703,15637749902),(1704,9187586560124805365912),(1705,846779544618852486),(1706,7121262966551994310710),(1707,68917073752787110376169632),(1708,68917073752784360993030304),(1709,869298094457921712),(1710,68915893008023661917339816),(1711,8375691105909326872748),(1712,609135414889351201539526746259),(1713,57128607994349596349423751),(1714,999899733328912531),(1715,1121530459983372438),(1716,4503209975216312363331333216944154),(1717,122056529404043),(1718,74357461139832446100340905),(1719,106115221594271),(1720,9076626847212521013386),(1721,824246153117810826),(1722,56221839838157080735432850),(1723,86871217659934),(1724,7121271967153038540830),(1725,138553633112234),(1726,68915413320611902811881606),(1727,1026926829993599118),(1728,8486529200736387342438),(1729,828762948696793223),(1730,8486335540454650331200),(1731,1116991675178483832),(1732,1035949974448357515),(1733,103371422700298189270614038),(1734,102266595254418),(1735,1135024761962668118),(1736,12617998512),(1737,11812577446),(1738,1049431082355728518),(1739,1013430877135913114),(1740,8412584596256037666984),(1741,136905708314840),(1742,1666395640378908759),(1743,1026944424931434711),(1744,124806650757288),(1745,9150693073077031854248),(1746,8412557571359201657000),(1747,68915413320611904489603206),(1748,138546586230896),(1749,106115490054313),(1750,136902151209129),(1751,12617982822367774367769),(1752,6936773003967330467988),(1753,623993417178062015559204397198),(1754,120410617757850),(1755,12987016787981905428497),(1756,15167996043),(1757,124806852067470),(1758,6493974569610265059464),(1759,9076694401758298161287),(1760,609135415000036175628993880199),(1761,12618117932005862875158),(1762,846779546699481258),(1763,68917073752787109503303833),(1764,1107986675684991111),(1765,936859786657513607),(1766,5111783788616692920817081547940019),(1767,6936696432327499325579),(1768,100616723611783),(1769,124257364656267),(1770,138553633153194),(1771,1040454121818611890),(1772,127005942538418),(1773,69823878640316744065187990),(1774,127006546411689),(1775,126454441320478),(1776,1022419932166848682),(1777,7969822201690503454870),(1778,810742502202212376),(1779,1004403333560213654),(1780,1008909131271159904),(1781,9076626847213997572243),(1782,1139516821147631786),(1783,11811512359),(1784,14966013982),(1785,963853886832238615),(1786,1008905284121591904),(1787,66498447197157976790171792),(1788,7896044219949998620695),(1789,963870386016215063),(1790,1008885483583037465),(1791,55314186107630342338822174),(1792,1035926881885814886),(1793,1139516820946329760),(1794,11437373169657520111647),(1795,869298093987979409),(1796,8191075032088930541703),(1797,11806208974138932191257),(1798,9298194897145512566875),(1799,1026944424931434649),(1800,1013431426757107798),(1801,8486213926217247629345),(1802,106115489857681),(1803,6936818046562217623722),(1804,8302034746649273950361),(1805,8412728724089436627079),(1806,113643491624268673533354039),(1807,1040453573673099399),(1808,999887088878043281),(1809,135797740019798),(1810,68916778546302146290286732),(1811,11812552843),(1812,122060556427411),(1813,7896057746693142413398),(1814,12282364039),(1815,986404330495336599),(1816,8412728729588270301396),(1817,720663361822548110),(1818,963876434941780054),(1819,74960116241692341310070841),(1820,7969952807728964640904),(1821,7505108121847589904689284564607031),(1822,98967590600816),(1823,13651032017342168522807),(1824,1108012517093335079),(1825,124257498931370),(1826,1950075682826665998),(1827,7084391982656736247872),(1828,1026919682966642856),(1829,106115221364797),(1830,68915893003518413156712602),(1831,69823805015474982675021977),(1832,708177871660773671217211375630),(1833,126453636219014),(1834,106115422879904),(1835,5132066198220639748153957162590360),(1836,626472924587480438006806388888),(1837,864774698855833633),(1838,864774697848676383),(1839,711652310518341665),(1840,69823694168372407342366889),(1841,9335174032858675601589),(1842,1139516820207952017),(1843,626466575771405937512113602728),(1844,7895891089862395871265),(1845,810742502202146832),(1846,1932094273827299350),(1847,1666466558409105458),(1848,1004401684494221398),(1849,138553431392342),(1850,122608029450298),(1851,9298275989428407902297),(1852,12618117932005862924313),(1853,9298122867041077305433),(1854,7121253957702868148336),(1855,106115422855195),(1856,136902151053457),(1857,711652313672720417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e2742c5231001 0x3e60d881b709d2 0xb7e10582df07cd 0x20ea274c6811821) (w 0x2f7a743c3c9078a 0x26b44794bdf879a 0x312a745cc171d13 0x22d446e88411132)) (q (w 0x23844fb88b69897 0x1c0610587009d1b 0x36c2728ce511175 0xb7a6d8c3c907ca) (w 0x5c445d42df8792 0x302428a4e8f90fa 0x1f4610587d09d23 0x3a4e09681350451))) (q (q (w 0x3a4274ac0e90a2d 0x2632748c41b1932 0x34b42c584171c5e 0x32645df8c09123a) (w 0x105e21d85f10836 0x35b248ec5f11d21 0x6d2604c2370d02 0x33e44864d6d8746)) (q (w 0x24363f389150fca 0x369a67cc41b0a29 0x2f1a6d3c00d0012 0xf2c31e86730796) (w 0x1f845488d0e978f 0x4645694d0f83ca 0x282c68a8d4495a7 0x6043f74e2f8cfa)))) (q (q (q (w 0x3a5e11286329d23 0x22a274cc45b1735 0x21b274dc8030a46 0x2d7274ec7f30a46) (w 0x19143c24e9f825e 0x30c22180489d43 0x9f46ca4ea3817a 0x2c601380b09b2b)) (q (w 0x30d26bbc09f1aed 0x4846444c358cf2 0x295e18e8a569913 0x39f2653c185194d) (w 0x1c0400c4e7d85c2 0x254e33f89528e03 0x360252ac5b514a9 0x16f46334d819196))) (q (q (w 0x38662d88e1898cf 0x38ca10bc5af042d 0x8ec5e34e3383e2 0x2ade0f98ab6978f) (w 0x3c26b1c02d1ac5 0x8dc3a940f18476 0x6be1b981ae8ea7 0x2d9a3cac5e50f29)) (q (w 0x8142c04b67840a 0x34fe1b48d3e8b03 0xb3a730c3691cc1 0x16e448e42cf8b5e) (w 0x34565058d14923b 0x105a70dc3ff1c35 0x16ec4b444178b72 0x3a960fa8aee92d3))))) (q (q (q (q (w 0x256255dc2031575 0x7d407849598d02 0x19a6340866881e3 0x398269fc2371a7d) (w 0x19fc48e4e61846e 0x105e33f8416923b 0x18b41cd85ed0f35 0x4a41124a099412)) (q (w 0x127c4864ea7825e 0x3aa611383a0921b 0x399a153c2a714fd 0x7ac3f94e678f36) (w 0xd6c7014eab8faa 0x3ab632288c09c07 0x306c34585f50cb5 0x1f1c3ae87cb11fa))) (q (q (w 0x230a757c4b90f82 0x2adc41f4eb18c8a 0xcb6196839a9d67 0x174a75ac12f1989) (w 0x1fea22fc59d08be 0x3ade40b87dd03ba 0x175a75cc3c51be9 0x29c4494ebb95ba)) (q (w 0x3af61588d7a814f 0x205c40c89f71049 0x172c4868e8c9d7f 0x23f44d5877b1b16) (w 0x3afa486c6f30dde 0x22d2486c90d0386 0x1a2c32e87bd0be6 0x23f43d28e510cca)))) (q (q (q (w 0xe2439587290dee 0x3ec6fc833305ca 0x34ec1d18af1121a 0x1a2e32288da8be7) (w 0x2e4c2f987bd91be 0xa3c103820b03ea 0xb0c15f80790502 0xd841f481db0492)) (q (w 0x9244ef45f3946e 0xb6410785f291b7 0xbcc11345f396b2 0x37e675688c2921b) (w 0x28226d1c6811b45 0x19146254a09851e 0x200c0828e8c9ca3 0x76c0fa8e511042))) (q (q (w 0x37e4578caf11a76 0x21b429088709d1b 0x2e4c56d8e8c9d7f 0x2e4c5784adb946e) (w 0xd8c6fc8af1946e 0x2b6e1078b5915b6 0x37d2746c0e10271 0x81c1e283c915e2)) (q (w 0x83c56d85f316b2 0x36143228e3c8be7 0xb5416c83d506b6 0x17741ad83ea95b7) (w 0xb646d185e91b42 0x19146c04af185aa 0x2b6c1f583c51c7a 0x2b6e57882d505b2)))))) (q (q (q (q (q (w 0x368c32288cb1981 0xf241b08d5f1c7a 0x2b6c55983ed07de 0x36222f9c5f315b7) (w 0xf244db4af1812e 0x17ce4ad85f2936f 0x21da5f3c49f17cd 0x23726afc8790c8a)) (q (w 0x36164708d818c8a 0xfa2068c23701a1 0x1eca6c4c3c905aa 0x19147004ec18af2) (w 0x19144db8e009d87 0x247413884169d8b 0x2f5a20bcbbf1646 0xd84068491d86b6))) (q (q (w 0x282416c88da97af 0x17cc51b83b9178e 0x282657c85f291b7 0x38046fa86150fc1) (w 0x379471e8d871982 0xd6c19e85f3178e 0x80c0ed836106c6 0x7fe50483e503fe)) (q (w 0x26e41f2cec31c79 0x28241ad836103fe 0x14846fa41ff8be6 0x295230ac8371b0e) (w 0x1be445a81c300f2 0x2b643c381710816 0x2454082893115c2 0x200440f88c10fc6)))) (q (q (q (w 0x22da3f0c645114e 0x2ba40e181670e26 0x282608288cf159e 0x2b6625985731231) (w 0x370c27985c7116e 0x1bcc37789ab0ef6 0x200c3f281051412 0x237c45488c31042)) (q (w 0x236c6af8bdf0fc2 0x34ec2f981db03fe 0xd6c1b083e483ff 0x81c2f98bc703fe) (w 0x22a429088c283ff 0x83c0ff48db91be 0x282675f887a83ff 0xf92574c2d907dd))) (q (q (w 0x7fc70189b91a6e 0x7fe5ac895b0be6 0x354a2f9c1e51585 0xe6a5efc13901be) (w 0x369475fc335056e 0x3abe757829c9d8f 0x3a8a764c2251af5 0x2042152c2c1054a)) (q (w 0x1f5a751ce5d1cbe 0x19144464ecb83d6 0x7bc6774ecd9116 0xa3c64e4cd199a2) (w 0x37545a84cef946e 0x2d4651b8cef051e 0x35ec677c2b118c9 0x28dc5a8828f0c5a))))) (q (q (q (q (w 0x22dc1d48eae96a3 0x394447088d91b52 0x34ec6af8ecd1726 0x7fc00c8a370b7e) (w 0x7b43f94e5196a2 0x19144004eaf90d2 0x396c76681ed1d9f 0x39464ad81ff1ca2)) (q (w 0x18bc24782ad141d 0xa4422d80970582 0x47c66881d69da3 0x294c64e4ed383b6) (w 0x115c62588a6993b 0x28dc322828f0c66 0x3b4a625c6bb0d06 0x76c0f38ddf13b2))) (q (q (w 0x7fc7668e511896 0x32761468c9c9897 0x18b46bd8cef0f11 0x312c64ecc9d051e) (w 0x1a0c4534c4b946e 0x327429086450d76 0x22d2625ca371896 0x1ecc2b985791c52)) (q (w 0x191476888dd1d42 0x33be6b28ed2993b 0x2dce2bc8b730539 0x394622b8b4b092d) (w 0x76c0f38d651041 0x1e2472888b716e6 0x23846d483a91da2 0x28dc6af8ecd193a)))) (q (q (q (w 0x2e3a64ec1ff1896 0x62750c33b01d2 0x3274769c52112b6 0x3362625cc4b03fe) (w 0x373a64ec39f0782 0xa2466c4dcf840a 0x6047234289993a 0xe741798224993b)) (q (w 0x49c25b4cd9873e 0x37fe08f8dfe896f 0x15b425985731635 0x3b2c3fa4b1b8ae2) (w 0x6d41e7800e9c8f 0x10c0228b6f07a2 0x37fc0e94ed581de 0x144276bc7ef0ef2))) (q (q (w 0x148400c8ed98d06 0x31845ed4edb8a32 0x1bbc24d87330e92 0x12c25edc1bf15c2) (w 0x23a4035863b016a 0x18bc04b82c1091e 0x18be2df829108b6 0x19c5d74edd9896)) (q (w 0x3b7676e806780ca 0xe8276fc2050361 0x2f6a770c28f05e6 0x5c43e285770aea) (w 0x1afc2268457116a 0x1f8440f83570122 0x3ec08c81291002 0x232444c88410b7e))))))) (q (q (q (q (q (q (w 0x1dec59847c58c8a 0x158c20587690922 0x1d5635f844d0eaa 0x239449b89110be5) (w 0x5c44ff875500f2 0x125a3f0c645116a 0x207c3f084570b32 0x222c00c87c513ca)) (q (w 0x1f167708d5f0c8a 0x1dfc39d88fd17b1 0x193c42148e58f0e 0x210e47285cb0ca6) (w 0x3b84769895b0f89 0x3b7462581ff1ca6 0x3b740c08e528f8b 0x1f8440f48e58f8a))) (q (q (w 0x39c06f8edb02f2 0x21dc44587c51ca6 0x3b744728645114e 0x166448c47e183fe) (w 0x1f1472980e70fc2 0x210a3f0cc4b1dba 0x1f844d18937867a 0x239476d86451116)) (q (w 0x394c07280df01ce 0x1f163e28edd03fe 0x1f8644581e7103d 0x20c40f381ed1dad) (w 0x3362472c1db0c5e 0x19143f049a38786 0x7fc4728c211663 0x23963e281db1896)))) (q (q (q (w 0x28f60af8a3d02b5 0x76c3228d650f09 0x23963e288e500ce 0x6045ecc1e70ef1) (w 0x2f644184bdb993a 0x7fc4728b3097b3 0x4a44f247c58f8a 0x312c317878911cb)) (q (w 0x5e43c44c218f8a 0x30863e28c2102f6 0x32763e28ee10f11 0x13c42e5844d160d) (w 0x27cc4d5877b0ac6 0x24d437886f30dde 0x12e43aa80791da7 0x22dc4ad81711152))) (q (q (w 0x1f1443c8c211042 0x115c2cc856c8eab 0x312c3178c9d0eaa 0x18bc4ad88da8c5f) (w 0x36e2317c7c50b7e 0x19c3174c9d946e 0x146476c88da80cf 0x3b5c0c087549daf)) (q (w 0x1e242df80df01ce 0x1d563e2862f00ce 0x23a42e38079161d 0x115c48c8a6b0ae6) (w 0x37c0738ed70eaa 0x312c2df80670f12 0x1f146108821119e 0x2082033c62f02ce))))) (q (q (q (q (w 0x76c72d81e719de 0x7fc3e2888d00ce 0x39e049894080cf 0x1d22033c0670f79) (w 0xa3c754462f8aee 0x313466c47559dc2 0x2506102815e8f8b 0x582587c30f16d5)) (q (w 0x3a5a5b5c439087a 0x7b43e64c2188ae 0x79c6674c4b83de 0x2f6e0c28bda989b) (w 0x336640e81e71111 0x1cac1ed88470715 0x7dc0eb48478e72 0x115c5da8c6899df))) (q (q (w 0x2b260cc8ac89cb7 0x2ca2754c09f18fd 0x1e32594c00b032a 0x2dfa3c6ca8d19ee) (w 0xe12236c40308da 0x89c5cd833b023e 0x47e119822f0446 0x2c8a546c09517d1)) (q (w 0x106c601850d0452 0x2fa601c8c088a1b 0x4fa50fca1f0d49 0x2ca209fca9909f2) (w 0x114c54c44f988b2 0x15fe52b857e9653 0x2f4a52bc13116b9 0x3b225aec5331352)))) (q (q (q (w 0x10642874bd38462 0x2f4e1148bd29807 0x282a604c1e90021 0x33de11f823906f6) (w 0x10220fec1fd0ba5 0x26c59d4ec9919e 0x375452e4b3b8262 0x11cc3154ed7851e)) (q (w 0x292e52588529db3 0xbe017802b0a29 0x1dac76dc1710abd 0x37f440c4edd91e6) (w 0x37d26fece830ffa 0x79c4414d0f9a1e 0xf141154e83902e 0x3b8e39d8b9e9dc3))) (q (q (w 0x23b2641cc831105 0x16a2705ce0b0206 0x1f7a772c3fd07fe 0x312e62587fd03d2) (w 0x37d2773ce83115d 0x3b846fa4ee99566 0xbd607082f49dd7 0xc1a776c2d10fc5)) (q (w 0x2ab46834eef841e 0xdcc5744aad86ea 0x2a444db8da115d3 0x84c2eb4ef1840e) (w 0x10644994213895e 0x3bc08d815c9de7 0x312c72388849deb 0x76c70a8dfc9c8f)))))) (q (q (q (q (q (w 0x3be61058e149def 0x341a77dca4507bd 0x16ec50c4d0785c2 0x3bf629e85d69433) (w 0x8a277fcd4f0c41 0x2f6c6f44f018302 0x26ce12689b29e07 0x108621082570c21)) (q (w 0x32780c1851e01 0xe8c6634ca7994e 0x175a782c3db058e 0xf7a100c4af0402) (w 0x79c4114f059e0a 0x79c4064f07918a 0x28741c54f0990b6 0x33d40968224943b))) (q (q (w 0x28ba785c6830676 0x31f419d833d05ca 0xac1624a2f84aa 0x3c361798331044e) (w 0x20326e8c02b1ba1 0x36fa2bfcdfb0afe 0x7743eb4dbf806a 0x26b64d684f69e1f)) (q (w 0x3302016c02d04b5 0x2e72788c37506de 0x1a72789c93511d6 0x30269ec35f1a7a) (w 0x4d462240c180e2 0x9cc0684c458b72 0x123431486109e2b 0x1400581389e2f)))) (q (q (q (w 0x133c06a8a309e33 0x13540658a3081ab 0x13562608516899f 0x6fa518c5b919f1) (w 0x32e07e81470196 0x6840ae88e7017d 0x69405f40fd834a 0x33e605a81ba834b)) (q (w 0x3c6e2e981a102b9 0x2cb278ec4730c61 0x6ca100c5d30402 0x18c278fc06d02f6) (w 0x31a2790c4530c76 0x3c5a791c43f0872 0x249278bc2b9056e 0x305c4414f2584a6))) (q (q (w 0x249c04b82269e4f 0xbcc06f83a09e53 0x3cb66e881389e57 0x20c2797c6810c21) (w 0x26c45524f31826a 0x32552cdc30cca 0x370e1468ce914f6 0x26ac1938e4109ed)) (q (w 0x1bb2720c6b90d9a 0x269c27a4f3385ce 0x3cde18886b29e6b 0x3ce635c866d0d3a) (w 0x34e2606cc0d09ed 0x158a79dc6f113e6 0x246be476b8ed6 0x255c2c34d7d801a))))) (q (q (q (q (w 0x41c42949578a4e 0xa641c64f3d8fea 0x29145254299853e 0x168c10685d2853f) (w 0x3cfe06f88309497 0x3d062d181f70ba5 0x3d0e0b8876b1269 0x1a72731c67d1cc5)) (q (w 0x3d1e3368f4599b6 0x3c12705c1df1c15 0xa1c53f4f05851e 0x2d562948b549e93) (w 0xa0a7a5c3cf0635 0x164230844f0e22 0xe2c76d8563052e 0x1e9c369876f071e))) (q (q (w 0xa0e0b886610f52 0x2af2227c2871475 0x77c5674711841e 0x390e1438e429477) (w 0xfa26d5c3611b55 0x2ee435c8dab1d8e 0xedc1358cac9d8f 0x1c441f783eb106e)) (q (w 0x36d2388c6b9041e 0x2a0c3bb4cad88ae 0xb74559477792da 0xb8472a4f4d83b6) (w 0x1c042ab8f4d106e 0x16bc175455783b6 0x22045dd82eb902a 0x5f417547018aae)))) (q (q (q (w 0x155c00c87011102 0x354c1dd8dc285d7 0x73c719811d12da 0x1fe440a817d011a) (w 0xbac45081ed03ce 0x22942ab80191102 0x180444042eb83b6 0x1f6c45081ef1cd2)) (q (w 0x67c010455785d6 0x74c013817d0032 0x155c0ed811d03ae 0xedc61e8afc804f) (w 0x175423a81ff0042 0x22942a78add1c22 0x174a0cfc55703b6 0x67c300c5d71952))) (q (q (w 0x9c40a81e31102 0xbac3ed81db114a 0x2bec48440278aae 0x39246e2470196da) (w 0x8457e83b706e6 0x22045488e350e02 0x1ae42d8881503c6 0xbac3ed88a5004e)) (q (w 0x38242e740278aae 0x7fa380c5b102fa 0x842d88afb97c2 0x155c0ee88150e02) (w 0x1fe40ed81e91102 0x2db617587db004e 0x2db448483611ac5 0x1c040108ca103ae)))))))) (q (q (q (q (q (q (q (w 0x77444088150b62 0x1401387f903d2 0x155c17587db03b6 0x35946b5896c804f) (w 0x6ba380c1db004e 0x20540ee87f9033e 0x155c17587db0e02 0x67e0ed8afb1212)) (q (w 0xe646d880db1985 0x229441b8e491506 0x9cc0cf8021004e 0x6be0ed83ed07d6) (w 0x20540e980f10279 0xdb43fc81dd1506 0x1f6c0ed83eb035e 0x67c010802705d6))) (q (q (w 0x3c60cf8021076e 0x2a0c1398e49073d 0x4f64528afd076e 0x4f401083630e21) (w 0x7743fc8a911c6a 0x1f6c07885b1102a 0x3c6013855705d6 0x27642e7809512d9)) (q (w 0x78c3fc88150b62 0x3c400c888103d2 0xbac3ed8557004e 0x48c4b8402783b6) (w 0x15e42e340f1807e 0xac0188924827b 0x6be1b98afc833f 0xbae34a831506f9)))) (q (q (q (w 0x7021ccc8a516cd 0xefc715455791f6 0x24436c80ce8b9f 0x33e11b80211506) (w 0x8dc36c8a5d0041 0x1c060568e248db3 0x1d22388cd8f0f69 0x14b4295866508ca)) (q (w 0x1b242b985c70b92 0xbf414d81b50762 0x1ccc3bd83db0746 0x280c37886ef138a) (w 0x3ec45581c315ae 0x5940ae833d06f2 0x9c44988351146 0x220412e838710ae))) (q (q (w 0x1e440a8021035e 0x3bc041822e88cb 0x10c06784650fb7 0x22410283991142) (w 0x26ec013884288cb 0x229403985511156 0x6bc44083991142 0x22a423285190042)) (q (w 0x31c3ed870091f7 0x10c10288a511f6 0x1196232808b019e 0x1192380c0ef0365) (w 0x53c13f446585b6 0x110421b824b006e 0x3dc0778409045e 0xde442188aa84ff))))) (q (q (q (q (w 0x229413f8165067a 0x840d78881004e 0x3dc6b683da84ff 0x10fc2a884091376) (w 0x1e1c39d827f11ce 0x125403680731216 0x229416d80c5017a 0xe644508205004e)) (q (w 0x840d788810086 0x22a42328815019e 0x13c17e8bec84ff 0x70c1918325003a) (w 0x2dec3c386f90e3e 0xa6c0da85730b92 0x10de1ef83db0746 0x34c00186c70c5d))) (q (q (w 0xc942e4801d009e 0x25cc0e181bf0646 0x1ccc39c86ef1336 0x14b42958495086e) (w 0x9cc07d88ab018a 0x5940ae833d06f2 0x9c44988351146 0x2284102838710ae)) (q (w 0x2204021825d0732 0x20540678021035e 0x33e13f851908ca 0x33c07b88a51245) (w 0x1024019844a81a7 0x1b40398163045e 0x31405f827304ee 0x33c07b80ef01a6)))) (q (q (q (w 0x2294232827f0a32 0x1b62067c043040a 0x253a067c0cf011a 0x354a069c0210062) (w 0x33c2e780d31506 0x15e438840d38042 0x22ac44f81af915a 0xdc40c480fd0d66)) (q (w 0x146419e8a2d05d6 0x1ddc01e815d02b6 0x290c41b80f501a6 0x228401388a516fa) (w 0x173c1028e150732 0xec207ec021019e 0x1a4414d82690cca 0x1cec47e83df07b6))) (q (q (w 0x171c3da87870efe 0x146419e88ab1102 0x56c17d8d2906da 0x1c4055883702ba) (w 0x6d40d8857308f2 0xe1c01388351146 0x173c1cc88a1040a 0x34c07e8021019e)) (q (w 0x840458a8281a7 0x184661418981fa 0x3bc07a808b12da 0x173c07e818901a6) (w 0xe7a067c021019e 0xb5466340d3876e 0x20da07ec285076a 0x36420c4c3b3076a)))))) (q (q (q (q (q (w 0xafa12ec2b1055a 0xbda016c2c1005a 0x1534109426981d2 0x20da109c22d0b36) (w 0x1a7c3358ce30c3a 0x3c84711869d1e8e 0x154401088a5051e 0x26ec19e88a51e42)) (q (w 0x215c1a287f9068e 0x8b6010828f1102 0x331c11b80cf05c5 0x18d435483a3174a) (w 0x1df44f1863f138a 0x14642a8813d08a6 0x1fe44dd88a5004e 0xa3c4408857068a))) (q (q (w 0x3472067c5790042 0x2e9441b8e430552 0x303c34e869f15be 0x27bc44f88a1019e) (w 0x19144538a3f1822 0x84147822d115a 0x1fe41a389bb067a 0x33e4408857068a)) (q (w 0x1e740168485167d 0x8d45d282a914f2 0x1142116c28f0476 0x95c493427f8b6a) (w 0x31541bcca83055b 0xc8432282e5114e 0xa3c78287331336 0x215c44080cf004e)))) (q (q (q (w 0x30dc51b40cf8042 0xee40c48d7b0733 0x20520c4c0fd051e 0xde43cb44378382) (w 0x3f46bd8a37051e 0x33c0108189051e 0x10fe0cd8b0e86f3 0xe6c5d28d0906f2)) (q (w 0x33c14781890f2e 0x249c4b640cf8042 0x1e0c3cb8c6500be 0xe1c1478925057e) (w 0x62606782430042 0xa3c5d183c31749 0x26cc17143798042 0x1aec1168091090e))) (q (q (w 0x3754533822d946e 0xa3c15f89250312 0x110606782430042 0xafc49281890459) (w 0x840678243051e 0x1214319422d8d72 0x2494147822d0897 0x8b606782430042)) (q (w 0x1ab4632809d12d9 0x2494147862d1ba6 0x299c11686ba88a3 0x84220837908a2) (w 0x82116c0cf0486 0x253c17143798786 0x17c4b682370476 0x6243cb8c65174a))))) (q (q (q (q (w 0x8414782bf124a 0x2052220c0cf0486 0x17c0e0896d0132 0x1e45bb8c5502ce) (w 0x1bbc0678243124a 0x8b44dd8f050e66 0x8401381891102 0x62c21b44518882)) (q (w 0x197221bc02702ce 0x315417283791b1e 0x1e42208451086e 0x22ac0678243124a) (w 0x3c1439987cb0dde 0x624440822d1376 0x6262ed8021004e 0x6246ea83790881))) (q (q (w 0x33c121828f057e 0x1242010c8a90042 0x3302067c08f0b7a 0x324a0c4c3bf0776) (w 0x44c6598a470d12 0x1e944d587710e3e 0x1d22116c4b90eda 0x31da1bcc51b0a3e)) (q (w 0x10de4928c550062 0xfb41f582731c91 0x148c63685ca8883 0x11440fb885a88a3) (w 0x12543f8802103b6 0xcc5208a5510b2 0x75407d8131023a 0x119604f86b913ca)))) (q (q (q (w 0x2cfc3068d4f1a59 0x18a45e484798d72 0x124c01889271482 0x166e04f86b90066) (w 0x189c47484b11529 0x265443386b50c76 0x216c42987f114c6 0x7d40f9819903e2)) (q (w 0x119442c81f70336 0x1ae42cd81d703b6 0x214416182c7124e 0x11940bf809f124a) (w 0x119412b8bc888cb 0x267c30382c488cb 0x2aec42d459b813e 0x1fc417184510b9f))) (q (q (w 0x3ec69a81db0176 0x8453d89e503aa 0x295442c84950cfe 0x267c301862d14ee) (w 0x20a44e6874b058a 0x1ae42cd849308b6 0x173a303c465013e 0x2ec3bd82e31276)) (q (w 0x37c2b181d70ed2 0x20a425c860702ce 0x116c24a885914ee 0x2194010862d089a) (w 0x180c249874b14aa 0x29ec2cd8b3f0cfe 0x1ae44e6899f058a 0x313a2e7c465013e))))))) (q (q (q (q (q (q (w 0x11443f8460788ca 0x18760ed80fb10b2 0x840fb885b18f6 0x27940ea8d350256) (w 0x1ae442f84950c0e 0x173c1488829013e 0x127c431460788ca 0x8430e8bbb0fa6)) (q (w 0x20a40e38d350256 0x216c0bc89e503aa 0x349c23282911052 0x173c04f86b90c0e) (w 0x1ae40fb8928838f 0x173c1488829038e 0x174a0e3c09f08ca 0x313c0e9446582b2))) (q (q (w 0x181e69a81d28b9f 0x5414d83051465 0xf7c065814704ce 0x273a133c1c30292) (w 0x2f92182c499093a 0x10e624784910872 0x26f224cc53916b9 0x17d4330449d8d02)) (q (w 0x1c543a6821f0046 0x5c40b78c5d0d82 0x13cc08581111966 0x87e60d842b0972) (w 0x9546328c9d0f11 0x38f2215c28f04a6 0x92421583bd0782 0x31541ca8d7a8857)))) (q (q (q (w 0x38f4188833714d2 0x10ac12488cf1b4a 0xac41518ccc872b 0x1f12158c255072a) (w 0x1e22158c2b104a6 0xac41cac181030a 0xaa471e42b184a6 0x10ae18882bf19ba)) (q (w 0xcea2fac2b10e09 0x2492196c333065a 0xbcc3c482b1013a 0x10ac196433b8bea) (w 0xa3c158833b0666 0x99e13383da8563 0x350c162808305c5 0xcee47683da865b))) (q (q (w 0xb146e8805f0f11 0x94c1ca442b8562 0xac479583a10856 0x20840f1895c872b) (w 0x32f404987e5111a 0x3c3403c8083058e 0xbb419882c5057e 0x3ec46783a3072a)) (q (w 0x3c32041c2b11e56 0xe5619882c500be 0xac4041839b073e 0x30e46204083851e) (w 0x4b409a87888563 0x17d625c884a8857 0x306c27a8c91102d 0x21ec1a388688c3b))))) (q (q (q (q (w 0x22dc0b888788c5f 0x1a7e72e88848c7f 0x35720ffc67d03fd 0xed470b46c79b32) (w 0xed65dc82d5050a 0x13d436cc9a7148d 0x14a4388c1070e0b 0x1d2e222861e8e2b)) (q (w 0x1d3622d82910c65 0x1e4a0a5c4570295 0x81468d477788d2 0x1e0e22b88e88efb) (w 0x24923c9c67f1461 0x1ed614782c104d6 0x1f6e3598adf1749 0x1ed225bc123096d))) (q (q (w 0x111c54948358122 0x692223c15b02be 0x2ec67c41a58336 0x44c4d68bdc9097) (w 0xac633e82b090af 0x187c1ff84451b99 0x1116176867d0562 0x24346e483311249)) (q (w 0x200230fc32b0cfa 0x23b640f88c103c2 0x206447dc1df0d3d 0xa72484cea30ffa) (w 0x1142485c3dd12f2 0x8342fb493b892a 0x262a2fbcb2d1066 0x3c9c440454b8a96)))) (q (q (q (w 0x25c62348f1c92db 0x230a4bcce7b118d 0x9dc22249959d36 0xac404b89fd057a) (w 0xa34198832b05da 0x307440c42b18c3e 0x267e66c88be857b 0x187a2a5c5af0a95)) (q (w 0xa22198c33113a6 0xcc41c883930e5e 0xcac30f867d1416 0xca422242898562) (w 0x25c39789fd058a 0x1a9c19c428d851a 0xbb433e879b06d2 0xdac6a842b18512))) (q (q (w 0x1e6a194c67d1416 0xbb41dc89d11b56 0x1914465432b876a 0x20c2f48da30663) (w 0xedc1f48ec705b2 0xe4e147862c8723 0xd843cd8da10bda 0xe461da82ed0722)) (q (w 0x1a1c1b28c950561 0x1ae41da832b0722 0xedc75f83e88563 0x233a195c2b10d72) (w 0x111646583918c8a 0x187e2f485eb12b2 0x1b1c53f83e10735 0x187c1b0835b076a)))))) (q (q (q (q (q (w 0x3332158c32b0562 0xc3c19a8dd7056e 0x1ac435c86511a06 0x1b9a195c6b10ce6) (w 0xd8616c824906c2 0xed666083e11781 0xed2195c3cd0655 0x1ae41e583c717ae)) (q (w 0x10ec72943b58bda 0x3c0068da10446 0x22d2328c6b90012 0x207c42088a7043e) (w 0x357c3228657071e 0x1d743e586cf014e 0x1dec3c084950da6 0x171c21d8dcb0f0e))) (q (q (w 0xa04313862516de 0x37446e485991a76 0x18d42f68123026a 0xb1c0ed82fb1b56) (w 0xce40e480fb1a06 0xcac1da82e51c06 0xcd458785730562 0x2aba10fc35b0d72)) (q (w 0x87c5cd8635812e 0x87e1ad86b91bd6 0x22a42cc8761116d 0x87c31a842b11b6) (w 0x380c19c80fb03b6 0x1ae419a8b0f0ae6 0x1aac3d6421f86b6 0xcdc06f80d90636)))) (q (q (q (w 0xc6e35c8b9b05de 0xadc18d82551939 0x340c16e821f04a6 0x17b46d5865106b6) (w 0x18f419582b1076a 0x1e7c45c421f8656 0xc6e2de85b51046 0x247469b89b71b0d)) (q (w 0x34ec566831a8657 0x81c40285b91156 0x1e842bc832b03b6 0x87c47182b110f6) (w 0x34dc48e8ec48637 0x368471e8da303b6 0x76c69b891d136e 0xed635c8bd68657))) (q (q (w 0x2aa40b88acf1ce1 0x14bc2e387870df2 0x3b0a31ac5bd1bca 0x2f042f588cf12b2) (w 0x36842bc863506c6 0xd8e1da882d109e 0xd6c6b7879f1049 0x39cc2e387870df2)) (q (w 0x394a31ac8071cee 0xe3c51b82811b72 0x31f417282ef04a6 0x23cc07d83370672) (w 0x1be41ad86b902e2 0x19462e387870da6 0x195e32885b91029 0xc6c32b85b91a61))))) (q (q (q (q (w 0x195e1ad8d6f1522 0x148432885bd1349 0xd8c54886350cae 0xac410f831b0656) (w 0x16e408288ac8c6b 0x23840b88be715c2 0x82c4038e77104a 0x15e456d8a911ade)) (q (w 0xd8c1ad85590c6a 0xac410f831b0656 0x1fcc73c8e748c6b 0x1dec3ae83631522) (w 0x18d443e85790b8e 0xac410f831b0656 0x19446b7880e8ca3 0xc6c195836306b6))) (q (q (w 0xc6e158821f0c6a 0x18d418d85b91411 0xa1c160431b8562 0x12145d7432b85aa) (w 0xb546c982550576 0x364a15dc31b0656 0xcae16a831b84aa 0xd8e45a8645116d)) (q (w 0xcae15d85b50656 0x350411d86b91a29 0xa8c15f825506ca 0xcae19582d5171a) (w 0x37c444f8c290ff5 0x3ab231ac5b50b72 0xcac16a88c30636 0xc6c1b08eb88637)))) (q (q (q (w 0x5de47981768657 0xe3c14085b91e59 0x2a442da88af02e2 0x20640bb86f112fe) (w 0x37ac17280fb0392 0x37e412a8dd718fa 0xd6c19583eb03b6 0xc6c35c83611bea)) (q (w 0xfa20bbc2b110e2 0x954557432b878a 0x87c15b8d7a8ca3 0xc2c6b38d5b146e) (w 0xce419b8c7d061e 0xd6c0bb831b0d72 0x195e32287c88617 0x195c339c5b51169))) (q (q (w 0x1fca32bc1770576 0x21b424f84511522 0x1a9e43c886f0faa 0x1aae25c85791db9) (w 0x238445b88211152 0x5dc15886a70c8a 0xc2c16e81c901f6 0x1a9e2da85b903b6)) (q (w 0x19b427e815113d1 0x19ca0a8c6b91cc6 0x237448a881f1956 0x195c0a886a710ee) (w 0x5dc15883e305ba 0xc2c0e480fb06b6 0x5461ad832b03b6 0x1f0c11980970ca1))))))))) (q (q (q (q (q (q (q (q (w 0x54412a86b91bd6 0x34b46e5432b86b6 0x284478b46738c42 0x19cc59b86190aaa) (w 0xcc4da8f2f0c52 0x8dc09c8f2d1b92 0xcac6eb830f1bd6 0x19a416e830b0392)) (q (w 0xd6c0a882550d72 0x3b9402d81b88393 0x87c310865100be 0x4d44da8d3d0466) (w 0x7242d9850909fa 0x375c2ee8deb061a 0xc2c0a882550cd2 0x8fc11b81770d72))) (q (q (w 0x332432b415186b6 0xfac18f83190bba 0x8fc1ad815107de 0xca45e041518d72) (w 0x6e60a8831b06ca 0xd9464a83611781 0x20ea0e4c6b90d0e 0x16cc0e482bb076a)) (q (w 0x5440bb831b0562 0xed42da883a8393 0x5dc18d82b10576 0xd840dc415182a2) (w 0xfba0a8c1c902a2 0x41c27a417785ba 0x27c2de89288373 0x266460a8b208393)))) (q (q (q (w 0x35cc3288af0843f 0x4ce04f85bd0266 0x27720ffc6b903fd 0x1242158cded087e) (w 0x1aea15dc49308d2 0x59c0d941ff83fe 0x1a0c27186b28617 0x3b6c32c829c8633)) (q (w 0x27cc4e2838b053b 0x24d40b886f112fe 0x16bc0a8431b8af2 0xa2419c415183fe) (w 0xa2625984f083ff 0xcd2195c23b19c5 0x348a0ffc67d03fe 0x17b4153435b8cf2))) (q (q (w 0xd867228764854f 0x26ca1b2c1231bfd 0x19fc21043b58cf2 0x10fe3418c448843) (w 0x2b4a234c14311f5 0x168c54e44fd86ba 0x16ce0f98f1e8a13 0x11b22eec1f113ad)) (q (w 0x16d427c446d88ee 0x18861fe8ef289f3 0xe4a32bc67d1a79 0x16e4286425d84ba) (w 0x87610e870c8a1b 0x1c52339c5ad1ab1 0xe5c1ca46a7869a 0x3561fa80d4872b))))) (q (q (q (q (w 0x1872100c1f30401 0x366c550439789da 0xa9611a82a48c3b 0x12ac04785bd091d) (w 0x1b3e2de8a8c8d8f 0x1422373c5b11e81 0x1a1c03345098b62 0x188620086208e1b)) (q (w 0x394238ac4011c35 0x19fc28647818b6a 0x1e7e2da8e5a8a1b 0x80224cc53b0931) (w 0xb5c15242018b62 0x87e2d7821e854b 0x2229dc681145d 0x33c23d0c37306da))) (q (q (w 0x2d5c27947ad823a 0xf041de8da08f93 0xf06530880c877b 0xbf414d825f0761) (w 0x406163810084bf 0xa6e54882070881 0xbf64748c13091d 0x399a1d8c20f0ba5)) (q (w 0x3e2436c3b913a2 0x1c5c41140f980b6 0x8646354877902e 0x39ec2bc87fa8433) (w 0x13b42e585c90a46 0x2456757887091f7 0xb0248ecb0f0f35 0x76c0da49299baa)))) (q (q (q (w 0xabe15781b4934b 0x26ce3f9835710f5 0x20424ddc207136d 0x205c407882512ee) (w 0x27465d886ae937b 0x18aa016c2870059 0x2c5a23dc47b08de 0x3c1c447426b84d6)) (q (w 0x275e1e0882293a7 0x2232317c62f10a1 0x26da4ecc8631572 0xd1c5ce49dd83b6) (w 0x27a61d48e0a93c7 0x204441082d10f9d 0xb6c3a249bd937a 0x28c61d18796945f))) (q (q (w 0x37f2519cf290589 0xea44894a439522 0x31dc1488a329227 0x31f46ec82550232) (w 0x298e2298d0494c3 0xa9e31582a70c65 0x2952533c17f1959 0x20c44f28a698066)) (q (w 0x299e533809f193e 0x5fc53384591919 0xe3a533c09f1112 0x12e4173856312fa) (w 0x22041408869151b 0xc409882c5124a 0x2ac45f8844d1062 0x59c0e48a671106)))))) (q (q (q (q (q (w 0x75c099885303aa 0x20c2533c5bd013e 0x724533803302f6 0x16f404f81d703aa) (w 0xc9c4d384f694cf 0x13f43e18b9a934f 0x1e623e1c6b906ba 0xe3a3ccc9250316)) (q (w 0xadc23c49e793ce 0x44c40f42b78c52 0xdbc6454a9390c2 0x5440104a9d85ba) (w 0x2ba465a40198032 0x7e40ae4aa183b6 0xa4419641f9807a 0x15414a821c865b))) (q (q (w 0x208a02ac38b0712 0x37f255cc7eb06ae 0xb6c5544aa19542 0x19144104abb85ae) (w 0x24fa569c81f159b 0x17da49fc3bb1576 0x377a183c307095e 0x1de4410894f04ae)) (q (w 0x24fc3cb8b7d0302 0x292c55f8a96895f 0x12ac33945f78b46 0x12e43db493f9066) (w 0x2bee3228eec95b7 0x174258bc36d07cd 0x19d435845d18b5e 0x7f62d881fc9643)))) (q (q (q (w 0x2cde0b1831302b9 0x3425a0cb41037d 0x23fc4f64b5786ce 0x1b34378897f148e) (w 0x297c64948ff8de6 0x297e3d1897f13da 0xf341c04b5d8de2 0xd144414b6d82a2)) (q (w 0x78c3e94b8d8ff6 0x78c3ee4bb190a6 0x38c2644bb99106 0x2f86695885897af) (w 0x2baa128c25103fd 0x14a43f54aeb8b46 0x1a0437f4be59046 0xc5479b46ff86d6))) (q (q (w 0x2e0e6f38b8297cf 0x13ca5f6c36f19f5 0x2f463ae899b17a2 0x304e42d86ed1031) (w 0x2d8e5b18f230811 0x24be03c892f10d1 0x1c7c4a388f3064a 0x193c3484c158df2)) (q (w 0x30543c387bb0b96 0x1fd44478853053e 0x11a4447852f111a 0x1fd442981030b7e) (w 0xc94523892e8c9f 0x40c37c871f128e 0x349c04887d6925f 0x172c24a888d1262))))) (q (q (q (q (w 0x193c441892f0f0e 0xa7c429888f0a5e 0x193e3fa85bf08d2 0x133a497c0791861) (w 0x293c1c64c158862 0x5445f187f0949f 0x9f613e844897c7 0x22343f281e31041)) (q (w 0x2ec65d8880c8893 0x30a625c822d1db5 0x106c61cc45b0905 0x31ec441450d8a1a) (w 0x19946494c3d82ce 0x193e32788109883 0x3116043811d03a1 0x5fc2db8e0915dd))) (q (q (w 0x18a449d848c8b6f 0x414766841f0c22 0x39243e187f51212 0x94c49382c314e2) (w 0x16d440888851106 0x222435c85bd0b5e 0x31ea49dc08b02a2 0x30f45704aef82ce)) (q (w 0x1fd4484852308a2 0x6f444480fb0246 0x2e3a61ec151110a 0x3b343408259129e) (w 0x124424a84ab187a 0x544418893b0116 0x30f620f8ecc84b3 0x544440883104b2)))) (q (q (q (w 0x124405b8d2e84b3 0x9644088eb5187a 0x2204418893b0116 0x3ad448440b782a2) (w 0x2cba12cc15103b6 0x158a49dc4ab041a 0x30f625c8b2f82e2 0x36341714c5d889a)) (q (w 0x249c143809d0586 0x31b60a8883104a6 0x3b32645c15105c5 0x31b464582731bb2) (w 0x249c143809d0586 0x31b60a8883104a6 0x20c4645c09d1e49 0x2de0a880b718da))) (q (q (w 0x57258fc681163d 0x26a448e4c6d89b2 0x22c46ce88a2923b 0x13c22f3c5e70bc2) (w 0x1c5c3f448a38a42 0x32d238bc7dd0fce 0x1fa60a881db1d6a 0x174a5dccbb9102d)) (q (w 0x208a619c2cf1866 0x22ac45c88051b5e 0x2ffe3408bfe992b 0x94c67283290011) (w 0x322c33e8f15013a 0xca604e82530586 0xd7c19a830f0d35 0xc3e129867d0652))))))) (q (q (q (q (q (q (w 0x327605d80b50361 0x18a432b8b1f0e95 0x5441718c9d091a 0x8dc04e82c3124e) (w 0xcd41868dbf063e 0x339433e825306be 0x94c6df8a55032e 0xca41af8d71013a)) (q (w 0x322c00280070cfa 0x28ec401430d861e 0x27ba187c8210c7e 0x1c67543298cfa) (w 0x20947478ace891b 0x16d4584474b900e 0xdc05c8490924f 0x10fc09a841d141a))) (q (q (w 0x94c161830d0b72 0x122a05cc329013a 0x16e449989230eee 0x267c01e808b083a) (w 0x16e40ed81511d3e 0xc360918683140a 0x212a194c35d19a5 0x248c07b815d09c2)) (q (w 0x2edc03882a9017e 0x3dc20a85528917 0x93c0788bab006e 0x267c194848b0012) (w 0x22c01e830d1d6a 0x2e40a881db0fd2 0x11dc0db408b8246 0x31b2078c075056a)))) (q (q (q (w 0x22c12c41b789be 0x93e22d8c488117 0x96607180df1959 0xab2109c5af0425) (w 0x8dc39342b5851e 0x102c03c8856861b 0x182c13d843a8653 0xf6432a86a4882b)) (q (w 0x10ee091848c87b3 0x2d0a23bc41b0c1d 0x122e0e28d3900fa 0x174a270cebd0c59) (w 0x258a2a9c5d517ea 0x742307c64d0ca6 0x4232ac17b0102 0x4ac0988c8903d6))) (q (q (w 0x1dde15d84088e4f 0x1dda3f4c1f30ca9 0x32ba3bbc41b1932 0x3a14460493383ea) (w 0x7dc2d881d492c7 0x28363b7855c940b 0x75a51dc5bb190d 0x2c262dd813103ea)) (q (w 0x24a258fc1f51475 0x24fa494c28f146e 0x37546c8493f841a 0x1102270c28f09c2) (w 0xc4c0d8422b8456 0x26e04d8b088883 0x592052c0a50291 0x14bc4214b43835a))))) (q (q (q (q (w 0x124c31484789757 0x95c1568a130d76 0xc9223cc09d083e 0x2b7c34d4a13869a) (w 0x2fd635c828f19b6 0x2b7a0dcc5290371 0x8542a94c49851e 0x10e42eb4c6d8b5e)) (q (w 0x19f419b4c878b5e 0x112c1604c9f86d6 0x3286184849c8897 0x32ae12982550e19) (w 0x115c20e809d0925 0x2ac45688632883b 0x13d45fd85ca95a3 0x1bcc37789ab0ef6))) (q (q (w 0x9de13b8c0497f7 0x253a602c4a317d5 0xaa46f0494f84ae 0x85610a8eba997b) (w 0xafc6ec8cbd0735 0xbcc5194cbd84aa 0x20c2661c28f04aa 0x32f406f8dd114a6)) (q (w 0xa3c661849d18aa 0x17c79f4a5382a2 0x27f404b8830997b 0x12e47a14cc382a2) (w 0x1f5c0ee82591106 0x1e42e282d7089a 0x5c41b04cc79022 0x32b41b0c88312da)))) (q (q (q (w 0x333c1af888f0a52 0x204444087f5198e 0x4a4071812d0232 0x337403c8cbd1986) (w 0x21a412a89fd057e 0x3ec6ec815114a6 0x9644184129893a 0x54424e81290522)) (q (w 0x148c4f78884997b 0x54444086811987 0x294c4348cbd06c2 0x204412a8f0b01f6) (w 0x20c408c87f51d4e 0x54424e81290522 0x26944794cbd80f2 0x1d9458c86f90ae6))) (q (q (w 0x2044441896d02e2 0x31ec44087f50a52 0x29fc1af831f111e 0x36465e82c304e6) (w 0x20c475380df0232 0x4a414382911e16 0x21a412a86811112 0x127407d815114a6)) (q (w 0x33d405b40d99bb2 0x36606c8005000e 0x132c2b7858f08d1 0x353403c840b1106) (w 0x176c31482c3136a 0xe4135827b19ba 0x3a40708d45070a 0x1a040a882ef01ca)))))) (q (q (q (q (q (w 0x3641728a5304aa 0x2da01cc1050286 0x6f401c8b8f1e32 0x220452982550d02) (w 0xe6343814302a2 0x31dc08f80e513c9 0xe44088b331672 0x36412a86810d0e)) (q (w 0xd8201cc15114a6 0x27c6568811020a 0xda46678ce500f2 0xbbc07280e91a8a) (w 0x36443482550d02 0xe44478a531102 0xcb405b403982a2 0xe417c82370476))) (q (q (w 0x54452980d904aa 0x54444086811986 0x47e25c82828073 0x27c65688111106) (w 0xdac20a89fd0bb6 0x3940748d451c92 0x21a412a888905de 0x294c78a80d905ca)) (q (w 0x2982094c1510d02 0x36409482f906ba 0xe43fa843b1102 0x4a6340815114a6) (w 0xafc18483671e91 0xe43fa81290cd2 0x54406c82551112 0x37241968c768073)))) (q (q (q (w 0x1e6c1778309171e 0x36412a86811112 0x3a52094c15114a6 0x8ec6a282f905ea) (w 0x36412a89fd0252 0x4a63408a531e2a 0x39241778f31171d 0x222478a81290522)) (q (w 0x294c12a868102a2 0x3a8428b412981b2 0xe4094866905ea 0x9543408a5301b2) (w 0x36607c81d48073 0x3b3a07cc0391d99 0x1ffc54c8453131a 0x14cc3ff89991006))) (q (q (w 0x191428688008253 0x4a42d6800504d7 0x3224677427b9006 0x9ee04f85ad04f6) (w 0xbd6401867f1d9d 0xbe60ed85a30ba5 0x176c3fd82e70505 0x108420e84b30fe2)) (q (w 0x9ac4008b0516ea 0x200c09485ad0c8a 0x1fcc17a827b0fd6 0xea45b48b9c84f7) (w 0xcb63228802863f 0x9ac017819f1779 0x200c17a827b0ffe 0x7fa135c5ad0252))))) (q (q (q (q (w 0xadc35d427b84aa 0x191440080cf0926 0xc401982c51006 0x75c06f87ef1a1a) (w 0x16f46b58e21011a 0x170c277855e856f 0x15d42bb89ce85eb 0x1ff415b8e5e86c3)) (q (w 0x1fba15bc1db1896 0xe1655b8a571476 0x5f60be83c30d25 0x129415d80730051) (w 0x102420880ce8053 0x115c54740cf9246 0x200c32288010122 0x3a9404a87ee8843))) (q (q (w 0x10846fe85b713e2 0x10860ed82b70fea 0x3a043e88ee11bc9 0x132e60b87fa88d3) (w 0x2a1c1dc819b0f2d 0xb644368d0b09df 0x143616c886d1892 0xfa40a8828f1b89)) (q (w 0xcaa286c3b90a1a 0xa160a8850d050a 0x218a195c6790c15 0x362a286c803020e) (w 0x34422b7c7fd020e 0x40c13545b78bde 0x1fbe47f81be8d27 0x21b652f85731db9)))) (q (q (q (w 0x143a47fc57314bd 0x37ca289c5130d72 0x6143c546938d26 0x208a4d2c7bd055a) (w 0x26d603c809f0386 0xb1c03c8a3112b9 0xafc680888f03c6 0x2743c588d30302)) (q (w 0x1f9c04f88230e5e 0x22aa4f8ca7b0122 0xe8408980e90a2e 0x3ec3de8c7d10ca) (w 0x27c4118cdd13e2 0x29ec04e878b0302 0x298c48149f18e5e 0x40c455880502c2))) (q (q (w 0x28c606d88d30226 0x76c0ee815b1009 0xc9c38e86f7136a 0xb9463b80db1462) (w 0x27c4118cdd0742 0x9bc12180910fce 0x1e2c0c0824d146e 0x21943978a7b013a)) (q (w 0x361a1d0c9f10492 0x6046328c63077e 0x27411849b58742 0x361c1548a791c4e) (w 0x26d41d08c63073e 0xe7c4da89a4873f 0x1a7a1d0c28f073f 0x3cf234fc1db136e)))))))) (q (q (q (q (q (q (q (w 0x1fd24d2c107056e 0x352c6bc49b5856e 0x2774740846903c2 0x11a62df81db1bfa) (w 0xb5c16d8c4d1575 0xb6c16b8d7c93e3 0x1f8c0f1888a9463 0x20944a2880e94a7)) (q (w 0xc3c44649459022 0x6ec23a8df6861f 0x1f32189c3130622 0x1faa3e7c7cf03be) (w 0x1f3e3e781e903c6 0x314a52fc5db1c81 0x3c12531c23b0f3a 0xe2a53fc6ef0e66))) (q (q (w 0x1521c5c1710752 0x15613282e7067e 0x174a132cb890fad 0xa541ee4a878b5e) (w 0x36842f5860a9577 0x10223cdc6b90f36 0xa9c2298ec90662 0x2c160f68eca8663)) (q (w 0x16f40ed817903a5 0x2cce04f89529633 0x1a0c59cc5bb0d75 0x2dd604c892496d3) (w 0x319c53b80bb05c5 0xd41258a5d0726 0x75c59c85df16ea 0x92e2dd80990262)))) (q (q (q (w 0x177c76b894b09dd 0x29741f18b390736 0x75c5b4824b051e 0x16ec67980990262) (w 0x8a46f684e08497 0xa3c0c5818f044e 0x3f41cc8da0844f 0x89e147822718c6)) (q (w 0x3aa21ccc12b13c9 0xf8e0c5824b031e 0xf8c1cc824b1d51 0xf8c0738b708497) (w 0x24c4e540e78496 0x5ec4f0424b800a 0x22bc29088b88733 0x13be3208d1287c7))) (q (q (w 0x199a2efc1ed056d 0x295c75944ef89de 0x173e69a85ce8c83 0x144a2fac5f5159d) (w 0x26e41be45138ace 0xa1443345678cce 0x3a045fb8e0693c3 0x7840f6880d10a6)) (q (w 0xb6c04682c29673 0x1f446374b69849a 0x2e261e683eb16eb 0x214c3e983cd1df1) (w 0x216a626c1ed03d6 0x31363f88c4d0b46 0x30bc1f583c71aa9 0x159a1e3ce6518de))))) (q (q (q (q (w 0x2be4548837706e6 0x7940f7880d10a6 0x168c42d8c4d03b6 0x1df407788288acf) (w 0x2adc69a4c2f8caa 0x217c5b78c2f18ef 0x4740d0877c985f 0x217c5b78c2f188a)) (q (w 0x311404381a48343 0x2fc0368d34985f 0x2043034cbd83a2 0x239c6178c4f197a) (w 0x217c5b780450342 0x2e2442941a18b7a 0x1f4c0d086079e12 0x76c62685a30ace))) (q (q (w 0x84c0ed86068343 0x1c04414456790be 0x2b40408087189e 0x337c62740ad83aa) (w 0xbaa056c0ad0c0f 0x7e40ad86b304e6 0x313c0ce81a31a6a 0x31405f8cbd00da)) (q (w 0x173a056c0ad078e 0x2b60568081010e 0x313c1e88d490ccd 0x34d20d1c03d0086) (w 0x35240e78a311b7a 0x2edc33341cf811a 0x334a0fcc85f1462 0x73451781f917ce)))) (q (q (q (w 0x2b404681cf189e 0x6840ed85670346 0x13346aa40ad90be 0x68e1e68af91c0e) (w 0x216c2d781591495 0x6840d1885303da 0x1aca0d1c0ad0fe2 0x16bc41983cd0bee)) (q (w 0x7840ef885b10a6 0x2b43f881a3101a 0x2b60d081db10be 0x16bc56e815719d9) (w 0x1fc442d8a8707d6 0x2ec40ee81e5079a 0x6840ed885f101a 0x2db20d1c0ad0fa6))) (q (q (w 0x33b434a831502ae 0x7361e683b10d66 0x2f8c548867509dd 0xff413983cd0fe2) (w 0x16bc0e641cf8806 0x76c0e781eb10b6 0x2be405687d30342 0x7360d183cd17e6)) (q (w 0x2afc1d88a970d65 0x31ba0e7c3cd0b5e 0x216c0f587f11326 0x217c57c81cd039e) (w 0x2b43e981a103b6 0x56437341a18346 0x68442981ef10b6 0x2b605687d30346)))))) (q (q (q (q (q (w 0x68642d815903f9 0x17620d1c0951a69 0x35520e6cadd1686 0x34d478488531522) (w 0x214a0e7c1db02b6 0x6746aa8cbd1e12 0x1b40e681cf01ea 0x217c05f80c500e6)) (q (w 0x311478441cd83b6 0x3bc1f3882910a6 0x1b40ed81ab033a 0x3c241f788528357) (w 0x76c0d5815b1a6a 0x12b205ac0b500da 0x11d405a8add1c72 0x355205ac1db10be))) (q (q (w 0x16cc69a41ab878a 0x212c0d588531e12 0x217c0b2815b11ce 0x181c58141ab83b6) (w 0x3d46aa88531e12 0x2d405e85810356 0x2d60ed885f039a 0x20604080871051)) (q (w 0x37c043c02b1051 0x5640b241ab80be 0x3bc605416583b6 0x199a05ac0b502ca) (w 0x20a20b2c2730622 0x574077819d188a 0x1b40ac81db1a6a 0x6742c08f08833b)))) (q (q (q (w 0x217c0388c6f10a6 0x21c05e419d816a 0x199c1e98273030a 0x6cc0dd80df0622) (w 0x217c183859d1436 0x3c22043c0ad03b6 0x6741ea808718ee 0x6c2043c0b5029e)) (q (w 0x35545fb80bd0356 0x53c0ed836d06e6 0x286c0b280c68357 0x37c18384ad1dbe) (w 0x217c69a88291e12 0x214c043814f03b6 0x21405a819d0356 0x35ac69a414f8056))) (q (q (w 0x53c05f84ad1e12 0x217c0d58853010e 0x21e0ce80b503b6 0x2fc25681d71e11) (w 0x57407b819d10be 0x53e0ac81db010e 0x12b41be8273018d 0x53c0408f09060e)) (q (w 0x67405a885f07aa 0x57407780f7166e 0x2060ac81db010e 0x2044298b750169) (w 0x20a403080f08103 0x6c407b80ef0812 0x3c22030c1db10be 0xa8c5fb8853139a))))) (q (q (q (q (w 0x23c784406180c2 0x3d476f83c510a6 0xf9a030c0610cce 0x3c244298bf716ea) (w 0x1140ed8061189e 0x2ac0578043007a 0x11642f85810102 0x752030c85f0b01)) (q (w 0x2fdc4298f09189e 0x204021803d03b6 0x34d2021c061008a 0x313c0e8814d1b9e) (w 0x114040803d03b6 0x54c1f540458086 0x1840228f0910a6 0x21e040804303b6))) (q (q (w 0x214c0ac8b7502bd 0x21c03080451e12 0x35541f3408783b6 0x21c0ed80f502aa) (w 0x10c0228f0910a6 0x56a021c08100c2 0x17343df82751a6a 0x794232885a808b)) (q (w 0xfac5fb8045101a 0x11602187d303b6 0x20340f28dc710b5 0x6ec155807517e6) (w 0x217c0228c6f0792 0x11602187d303b6 0x214c5d881ef0341 0x11602187d3008a)))) (q (q (q (w 0x216c59684a71c31 0x217c4298bb103de 0x18602280430fa6 0x20340ae81a31d49) (w 0x12c40f284431dca 0x11c405681db10b6 0x32a43e9885f11ce 0x184022804310be)) (q (w 0x2062d0821480eb 0x98c62789c91051 0x20342ee81db010f 0x1d4040885b03ca) (w 0x10c3e9885f008a 0x2664585404580c2 0x18602280f710be 0x266403089611659))) (q (q (w 0x11407b81db10be 0x794043880c80c3 0x114077806110b6 0x10e0ed80430fa6) (w 0x2a444db8ae90ccd 0x16f42d78f0910a6 0x1802021c04303b6 0x5642d781db10be)) (q (w 0x19145b48860808b 0x355459c838117ee 0x78440681eb0fa6 0x216c0f6885303b6) (w 0x218c02187f1008a 0x20341e28bf280c3 0x1fc40f681e110a6 0x1f4a03ac0610086))))))) (q (q (q (q (q (w 0x77c0f4880d0402 0x216c0ac8ab310a6 0x1fc40ed885f00ea 0x802030c0610086) (w 0x20343e9885b02b2 0x217c0ef81e903da 0x1f4a03ac0430fe2 0x11442d81eb05ba)) (q (w 0x1fc4030807510a6 0x8345ca40458086 0x18642f85af02b2 0x1d63da87670f2d) (w 0x2064c58abf09c5 0x1aca043c0451015 0x20610783cd0102 0x2ae1078d570761))) (q (q (w 0x2cb42d084a70ce5 0x23a2055c20f0156 0x1ccc03c876918e6 0x1e5c42880871e26) (w 0x175c0fb81a9101a 0x219c2538cb910b2 0x15cc2d18b2d0b1e 0x5642d7804510be)) (q (w 0x15fa043c29f10a6 0x2f82057c0fb0f26 0x59c03c807518f6 0x1bbc05781bf1406) (w 0x191477d88610e66 0x7dc431880d05a2 0xec42e98853053e 0x1843e9804510be)))) (q (q (q (w 0x175a030c1590b5e 0x2cb404384a7041e 0x16bc42f815900c2 0x18041048b3f00c3) (w 0x16bc5e4815910be 0x21e32686a480eb 0x16bc1078c331ddd 0x154c7078600816b)) (q (w 0x16bc42f80610412 0x1ad431d8adc80c3 0x83c1e683b10702 0x1ada078c5a30b5e) (w 0x18dc354414d8b46 0x54e1e78c2c829f 0x3a0aaca431969 0x596223836d06e6))) (q (q (w 0x6761b683730019 0x68641f81e50021 0x2aa20d1c125107d 0x26dc77b81ab95d2) (w 0x76c70a815503b6 0xf3477b41cd879a 0x73e0de85a31212 0x2fc40e8c4791d51)) (q (w 0x200420985bd0392 0x1ffc20488030c8a 0x2bca0eac1db0fd6 0x2be41738c17067a) (w 0x208443c88b7132a 0x24c43ee41f9850a 0x1d8c4b98d8b182e 0x806755887083fb))))) (q (w 0x148c69d836f1be9 0x804523871d03fa 0xfb41f58273067a 0x76c0fc89b71c2a) (w 0x2b40838285079a 0x169c0ea802702a2 0x73c2d185a50b32 0x15b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222849156487367540645478612998),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,14362820694),(16,14362787926),(17,103375185313602399407587400),(19,14362001441),(20,8191277694621783826574),(22,1035927981665919144),(23,9076798002144061022343),(28,15503646784),(29,45199106531676837930013731261190864902),(32,65289410570967669760229511),(33,100065826226209),(34,12214255649),(42,777456570215056156365320282161),(48,136354542829622),(51,9150621010532305518689),(58,15100985398),(63,130307631538349),(64,5132063716900431918662114715639960),(65,12550856816),(67,14020088509751938744369),(69,123157584338977),(77,118210453299335),(82,5679292590952196048860084468629521),(83,188030850195478),(84,3288653839),(85,1026944424998527169),(86,9335047914475379425313),(87,8523368639639487447063),(88,114910240563337),(89,19647258443769187041280026),(90,136904500322497),(91,963870935370252352),(92,16711606407),(96,7674638263315078430856),(101,708186330525489717430808944659),(103,8412683688093364248721),(104,1107987775264055465),(105,106115422830746),(106,2028471242300489109506482273075206),(107,40877493286866794838342464823359701023),(108,4503160451873007694018565123489931),(115,14429937823),(120,76473708702630278289866932),(124,12886401088),(126,12953542829),(128,11140472847),(135,10738720922),(143,3615971713845878472735),(148,1013429227599626264),(153,12282224791),(157,963870386419859607),(158,12987070831177367224352),(159,9113718516837315715287),(165,125359493963915),(166,1139544861982859452),(167,14020088496555383291949),(168,1581239),(169,139104932823221),(170,1008905832937685025),(172,14564114486),(178,37887480797530382442554372996218388627),(185,122407096840672632358789126),(187,106115221422225),(190,1139532764066087071),(196,1026924631440097448),(203,981886983952621703),(206,8412584594056007590027),(207,12550594695),(208,67705232996282978609143839),(209,67707778687504694805348448),(210,8154397714523997978760),(213,58337312398979500560556062),(215,5111697095030620211161146711277600),(219,7859263322892843270280),(220,12618117929805699014681),(227,135801901146166),(228,10738720915),(230,9335061413727039660062),(231,1139532211960422431),(232,1040453570384773258),(234,7822338305141932015640),(253,117570471175457090184601610),(254,71284395073523871631588048679280517142),(255,1121499123901980838),(265,1139536065151049873),(267,123709823656081),(268,37222846517228018106441285650011521162),(270,3689583026114675408906),(271,69521647356566367231918215),(272,1414215499172503607),(273,91819019944070),(274,94018043199622),(275,1022423230835843206),(276,124804368777350),(277,9187505475537887125664),(278,104878779373510317423648799),(279,92918531571846),(280,95117554827398),(281,99515601338502),(288,23757373539),(291,1324114368224616454),(293,126456052310155),(295,1933451),(296,9187518983037966016681),(300,14698078355),(301,1035927981128999046),(302,15168135341),(303,307039355139028687716138410018),(305,87971601784967),(306,9150449851753615007760),(307,239478555724302879372056982676053456799775627191435274),(308,116010692018355),(309,123709487775768),(315,1108012515215155369),(317,1121523313359126711),(318,128102769434758),(319,120960977649869),(321,3615971711097099403295),(322,16980123835),(324,1540347076943732806),(326,9298280512273448853643),(332,1414190210337841178),(333,1026926830530420889),(334,63145347823020697107979014712485896223),(335,1116998272919207993),(338,6383294109016499798150),(339,124258371403944),(342,15503540359),(343,623988277804297955955711361172),(344,9334921798841600917665),(346,15503679623),(347,1008889883777048600),(349,122059549622414),(350,9298167939323516395550),(357,123616834470152191827386402),(359,1121521666642124960),(361,277328793864097631546246447120),(367,106115221528721),(378,856683826994317094600625569815),(379,100067639189650),(380,1139534415682797601),(382,8744783633713387356302),(385,14020088496554242416693),(386,117269494288329120636485649),(389,990879888884989979),(390,105565264421008),(391,708167596012793995239099334743),(393,66498631651092863611306128),(395,549711876184927797274559578252),(396,5132063722642645071861871201935512),(397,309514329630048393312789061646),(399,63144820787425168969048615455581233184),(404,60149335686491133622616095),(405,1121523866068074662),(406,10201391128),(408,8486520203983835267240),(413,19647258430245742634549270),(416,123617129618052973334986786),(421,102816283992203),(424,11806479223652350337056),(429,136904701657257),(432,117269494288334069109948482),(433,15436824666),(434,824242854582894622),(444,123314123386405015691821122),(447,8265141265648747413646),(449,1116994424628682904),(450,67103315809226976058810392),(453,94905288935630121780789279),(456,1876071),(457,15839543483),(458,842273747645980823),(459,103371201177208931308200006),(460,122056462221451),(463,136351992594552),(464,16644530296),(470,37781330205425513064038426),(472,1013431976714764481),(474,136904701427881),(478,1139535512979595432),(480,7084369466306188484638),(492,7708107968795989421022639869624376),(497,9150593986729276547159),(498,126455918198952),(508,2069045967748743301938436611784736),(509,14794739153262386675778),(519,1468229558448218118),(522,9150693073077031870630),(523,136354945843415),(526,122060489285767),(528,8265127751547974066200),(529,1035951624051933389),(533,968374535333167216),(534,1414224301640867890),(539,842257802848223370),(540,8412715218239430983822),(541,1107987775196700807),(543,118761685704839),(544,6936809037162395943052),(546,1884389),(547,564567458592767445992035500180),(548,864777999538323489),(549,124259780657322),(551,11611021454),(552,29319808824933322819051542),(554,139103389311181),(559,8302034749397180612748),(564,9187347830307059146785),(566,1067475172176085197),(571,1108013067185873062),(572,15503966343),(573,15168282765),(576,8412728729038447386839),(577,122059348295819),(581,470998317565342842645749523435854686732305),(582,1107987775196676231),(587,999920078253801619),(588,1139534415548588247),(590,127005875388566),(592,15839346861),(599,102814941585438),(603,824242854582894678),(605,27112816739),(613,103371201042062459512487958),(615,16617236399593237087901235419493253126),(616,61479310120979652655408114430147624994),(618,1040451924875460755),(624,16913285307),(628,15503941815),(636,120410886070411),(638,1107986125795041427),(639,106115489988641),(644,139103322112159),(645,9113587888804125139090),(646,819738702582046743),(649,8154433776309922652310),(651,127008023134358),(664,26106183779),(666,1121521666105204940),(669,571983612040409045366091284506),(671,136903829151945),(674,9187505493132153921738),(675,19647258443769736931442730),(676,9187437916593795047574),(677,1139547610225057952),(680,1121521666105114777),(681,8412728729588269842585),(683,19647110820264355939172366),(692,37783396371375504717447200),(693,1013430877135978650),(695,6937138747480824195413878281789495),(703,963870386419859479),(704,1026944424998019217),(708,1013430325970452510),(709,127008090284242),(713,8080633258976679764108),(714,1139536064883155144),(717,9113587888805333164166),(719,1135037412252590240),(731,134702188298408),(738,13557440685),(744,123709823844560),(750,122056462246035),(751,1008889885924794401),(755,203424282624101),(761,12987016787981636984849),(762,36573363742594709521121305),(768,1026944424998535328),(775,37783101264017565484982304),(778,74961665921321318558793817),(782,76171514222282312030781640),(783,1876151),(784,9076798001593365766279),(785,12214657078),(791,9150449853955188408377),(794,10552541996447690915854),(796,9076798001594171072659),(799,981886980864598043),(800,554664240915659590130463809632),(801,138554371571884),(803,26106265702),(807,74960485185573317100970048),(808,127005875093643),(810,8191075032088662122635),(811,1121515066753458342),(819,819754099772031030),(820,127005942538416),(825,8412728725739174199456),(827,138554908508340),(837,136354877866097),(841,1013393482733314071),(843,75264229494205337832972438),(847,8264920551324593168415),(849,11806208971389213605905),(851,4464503917492159569945),(853,309514329630169990502728065046),(862,14351864145614343323654),(863,8486502190684971319430),(864,14499438098204019736582),(865,14315123789751604543522),(866,14942159955973048975366),(867,123708615418001),(868,15089887040847405711394),(869,65289705903524282327285908),(870,3449143),(871,13959946379),(872,1932097572630560800),(873,3547451),(874,37781330205429911982964758),(876,1544767111539646486),(877,138553633112107),(878,19948530483311984024567814),(879,3481873),(883,139103322177695),(884,3514649),(885,3547417),(886,26296202859679909463449626),(887,3383583),(891,3514655),(892,3547423),(893,14499591230488700059682),(894,14647165183078376472610),(895,1121523313090437255),(897,26576027750),(898,26599578080275080573018134),(899,11806461178467179749408),(900,1765467131706925062),(902,8486502173637977514081),(903,123709554950289),(904,26599578080275080573018137),(905,125359023669263),(906,123708548309127),(907,916151800548384049512738865168),(909,1292586425543950368),(911,3547447),(912,2434136759790973803798492227059736),(914,3383611),(915,64985629549024475609833505),(918,13872496542762679066649),(919,11409891467),(920,80273610948675),(925,3547457),(926,3187043),(927,3689727158897085054986),(928,3187015),(929,14647165200672710262850),(930,96768365830279),(931,14942313105852063088706),(932,15052993570294320398402),(933,5801393134317497642352485331558432),(934,1851531),(935,3318087),(937,1135044010798751913),(938,842273745968119942),(939,896308694488260742),(940,9298276025712023183453),(941,1819510327235371014),(942,3383639),(944,29319845736440270485192726),(945,3514711),(948,3383643),(949,1292583126337929242),(951,3514715),(955,609136322985812599293789454438),(956,711649014735487006),(958,7969898747490334834833),(960,138553633497235),(961,122060489171086),(962,1035908187906162790),(964,80273610948720),(965,1116972981198831736),(966,74357350635025433149751443),(969,127008090284182),(970,33853944717761840547381292),(971,12617998490),(972,7342646401888297271434),(973,69823694141348060060778662),(974,13557538989),(975,1026941124987109530),(976,8412584594056007590023),(977,3416435),(978,3449203),(982,999886538786676871),(983,27808651527870649867649038),(985,4612231016111217016920),(986,12550742158),(987,4464634531228745654297),(990,16644882552),(993,1004403334365520010),(994,846779546565034118),(996,42041297796418856933272514776873041942),(997,3383667),(999,711652313672458273),(1000,12953428113),(1005,9335043396581698486442),(1008,8486367051903113371681),(1012,999886538518175883),(1015,477898050077183346066248122390),(1044,819735405792378934),(1046,837768498281513018),(1048,864771402066083904),(1050,12550742161),(1051,963869287847886934),(1053,981883686357368922),(1055,1008886590141939808),(1057,36574175444400737622622240),(1059,8681480432176133911903036615426074),(1061,8117508748120295637137),(1063,1135006073687965820),(1067,26297162157928485549760526),(1078,567633026705406755305683358457672637825046),(1083,916150590515489564037988368414),(1105,12618117935304398225478),(1133,1117015867252408409),(1138,100615985512595),(1139,125359158403281),(1141,2629919),(1142,8486511167094544711713),(1143,9150621011629736509529),(1144,1117015863091658841),(1145,10551947470165694996502),(1146,5801383230797183359292692140400662),(1147,122059549188238),(1148,14899847313),(1149,871585958027008451779867836448),(1150,3449209),(1151,1032518460753602047669952765978),(1152,8264979067335235330075),(1153,1026940026482163865),(1154,26599578134303431016497166),(1155,564568062428483462197262221462),(1156,1008911880251703329),(1157,309520072249192106574746091552),(1158,842273747645841542),(1159,8486484160886587252763),(1160,2892063),(1161,37782916774043986778521632),(1162,8265006138415116664865),(1163,711647912471961630),(1164,14765744338),(1165,106114684551229),(1166,1139531664017686696),(1167,1013431976714305681),(1168,8412715216040072102030),(1169,125358554357905),(1170,12550717582),(1171,14698545287),(1172,138553901670542),(1173,86441553801713007995387935),(1174,94018847850526),(1175,43221164334284717909336089),(1177,999905230819803275),(1178,10551947470165694996494),(1179,55917283778202527154577440),(1180,1008893187613794337),(1181,123709958037649),(1182,1013431975237787790),(1183,1026944424998527121),(1184,7969822186296669536401),(1185,11437526296992653131814),(1186,792357794553666578273781809182),(1187,10551974489564368805902),(1188,2629947),(1189,134702389682331),(1190,309514328670813196232205615135),(1191,127006143553671),(1192,88520954478656),(1193,1040456872677785742),(1194,8117436690526526242970),(1195,20605062413339159549062761540888313881),(1196,127558852821175),(1197,14899929271),(1198,19647258394216945615552526),(1199,103912170848314),(1201,8486511163792654278743),(1202,139100771729562),(1203,15503966423),(1204,968361891486441614),(1205,537320986753730234229943689230),(1206,103371201321342811081539606),(1207,1670904189352116284),(1208,14027432106),(1209,3514721),(1210,12987052816778924843040),(1211,309514329630138468605683433504),(1212,9298167937124090740825),(1213,7017939054247568540749851177074694),(1214,2842939),(1215,3416379),(1216,1292566082363932698),(1217,1008927827263717472),(1218,9298276004824792498293),(1219,539769061058762446553242501160),(1220,1026944424931451089),(1221,1139536065151565984),(1222,127008023118026),(1223,1013431976714674336),(1224,1139536065151107225),(1226,1008923974476628057),(1227,9335065931070697578586),(1228,125359426797777),(1229,3383607),(1230,9150693073077031714958),(1231,1031447472856350753),(1232,2629943),(1233,9334894775043001237638),(1234,554655172754491303161277718551),(1235,26297162157928486757777430),(1236,16980418780),(1237,3449175),(1238,1292580927314640918),(1239,26599578080272879938953242),(1240,3088727),(1241,9150422813657874776121),(1242,1008911879848075288),(1243,12953428128),(1244,139101174341792),(1245,12953428121),(1246,41875103907943642026640147687741325342),(1247,1396148323769171990),(1248,9150593984536427307062),(1249,12654903332112488210463),(1250,3416445),(1251,9150593972441799458873),(1253,1035927979383939206),(1255,14315123807345938333762),(1256,139104597278893),(1257,9150593972440189042721),(1258,6936818046562217599110),(1259,9150449851754554531870),(1260,1116998272918880313),(1261,15101255863),(1262,12953428001),(1263,12550799526),(1264,869297544634531894),(1265,96718677800160054364004384),(1266,10671571094),(1267,17833722122377505911652378),(1268,37781330205429360616488985),(1269,2213875031462281166870),(1270,1414163272303042586),(1271,2015457),(1272,58035080966592741019230241),(1273,3416411),(1274,2842967),(1275,37782510941183411803652118),(1276,1558296054712688666),(1277,1013431975707672735),(1278,127005875323022),(1279,1035947767908458579),(1280,106114214731921),(1281,19647110820264355939139598),(1282,123705729695886),(1283,134702658117778),(1284,9150593984536695742522),(1285,136905708314808),(1286,1932094823784398922),(1287,138554371612844),(1288,123159598211216),(1289,11437526291493953937430),(1290,35062206468091818094813210),(1291,3039553),(1292,118208171557017),(1294,37783396389387154447810586),(1295,37783211994006760236449824),(1296,37783211921949166198521888),(1297,227808473500905415388657041430),(1298,3039543),(1299,999917328333389959),(1300,65289669010057027776749704),(1301,122059079401553),(1302,102816753819802),(1305,98417700552850),(1306,1693419986251063352),(1307,1884387),(1308,1135043456143368222),(1309,118208238706835),(1310,455612715245090992391564951686),(1311,135797739929686),(1312,122059750563975),(1314,1116992773347090489),(1315,1396148323836420118),(1316,1035927981263085710),(1318,19647258443765338347929626),(1319,37783211921946417352228890),(1320,999887088878010503),(1321,8486367044206531452959),(1322,14698463374),(1323,8191322730618527293575),(1324,9529810983),(1325,122059348115591),(1326,12550799502),(1327,8539466438836770384869218417262614),(1328,1040432681274515590),(1329,111063225254061),(1330,1666385743700254775),(1331,105563854987328),(1332,120406657843335),(1333,76472970805842434749710536),(1334,103372308143962049745707030),(1335,564567761230167837053526679699),(1336,100616656527502),(1337,626472319460465326592039141518),(1338,139104060407989),(1339,15906218126),(1340,12684992654),(1341,11409891470),(1342,1139516820744831129),(1343,1292635901755064352),(1344,8264857502583775559738),(1345,963873134997454934),(1346,135800424751254),(1347,123709823844512),(1348,9335174020214291865753),(1349,27808651554922487624187926),(1350,27506272463000450896314394),(1351,127008023068814),(1352,12953493657),(1353,8486322015906839584791),(1354,13960298655),(1356,1026944424662982860),(1357,87971601760395),(1358,1139547607875887249),(1359,1121521666642092236),(1360,1008899235867918369),(1361,1026944424931451080),(1362,37783396384898398025883670),(1363,13872514559909296537625),(1364,810742502202261534),(1365,9335061411529963667552),(1366,9187586552975899041952),(1367,11141234827),(1368,13557612703),(1369,106115020226720),(1370,9298280544712330510548),(1371,122056462180491),(1372,9150296712868308394014),(1373,11806208974138261200928),(1374,106115221528736),(1375,1013431976714641568),(1376,139104060383445),(1377,12987016787981636993041),(1378,999887088878010507),(1379,15101149329),(1380,9335151503315867803803),(1381,1121531563521802409),(1382,10604044318),(1383,10551929440923711389721),(1384,111062084280479),(1385,15436333086),(1386,75264709082526907604025494),(1387,16926990841650492131688462),(1388,14697603155),(1389,4464634533428104454169),(1390,1026944424662892697),(1391,134702725243050),(1392,29319698112917294823981078),(1393,29319698112917294823981070),(1394,29319845736440270149648410),(1395,4280086028447740739658),(1396,106114214789273),(1397,139103321940141),(1398,16980394189),(1399,125359023570971),(1400,126458737115275),(1402,102815746965565),(1403,16926990841650492131721238),(1404,139101174431903),(1405,1035907086716248113),(1406,106115422945433),(1407,139101174431897),(1408,1139536065151377561),(1410,864770299802165273),(1411,122059347337287),(1412,968380033428209799),(1414,1544764912113598486),(1415,139102986346675),(1416,75264635318071910108684488),(1417,10551929453568162258970),(1418,1067476821644869837),(1419,7121289988699447361689),(1420,87421241942049),(1421,4503237210804313755287719671758870),(1422,1765467133854670854),(1423,118210453299347),(1424,9335169523761221697716),(1425,127008761372838),(1426,128108541313191),(1427,15839223947),(1428,1026944424662982859),(1429,11437373169657520209951),(1430,125359426871496),(1431,12765556771658043711519),(1432,8486367051903851569185),(1433,1040456872677859478),(1434,102816283967515),(1435,7969808679346279465096),(1437,118208171556999),(1438,1108012513067081799),(1439,16711999710),(1440,27808651527870649867649046),(1442,103371348841224717371850774),(1443,17833722122367609568706582),(1444,139104597278907),(1445,138553633513674),(1446,138553633497292),(1447,12618009843415447429145),(1448,16913318075),(1449,1040442577953046670),(1450,12618117929806504124441),(1451,1107987775196831897),(1452,15503966391),(1453,1666395640714379335),(1454,710654055224876170918406578202),(1455,931024605758134528723592339478),(1456,10551929440373620023313),(1457,125359024185548),(1458,1013428124329910414),(1459,125359426314385),(1461,7416487435122425118868),(1462,9335169500119573987480),(1463,139103523545288),(1464,102816552272011),(1465,37783211944481459865616416),(1467,103916064104594),(1468,842273197286178962),(1469,29319845686869884500394006),(1470,12617998475),(1471,8191345281055948701898),(1472,123709756719309),(1473,68916999808164484594475158),(1474,139100771688602),(1475,106115422855322),(1477,125359158419656),(1478,8043645190834743615543),(1479,9076635854412245549202),(1480,74357461139831894129655943),(1481,138553633497302),(1483,136904701657289),(1484,139102986518701),(1485,9076626847211648532614),(1486,11806479192865622130720),(1487,11806479192865622065184),(1488,1139544860908806325),(1489,1139547609687875765),(1490,846779546498138282),(1491,16711925975),(1492,16980345005),(1493,36574175444388092634726425),(1494,5050929127934261315144297748938774),(1495,15436693674),(1497,86441553675610017862246425),(1498,68916963058805820916039834),(1500,8043645194136902647841),(1501,10671571089),(1502,9076825023187707347079),(1503,127558852821207),(1504,68916999794653686249390248),(1505,11584893080700599877643),(1506,921139227927490594241308688466),(1507,139104865493165),(1508,15436529718),(1509,16443465941),(1510,134702725243034),(1511,8412715217138912657562),(1512,124825907809688310046449686),(1513,138548264124550),(1514,1040453573673566409),(1515,119861130453143),(1516,58034269170230913495998497),(1517,58035339135439730027274273),(1518,10551929453568162258958),(1519,64684468167414377576849542),(1520,8043618185727237677083),(1522,9150296712869919252510),(1523,139102986379445),(1524,1040455771220271273),(1525,122059751006406),(1526,1121502422638174368),(1527,11812520081),(1530,1121523865530884277),(1532,12987052816778589241376),(1533,710644683172109104193011449878),(1534,127008492830855),(1535,127558852468871),(1536,2015447),(1537,67103352950441143818174599),(1538,123709957972166),(1539,127008022683795),(1540,44131105699797613446176793),(1542,1670883296013762582),(1543,1121523315305160857),(1544,2015451),(1545,4543710409148386094868209466605594),(1546,136128400686889749762659555718424179056646),(1547,1540281106246066198),(1548,8191075032088662139022),(1549,1540281106246066246),(1550,9298140884736309698590),(1551,27506309415020548453507086),(1552,1017933922107998342),(1553,27808651550416138681237526),(1554,122059751006350),(1555,27808651491857247890653210),(1556,36573400654127493898756127),(1557,9335174032858675609781),(1560,16926990841650492131713038),(1562,1121523315305357481),(1563,127006546550953),(1564,14899789963),(1565,16711925943),(1566,12765556774406822780959),(1567,999887088878010513),(1568,111830250545357214578073655),(1569,116009685147786),(1571,57128644878783260614418486),(1572,16443203765),(1573,1008889889078911009),(1576,9076811512392046551190),(1577,846779546498138285),(1578,12550815898),(1579,206716307021912),(1580,8191106557836413485191),(1581,123615100291544634567647238),(1582,12766061179764983947295),(1583,127005405561001),(1584,11806208973589042167833),(1585,102816485294234),(1586,103366643761299),(1587,13960265887),(1588,14698545350),(1589,66498447071047290813808778),(1590,1026944424864129177),(1591,869296444452053046),(1592,10671538203),(1594,67707778714526292569571424),(1596,1108010867088416903),(1597,125359023669390),(1598,127005942538390),(1599,80273879416966),(1600,1396148323836420134),(1601,8043645190835213647905),(1602,2213875032013177929754),(1603,8412728729037708722318),(1604,968361341193633816),(1605,12550856839),(1606,1026941125120966798),(1607,15168397482),(1608,8043744286519219970071),(1609,13651113082135461191735),(1610,846825948315760488369074667608),(1611,75264709041975267423592602),(1612,135255299907686),(1613,139104865444013),(1614,7711585796857653264529),(1615,1121496924475826326),(1616,1040433231030558870),(1617,8191340774706736480402),(1618,963870386017198219),(1619,1026923531458642059),(1621,999899733798363233),(1622,14698561690),(1623,999887088877944971),(1624,15168282794),(1625,12617969311018801094687),(1626,1008911880251637793),(1627,26296202859679909463449614),(1629,1026926829993599111),(1631,999887088878035079),(1632,1026919682899542184),(1634,87971601760391),(1637,1040432129505370247),(1639,864790096045736000),(1640,7084265876919165919265),(1642,102816283992218),(1643,8191340768108727459987),(1645,102816753819818),(1646,12416532649),(1648,1108012517094113351),(1650,11611193486),(1651,16980394157),(1652,102815948292238),(1655,1013431972620583054),(1658,118209782366343),(1659,9187586560122657620120),(1662,56826413423925238221193367),(1663,12550873269),(1664,68915893003516762278486159),(1666,15168258235),(1667,1121502421430042769),(1669,106115422920864),(1670,11812397191),(1671,4543737650481146651058823999266847),(1673,1139544861982654637),(1675,1103504516803125429),(1676,15906218150),(1679,1121523865061089449),(1680,114362968227982),(1682,139104060145757),(1683,14698545294),(1689,1117015863091470423),(1692,1558295504688332826),(1693,1117015867252736089),(1695,9187482970183999873193),(1697,11812520075),(1698,9076635854963142459558),(1699,869298643206914078),(1700,9335043392731595620505),(1702,3615971714397513334806),(1704,9187586560124805365912),(1711,15436562490),(1712,609135414889351201539526746259),(1714,999899733328912531),(1716,4503209975216312363331333216944154),(1717,122056529404043),(1719,106115221594271),(1722,56221839838157080735432850),(1723,9799065630),(1725,138553633112234),(1726,1026919682631073934),(1727,1026926829993599118),(1728,138553901154417),(1729,828762948696793223),(1730,16913318012),(1732,12953518253),(1733,103371422700298189270614038),(1738,128103306305670),(1739,1013430877135913114),(1740,8412584596256037666984),(1741,136905708314840),(1743,1026944424931434711),(1744,124806650757288),(1745,1117019716348993704),(1747,1026919682631073959),(1748,138546586230896),(1750,136902151209129),(1752,7121276475701340618900),(1753,623993417178062015559204397198),(1754,120410617757850),(1755,12987016787981905428497),(1757,124806852067470),(1760,609135415000036175628993880199),(1762,846779546699481258),(1768,100616723685511),(1770,138553633153194),(1772,127005942538418),(1773,69823878640316744065187990),(1774,127006546411689),(1775,126454441320478),(1776,1022419932166848682),(1777,7969822201690503454870),(1778,810742502202212376),(1780,1008909131271159904),(1783,11811512359),(1784,14966013982),(1786,1008905284121591904),(1788,15436873824),(1789,963870386016215063),(1790,1008893188151312417),(1792,1035926881885814886),(1794,11437373169657520111647),(1798,9298194897145512566875),(1801,8486213926217247629345),(1802,106115489857681),(1806,113643491624268673533354039),(1807,1040453573673099399),(1812,122060556427411),(1814,12282364039),(1815,76171514150200526589321396),(1816,8412728729588270301396),(1819,74960116241692341310070841),(1821,7505108121847589904689284564607031),(1822,98967590600816),(1823,13651032017342168522807),(1824,8539466439748039542110470267093014),(1827,1008911879848984609),(1828,1026919682966642856),(1829,106115221364797),(1830,68915893003518413156712602),(1831,69823805015474982675021977),(1833,126453636219014),(1834,106115422879904),(1835,5132066198220639748153957162590360),(1836,626472924587480438006806388888),(1840,9187519002829309534377),(1845,810742502202146832),(1846,1932094273827299350),(1847,1666466558409105458),(1848,1004401684494221398),(1853,9298122867041077305433),(1854,869293696008462448),(1855,106115422855195),(1856,136902151053457),(1857,8043645194133748531233),(1859,981890834323800154),(1860,12654876294568583880726),(1861,27506309415035391927640086),(1862,7896012694752607789190),(1864,6899780425081760563224),(1865,1022435325195247754),(1867,1017924576259162246),(1868,9076712416156807479430),(1869,963853890657984601),(1870,7896044216647773003834),(1873,864778000075071521),(1876,87420973432966),(1880,15033229408),(1882,100616052662407),(1883,8043492068451037167649),(1888,4612231016111217008728),(1894,15436611648),(1896,138553901957259),(1897,302186860561159425336813953943843381657614),(1898,626466574553772195014092398729),(1900,124258841370826),(1901,12765561280206010277919),(1902,27808651527885493341773846),(1905,15975443353523980730400),(1906,1135030266232520905),(1907,8265123235304366096417),(1908,67706967134359789363265632),(1909,75263897281644985362677856),(1912,15235293337),(1914,7969961801733610037384),(1915,8265010643114659086369),(1916,12953550993),(1918,8302034750498034417817),(1919,136355079848078),(1920,124807120380038),(1921,67706930290403540391215137),(1922,1441254689458290720),(1927,7084198277837396107289),(1928,9187505475537685840044),(1932,963857191877664907),(1933,557140121031123836629127708808),(1936,16980222122),(1937,14698619081),(1945,26296313544650700127199258),(1946,1400667868462891030),(1948,9335174020214560587957),(1949,1292583126673473562),(1954,75264709168092000109895850),(1957,9335151480773329436820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec44586190655 0x22246a684090bb6 0x2e3414f81450486 0xc745238327068a) (w 0x7b46c5414585ce 0x2e5c46041f992da 0x38fc27b85db0bf2 0x22fc45784090972)) (q (w 0x1e8c0fc85231a76 0x51438e87190ec6 0x516013831d134a 0x8062af81671775) (w 0x11469d85bd1875 0x169c0e781d5028a 0x2b448485a50b32 0x80462542158b46))) (q (q (w 0x242445788850972 0x802151c75f13e6 0xa8c5828c830972 0x8540fc875f13e6) (w 0x169c0e7802703aa 0x24242b985a50b32 0x20c20fcc5a3015a 0x22c2de8b190caa)) (q (w 0x24240ed81ed160a 0x312c2de8c3e8403 0x7e407d8201110a 0x76c48a8145008a) (w 0x16942cc85a703aa 0x168c0568909039e 0x5142de817c828b 0x168c0ed80ad1212)))) (q (q (q (w 0x2adc52b8830815b 0x221458285bb1476 0x168c0ed8909136a 0xf3470a4145815a) (w 0x75c393883e82fb 0x35dc2dd81db1612 0x5f458f85a3039e 0x3620eac1db015a)) (q (w 0x5ec657805b0882 0x16ec58f8af903aa 0x7341e680ad03b6 0x31d202dc5a3039e) (w 0x22fc06740d98256 0x26d40a28c4b03da 0x169c056805b1212 0x1c3a02dc5a30b4a))) (q (q (w 0x12e454540ad8a7a 0x60c0c38828819f 0x73626c84c2828b 0x24c04c8cd1107d) (w 0x73e33287b68127 0x216c4388107148d 0x32045128e3e83ab 0x8064b78c4083f3)) (q (w 0x20c210ac18f16e1 0xa8e008883f03de 0x1484175c3a709a1 0x172c35183dd173e) (w 0x266c4b987a30e66 0xc1e173871d0e32 0x2c3201fc03f02b5 0x14640ac8c1705ce))))) (q (q (q (q (w 0x26412b82c48623 0x1d842b987c8862b 0x75638f81d48657 0x1d8c4b985c70add) (w 0x12e45a788848703 0x23121e3cb8d068a 0x16f45ac43d18eb2 0xf9e2de86ba87a7)) (q (w 0x17b40c58c631b4d 0x180c14783930446 0xf4c10a824d04ae 0x85404f8924842b) (w 0x186455a421587ce 0x5e4754422387fe 0x1f0418f43d382f6 0x2c478d431f8e76))) (q (q (w 0xf9e2c689a88163 0x2072220c6790889 0x5c41048465821e 0x2b6c54687ff02ce) (w 0x22cc140844d10ea 0x2d3431682a70726 0x19fc4c2885f0042 0x10142f484450d02)) (q (w 0x8e422088d30bda 0x26a2238c23f047a 0x1192238c4710b46 0x11341408c2702e2) (w 0x17a411f82a70c5a 0x17bc35883a30472 0x21d44d485730bda 0x69c0d485991166)))) (q (q (q (w 0x26a42f685ef0d62 0x17b42f786b10786 0x1ecc2bc88b2834f 0xcc433f86151726) (w 0x101c20085e9119e 0x8e44278471117e 0x1104469823f047a 0x53446b41a9834e)) (q (w 0x17b42f783a30752 0x5340b889ea829b 0x17b42f4839310ea 0x8f441b81131166) (w 0x333c5df8239047e 0x217c11e823f0472 0x6a430582430c3e 0x38da198c5e90bd6))) (q (q (w 0x8e411f833d1416 0x366a200c1a9047a 0x101e0d48cf70a9e 0x232a220ce6d0e39) (w 0x232a198c3910662 0x17ac2f483910c16 0x53464244658352 0x854087887502ce)) (q (w 0x8fc667840103b6 0xcc440e885f047a 0xe4446584650486 0x1c1a238c2390c3e) (w 0x21d40a68c811342 0x333c200885f042a 0x101c469823d047e 0x11941218331103a)))))) (q (q (q (q (q (w 0x8e430f83911196 0x17a45a6414d88e2 0x5341f38331880a 0xe460d486ba829b) (w 0xf9e1a385211085 0x1232200c5991351 0x191464c4407826a 0x217a232c8cf0352)) (q (w 0x119445244718c3e 0x3b740898470891b 0x15cc2de899f1552 0x123425c83911352) (w 0x8e411f84011166 0x53643a814d047a 0x44c40e83d313c9 0x20dc25c89a701f6))) (q (q (w 0xb9c19888b31932 0xd4205895910be 0x17a430586090486 0x53443a81a90bd6) (w 0x17c411f823d0472 0x17a41c9414d888a 0x282a0a6c14d0bda 0x35440a681a906ee)) (q (w 0x39c435d414d8352 0x8e411f814d09da 0x5362df81a9047a 0x15e423286150f65) (w 0x10142f48b4d1166 0x8f4467884f0b7e 0x5344698239047e 0x16bc1c8414d834e)))) (q (q (q (w 0x84c0a6c14d117e 0x6a65ec883e834f 0x2f92109ccb5010a 0x8e63bc83650172) (w 0x1a4211ec4f90991 0x184c11fc4f31362 0x2e45ff88231572 0x3ec78c81390472)) (q (w 0x54440880e30966 0x194211ccad3102a 0x2b4c07183319aee 0x2b4a11cc23906ca) (w 0x13ec21f87790662 0x2eaa11cc0e30472 0x124a198c8231572 0x120a1b2c0910b72))) (q (q (w 0xb1c50143918b72 0xf4e5cd82bf067a 0x310c11288310f9e 0x38c07d80790722) (w 0x141c27d843f02a2 0x124c11c8365024e 0x5c43b543658b72 0x1f3c787826a8723)) (q (w 0xe444794401996a 0xd9422d8c7e8723 0x101607184fb087e 0x310c11283d31061) (w 0x1004202807900c6 0x8e40a880e301f6 0x49c28384fb087e 0x10fc63f406386ca))))) (q (q (q (q (w 0x18c04880e309f6 0xf4e2eb8908824f 0x18c042832f0589 0xd940938069024e) (w 0x2e6c22d836480c7 0x13ec21f850700c6 0xac52a406381c6 0x1a603180e30272)) (q (w 0x1a409182291841 0x18c07184c901c6 0x38c03184c880d3 0x295402f8ca2824f) (w 0x1a409385b508b2 0x1c4a02fc0e300c6 0x3ec0df81c302ce 0x174c65a4063829a))) (q (q (w 0x16d40a8806303b6 0x61c036859280c7 0x2bbc0df406983b6 0x1be4031808500d2) (w 0x136426d84f70eca 0x3ec11e8019098a 0x4e420582390966 0x17c28280e30066)) (q (w 0x79c4464063829a 0x38c03184c880d3 0x1322031c05f0a0a 0x38c02f80858a0a) (w 0x18c1128229191e 0x17e071805f0066 0x38c0a0802b14d1 0x23d4447402b80be)))) (q (q (q (w 0x18e4e184f280bf 0xae071802b0991 0xac2dc85070d75 0x49e0d087788057) (w 0x68640781e10fe5 0x8e640b81e10ff5 0x8f642c839110a1 0x2f5a197c1330055)) (q (w 0x4c4754436588ae 0xac071845b06ca 0x27c0a68c8d06cb 0x16f424944018056) (w 0x100401581cb06ca 0x72c0198ea88397 0xac07184010322 0x64407180848323))) (q (q (w 0xae01583651562 0x5343e88a910019 0x25604a8932810b 0x140a8858b1395) (w 0x24820c8c0970056 0x5342dc85010a6e 0x50404b81910397 0x4de0a88005026e)) (q (w 0x2af20a0c27507dd 0x53449f4191840e 0x10060a6840886cb 0x262a202c14d1321) (w 0x5344814409829a 0x11960a68594888b 0x29ba238c14d14e5 0x5344cc4483829a))))))) (q (q (q (q (q (q (w 0x129e0a68a98891b 0x2c42256c14d1241 0x53454f44c3829a 0x13260a68adc898b) (w 0x32007c14d001d 0x534004400d829a 0x13360a685348013 0x2e2a26cc14d11cd)) (q (w 0x5342a844db829a 0x13be0a6854489c7 0x2dba27cc14d18f1 0x5345de44fb829a) (w 0x14160a689528a03 0x3232283c14d1769 0x5345354535829a 0x15460a68b008a8b))) (q (q (w 0x26222b3c14d1975 0x5346804593829a 0x16760a68cc08b2b 0x35822d2c14d1afd) (w 0x5346e045a7829a 0x17360a68d988b67 0xb3a2e7c14d1bb5 0x5342c042cf829a)) (q (w 0x17a60a689068b03 0x39322f5c14d1781 0x5345e745ed829a 0x4fe0a6813e8bdf) (w 0x1e7a2fbc14d0f19 0x53459445fb829a 0x18260a68ca68c0f 0x367a305c14d1545)))) (q (q (q (w 0x5345964615829a 0x18de0a68d7c8c3f 0x622326c14d1e21 0x53421c4189829a) (w 0x19460a686728873 0x392232ac14d16cd 0x5342234673829a 0x19d60a68922888f)) (q (w 0x369a0a5c14d0295 0x53414d4695829a 0x152e0a6854a8537 0xbf210fc14d043d) (w 0x5343d042fd829a 0x1a960a68b828d47 0x321a354c14d18f5 0x53471846b1829a))) (q (q (w 0x154e0a685528d6f 0x2d8a380c14d18d9 0x5341154713829a 0x1c9e0a68b328457) (w 0x2023acc14d1da9 0x5340554081829a 0x18060a686008157 0x3c205ac14d0169)) (q (w 0x5340b240f1829a 0x6760a6819c82cb 0x284a0a6c14d0901 0x30540a44481820e) (w 0x20923b3c463028e 0x16bc3438aa50102 0x2092040c4ed0fd6 0x1fac04085a3154a))))) (q (q (q (q (w 0x1ec41ec868c8103 0x34c3e583a31022 0x176c780865b0f2e 0x1a8414784e1055a) (w 0x2084322881f0cca 0x21a069c7c70e6e 0x1a8440889450752 0x21e40787c70e6e)) (q (w 0x544380857f0101 0x13b425c80d3010e 0x2052040c8210cca 0xaf42d7808112ce) (w 0x207c2b986a10ab2 0x2aba040c8210c8a 0x107c5c987790c0a 0x125c6bb8493151e))) (q (q (w 0x20440b8df108ae 0x191440f85730d42 0x10ec53040819042 0x20441e08ab90d02) (w 0x31a2043c33d0d0e 0x136c0ae84130886 0x1c4c24b820701de 0x96426a863108da)) (q (w 0x1b42069c5b508ae 0x1c7424a88191bfa 0x102c1918c690b12 0x1fac05786a7069a) (w 0x15cc40782e701a6 0x11b43898021092e 0x115c12c84d50c62 0x208c0a8880d0122)))) (q (q (q (w 0x2be2da8b3f013e 0x64c66b85950b99 0x115c2da80af186e 0x2bc5a98a54815f) (w 0x15fc22840af88ae 0x6aa069c7eb102a 0x6ae10389bb1522 0x28ca1ecc91701a5)) (q (w 0xad4780446d8bfe 0x20846ef84e10f2e 0x135640783b7050a 0xaf22acc4af1271) (w 0x29a2c4c5731746 0x1e4a2cac8930226 0x13342c5c58b0056 0x33a41dd8694899b))) (q (q (w 0xeee3cb89250f6a 0x17361fa83f714c9 0x18161fa83f3165d 0x18142b18c711025) (w 0x10b621686328c0b 0x1812368c4570a0e 0x228a302c3f507e6 0x17ca3b5c3f507e2)) (q (w 0x191444c478d8ef6 0x165440947939136 0x17363d385cc8f3f 0x224c2ca89f51a71) (w 0x64c6038813112a 0x31540b383f30316 0x1e9c3c9866105ca 0x173443583f507ee)))))) (q (q (q (q (q (w 0x24941de8db28327 0x93c3a6845b0e5e 0x64c39880970696 0xab433082e50736) (w 0x1e9c2e6886b051e 0x64e3c983f507ee 0x1cc42b181951129 0x31540cac2ad02ce)) (q (w 0x1e4c1fa83f3051e 0x1e5a1a5c1930ede 0xd2c5bb828f032a 0x1e4c18e83f507e6) (w 0x1e7a0cac1930ede 0x116c1628a8f15a2 0x1d8c3c98291012e 0x4c4053434b8326))) (q (q (w 0xa0c302881301f6 0x27420f8a55112a 0x1cc21dec3f507ee 0x21ac17383bd0696) (w 0x1dbc3b18793032a 0x158c44a41958326 0x3ec4f28167031a 0xfcc2ca80a71026)) (q (w 0x64c3b7876307ea 0x204c0f08bb28697 0x1fdc44a889710d6 0x295430384370256) (w 0x1bdc54785050396 0x106c2c5800b0326 0xef63c9834b180e 0x225c1f9cc05094d)))) (q (q (q (w 0x24440987d90be6 0x25cc44d83bd013e 0x146420d85b90326 0x6543c9834b0b16) (w 0x64c4ad88548327 0x2adc39841958b76 0x7bc0458d650fb2 0x225c0a8887f03b6)) (q (w 0xd2e2de819310aa 0x1cc21dec5bd1ad5 0x21546b283bd1d6a 0x226a21bc5bd0326) (w 0x13c43ae877b1586 0x7c43ec87f70a46 0xfc41a5843703e6 0x225c0ca889307ea))) (q (q (w 0x1fdc1b58c7c832b 0x1dac07d8523113a 0xfc444980a709e2 0x29e0c9885507ea) (w 0xcbc0df81671959 0x13644c6432f81f6 0xcf463e434b8b16 0x30e43098e930d22)) (q (w 0x162c2dc84770a32 0x9543408b230836 0x2274749869687e3 0x16e423b83f11872) (w 0x29c591841b0b16 0x1e9c3e587630f62 0xfd41fb82e50cc2 0x1e4c12a8681112e))))) (q (q (q (q (w 0x70a1f8c19310aa 0x1cec37c83df0202 0xb1c03c8a028203 0x1cc41488d4313fa) (w 0x1d940538cf5025a 0x376407d833d0202 0x204c0f383f1093a 0x225c0a8887f032a)) (q (w 0x1e4c0c9885504aa 0x162c29984ac814f 0x2152096c5af0836 0x16bc3c9819316b2) (w 0xa1444240a7814e 0x148c4b64193918e 0x1bcc2dc89ab1102 0x21e20cac88311e6))) (q (q (w 0xe5457a43f18106 0x1ccc19a833907ba 0x7042ab86ef067a 0x249415f8079058e) (w 0x1a0412a8039051e 0xe563378400866b 0x2d3422b8ed9124d 0xa2c2d9822487eb)) (q (w 0x140c238428b8526 0x96a149c4570926 0x24ba12dc9250f6a 0x362416087fb067a) (w 0x1d4a1fbc2871376 0x19341f48e87079a 0x5c432288b507ee 0xe1c17387ef0c7e)))) (q (q (q (w 0xb611a802c87ef 0x204221bc981037d 0x1f3c3fa87d703ba 0x11de48b89bc88e3) (w 0x1ae407d83390afd 0x10de0b88436895b 0x306226cc5ab0d75 0x26411344f183e6)) (q (w 0x26614284e11252 0x172a113c963114d 0x9c40ff45038a46 0xeea138c3691a3e) (w 0x2f74589807902ce 0x14344ca8b1a8b2b 0x37122d5c8c309da 0x5441db8afd0536))) (q (q (w 0x3bd413c815e8537 0x9e6077853d0412 0x120a2d9c3bf18a5 0x110c24444838822) (w 0x25ac19e8b6b02c2 0x1f940f28cb70b56 0x163c29a88c30122 0x16d42b9856509b6)) (q (w 0x14d618e89e51042 0x17e4121860d11b1 0x1984193827d0bb6 0x14643d186cd02c2) (w 0x241437886f30816 0x9f60898bdd10ae 0x11240f287011185 0x12cc003827d0acb)))))))) (q (q (q (q (q (q (q (w 0x208426088a901ba 0x1f94071818313ca 0x146435b899484fb 0x22a440181dd120a) (w 0xcf42b28cb68b57 0x16d43f285ab04fa 0x208408984bf0966 0x22a4071818313ca)) (q (w 0x244354427d8982 0x37429a827c897f 0x12fc07184c11152 0x1e4354427d8306) (w 0x9f60c1827d097f 0x38a422b85991695 0x3a42da849d146e 0xb9c13e40e381c6))) (q (q (w 0x3154071886310f2 0x31a2071c0e90306 0x1b52074c6a90652 0x9f61a2810303be) (w 0x38e0c180e31959 0xca61b9836d1c79 0x187a111c6b90445 0x16f42ee436d8a9a)) (q (w 0x7ac5dd87e4893b 0x2941ef45359006 0x1d941a2873b0dd6 0x7d460b8451111a) (w 0x239408780fb10c6 0x200c07188b713ca 0x3a6c3f28179093a 0x12740bc85351152)))) (q (q (q (w 0x722052c1791776 0x29605288c303ee 0x4ac04f817903b1 0x2f72052c0a50b76) (w 0x154a0ecc70711d6 0x27a21b6c60106da 0x3092228c8790c7e 0x2c21585f70946)) (q (w 0x208449a80790d06 0x38c45b8879014a 0x10ac34188470dee 0x18fc0a8888d0016) (w 0x21e407180a51042 0x237c2928c1a8857 0x3944e78c9f081a 0x15f402982af0d7a))) (q (q (w 0x82427e85730af6 0x27e469c811101de 0x1dbc479830f126a 0x32442386f70ec6) (w 0x236435088cd108a 0x294410863f0a76 0x21e41d480e3116e 0x3960538151111a)) (q (w 0x200c157c20906d9 0x39433e88df0bea 0x208431f842b1152 0xea407188b7014a) (w 0x3960a8888d10f2 0xd3c3998abb0439 0x200c377805906a6 0x6fc21b833b0722))))) (q (q (q (q (w 0x12e407280fb0232 0xea4466842b1152 0x21e405288210c7e 0x38c45b8151111a) (w 0x268a02cc0830b5e 0x20e00580070302 0x1184279851d12ad 0x1bcc76e83911356)) (q (w 0x233425c830f020a 0x200c43c8821116e 0x276c45440e5814e 0x16fc05280e301ca) (w 0x164470808302a2 0x46610484048107 0x16602c88e10106 0x77c40185810891))) (q (q (w 0x2234052882100b2 0x324a02cc5af02a2 0x18fc24540838f46 0xc3e08988b7108a) (w 0x36a41db89d90d1d 0xc3c0c08405036a 0x1d7437c89f30f62 0x12e465987650ebe)) (q (w 0x22a446f845d0b42 0x146429e854f0992 0x208407188b70192 0x3bc02c8863014a) (w 0xc3e32a87e50412 0xc3c19dc5af0c01 0xb3c46f42098412 0x129c30a898e861f)))) (q (q (q (w 0xd3e2d686010b5a 0x168c47081cf061d 0x824401805910c6 0x22dc1a788a90972) (w 0x3cc635430f81c6 0x2d84251848d02ce 0x1d942d786f90baa 0xc3c5438519182e)) (q (w 0x2c3f2834f1152 0x1a4c40180e3116e 0x218c05288210412 0x16bc48f40f380b2) (w 0x16bc2558439061f 0x22dc4108c1f00f2 0x28b473e434f8a32 0x18fc1db8e5507d6))) (q (q (w 0x29441080e302ce 0x33c2b9830e86db 0xd3c0ef888d06da 0x29441086930a32) (w 0x200c02c886301e6 0x1c3c07188b70412 0x16b41b240cf81e6 0x3cc06788a9069f)) (q (w 0x11444b38b50819f 0x208443180e30d42 0xf0c3cb40f3814a 0x18fc5a343658302) (w 0x3cc470436d90f2 0xd141b685ad06ca 0x76c401820f111a 0x218c1048693019e)))))) (q (q (q (q (q (w 0x38c052882100b2 0x2942ca882081e7 0x22341a2836d14fe 0x1a4c06781db041e) (w 0x294410805910c6 0x22a4104880301c6 0x29c362405981e6 0x3ce0538742819f)) (q (w 0x1d1a104c0a707f5 0x29c4e74365814e 0x1036053874887f7 0x1b02215c0a70d79) (w 0x29c1fc4451814e 0x122e0538c5a87f3 0x7ea24ec0a70f29 0x29c00141fb814e))) (q (q (w 0x5ce05381728007 0x99a251c0a7099d 0x29c1bc4267814e 0xc16053830486f3) (w 0xd82264c0a70db9 0x29c3b34361814e 0x133e04b8788814f 0x14d633d85ad15a9)) (q (w 0x3e229dc3870031 0x2a0c00c454d82a2 0x154e2d78abe8a9f 0x4da2b2c5b50f05) (w 0x16fc2ef41378016 0x16ae2d7893a8af7 0x10722e6c6950f35 0x16b4055441d8b72)))) (q (q (q (w 0x5360a684988157 0xc4a24cc5af0d6d 0x8ec2d943138476 0x175633d8b208b5b) (w 0xbe22eec7990775 0x19f418c42f98b5e 0x15be2b788a08633 0x1b421c0c4ed0701)) (q (w 0x1a045c844ed8b6a 0x44c4d68b128bbf 0xd2c51b814a8bef 0x52e2da84590ada) (w 0x3a45ee84950e35 0x16d40a58ca281d3 0x52e0c384590016 0x52c2da8e291d2d))) (q (q (w 0x16d424b814b0452 0xba421583fa88b3 0x1402174c323146a 0x25e460b4497813a) (w 0x1d2c37989ab0b5e 0x3ec06f81df0eaa 0x169c19b8807104a 0x1c00582ef09fa)) (q (w 0x17ac45d81511122 0x25c6dd400b915a 0x175a04bc2910e9a 0xbbe2d785d30b26) (w 0xe52280c34716bd 0x138c1b8869d0446 0x1c2ef42238cf2 0x35d41398636872b))))) (q (q (q (q (w 0x16ac10f45a78586 0x33942d3830d043f 0xe541618151000e 0xce404e89250d06) (w 0x33d410f433984a6 0xc341ca83390612 0x33942d382c302a2 0x1c129809d124a)) (q (w 0x4043dd8aa6843f 0x21f405c89b310f6 0x64129880f0fe6 0xce619788b88613) (w 0x1d2c259858f0ad5 0x1fea1cacaa716aa 0xce41ca832f865e 0x3ec47981bf02ce))) (q (q (w 0x2a9c41243958032 0x641ca87eb1046 0x1bbc3ae88fd0172 0xc241ef87330e6e) (w 0x4d409182c3058e 0x249410f80fb025e 0xcba1cac253013a 0x1ccc377833906ae)) (q (w 0xa041d48b9f086e 0xd5c471432f81f6 0x2e455c832f100e 0x48c1628309072a) (w 0x87c07d812f026a 0x27449282c3058e 0x1c00280b704a6 0x2da184c21f026a)))) (q (q (q (w 0x11c2002c007000a 0x16bc0a88309127a 0x87c0918033025e 0xf3c18c40b7813a) (w 0xbe453885530c6e 0x5440ed847100b6 0x22d40b8881e85f3 0x3941d18645149a)) (q (w 0x29543138d5f0d6a 0xbe42d180050926 0x2dc35086bb16b2 0x33942d785bf02a2) (w 0xb0c16382c50502 0x640918033025e 0x274492821f026a 0x32fc3c4400584a6))) (q (q (w 0x28642dd81f102f6 0x43407f80191006 0x7ec21588210192 0x233443c83a50d86) (w 0x160440140b7908a 0x11240f381df1186 0x1e22064c88d1042 0x57c0b180ef007a)) (q (w 0x40c1b640e5840a 0x141400c40ff868a 0xdb4376810d81f6 0x4be31f887905ce) (w 0x39209ac0510439 0xa0479084e31492 0x87e51b874d0122 0x6407d854301c9))))))) (q (q (q (q (q (q (w 0x1cac37b8b13037e 0x23843a6821f071e 0x18fc43c82e70752 0xcf407f8803146e) (w 0xbe61ea831d13b2 0x100402584bd0f11 0x125c26488f90a22 0x19ec2a185b90a7e)) (q (w 0x6c00c80fb0212 0x1bdc0e08b13037e 0x211417c89ed0e56 0x3fc401863f10f2) (w 0xf5418e89d90142 0x1e416487e50a0a 0x6fc07d8b130032 0x704392873307b6))) (q (q (w 0x2cc4f6872b0dee 0x7ea00dc63f10f2 0x1b0c16980a180f6 0xf6c1a1833f0036) (w 0x1bdc39981c1037e 0x27b4059872b0e4a 0x18fc43c8845119a 0x1ec07287e48037)) (q (w 0x3ec0fd85430096 0x70458981bf0032 0xec3f2404b908a 0x87c0008051009a) (w 0x1bec36b8803043a 0x13442f88845119a 0x25fc3d186df071e 0x1b0c02586f10dea)))) (q (q (q (w 0xd0c4ec834707ae 0xc7442288cd067a 0x3fc401863f05ce 0x23841ea83a7074a) (w 0x643c801b0752 0x52406580150005 0x15dc2514003809e 0x171c2e58431002a)) (q (w 0x1ba44b98149028e 0xc8c57b804f0e3a 0xee08181e11862 0x172c00a816f014d) (w 0x5240df89470b8e 0x78437486f712e6 0x196457240158206 0x10ac104816f0aee))) (q (q (w 0x135c07686e10dc6 0x51c21a8017019a 0x5e17f81e10292 0x742bb842f05d1) (w 0x251c2e385cb02de 0x1bac3778787037e 0x1a4419280170dca 0x543dc871d0e5a)) (q (w 0x14bc0f081030076 0x1f8c0f58800802b 0x12e559859c802f 0x136493845708b1) (w 0x29e4da81db1565 0xef42de8c591d51 0x32e0ed809f0392 0x23416182dd14cd))))) (q (q (q (q (w 0x11e400b40cd83b6 0x16f475487e50c8a 0x7ac0ed81c9077a 0x50c0f680cb019a) (w 0x32e16e8bee802f 0x95c12682a50095 0x12e16e80910286 0x32c0258acd11d9)) (q (w 0x76c00b89091bfa 0x5e0f081430b7e 0x200c32284791001 0x7240eb8ea9023a) (w 0x76c2de83bd013e 0x2ba4735404b802e 0x76c0f28a91136e 0x6ac02585bf1bfa))) (q (q (w 0x12e2df804b1bfa 0xef413181c91d51 0x4408b8b188197 0x32d40ed83bd04c6) (w 0x38fc25c8c0c819b 0x3344da40e58bb6 0x3362df804b002e 0x2a6c1318b191061)) (q (w 0x20c2076ccb503b6 0x3b408e8117077a 0x26d465a80cd03de 0x5c2df81db0096) (w 0x26d40ed80ca819b 0x2082076c5bf002e 0x19e477f406980d2 0x2832084c6110c1a)))) (q (q (q (w 0x38fc6a687a70b86 0x9c25c81090bb6 0x3a0c22680fb024a 0x2954249803705ce) (w 0xf412b80450952 0x26d40458e1f083e 0x12bc40785bf002e 0x306a0a1c0ed019a)) (q (w 0x1e9c3b1876f05ea 0x18cc2ed80e51c7e 0x1ac013804502ce 0x102c20d89fd1d06) (w 0xa44036814b08b6 0x203c0a187791872 0x50e06680ed095e 0x2f6c43480e50c65))) (q (q (w 0x116c0898e8300d6 0x9c148806d0296 0x102c20f841b17b2 0x1ae0f380ed019a) (w 0x176c173811f004d 0xdc0848869024a 0x3a0c01e8257129e 0x124452a8bd90952)) (q (w 0x1534022806b1872 0x5c4da814303ce 0x24407680cd0b7e 0x79c4074037819a) (w 0x79c448406b90d2 0x19c47a5406d904a 0x93434a891d17ce 0x16f40e481d081cb)))))) (q (q (q (q (q (w 0x27c41e7884a81db 0x3dc0728b308213 0x2441618ba91d46 0x25f44fc40e580d2) (w 0x16c4677411f871a 0x15cc35a82bc8287 0xd340818af6828f 0x7466508c7c8293)) (q (w 0x7964a18a59071d 0x1c1a0f5c2e70291 0xe3a0f6c9ed1292 0x1c7439589431bde) (w 0x7ee14089e683df 0xafc19e82430641 0xe3c1d1828107d2 0xb9c38e872b13da))) (q (q (w 0x95468c8d12843f 0xa4602984c884af 0x946730836904a1 0x21a2152c2711a7d) (w 0x32d2164c88302e2 0x68a169c2d705aa 0xf459b41a38236 0x60c65642d7824a)) (q (w 0xe0c16f42e98982 0x15e450e42df82a2 0x1fcc403817105ce 0xbd61d183b7079a) (w 0x1fec3f5880509fe 0xb840a880450842 0x5c23482df1bca 0x29a16fc5bf1bfa)))) (q (q (q (w 0x16fc16f8dfd05ba 0xe1402540a7802e 0x29c00b81db0b72 0xb7e5f38b6c814f) (w 0xb8651d85b90c81 0x25406c8cc5107d 0x29c0ed8a3b0b72 0x14cc30a8316812b)) (q (w 0x2ac04a40d98b72 0x105c31482c0812b 0x24401484cd151e 0x230c2dc86451182) (w 0x76c0558dfd05ba 0x3ba2014c095014e 0x3c72940958fa2 0x1f4450080850012))) (q (q (w 0xa4600867f1522 0x29e048844e810b 0x162a17cca910051 0x220e5c5050396) (w 0xfe09286a3007e 0xbfe0ed8aa11479 0xa408d8137024d 0x351a09bc0ab010a)) (q (w 0xc261e483731a1e 0x2ac04282ff0051 0x26ec00742ff826e 0x6d40dd805d024e) (w 0x76c17f83730612 0xbe405580850052 0x1744dd803e80bb 0x17617c802903b6))))) (q (q (q (q (w 0x49a0a0c3730281 0x1020c3c1870306 0x672020c541024a 0x13041f681271b62) (w 0x574184843d0a1e 0x10409b8187088e 0x16e426d85970a82 0x2ac042802903b6)) (q (w 0x5920c3c05d05f2 0x6c42ea84c70566 0xf3428985150a1e 0xffc2a08ee5087a) (w 0x11a0b2c5b907fa 0xa40ed81650282 0x17417c80ab010a 0xfb2023c137030e))) (q (q (w 0x4dc023815b0612 0xa4055808505f2 0xb4c6fa405d83b6 0x11c0ad837300ba) (w 0xbe401481db026e 0x11e042804b0156 0xaac0d8829b032d 0xbe401f83c9030e)) (q (w 0xfb4014804703b6 0xbe4023803f0792 0x49a01fc02903b6 0x644006c009001a) (w 0x21417c803f01de 0x2ba2023c0290156 0x11e023802903b6 0x230202ec0850095)))) (q (q (q (w 0x17446186450b16 0x2ac014804702ae 0x27c4b4403f807e 0xa60ed8029007e) (w 0x16e433d8543005d 0x31423a80bc807f 0x76c2dc8a50808f 0x1064514405d8262)) (q (w 0x1cc03884010012 0x9cc341837c8013 0x2fc063803f005e 0x16e401e82d702c6) (w 0xfe092802903b6 0x16e401f85d71969 0xf4c02e802903b6 0x17401481db0b72))) (q (q (w 0x76c2dc83d2807f 0x102038c05d0052 0x1062ec861f035a 0x58c0ae80f70011) (w 0x10465a803d05ae 0x76c01f8071024a 0x2302004c05d0052 0x1ac438403f8fc2)) (q (w 0x1cc04480be8083 0x14f42228cb5007a 0x2402e802903b6 0x1ae1a784708013) (w 0xa400480719212 0x187c2e9400980ba 0x16e42388cb50a7a 0x110c02e802903b6))))))))) (q (q (q (q (q (q (q (q (w 0xd3c48440858012 0xa4042803d0113 0xa4035408580ba 0x9cc339406b80ba) (w 0x300a05ec2c3058a 0x174c2c7861f098e 0x57400385b901ee 0x76c035853d024a)) (q (w 0x9cc3a2406b810a 0xb5c341867b06fa 0x2140ed812502c6 0x1740358cb51212) (w 0x19cc4b840c58052 0x11c16b816304e6 0x31401786210802 0x214092815d01ee))) (q (q (w 0x32d42dc80091212 0x17403581db0052 0xbc29b8674805f 0x240358909196a) (w 0x231a004c02900ba 0x19d4247402f80da 0x17628c858a808f 0x26d2035c1db05c1)) (q (w 0x1ac0148121002e 0x1fa42788ea880d7 0x242dc808f00d6 0x30c13a804880d7) (w 0x76c51d4049817e 0x2b1401480090546 0x391c09081db0b72 0x1942035c06b0052)))) (q (q (q (w 0x1bc06c406d83b6 0x20c2037c53d02f6 0x14f4094806f1812 0x76c2d08a3b0bb2) (w 0x1b603680090052 0x14f450c80b116c9 0x8bc0f4826b1912 0xa42dc88310022)) (q (w 0xef40ed8a3b0012 0x46035806d03b6 0x175a036c1db0159 0x122037c1db0b72) (w 0x76c29c84a708de 0x23c36385d70012 0x12ac03681db0b72 0x1a2008c01100d6))) (q (q (w 0x1a601f80498c8a 0xfc75880290b16 0x32d425284450b16 0x1ae00880291212) (w 0x12ac036c2af08e1 0x4401485b900d6 0x11c477e8cb480d7 0x21601481db0b72)) (q (w 0x322037c06b00dd 0x1bc01f85b90c8a 0x23e2037c0290022 0x150429b84010b72) (w 0x44037806b010a 0x4401480850112 0x11ac1a5406b80d6 0x1ac33f86390802))))) (q (q (q (q (w 0x15043be406f8b72 0x1cc60381b2810b 0x76c042840100de 0x1ac33f86390236) (w 0x3bd2037c0ef0b72 0x14f413c8c510eae 0xa40ed806f196a 0x1ac33f80110012)) (q (w 0x162c035406f8236 0x24037821280e7 0xa400880730a7a 0x1cc29b85410eee) (w 0x1ac33f85f10b72 0x26014801100e2 0x4613281e313ad 0x1c8c1d5814f0411))) (q (q (w 0xc0a014c3590e42 0x146c28f80290602 0xc9c4ba85c704c2 0x2714366877b148e) (w 0xb9c37886f30dde 0x109c00f80d48053 0x44c3828cb30b96 0x1d8c3768cb7009e)) (q (w 0xb9c595871d12e6 0x2f7400e8326809f 0x1ae08986ef1336 0x641af8d170d39) (w 0x1be2dc86b90042 0x1ff424f80a70f99 0x11342ed82a680e3 0x1fec25c855d0cb6)))) (q (q (q (w 0x1f2c3b485b90ff2 0x1ce3fe85c90ef6 0x19b42b9805b0b6a 0x16e469d8071046a) (w 0x1ff473d8ba90cc6 0x16e2dc89950b72 0x1be449585bd0fd5 0x16e43fc8c930f52)) (q (w 0x2d040b38796810b 0x3a742de87eb0afe 0x1fe43fd84b9010a 0x2263f887fd0b72) (w 0x76c4da8d070199 0x16e43fe8d3b010a 0xf0c04440858ff6 0x21474e8285136a))) (q (q (w 0x34ec15287f10ffa 0x34a042c5b90a32 0x1ea437c892b0b7a 0x2e92044c5b91926) (w 0x22474e83c3051e 0x1fec04285c30b82 0xa943f887f90ffa 0x16d428c85b91a76)) (q (w 0x198c336805b1bca 0x1ff42dc8e7b1a76 0xf7c32985c880b7 0x1da439d877b132a) (w 0x1ff43f58edb0ee2 0x1ae402d869d067a 0x1fec28c85b91a76 0x2d02042c7f5136a)))))) (q (q (q (q (q (w 0x5c40a884690afe 0x1ff42dc8d3b010a 0x3792042c7eb0ff6 0x186466d837b04ae) (w 0xa143228227051e 0x16f40428e9d132a 0x1a7434c87fd1cf6 0x1ae469d805b1596)) (q (w 0x1fe43fd84b90a32 0x27446f240858b72 0x22635c8acb1e72 0x2242b985b50109) (w 0x34ec3fe8e7b00b6 0x211a02dc5190b72 0xea476e876f01f6 0x21635c81711db6))) (q (q (w 0x1f32044c28d1219 0xb1c05184950182 0x1cec3bd83df11f6 0x157c03c87710ed2) (w 0x379466a81670f5e 0x2b2c6ca833d06be 0x1fe435c86990d3a 0x26d43f587fb0ffa)) (q (w 0x2e404481510fea 0x3a4466a408f8b72 0x7fa051cde50c12 0x94468f8369164a) (w 0x345c33b83ff0146 0x21474e8089011e 0x54405c89b50fea 0x15e43508d3b0a32)))) (q (q (q (w 0x1fe425c805b0ffa 0x16e42de87eb0ff6 0x28b42d68de4810b 0x146435c869d1596) (w 0x2652047c5b91a76 0x198c0398de500e2 0x3a740b3808f179a 0x1fe425c8b411dba)) (q (w 0x15fc02d87fd0af2 0x1fac3fd85b9010a 0x20d410c40718b7a 0x13ac2018643164e) (w 0x23c5e6867709ce 0x3a743508b4102ce 0x16c2bc857f1dba 0x1fac3fd87f90972))) (q (q (w 0x2142dc87fd0b7a 0x36b2039c071046a 0x1c4039808f876e 0x15e469d8edd1d3a) (w 0x1fe425c805b0ffa 0x2142bf87eb0ff6 0x26d202dc5bd0b72 0x34ec2de805b08d2)) (q (w 0x325a02dc7fd0b72 0x16a038c6b9145a 0x153c5c2405b8b6a 0x252039c5b90032) (w 0x2166fe8aad05ba 0x25655689dd1be9 0x16e401080b900e5 0x2242a78cd480e7))))) (q (q (q (q (w 0x20dc05c80730147 0x8400c806f04e2 0x16e469d85190a46 0x19144ca406f80b6) (w 0x195c12a8227015b 0x2c62dc8d3b0a32 0x1dcc1a98b9d0b0d 0x10340798c610d92)) (q (w 0x3b7437784610e66 0x2fe082839111e6 0xe9c3998abb086d 0x242447980bf0dde) (w 0x41445e883d110a 0x1e8c71d40bf9032 0x23cc60986f1067a 0x5c42dc88a10d72))) (q (q (w 0x30642d82e71032 0x54406081db0109 0x34ec28c86b9017e 0x22bc25c851d0a4e) (w 0x16c2de8819020a 0x2162dc806f1142 0x89c4ea8bdf18f9 0x9c455588c30c8a)) (q (w 0x2fe28c85b91a76 0x2fc0448de919a9 0x9c405880b91bea 0x16e42de8d3b0a32) (w 0x226037808510e2 0x2c635c8cff1855 0xfec3a080ad081d 0x2d042fb80130afa)))) (q (q (q (w 0x231c03881671bd2 0x22f469d85190162 0x22bc25c851d0a4e 0x16c2de8819020a) (w 0x21443885b91142 0x2b6037808910b6 0x2284058ca7f0b29 0x16c2de8819068a)) (q (w 0x21c4044885b0b72 0x221202dc06f010a 0x16cc6fa805b011e 0x21c42dc8d3b015a) (w 0x16e044806f010a 0x76c4848bed0129 0x16f4042887100b6 0x34ec28c86b900de))) (q (q (w 0xa0a02dc5b50b72 0x3d12037c5f70bf2 0x21635c828f1892 0x1e3a02dc5af00b5) (w 0x193c442408986ca 0x153c1e187c4811f 0x6bc64585b90032 0x22041ab8019113e)) (q (w 0x16d42dc88a102a2 0x39ba04ac5b91156 0xf444b28b4905ca 0x1d8402f81670ae6) (w 0x41437c8acf0f46 0x325441187650ebe 0x16e446288b90b7a 0x17e02d809502a2))))))) (q (q (q (q (q (q (w 0x99a056c4b90655 0x2fe39d86f90dd6 0x210c060c0ad116d 0x65443440c386ae) (w 0x54406180c59022 0xd5c55288e0818f 0x21bc2b488ba81ab 0x16c1ab884301aa)) (q (w 0x16c06380c501b3 0x2082062c5bd02a2 0x544063c8110662 0x25402f80c5020a) (w 0x30a062c5bd00b6 0x2540a880f900b6 0x2b3a061c05f00b6 0x1be437586350006))) (q (q (w 0x205c45d8aa70f76 0xd5c42180d51072 0x27dc44840d580b6 0x54406180d51106) (w 0xe1c02f805b012a 0x41406340c3818a 0x16c04a81510186 0x2fc3b240c38b7a)) (q (w 0x17d41ab84f302de 0x206444284b9020a 0x20f445e88af0b7a 0x2540a8805f0186) (w 0xea02fc5b500b6 0x259414282e5053e 0x2c4c479816710f6 0x1d943b086f907a2)))) (q (q (q (w 0x16f464a8823020e 0x22e4468884910ca 0x16e402f802100b6 0x16e406080208077) (w 0xe1c06a40959086 0x16c522809501b2 0x2562dc857f0042 0x5c42bc89e110a1)) (q (w 0x203442c85f50ec2 0x15fc010834d053e 0x8f44158014817f 0x8fc2ad81710bc6) (w 0x30625c87610bea 0xe042818463009d 0x21bc523871d12e6 0x30441c88b110b2))) (q (q (w 0x30636c8c16809f 0x13c4068817101e 0x214c4438014809f 0x30e4088883105e) (w 0x219c42688d50029 0xc5ee4015954a 0x1eec37c86eb1626 0x20e442c88bb154e)) (q (w 0x28e456d4003802a 0xa14001880d102e 0x2fc02783870186 0x8402d857f012a) (w 0x16f401d85b900be 0x1be413381928007 0x1d9443887330dca 0x73c0b8816f17a2))))) (q (q (q (q (w 0x2b6c2bf834d0ade 0x231442d84b90bea 0x22f445785bd1032 0x8402d8003107a) (w 0xe2da85b900be 0x2a943b2819303a9 0xd342da88af1b16 0x77c0828151008a)) (q (w 0x16f440c88c51212 0x16e40018027002e 0x2a9c45d400380b6 0x563b287bb182e) (w 0x1f12001c5af0005 0x59c3f983c31916 0x1d9437c81bf11e6 0x20140568c17148a))) (q (q (w 0xc02d85b90ff2 0x5e00187fb0fea 0x16c00b89f7100d 0xc3fd85b90ff2) (w 0x2ea4068891c802f 0x1fcc0b88ae50ae6 0x1fe425c805b0d72 0x2eba01dc5b90006)) (q (w 0xbcc2e78e990516 0xcdc01d8c9b1916 0x3ec35c833d095a 0x16e42bf80030fd6) (w 0xec42188028077 0xc3fa880500b6 0xfe45ad8c1a8077 0x1d742bc84b90cca)))) (q (q (q (w 0x13e09e877b0f96 0xadc00b803b100e 0x1fe43f6805b0ffa 0x1fac3fa88050b72) (w 0x5e2d780030ff6 0x1b344d5850109e5 0x17e379803b91fa 0x5e2de85b5002d)) (q (w 0x5c461488ff0de1 0x16f43fd87eb1256 0x1fc440287f90b6a 0x5c14287f302a2) (w 0x37f204ac0030b72 0x2540ed85bd02fa 0x3bda04ac0170b5e 0x20143f6804f05ea))) (q (q (w 0x16bc3fe8095100e 0x1fe42de87eb00b6 0x1fc42da87fb0b72 0xe001801702a2) (w 0x8400180b90145 0x374200bc5b90032 0x376407081390542 0x2562dc8c7d0cd2)) (q (w 0x16e435c8e590bd5 0x4e45c740a38006 0x16e435c8695001e 0x21bc4fb887c817f) (w 0x7447468dd88187 0x2e40de85b9018b 0xd8a063c00306be 0x25c5e9800b0d56)))))) (q (q (q (q (q (w 0x16c06180c70d72 0x2e405f835f0146 0x6408281bd0006 0xda4068400b8b72) (w 0x3a2443840a38d72 0x16c0058d8b115e 0x28c2dc8019020a 0x252005c5af0006)) (q (w 0x28dc67340a3837a 0x28c00540bf8146 0x8ec00180bf1c5e 0x194c45b40a38016) (w 0x305c6c585cb1406 0x2f43b2878700f2 0x8ec02d82550202 0x2fe01c833d0b72))) (q (q (w 0x31e2dc8019020a 0x31c6af8e8b06c5 0x64082805b0146 0x2e2d7800b0b72) (w 0xd14567816f04cd 0x21cc39d86f90dd6 0x1d9442888691056 0x28e0828c171d16)) (q (w 0x1ba437b873304cd 0x2bdc38e899b02da 0x21bc1a282e7148e 0x20e4458888310b2) (w 0x6400581050146 0x312005c05b0b72 0x2e42dc80a386be 0x4e42f440c58006)))) (q (q (q (w 0x31412880c7801e 0x31600180b90b72 0x5e0018073002d 0x4140de80bf0129) (w 0x5e0de80c5002e 0x3c6409c80df0ea9 0x1ae41af82ed066e 0x1ce00185b90172)) (q (w 0x2fe0ff82490bd5 0x1cc05f8369018d 0x1ce00185b90172 0x1ca05fce0d0ec1) (w 0x28dc12e4073837a 0x16bc005801700e6 0x25b41e38f04802f 0x1bcc37789ab0e66))) (q (q (w 0x16c04281590b2a 0x37ec010800b0006 0x3aa039c5b9002e 0x7342aa84e505e2) (w 0x318c0388b71044a 0x1382062c0030b72 0x29ea063cda10786 0x2e9406383b5090e)) (q (w 0xc03980c7851e 0x18da068c0170016 0x35668284850f6a 0x34451b800b00e6) (w 0x16bc00b800b0b5a 0x5e00f84c88017 0x28a005c5b50015 0x291c40740738172))))) (q (q (q (q (w 0x1d843b2871f0b12 0x20342bf8345169e 0x205425c881900e6 0x2f424284a080e7) (w 0x2aa412a809500fe 0x2562de800304a2 0x291c191825f0649 0x1cec38f83db07be)) (q (w 0x2d3c3b087650af2 0x254406857f068a 0x37c440c84b900e6 0x202440885af0b6a) (w 0x16e42de88151036 0x1ce005800300b6 0x2c03985bd15a5 0x2c2de89088017))) (q (q (w 0x3a2c428400b8b5e 0xdbc72b4073901a 0x3a2c4168095879a 0x16c14280030d72) (w 0x28e2dc81510042 0x2aa40698a9d122d 0x5442bf80a31032 0x2e5a051c0030b72)) (q (w 0x19ac32d85550bb6 0xdd430d869b0cc6 0x1d7c3d180a3186a 0x16c35c84b9182e) (w 0x5442bf80210006 0x1ae404a40a38b72 0x1f5204ac0030b72 0x21c443c87d10be6)))) (q (q (q (w 0x305c3ae877b1d16 0x2e62dc81510042 0x20643b0863d028d 0x16c05183cb0172) (w 0xa140a8857f0042 0xb5441d40a38b72 0x216443783f705b2 0xa1404a80a3102e)) (q (w 0x5442dc857f0006 0x56403888508147 0x2e6061887080e3 0x1864308841f0189) (w 0xc9c34d85db0486 0xe7417285b71a9a 0x1ae41b780710766 0x1d9438f813b0006))) (q (q (w 0x842bf805b182e 0x17b2038c5b902a2 0x59c05c80710b9a 0x28c3a98e8b159e) (w 0x305c3b286f90006 0x544010857f00b6 0x1d82038c5b90016 0x2e2062c819183a)) (q (w 0x3a2c56780711cfe 0x305c3b286f9018a 0x16e42bf802100b6 0x1c600580a302a2) (w 0x5a422883490e11 0x1ac523832702da 0x127c3bd871d15c2 0x82c3ee85f303fa)))))))) (q (q (q (q (q (q (w 0x841738e8707d6 0x216445788390b72 0x319423640b982a2 0x2fd427083b30736) (w 0x22dc05c886f051e 0x15fc2f8805b06de 0xc3a985b902a2 0x2c0518071102e)) (q (w 0x3f41fb80c28173 0x216405c883b05aa 0x1d4c0388817115e 0x84001805b0146) (w 0x16e400581510afe 0x22d2038c5b50b7a 0x21e2051c8c1017e 0x208447088b70d56))) (q (q (w 0x28c32284e11186 0x544010805b0afe 0x16f404a8a370b72 0x216204ac0710016) (w 0xb645698e8b07ee 0x16c06a8d5f07ca 0x15fc51b80210006 0xb2051c5b902a2)) (q (w 0x544051802d85aa 0x1c400580950b7a 0x3baa038c5af0b6a 0x11a46fe89dd1d02) (w 0x1c40ed800b0006 0xb2005c5af0b7a 0x54c403402d82a2 0xc1fc85730af2)))) (q (q (q (w 0x16e43fc85f10fda 0x1c602d800b0ff6 0x15fc0638e8b0fe5 0x201c5d48de504a2) (w 0x1c41fc85730af2 0x1fb4001805b0ff6 0x16e43fc89b50ffa 0x17c400585bd0fd6)) (q (w 0xcb440040718b6a 0x201a038c00b00e2 0x3a2c2bc87f3050a 0x1fea04ac7f90ec2) (w 0x11a42bf80950b6a 0x16c2dc85bd0fd6 0x54400587fd0006 0x1652001c5af00e2))) (q (q (w 0x33c385400b80be 0x2404457405b848e 0x291c1eb805480bf 0x1c61b88de280ab) (w 0xb0c33980970f85 0xc12a89fd14e2 0x18ec53a40958122 0x1ccc035848a8147)) (q (w 0xb9c1658b9f0166 0x12dc352406b8752 0x2e600185b90032 0x282443d89371a89) (w 0x2cd205fc5b90d72 0xad41478335121a 0x25c3e183f1017e 0xe600182550072))))) (q (q (q (q (w 0x13c08980ad10f9 0x21a4415862f10a2 0x844378a0910f6 0x44c00540ad8b72) (w 0x1bcc4d5896c8017 0x2e08985950016 0x15cc62387db10cd 0x216441383f9009e)) (q (w 0xa3c1cf85210016 0x842da85f1015a 0x29b2005c5b90072 0x26ac4b689ab0076) (w 0x121403f84a08073 0xd9c20a80bd1b42 0xc04b8a610f86 0x368a03fc6b904aa))) (q (q (w 0x10ec03f409797d2 0xe1c00186b9017f 0x23441b08b408187 0x147c08984b902e2) (w 0x14ec4e083e30a42 0x24ac72086f2818b 0xf8c08982e70972 0x33e2dc853b1382)) (q (w 0xb9c25c85db0505 0x14ec4e083e3019e 0x1ec21540cf8b72 0x109424f836115c6) (w 0x19c410284010fa6 0x3d405186b302be 0x209c42e8003079e 0x189462f40d18ae6)))) (q (q (q (w 0x102c33182770d5e 0x26ac3d283970cb6 0x3662ed85bd0d72 0x70456182911a71) (w 0x37e379877f0eda 0x26ac06c8ce1072d 0x344333824d01be 0x15cc433833d1752)) (q (w 0x210c07d810b0222 0x12e403983f9009e 0x5644138be110c6 0x1ae442c886510a6) (w 0x14ec1c385bd0be2 0xf9c45b40738b72 0x44c74588b91106 0x14ec2da80cf00e6))) (q (q (w 0x2e00580c30b72 0x1ce43882b500fd 0x1ae40398387017d 0x33c74540738006) (w 0x44c45780b110e2 0x271c2dc88a110b6 0x16d4005888500e6 0xdac37f8a608017)) (q (w 0x90457340738006 0xfec0b7873d0e7e 0x198c2bc845d1682 0x2a2434e887d0446) (w 0x17c400186b906e2 0x17fc5d6407f90e6 0x2c62ed86b90486 0xafc16284850b89)))))) (q (q (w 0x375422540bf850e 0x2fc05880c399ce 0x44c03f882d050e 0x16d443788510972) (w 0x16e4010851f0a36 0x1fe0018519181e 0x1e74058c48514f1 0x31e0428ba5018e)) (q (w 0x1fe28c807f051e 0x82439e87ab1789 0x1d7c24d87a306c2 0x15dc2ba857900c6) (w 0x12e41fc81131966 0x21cc415885110f2 0x31c86910de 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,539798076311401317939133284383),(1,1826968),(2,15100993671),(4,1761313),(5,74961924220797987607281695),(6,554651545608169674432371097633),(7,98967590600851),(8,614076294640216609290952581153),(10,8762624936448243132231489169858582),(11,2619590790750765441034),(12,14362820694),(13,539798076311401319588400726047),(16,14362787926),(17,103375185313602399407587400),(19,14362001441),(20,26217079552327044783246324607328581343403036573718),(21,1728663),(22,15436619949),(23,9298167925029865488417),(27,8523395666734004052001),(28,8539508527291192037298493272285206),(29,127243907022870158676254742),(31,8486511185786645037089),(32,8265006138415519318049),(33,100065826226209),(34,12214255649),(35,999915679065972878),(36,864777996786737185),(37,106112536551457),(38,14765744336),(39,309521583406466637507410018336),(42,777520040111880527554663555094),(44,15100698736),(45,30829084315358019092299782),(46,15503908953),(47,8265123232001669980187),(48,136354542829622),(49,2431042594405875800850932428404005472645152799),(51,9150621010532305518689),(52,8486511185786644996129),(53,4560672553060346798519302003057408087020535839),(54,8302034737850295124001),(55,17115656360431076157566888998676455450),(56,9187451425743409717398),(57,136904701632695),(58,15100985398),(63,5050891987011745276506371747217439),(64,126943040793679835678834718),(65,15385107025064159043639),(66,1121518917258797237),(67,69822550470225539537248286),(68,1598832848935682120),(69,123157584338977),(71,74961665822243225328615488),(73,8265006123571307733025),(74,127008559784081),(75,1117019716349018295),(76,126456790737055),(77,118210453299335),(80,117570065252510226595323919),(81,139102986543285),(82,10671513712),(83,1417361),(84,3288653839),(85,15101255873),(86,337597330892970074906862197516177697407007),(87,8523382156486488776734),(88,122609171144877),(89,19647258443769187041280026),(90,16711950529),(91,30906822692825546287289583558893584390),(92,1004403333761417302),(94,101716906524814),(95,14966694054),(96,27506309415035393538449430),(97,124259780632746),(98,528159444072965385446566410640600466718751),(99,75264155671194196648575146),(100,999904680996634657),(101,10738720921),(102,9664471073),(105,4340886313113935471020232163983390),(106,1017936123883061420),(107,40877493286866794838342464823359701023),(108,4694651268432083198475524875737437331878764626),(113,14698045552),(114,5131994387723542421503323778326561),(115,14429937823),(116,36390740115879210503304710186944684046),(118,127004331729034),(120,9335169517712632627380),(121,1787984033285242952),(127,539798076311401316838078144537),(132,42041298014327739239565675992766488609),(134,1040433778034130967),(135,10738720922),(140,16980385945),(143,27808651550404043046469658),(150,127008694263950),(151,4685776416520954285562809484050463),(153,12282224791),(154,3689583026114675408911),(159,1112512817717256407),(161,123705729663118),(162,986388384355237942),(163,71334888480496226650529822),(164,36572035410388216220696601),(165,1794187),(166,1139534415481479383),(168,1581239),(169,139104932823221),(170,1008905832937685025),(172,14564114486),(185,14942272559708702466054),(187,106115221422225),(196,103916399624360),(207,12550594695),(208,6862900447730471485473),(209,8265109703064537874528),(210,8154397714523997978760),(211,139103321661585),(212,67706930159792552986853409),(213,106113476534302),(219,7859263322892843270280),(220,12618117929805699014681),(227,135801901146166),(228,10738720915),(229,127008022667406),(231,4612231001816558919705),(232,127005875413142),(236,299607786041985620508739362830),(242,6369444181292312450041462837887002),(245,36572183006858804033962009),(246,36572404390320531703070746),(247,1059729870828753391250112397338),(252,29622040279825436851494950),(253,51683755756557914004045850),(254,71284395073523871631588048679280517142),(256,309521583221999196218746953783),(260,1805998431794724936),(266,127006143774879),(267,123709823656081),(270,3689583026114675408906),(271,15791282218584441806874),(272,1414215499172503607),(273,76171514154724468523966617),(274,94018043199622),(276,124804368777350),(277,1121502422705201312),(278,104878779373510317423648799),(280,95117554827398),(281,99515601338502),(284,8043492068447883051041),(288,23757373539),(293,126456052310155),(295,1933451),(300,14698078355),(301,1035930730847387782),(305,87971601784967),(306,9150449851753615007760),(308,116010692018355),(317,1121523313359126711),(318,4611978784842451247129),(319,120960977649869),(321,3615971711097099403295),(322,16980123835),(324,1540347076943732806),(329,9335165012465482915982),(332,1414190210337841178),(333,12953542809),(334,63145347823020697107979014712485896223),(335,1116998272919207993),(339,124258371403944),(342,15503540359),(343,15101313177),(344,9334921798841600917665),(346,15503679623),(349,122059549622414),(350,9298167939323516395550),(356,8043645209524696244251),(357,123616834470152191827386402),(359,136904298963104),(367,76473708666583888547807384),(372,14698602643),(373,4125806661722647056822951430598892224627671074),(375,123709756735648),(379,100067639189650),(382,1067475171706224782),(386,14315123814493300858897),(387,232727146903581621919386380853788490847836115717849105),(389,990879888884989979),(390,105565264421008),(391,123709823385745),(392,65590940738811861810855958),(393,8117508746471296729232),(394,127005002817671),(397,309514329630048393312789061646),(399,71952822241183772580715340377056829472),(404,869296444452053104),(406,10201391128),(413,15101264032),(416,123617129618052973334986786),(421,127008425828554),(424,11806479223652350337056),(429,136904701657257),(433,15436824666),(434,1824012830304206920),(438,539798076311360784441431810070),(444,15052993577442018517068),(447,8265141265648747413646),(453,94905288935630121780789279),(456,27506087995559712257204246),(457,15839543483),(459,103371201177208931308200006),(460,122056462221451),(463,136351992594552),(464,16644530296),(470,37781330205425513064038426),(472,1013431976714764481),(474,136904701427881),(477,12550619278),(478,10738720907),(480,7084369466306188484638),(492,4340886313113935682692713923477534),(497,9150593986729276547159),(498,126455918198952),(499,36574175444400187866800160),(505,1013431976513429702),(506,138553633497223),(508,252569087859954016349906550816),(512,14228750536),(514,139103321718937),(515,1108003718316875911),(516,139103322177696),(518,1837523629186318408),(523,136354945843415),(526,14698602631),(529,1035951624051933389),(534,11585573202866460909618),(540,999920627875446926),(543,118761685704839),(544,1400669517797580822),(546,119311441690777),(548,864777999538323489),(549,124259780657322),(551,11611021454),(552,1769933346462318598),(554,139103389311181),(556,120960977551494),(559,8302034749397180612748),(562,139103053766856),(568,864778000075456545),(571,5111707020012651614580096152895518),(572,15503966343),(573,15168282765),(576,11437526309087280939033),(577,67103316034431699727360147),(581,15089702383366206349318),(582,15101231313),(588,123709823844564),(590,4132561611054912176172),(605,27112816739),(607,14698102799),(609,9187577553475373555912),(610,136904298930380),(612,1254459670602641915910),(613,103371201042062459512487958),(615,80273946493040),(616,61479310120979652655408114430147624994),(618,106113475756062),(620,16510623963),(621,14832853192),(624,16913285307),(625,136903761952921),(628,15503941815),(630,94909015754472937713262642),(631,1121520016971997386),(636,135254359924871),(637,16980353224),(638,1107986125795041427),(642,127008022642830),(643,8191340771957957787802),(644,139103322112159),(645,9113587888804125139090),(646,819738702582046743),(651,127008023134358),(664,26106183779),(666,1121520016703504534),(671,136903829151945),(674,9335052420824927125704),(675,19647258443769736931442730),(676,9187437916593795047574),(677,139104932864160),(678,1499200),(680,139103321989273),(683,19647110820264355939172366),(684,8264983605017978347550),(690,14698487950),(691,106114953126023),(692,37783396371375504717447200),(701,83569393803297),(703,963870386419859479),(704,123709957546129),(709,15503917271),(713,123709890978001),(714,10552379831124628865055),(717,9113587888805333164166),(718,98967859069096),(719,1135037412252590240),(722,106114953126030),(723,460569009612011408488095957134),(744,123709823844560),(750,896319140855398538),(755,203424282624101),(759,999919527357120666),(761,12987016787981636984849),(762,36573363742594709521121305),(763,26297162157928485549760538),(765,120409946636442),(768,123709958062240),(771,123709622509771),(773,123709890977992),(775,37783101264017565484982304),(782,76171514222282312030781640),(783,15101305032),(785,12214657078),(791,9150449853955188408377),(795,98967590600846),(799,981886980864598043),(803,26106265702),(810,15100747921),(819,819754099772031030),(826,14228791441),(837,136354877866097),(841,1013393482733314071),(842,98967590600871),(847,8264920551324593168415),(851,4464503917492159569945),(852,14698102926),(853,309514329630169990502728065046),(856,1013431426153185422),(863,8486502190684971319430),(865,14315123789751604543522),(869,65289705903524282327285908),(870,3449143),(871,13959946379),(873,3547451),(874,37781330205429911982964758),(877,138553633112107),(883,139103322177695),(886,26296202859679909463449626),(887,3383583),(891,3514655),(892,3547423),(894,14647165183078376472610),(897,26576027750),(899,11806461178467179749408),(902,8486502173637977514081),(904,26599578080275080573018137),(905,14698619084),(906,123708548309127),(907,916151800548384049512738865168),(911,3547447),(914,3383611),(915,127008022716566),(927,3689727158897085054986),(934,1851531),(935,3318087),(938,842273745968119942),(940,76470461742367347477454985),(941,1819510327235371014),(942,3383639),(945,3514711),(948,3383643),(951,3514715),(956,711649014735487006),(960,138553633497235),(962,1035908187906162790),(964,80273610948720),(965,1116972981198831736),(966,15200626076826783178769),(971,12617998490),(977,3416435),(978,3449203),(982,999886538786676871),(985,4612231016111217016920),(986,12550742158),(990,16644882552),(993,1004403334365520010),(996,42041297796418856933272514776873041942),(997,3383667),(1008,8486367051903113371681),(1046,837768498281513018),(1053,981883686357368922),(1055,1008886590141939808),(1057,36574175444400737622622240),(1061,8117508748120295637137),(1078,567633026705406755305683358457672637825046),(1083,916150590515489564037988368414),(1133,1117015867252408409),(1143,9150621011629736509529),(1144,1117015863091658841),(1145,10551947470165694996502),(1147,122059549188238),(1150,3449209),(1154,26599578134303431016497166),(1156,1008911880251703329),(1157,309520072249192106574746091552),(1158,842273747645841542),(1159,8486484160886587252763),(1160,2892063),(1161,37782916774043986778521632),(1163,711647912471961630),(1164,14765744338),(1165,106114684551229),(1171,14698545287),(1173,86441553801713007995387935),(1174,94018847850526),(1178,10551947470165694996494),(1182,1013431975237787790),(1184,7969822186296669536401),(1185,11437526296992653131814),(1189,134702389682331),(1190,309514328670813196232205615135),(1191,127006143553671),(1192,88520954478656),(1194,8117436690526526242970),(1197,14899929271),(1198,19647258394216945615552526),(1199,103912170848314),(1201,8486511163792654278743),(1203,15503966423),(1204,968361891486441614),(1206,103371201321342811081539606),(1208,14027432106),(1209,3514721),(1210,12987052816778924843040),(1211,309514329630138468605683433504),(1213,7017939054247568540749851177074694),(1215,3416379),(1217,1008927827263717472),(1219,539769061058762446553242501160),(1222,127008023118026),(1226,1008923974476628057),(1227,9335065931070697578586),(1229,3383607),(1230,9150693073077031714958),(1237,3449175),(1239,26599578080272879938953242),(1243,12953428128),(1244,139101174341792),(1245,12953428121),(1247,1396148323769171990),(1248,9150593984536427307062),(1250,3416445),(1251,9150593972441799458873),(1257,9150593972440189042721),(1259,9150449851754554531870),(1260,1116998272918880313),(1263,12550799526),(1265,96718677800160054364004384),(1266,10671571094),(1270,1414163272303042586),(1271,2015457),(1272,58035080966592741019230241),(1273,3416411),(1277,1013431975707672735),(1278,127005875323022),(1279,1035947767908458579),(1282,123705729695886),(1283,134702658117778),(1284,9150593984536695742522),(1287,138554371612844),(1288,123159598211216),(1290,35062206468091818094813210),(1291,3039553),(1295,37783211994006760236449824),(1296,37783211921949166198521888),(1297,227808473500905415388657041430),(1298,3039543),(1299,999917328333389959),(1301,122059079401553),(1307,1884387),(1308,1135043456143368222),(1311,135797739929686),(1312,122059750563975),(1314,1116992773347090489),(1315,1396148323836420118),(1316,1035927981263085710),(1318,19647258443765338347929626),(1319,37783211921946417352228890),(1321,8486367044206531452959),(1322,14698463374),(1325,122059348115591),(1326,12550799502),(1327,8539466438836770384869218417262614),(1328,1040432681274515590),(1329,111063225254061),(1336,100616656527502),(1339,15906218126),(1340,12684992654),(1341,11409891470),(1342,1139516820744831129),(1344,8264857502583775559738),(1346,135800424751254),(1347,123709823844512),(1348,9335174020214291865753),(1350,27506272463000450896314394),(1352,12953493657),(1353,8486322015906839584791),(1354,13960298655),(1364,810742502202261534),(1368,13557612703),(1369,106115020226720),(1372,9150296712868308394014),(1376,139104060383445),(1377,12987016787981636993041),(1379,15101149329),(1380,9335151503315867803803),(1385,15436333086),(1387,16926990841650492131688462),(1388,14697603155),(1389,4464634533428104454169),(1391,134702725243050),(1392,29319698112917294823981078),(1393,29319698112917294823981070),(1394,29319845736440270149648410),(1395,4280086028447740739658),(1396,106114214789273),(1397,139103321940141),(1398,16980394189),(1400,126458737115275),(1403,16926990841650492131721238),(1404,139101174431903),(1405,1035907086716248113),(1407,139101174431897),(1411,122059347337287),(1415,139102986346675),(1417,10551929453568162258970),(1418,1067476821644869837),(1419,7121289988699447361689),(1421,4503237210804313755287719671758870),(1422,1765467133854670854),(1429,11437373169657520209951),(1435,7969808679346279465096),(1437,118208171556999),(1438,1108012513067081799),(1439,16711999710),(1442,103371348841224717371850774),(1443,17833722122367609568706582),(1444,139104597278907),(1445,138553633513674),(1446,138553633497292),(1447,12618009843415447429145),(1451,1107987775196831897),(1452,15503966391),(1454,710654055224876170918406578202),(1465,37783211944481459865616416),(1468,842273197286178962),(1469,29319845686869884500394006),(1470,12617998475),(1471,8191345281055948701898),(1472,123709756719309),(1475,106115422855322),(1481,138553633497302),(1483,136904701657289),(1484,139102986518701),(1486,11806479192865622130720),(1487,11806479192865622065184),(1488,1139544860908806325),(1490,846779546498138282),(1491,16711925975),(1500,8043645194136902647841),(1505,11584893080700599877643),(1507,139104865493165),(1508,15436529718),(1509,16443465941),(1513,138548264124550),(1514,1040453573673566409),(1518,10551929453568162258958),(1522,9150296712869919252510),(1523,139102986379445),(1525,122059751006406),(1532,12987052816778589241376),(1533,710644683172109104193011449878),(1534,127008492830855),(1539,127008022683795),(1543,1121523315305160857),(1544,2015451),(1545,4543710409148386094868209466605594),(1547,1540281106246066198),(1553,27808651550416138681237526),(1556,36573400654127493898756127),(1564,14899789963),(1565,16711925943),(1566,12765556774406822780959),(1568,111830250545357214578073655),(1571,57128644878783260614418486),(1572,16443203765),(1578,12550815898),(1579,206716307021912),(1582,12766061179764983947295),(1583,127005405561001),(1585,102816485294234),(1586,103366643761299),(1587,13960265887),(1588,14698545350),(1591,869296444452053046),(1598,127005942538390),(1599,80273879416966),(1600,1396148323836420134),(1602,2213875032013177929754),(1605,12550856839),(1607,15168397482),(1608,8043744286519219970071),(1609,13651113082135461191735),(1614,7711585796857653264529),(1617,8191340774706736480402),(1618,963870386017198219),(1621,999899733798363233),(1622,14698561690),(1624,15168282794),(1625,12617969311018801094687),(1626,1008911880251637793),(1627,26296202859679909463449614),(1634,87971601760391),(1637,1040432129505370247),(1646,12416532649),(1650,11611193486),(1651,16980394157),(1652,102815948292238),(1662,56826413423925238221193367),(1666,15168258235),(1669,106115422920864),(1670,11812397191),(1680,114362968227982),(1682,139104060145757),(1683,14698545294),(1689,1117015863091470423),(1692,1558295504688332826),(1693,1117015867252736089),(1700,9335043392731595620505),(1702,3615971714397513334806),(1711,15436562490),(1716,4503209975216312363331333216944154),(1719,106115221594271),(1725,138553633112234),(1728,138553901154417),(1729,828762948696793223),(1730,16913318012),(1739,1013430877135913114),(1744,124806650757288),(1748,138546586230896),(1754,120410617757850),(1755,12987016787981905428497),(1774,127006546411689),(1776,1022419932166848682),(1778,810742502202212376),(1780,1008909131271159904),(1784,14966013982),(1788,15436873824),(1790,1008893188151312417),(1792,1035926881885814886),(1794,11437373169657520111647),(1801,8486213926217247629345),(1806,113643491624268673533354039),(1812,122060556427411),(1814,12282364039),(1823,13651032017342168522807),(1824,8539466439748039542110470267093014),(1827,1008911879848984609),(1829,106115221364797),(1831,69823805015474982675021977),(1833,126453636219014),(1859,981890834323800154),(1861,27506309415035391927640086),(1876,87420973432966),(1883,8043492068451037167649),(1888,4612231016111217008728),(1894,15436611648),(1896,138553901957259),(1897,302186860561159425336813953943843381657614),(1901,12765561280206010277919),(1902,27808651527885493341773846),(1905,15975443353523980730400),(1907,8265123235304366096417),(1912,15235293337),(1915,8265010643114659086369),(1916,12953550993),(1921,67706930290403540391215137),(1922,1441254689458290720),(1936,16980222122),(1937,14698619081),(1945,26296313544650700127199258),(1946,1400667868462891030),(1949,1292583126673473562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2141fc8c471749 0x8442c8159104e 0x1612067c28f0b72 0x261c1ee8775075e) (w 0xd0c23186530412 0x12d421388b7067e 0x25b478285c70b96 0x179c6598397182e)) (q (w 0x1e8c4d587330ef6 0x165437886f30dde 0x1fc03180cf0226 0x1a1c2da85bd0be2) (w 0x18e2dc80730042 0x1fe5d280b114c5 0x26ac6598519018d 0x12e414785950de6))) (q (q (w 0x18c457887110b6 0x2c03980210b6a 0x183c48540638b72 0x198c2bc80b18752) (w 0xdc4544869d10ce 0x3492063c0030d72 0x12143318ae714f2 0x17fc3188699089a)) (q (w 0x1ae4673863d0bb6 0x1dc2067c0bf050e 0xea476d860f1dc6 0x199c06788670af2) (w 0x214c43184b9018e 0x1cc01085b510b2 0x31e0018c0f0b72 0x24ac1418a5f0de5)))) (q (q (q (w 0x34617381130972 0x22ec22e806b06f1 0xc17d8a890446 0x1ae45888390a32) (w 0x127c1ee83a5060d 0x113c16087dd058e 0x1bdc3998bdd00f2 0x90c193871d1336)) (q (w 0x1ac41d8287017e 0x220c41c88b1116e 0x31c08982e701a2 0x17c40018519181e) (w 0x16e403980210b6a 0x1cc0ac80c680d7 0x31e27d8152817f 0x2b0c0b4816d002d))) (q (q (w 0x25cc0df8bdd072e 0x5e08986f70ec6 0xd0c5cf82eb07b9 0x1e9c5238055067e) (w 0x5c39c871d0e56 0x220c41c88b1116e 0x2fc08982e701a2 0x16d42de85f100d6)) (q (w 0x16e403980210d0e 0x22bc068885a802f 0x842da8063002e 0x2e2dc800b00e6) (w 0xf0c5be8c650ef1 0x16f4407892d056a 0x1564218820802f 0xaf400b8387010e))))) (q (q (q (q (w 0x20242da85f107f2 0x20542908df11022 0x16f400588190b72 0x5e2de800b1046) (w 0x2aa2031c36b04f5 0x24b4607808500fe 0xc2de880f00c6 0xfe479082bc80c7)) (q (w 0x24b4031851909c6 0x20242da85f10006 0x16f42dc88151032 0x198c05840639be2) (w 0x2a2434e82bd104a 0x206400186b906e2 0x33c053847680d7 0x16d4607806b1552))) (q (q (w 0x37c425c88191022 0xc41085b9102a 0x5c03183870b7a 0x1ca41c4406b8016) (w 0x51c31583a301b2 0x28c31d82811552 0x15cc15e8b991e42 0x146427183f908a6)) (q (w 0x1cc40682e700d6 0x16d42f8800300c6 0x37c425c88191012 0x16f42dc800b102a) (w 0x3c0c1dd400b802e 0x2c65a894f0122 0x1ca41c740178b7a 0x176c3198e410502)))) (q (q (q (w 0xb9c69c8283089a 0x12e40b88113045a 0x16d404a8ee70086 0x9c00180170082) (w 0x16f44e98cb50b72 0x1b6c1c740638016 0x390431b8729018e 0xa0c2ed8b9706b6)) (q (w 0x12e40b8811305ce 0x1cc773844f0086 0x5c02085b50122 0x32d42dc80270006) (w 0x5e03185bd0016 0x1ec41cb8b3d1c39 0x1e9c3e582430ec6 0x16f435c8e3f03f2))) (q (q (w 0x185c70e40638a42 0x266c3b187b10046 0x90c3a789430e3a 0x176c120899d0f1e) (w 0x10c173882100c6 0x274c04a85210782 0x10440c85f10d72 0x2442da88110ab2)) (q (w 0x12e42de8cb50006 0x2c01380171be2 0x117411140638b72 0x18dc02b8a890e7e) (w 0x147c607855d0abe 0xc28c85c30a36 0x15e2dc80270972 0x152427186751a41)))))) (q (q (q (q (q (w 0xed431b837100e2 0x35341cb80fb0816 0x1e9c3b1876f00ae 0x9c0ed85bd1c7e) (w 0x24422785b50b72 0xc039804305ce 0x2d2c185811e8087 0xea4229847b0502)) (q (w 0xbc15e82231af6 0x2e5c31b80c701ea 0x18c02185db06b6 0x16d40488df1089e) (w 0x32d42dc802703b6 0x156402088191036 0x2c00180171022 0x2e4010400b8b7a))) (q (q (w 0x44c4df40178b72 0x16d4056880e8087 0xb9c03740578b7a 0x5c425c88dd10ce) (w 0x1da418f885280c7 0x1aac76d81130ee2 0x2c35c80630af2 0x1ae45ab40638972)) (q (w 0xa1c061406b8006 0xa9c242863680df 0xc3e180d500d6 0x1a2c46d406b8e9a) (w 0x275c02a40718a42 0x188a02ac8111046 0x1547458a930226 0xd1c421407180e2)))) (q (q (q (w 0xf8c45c88b710b2 0x16e402b80711106 0x1d3400b85b50b7a 0x2c51b806f00d6) (w 0x1c643686f080af 0x18c5e4892b0226 0x5c25c806b02e2 0x2c51b874d00de)) (q (w 0x18e00585bd15a6 0x2b4c039c1131d15 0x357c031851902b2 0x1ac3a680170b7a) (w 0x15c0058a3700de 0x37e400585b506c6 0xf40d240178016 0x2b7c171825b1742))) (q (q (w 0x121423e823718c6 0x341406a84e10896 0x1bc0358017051e 0x5e0058a370006) (w 0x2c2de80490fc1 0x2e0058df9002e 0x176200bc4511639 0x16bc00540498c3e)) (q (w 0x3bc472786668017 0xc54889bb040e 0x20b202bc00b02a2 0x26ec1038ef11c9e) (w 0xc02b80d11522 0x16e400581510042 0x2c14d800280af 0x3bc4727883a80c7))))) (q (q (q (q (w 0x15c54889bb040e 0x16d4005800300c6 0x2acc227863680af 0xc57482dd0122) (w 0x36007800c80c7 0x76c57481551376 0x15c0ed80630006 0x3e2d781bd0016)) (q (w 0x26ec1038ae907c9 0xc007800b1522 0x2c2de81aa801f 0x31f2001c003001e) (w 0x315c468400b817a 0x9540e8800a801f 0x238c1d489ec8017 0x7b202bc88f10ca))) (q (q (w 0xc5ac40638752 0x17602e801880d7 0xc25c81711da5 0x1fe00186ba80df) (w 0x2b8422281031009 0x304a042c519118a 0x270429082e7068e 0xc6b48490810f)) (q (w 0x28e2908072812b 0x24ac053c0790219 0x1cac37b893511e6 0x15e0b8886500ae) (w 0x2b628c858b1411 0x25c048862913f9 0x1e45714097958e 0x14842c580188163)))) (q (q (q (w 0xc3a05cc8430a32 0x30e2d180bf841a 0x155c38182cd0df9 0xe9404880790fca) (w 0x27640f6812f074e 0x2114466863f11be 0x1ac2f8886310f2 0x18bc4218870818f)) (q (w 0x23ca067c0ad10f6 0x1ea437c89350142 0x28617386c309a2 0x1bb457b80a70aad) (w 0xe9c1d280a10686 0x5c42f882d10166 0x14c406240a185ce 0x6425c80730506))) (q (q (w 0x29e43282e7118a 0x162c20d8a2b0109 0x1f9c04888f7014e 0x219402b86a10142) (w 0x5c42f888d11092 0xc03580c7019e 0x15dc3b4897a810b 0x1dec03e807b0216)) (q (w 0x2fe40378e8b07f2 0x127c2c580191382 0x271c132882702b2 0x33c0b885f1068e) (w 0x17602e884280df 0x1ee3e987df07ce 0x21c08985f310b5 0x23cc07d85050032))))))) (q (q (q (q (q (q (w 0x1ce403c86ef12e6 0xb441ef85570e66 0x5c40de806f00f6 0x3dc4a0406f819e) (w 0x3a2c04a80fb0cea 0x72c00c89c10972 0xcf41a38a4502b2 0x3ec5a3407b82e2)) (q (w 0x1f62c5850502b2 0x21c039884310b5 0x24403d807d0032 0x33c0b8808500de) (w 0x1be03581bd018e 0x21641f3834700b9 0x1bc45c88b7115e 0x2344050405d80d6))) (q (q (w 0x1be432887b1092 0xa7c03dc69315ed 0x1a8403787e7034e 0x219402b817105ce) (w 0x106c1f9405790f6 0x5a037c0030b16 0x5ac27b80250a4a 0x44c7028cb302de)) (q (w 0x1bc00c84b91626 0x1ccc377899b0eba 0x20ac2f882d107be 0x308c2b980be802f) (w 0x102c00c84b90226 0x2b1c248812d089a 0x5c3ea84ab0122 0x31c02b88510c5e)))) (q (q (q (w 0x5e001806b00ba 0x15e02b834700e9 0x56429e82e700f5 0x3ccc03a407b8b16) (w 0x5c402b807b0032 0x17403580c7002e 0x266c6488a46802f 0xb441ef873300de)) (q (w 0x1fea02bc859116e 0x1a9c10688bb132e 0x64648840b0daa 0x1f74048812d127a) (w 0x22e442c834700ae 0x1ac02e801710de 0x16043fd40178006 0xd7405e40579772))) (q (q (w 0x332c12a809114c2 0x6f402eccb51212 0x1d8c0488b4480f7 0x291c2b1871d089a) (w 0x1144e38113045a 0x32d402f84b900f6 0x6f402089d31dce 0x5c00481e7004e)) (q (w 0x195440140418006 0x25c036407b8892 0xc00b8041037a 0x1f542c087f280db) (w 0x289438b407d8006 0x11c40088405148e 0xb9c004802703b6 0x104c0244011808a))))) (q (q (q (q (w 0x24404a84910a32 0x1f40b880110956 0x12e403680450226 0x78c01381db037a) (w 0x10400b800903be 0x77c02080570006 0x4600181bd002e 0x162c0e585190161)) (q (w 0x111424a8bea802f 0x642c5841b002e 0x214c0f587f50146 0xb2444188850a9a) (w 0x20a020c00310d2 0x24ac37686f10d12 0xb9c037801900e6 0x220c020854d10a6))) (q (q (w 0x1532020c8690592 0x42407240498022 0x123c023802f01ee 0x32d444280910af2) (w 0xbe00185731212 0x90459583410f21 0x1ea41d582830e3e 0x22443328c41142a)) (q (w 0xbc5638471080a 0x8b46148d39089a 0x12e4024804505ce 0x1040ed8009004e) (w 0x220c1648869111e 0x6f4008882f110e 0x27426740118be2 0x1062748010805f)))) (q (q (q (w 0x3a2023c00317f9 0x15942b880790966 0xd2c00c84db0306 0x11c3c584590ae6) (w 0x52c22b8865118a 0x44c01d40498006 0x1ecc2cc88668077 0x25d43bf803b10c6)) (q (w 0x15cc1a580190a42 0x11c22c403b88ae 0xee22b803b00af 0x6408986d51305) (w 0x271c02384590696 0x12401d887110b6 0xee00884570082 0x17ec24a8167002d))) (q (q (w 0x162c20d898d0a82 0x2c1c4d7401788ae 0x44c58d816715c2 0x23c00b80190a42) (w 0x223c0de804110a6 0x4422b803b110a 0x2f2c56440178006 0x163420484991b2e)) (q (w 0x164c5ea403b88ae 0x15c020c0030c16 0x4400b804988ae 0x104c2548488802f) (w 0xf40db40578006 0x246422c8b7f0056 0x4422b805709b6 0x32d4484800903b6)))))) (q (q (q (q (q (w 0x5e00181bd002e 0x5a015c4db08b1 0x21e2008c0110092 0xc3c2384017819e) (w 0xf600181db055e 0x7ba036cbe70665 0x24d42ab86f7058e 0xe3c122813480fb)) (q (w 0x20e4cd87251286 0x101a042c0111abd 0xc38680878d06 0x169c587806c812f) (w 0x3a2c57280fb0ae6 0x27400c85210972 0x1c346558097000e 0x1f2036c00302e2))) (q (q (w 0xb9c03ec171068e 0x2a40fd82c0812f 0x20c39983df058e 0x233446c809700f2) (w 0xd1c0f683a7074a 0x20e173836302e2 0x25e4cd872503c9 0xb2c2e485770819)) (q (w 0x1ccc3bd83df0ca6 0x14b403e8079012e 0x210c46488410a56 0x7b41d280830c8a) (w 0x1b45e482e7068e 0x28dc1b1817119ce 0x4404287bd1bf2 0xc043806680db)))) (q (q (q (w 0x6446d828880fb 0x295451385450816 0x38c01787890aca 0x20e00184570296) (w 0x137c52683a31095 0x59c23285450962 0x328c2b282fd058e 0x1c493809d1c5a)) (q (w 0x1154389870d087e 0x115c31982810c56 0x13b2003c003146e 0x159469387650da6) (w 0x20e071802f0106 0x1164260848308c9 0x23bc00c841d1ca6 0x20c322884307ce))) (q (q (w 0x1c5e482e7068e 0x28dc22a87bd1abe 0x37e400184570296 0xe2a003c01100da) (w 0x1c943b489c5053a 0x1b61d487330e6a 0x20ac00c8a09009d 0xd441aa821c8107)) (q (w 0x288442e8051052a 0x242c0318a4f00da 0x19940b885790636 0x317431940518752) (w 0xeb439982810ed2 0x2dcc1b14063973e 0x1f6008807c80db 0x6403e805106c5))))) (q (q (q (q (w 0x19941d4806d0a42 0x394a028c0110f7a 0x1443c083f50296 0x4451b8d5f1b0a) (w 0x1e0088df9000e 0x62028c0110f79 0x1c4c01d406d8d06 0x200c07f886280fb)) (q (w 0x16472982af000a 0x28dc576807d0e9a 0x256c5e440858006 0x5c42fa81eb0032) (w 0x2002043c0031abe 0x21c04286450232 0x28dc576807d06c6 0x14400380111b0a))) (q (q (w 0x21629e801880a3 0xea406b806300d9 0x195457d406382e2 0x19141b1880100c6) (w 0x3b4472980590f02 0xd1c1ab8bc9000a 0x1ef43508a37067a 0x5c42c140598006)) (q (w 0x127407982990ee6 0x23f434686490866 0x1cdc2f284670e4a 0x288450f84d30e66) (w 0xea402c8569173a 0x1443de86651abe 0x3b3400880070b7e 0x125402640078022)))) (q (q (q (w 0x1364ba8bf90ae6 0x2c6a028c42300f9 0x16600181bf02ce 0x1c0f380111bf1) (w 0x294c32a8e1280c7 0x191403d406d837a 0x440de806300da 0x322003c00703be)) (q (w 0x1c76640638006 0xc59f40078022 0x1ee0018c3a80db 0x21e2278a710c6d) (w 0x16e130821b00b5 0x26e416e8a7d0b39 0xc9a050c21115d2 0xb9c523816900b6))) (q (q (w 0x166488805880b7 0x1d4421284b30045 0x59c24585ef195a 0x1d740e181c10222) (w 0x1343c3877b0df2 0x209c00c85f108ae 0x16fc0a889c110ca 0x107c0a240238006)) (q (w 0x8c03c8a550d52 0xd943ad402382a2 0x12d4213802508c6 0x3c27a85cb0b8e) (w 0x2b642e3400f920a 0x191c1824025920a 0x1f9a054c5c91b6e 0xa447180a90142)))))))) (q (q (q (q (q (q (q (w 0x148c02384590ae6 0x23440128d330a36 0x10c10d8457009a 0x1bcc37786cd0ef6) (w 0x16fc2f883d517ba 0x9601180190226 0x59c22c857316f5 0x349c354841f092a)) (q (w 0x9403c845714aa 0x8e00c80230226 0x960a8806110b5 0x241425981831b69) (w 0x10b46da40298226 0x197c32e84b30bb6 0x1a24014406188ae 0x32dc0a588c5107e))) (q (q (w 0x1164030804105ce 0x1bc44bf87a3008e 0xa622b82e717ba 0x29542b2841f0055) (w 0x9422b802900f2 0x162011c0190046 0xa622b804d0a42 0x2e0402087130761)) (q (w 0x44c22b802910e2 0xc00c815110a2 0x1c4a011c02310f6 0x11c112402992e2) (w 0x31a42838c070052 0x106c0a584571e46 0x8e00180230b16 0x1dec0218261001d)))) (q (q (q (w 0x1bbc47e86cd1356 0x44c5ee8ad70de6 0x25cc2f9400f85ce 0x5b402d84c90e3a) (w 0x3cd4193402982d2 0xfaa00ec01d003e 0x2f1c1e6820718de 0x3a2c027857f10ce)) (q (w 0x209c43289c110b2 0x7e2df81bd02a2 0xae45b80a311bd 0x20e45fd80291625) (w 0x3c0398079003a 0x3e00182e70226 0x3c1f18521014d 0x54400c801f0056))) (q (q (w 0x8c2f889670b7e 0x1e343ea400f8006 0x257c6598ef90eba 0xf5400c80830972) (w 0x2144437887b0b7e 0x3b0443e401d82a2 0x21e44b3801c803f 0x16fc011800f015a)) (q (w 0x1c7c00a400f8006 0x1fec294834d148e 0x560018113055e 0xf342d1895501e1) (w 0x1fec0f58167041e 0x22e445780150aa2 0x134c044401582a2 0x10a42f0824108c2))))) (q (q (q (q (w 0x17dc14183911dba 0x540b884b900e6 0x145a00ec2e70226 0x7ac25987fd0346) (w 0x22bc02f88c50506 0x105c61c85db00de 0xb9c00e80190836 0x8c00780250be2)) (q (w 0xc15740298006 0xf342d186b28057 0x2b6c0e7866310fa 0x6425c802b0fe6) (w 0x21ec437887100de 0x8c00780250052 0xbba007c003167e 0x240ed8b810e26))) (q (q (w 0xb540aa800c8047 0x76c1f782d905ba 0x11c2cc8458804b 0x2422b8b930053) (w 0x37f406e86ca8083 0x3c8c02b8cad18d2 0x76c26d81830826 0x8a4021c25908ae)) (q (w 0x52c22b804708b2 0x8c00781bd0082 0x3a1c58b4041801e 0x113c161824d0d2a) (w 0x12c11c82dd0122 0x1672027c1db115e 0x2a44574800d05ba 0x2caa006c1db136e)))) (q (q (q (w 0x3419e8d3b0882 0x44c0de804f004a 0x1141738009004e 0x28400f400d82a2) (w 0x21e443881a10096 0x3443d886f015a 0x36020800f037a 0x3bdc34f83e10b39)) (q (w 0x941bb837506de 0x3c0de83d5001a 0x85c25586b0801b 0xabc75b401f8122) (w 0x872027c003037a 0x14c1308301052e 0x291c4f6838f187a 0x1c7c36989f3038a))) (q (q (w 0x1d943af85e10df2 0x14641888c171a9a 0xb9c00480270226 0x1802029c171008a) (w 0x14e029800303b6 0xabc3f9405782a2 0x16600187d503ba 0x1640208057009d)) (q (w 0x3c00681db003e 0x288c2e18c16801b 0x9410f833d0ec6 0x5440228009004e) (w 0x81c5748e00801f 0x379200fca911376 0xddc1ba836f0d3e 0x960de802507aa)))))) (q (q (q (q (q (w 0x15cc17480e90031 0x2742b684b30f0a 0x1aa422b8cad00f2 0x2304430890f0296) (w 0xc0b3800d02a2 0x38c01786a88083 0x5c4020864506c6 0x1162017c00d02ce)) (q (w 0xbf420e8a0f0b22 0x2c4c03c80191a4e 0xe3c39586f70382 0xb9c31586330502) (w 0x1060018457146e 0x5440068bc9005a 0x191400f8800809f 0x2f245d387bd03d6))) (q (q (w 0x293a00fc00302a2 0x36a414085791c96 0x200c1948d7b11c2 0x28dc1b18aff03d6) (w 0x1ef40f588030652 0xb40a88bc9174e 0x7e6fc801f0006 0x17842308bc30e7d)) (q (w 0xa0c1c88edd12fe 0x12e4378851b0a3e 0x640898b1300e6 0x5445e482e7003e) (w 0xbc6fc804f06c6 0x296c35f401f801a 0x12c16e809108ae 0x7c00680030012)))) (q (q (q (w 0x3a017c00d1bf2 0x12c1b1817105ba 0x9c089800d037a 0x54400f80450012) (w 0x3e0068df9005e 0x357a00fc003174d 0x357a007c00d001e 0x2c545a6402f801a)) (q (w 0xc22b862b0076 0x13bc09f86848077 0x54422b84d90076 0xee0068a37001e) (w 0x1ef2025c02b001d 0x2ac007404f8292 0x5c4027832c80af 0x3c2df801d002a))) (q (q (w 0x6405a82e7001a 0xbc007804b00ae 0x340a88bc90076 0x12042fe81b8802b) (w 0xd8a00ec6451006 0x340118d5f00a6 0x360a88015001e 0x3e34981130109)) (q (w 0x5dc559826d0c6d 0x24416e82c3089e 0x142c08e8ea8802b 0x304454281c91562) (w 0x8e0a5815108ae 0x3aa2017c1730975 0xe2201dc1c90496 0xa0415c86d31236))))) (q (q (q (q (w 0x134057837f0f0e 0x208c00c877908b2 0x2cfc4b3801508f2 0x52c4108645103e) (w 0x115c0068819101e 0x3440782e70006 0x15cc3d9404b8046 0x208c00c84590a42)) (q (w 0x207c59f896708f2 0x115c00688210c8a 0x34a026c8250006 0x259c00a89170356) (w 0x5444108645103e 0xc00688171032 0x8ac342404f8096 0x75c04d8a49079a))) (q (q (w 0xc0a8809f0076 0x1942cd8c3880a7 0xc08780ed08f2 0x1aec0a8805300af) (w 0x16e02780598006 0x16942d483131add 0xcc6868a110576 0x5401d81d71482)) (q (w 0x17e0018151013e 0x3aa4367859f049d 0x18600181c908f2 0x13c025806580be) (w 0xa04546404b80b6 0x8c406404f889a 0x16e0a8804b001a 0x34406805900c9)))) (q (q (q (w 0x12e025805b02a2 0xc0a881c70d75 0x1914014881e80b3 0x20640268457001a) (w 0xf62014c00d1042 0x5444b382070416 0x191440f8003001a 0x20644108029102e)) (q (w 0xa4a014c04b001a 0x1360018685013e 0x18ac5a684731529 0x7d4014405b88ae) (w 0xc28a40298096 0x196001856c8097 0x75a039c0030925 0xc0e940838006))) (q (q (w 0x22600185ee810b 0x28aa04dc00308bd 0xc386409d8006 0x19e00180668143) (w 0x2bc2051c0031da1 0xc21c40a78006 0x2b600187ac8153 0x30e2057c00308f1)) (q (w 0xc1cc40b18006 0x2fe0018e28817b 0xda062c00313f5 0x53454340038006) (w 0x168c16f40378b1a 0x26a063c20315f2 0x159c03b8401078a 0x31438a8cc51a1a))))))) (q (q (q (q (q (q (w 0x5401d802d0496 0x1f2016c20302a2 0xde2c6803704fe 0x642bf834d0181) (w 0x102403787eb0a32 0x3440781510aa2 0x344118037102e 0x1bc5c08712806f)) (q (w 0x2b6c00c407785de 0x205c01580ab0fd6 0x208c01b8a3900ee 0x31a00cc20f001a) (w 0xde10180610aa2 0x332013c009004d 0x324a00ac1db002a 0x5401440619472))) (q (q (w 0x1fa00ac00d1032 0x14c03f40778d0a 0x14e00a802903b6 0x5401481db0045) (w 0x14c0ed805e8047 0x8e00a80290046 0x8c0a8805700fd 0x5600a802903b6)) (q (w 0x52011c1170109 0x191440f80b50032 0x6600a800d1042 0x52014c02d0029) (w 0x6600c8029006e 0x5600c80b50029 0x3400a80591019 0x1c569400d82a2)))) (q (q (q (w 0x8040134015801a 0xea440b82bd1442 0x13403f4019904a 0xb60068ecc8053) (w 0x266c3ae801d0041 0x59c3998b3b015a 0xd1c18e81ed07b6 0x27447885ca803b)) (q (w 0xb0c041803503e2 0x1dec1ef82c71a1a 0x91405b40358e66 0x25c4a18a4702ea) (w 0x741d380351336 0x19140528e530026 0x27c6fc82e7068e 0x23bc0f889688027))) (q (q (w 0x23641f388430042 0xd8c125809f0026 0x5418e8d5f1bf2 0x98c2bd4013868e) (w 0x760ed8df90076 0x54014802d0026 0x7c40654029863a 0xa601487bc806b)) (q (w 0x4a011c1790045 0xa40168a3700b6 0x740164013802a 0x1ef418e80150026) (w 0x27c0bf86a88027 0x2b043138ab08053 0x50c24680331492 0xec04f86e70a12))))) (q (q (q (q (w 0x13c039403783ee 0xc40198021058a 0xec1b181670262 0x7dc0148a050286) (w 0xa604f831d1abe 0x243a009c0150026 0x1bb465b8167097e 0x16640b380648063)) (q (w 0x28dc67384570082 0x27fc03881be8067 0x44c019890f116a 0xc74009801f0042) (w 0xcc000836c8083 0x357c08980410c8a 0xc74009801f0042 0x18a019c02d15a6))) (q (q (w 0xcc01fc03f0c8a 0x10601a8033801a 0x29543b189ff169d 0x1c44523840b0e3a) (w 0x20044b18345020e 0x19ec01086450082 0x37e418e801300fe 0x27c0068ecd1abe)) (q (w 0x35341b140418066 0x1c4420585f914aa 0x200c4ca850d068a 0x27c02088d9006a) (w 0x346af8ecd05ce 0xcc03f867b0042 0x2d72019c31d0026 0x2b4c1b1892b02e2)))) (q (q (q (w 0x357c01985a300a2 0x7c01b831d0042 0x7e0198013063a 0x4c00f81db0a95) (w 0x115c044401f8066 0x27b4208836302ce 0x150c392804b0716 0x28fc400873301f6)) (q (w 0x9f45ce86d50042 0xc7446e80310752 0xb9c00f80130d0e 0xc6569800d1d9a) (w 0x253400d8281191d 0xc432288e10752 0x357c1738a37003e 0x2b4c0068ecd1bf2))) (q (q (w 0x15e430780b28037 0xea43228363121e 0x1162018c00d1d9a 0xce22b83f51696) (w 0xcc00080311b01 0x37e47668ad30036 0x357c51b801f001a 0x244c32589768037)) (q (w 0x23741d485790c1e 0x8844f240318c8a 0x1b5439980fb0e4a 0x200a01bc3a9173a) (w 0x238401b8345006a 0x3b3402d83630062 0x346af801b1bf2 0xfa00dca37003e)))))) (q (q (q (q (q (w 0x72018c01b001a 0x6c018802d063a 0x19141c588dc8037 0x2bdc378800112fe) (w 0x5c4173801f037e 0x137430e400186c6 0x19ec29f85350986 0x3ec089800f0042)) (q (w 0xc740198ad30002 0x4c00d8a37003e 0x6a000cd5f005a 0xf2000c0010052) (w 0x4c00d800d059e 0xcea007c00103b6 0x76c00780c5098a 0x600d80130002))) (q (q (w 0x3e006801710d1 0x208c40c852100a9 0x3aa40c686a88027 0xd2c0108013013e) (w 0x52c22b804708b2 0x6e02a8818802f 0x13e4393812b18fd 0x1464058801b013e)) (q (w 0x6e33f858b0836 0x132a00ecca50179 0x291c38e876303fa 0x2940bc89e501f6) (w 0x740768ea903e6 0x8401a829f1a76 0x8400980af063a 0x4008800f002e)))) (q (q (q (w 0xc7400d800d063a 0x3e00680010022 0x5e007806f0001 0xac5f2857f0f91) (w 0x6e41180210b46 0x20940308a1713c5 0x12440b84b90036 0x2044411831d0042)) (q (w 0x4441183c1101e 0x5c007800d0002 0xef40764017863a 0x400b81f70037) (w 0x10c05f400f801e 0xa041638546802f 0x321200ec2c50586 0x7412181f9005e))) (q (q (w 0x2a459b401d85ce 0x3bc6a48759193a 0x12a427d8108803f 0x27c400f8167012a) (w 0x3bc048802703b6 0x1e3c0b9838e803f 0x7e438c824112fe 0xb0412182811902)) (q (w 0x741d1801f0586 0x24417380fb022a 0x6200ec0270972 0x30400e88231472) (w 0x14840018017102e 0x17c465a89091032 0x208c1e0800f004e 0x2024408880f063a))))) (q (q (q (q (w 0xe00680010022 0xea410087a50101 0x5e411882500c2 0x205c00b85a30079) (w 0x208c1e080270092 0x203c0018811063a 0x3c00680010022 0x3c0ed80010036)) (q (w 0xc03680008007 0x24c0118e468003 0x1fa001c08d03b6 0x2f9c2d3400f838e) (w 0x3aa450382531b06 0x6640cd81790d66 0x339c4f2809f0106 0x3c0998a370e9a))) (q (q (w 0x2f22008c0150002 0xc342d340178002 0x3aa41298e2d19ca 0x20c00681f302f2) (w 0x4cc00cc9e5013e 0x4456980a3002e 0x62008c00d000e 0x48c5304019817a)) (q (w 0x2e419e8ab918fa 0x208441188111032 0x340038001101a 0x4007401b8022) (w 0x3c099800a801f 0x2e008801b013e 0x62007c01700f6 0x3a008c0170266)))) (q (q (q (w 0x20fa005c00b00da 0x1c03388190392 0x11404581db001a 0x21a003c00b0002) (w 0x24240d4809109fa 0x20a007c08b196a 0x3c001c0030266 0x3405380070cfa)) (q (w 0x2c022800903b6 0xc02e40078002 0x2c022800703b6 0x52001c001001a) (w 0x1e008801700f6 0x600080750005 0x434089ef0005 0xe1c38001800e))) (q (q (w 0x422b8a371a09 0x260f08024800f 0x2005c2850001 0x63c000400d851e) (w 0x460c28000801f 0x200ac18b0001 0xe6c00040178302 0x6e1e180008033)) (q (w 0x200ec3b90001 0x2e1c000401f877e 0x964ef80008047 0x2a02013cd0b0001) (w 0x33f400040298006 0xb667480008057 0x2017cde10001 0x1d5400040319bd2))))))))) (q (q (q (q (q (w 0xd65d280008067 0x201bc7970001 0x624000403d98aa 0x1061c98000807f) (w 0x2021c7b50001 0x297400040459e0a 0x1265bc8000808f 0x2025c2b10001)) (q (w 0x2d24000404d8bba 0x1466248000809f 0x2029c4e10001 0x67c00040559916) (w 0x166575800080af 0x202dc3a10001 0xe7c000405d98c6 0x186073800080bf))) (q (q (w 0x1352031c2150001 0x156400040038006 0x19e486800080cb 0x2037c3bb0001) (w 0x165400040718132 0x1ce53d86368003 0x59c03c805d005a 0xda016cb1317ba)) (q (w 0x28dc029407d8036 0x28dc03e80528103 0xd40258026810b 0x144027401d803a) (w 0x158403c857300e6 0x1ccc37787690382 0xd8c7668347008a 0x113400e8ad31792)))) (q (q (q (w 0x59c0298ce70c66 0x2140068a3700be 0x2c0294027800e 0x37e40138a3700d2) (w 0xd8c79d8000804f 0x59c56980211792 0x34319844d00fa 0x9c03f867b146e)) (q (w 0x3b32000c081000e 0x2042003c00903ce 0x400380650006 0x2c0404001804e) (w 0x60008df88007 0x3402a80a100bd 0x1d340188032800f 0x1c51b800100aa))) (q (q (w 0x6000807b0002 0x26000806100ed 0x27c04180570075 0x1c014806e804f) (w 0x24000809f00aa 0x404f806e800f 0x29dc03882e28013 0x10c0068a370c5a)) (q (w 0x11c63380bb008e 0x3c013809f009a 0x1c03d80010012 0x11c06182e28003) (w 0x168c2e8400794f6 0x1a14303800708fe 0x14c00e805913de 0x340008a370c66))))) (q (q (q (q (w 0x9d413782be8013 0x252c2d1804e803b 0x1ab42e840278032 0x1bc01b802988fe) (w 0x1c01480268063 0x14c262863d0062 0x343198cb10082 0xc51b80010012)) (q (w 0x3400d80188007 0x28dc3a6806700a6 0x60018001000a 0xe01f801f05c5) (w 0x3682002c15b08e1 0x3774029802300ba 0x1e00680010016 0x26047857f12b9))) (q (q (w 0xb408980390de5 0x240b0851902b2 0xaa4171802f003a 0x1fc3018025058e) (w 0x8402983a30026 0xa7c4a8815a8013 0x21da005ccb703b2 0x20444128707142e)) (q (w 0x337400e80750016 0x8400485bf0006 0xb940488cad0a2e 0xe8c037807900b6) (w 0x36c02e8269006e 0x403e804901c2 0x26003800d007a 0x1bc01b80910005)))) (q (q (q (w 0x3840024003800e 0x7417b82db01b6 0xc11b8c5f19ba 0x4003800903b6) (w 0xd2001c00d007a 0x441198bd30036 0xc00082ad002e 0x1b4000806b001a)) (q (w 0x29e401540038002 0x8c2002c09f13ca 0x3c0008287062a 0xa1c0028003002a) (w 0x400180630476 0x100d6 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h95 h97 h103 h117 h120 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3934,(R u1 Z8 1),(R u1 Z8 1)⟩,Z812,(R u98 Z1737 98),Z2634⟩,⟨⟨Z328,Z4068,Z328,Z328⟩,Z1023,(R u103 Z1989 103),(R u127 Z3062 127)⟩,⟨Z517,(R u18 Z1299 18),Z2205,Z3493⟩,⟨(R u78 Z650 78),Z1444,Z2343,Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3977 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),Z1792,(R Z2699 u120 120)⟩,⟨⟨Z353,Z4115,Z353,Z353⟩,(R u82 Z1103 82),(R Z2034 u39 39),Z3177⟩,⟨Z545,(R (R Z1363 u31 31) u59 59),Z2229,Z3582⟩,⟨(R u78 Z704 78),(R (R Z1499 u95 95) u125 125),(R u78 Z2370 78),Z3833⟩⟩,⟨⟨⟨Z176,Z4005,Z176,Z176⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),Z2799⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2103,Z3319⟩,⟨Z564,Z1398,Z2258,Z3633⟩,⟨(R (R Z748 u31 31) u47 47),Z1535,Z2446,Z3873⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R u34 Z1910 34),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4164 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R u98 Z2154 98),Z3412⟩,⟨Z615,Z1425,(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨Z784,Z1643,(R u34 (R u18 Z2551 18) 34),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3961,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u78 Z816 78),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2641 u119 119)⟩,⟨⟨(R u87 Z332 87),Z4072,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1057,(R (R u103 Z2005 103) u119 119),Z3087⟩,⟨Z524,(R u82 Z1316 82),Z2214,Z3500⟩,⟨(R u78 Z654 78),(R (R Z1469 u31 31) u61 61),Z2356,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1801 34),(R u117 Z2745 117)⟩,⟨⟨Z377,(R Z4120 u120 120),Z377,Z377⟩,(R u82 Z1113 82),(R u103 Z2044 103),(R (R Z3201 u61 61) u64 64)⟩,⟨Z550,Z1369,Z2233,Z3593⟩,⟨(R u78 Z713 78),Z1504,Z2376,Z3841⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4013,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u87 Z948 87),(R u98 Z1841 98),(R u55 Z2860 55)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1196,(R (R Z2116 u97 97) u121 121),Z3328⟩,⟨Z590,Z1402,Z2265,Z3641⟩,⟨Z757,(R u78 Z1540 78),(R (R Z2459 u47 47) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4050,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),Z2991⟩,⟨(R u65 Z452 65),(R u57 Z1251 57),(R u98 Z2161 98),Z3437⟩,⟨Z630,Z1429,(R Z2323 u125 125),Z3733⟩,⟨Z794,(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3966,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z820,(R u103 Z1777 103),(R Z2646 u119 119)⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4078,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,(R u117 (R u87 Z1065 87) 117),(R (R u103 Z2009 103) u119 119),(R (R Z3096 u59 59) u64 64)⟩,⟨Z530,(R u82 Z1325 82),Z2219,Z3525⟩,⟨Z659,Z1478,Z2361,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3988,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z902 82),(R u34 Z1812 34),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z386,Z4125,Z386,Z386⟩,(R u82 Z1120 82),(R Z2063 u120 120),(R (R Z3225 u125 125) u128 128)⟩,⟨Z556,Z1381,Z2247,Z3613⟩,⟨(R u78 Z718 78),(R Z1525 u14 14),(R u127 Z2418 127),Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,Z952,(R u103 Z1880 103),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,(R u34 Z2125 34),Z3337⟩,⟨Z598,Z1407,Z2269,Z3651⟩,⟨Z772,(R u78 Z1546 78),(R Z2482 u128 128),Z3899⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4056,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z3010⟩,⟨(R u78 Z491 78),Z1267,(R (R Z2191 u47 47) u59 59),Z3462⟩,⟨Z634,Z1436,(R Z2328 u125 125),Z3741⟩,⟨(R u78 Z804 78),(R u34 (R u1 Z1663 1) 34),Z2594,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3972,(R u1 Z92 1),(R u1 Z92 1)⟩,Z828,Z1781,Z2681⟩,⟨⟨(R u87 Z343 87),Z4091,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u18 Z1083 18),Z2026,(R Z3118 u128 128)⟩,⟨Z541,(R u82 Z1332 82),Z2223,Z3574⟩,⟨(R u78 Z700 78),(R Z1494 u95 95),(R u78 Z2365 78),Z3821⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3997,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z909 82),(R u98 Z1827 98),(R Z2776 u53 53)⟩,⟨⟨Z398,Z4131,Z398,Z398⟩,(R u87 Z1158 87),(R u57 Z2076 57),(R u127 Z3258 127)⟩,⟨Z560,(R Z1392 u95 95),Z2254,Z3618⟩,⟨(R u78 Z722 78),Z1530,(R u127 (R u103 Z2425 103) 127),Z3863⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4040,(R u1 Z213 1),(R u1 Z213 1)⟩,Z963,(R u103 Z1893 103),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z434 65),(R Z4154 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u87 Z1213 87),(R u98 Z2145 98),Z3355⟩,⟨Z611,Z1420,Z2276,Z3690⟩,⟨(R Z776 u95 95),(R (R Z1628 u31 31) u64 64),(R Z2487 u128 128),Z3904⟩⟩,⟨⟨⟨Z300,(R Z4061 u120 120),Z300,Z300⟩,(R u82 Z1010 82),(R u98 Z1949 98),(R u127 Z3049 127)⟩,⟨(R Z509 u66 66),(R Z1286 u121 121),Z2199,Z3467⟩,⟨(R u78 Z645 78),Z1440,Z2332,Z3756⟩,⟨Z808,(R u34 Z1719 34),(R u55 Z2606 55),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3936 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z813,(R u98 Z1739 98),Z2635⟩,⟨⟨(R u87 Z329 87),Z4069,(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R Z1046 u23 23) u53 53),(R u103 Z1993 103),(R u127 Z3063 127)⟩,⟨Z518,(R u18 Z1303 18),Z2210,Z3495⟩,⟨(R u78 Z651 78),Z1445,(R Z2351 u14 14),Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),(R u117 Z2732 117)⟩,⟨⟨Z363,Z4116,Z363,Z363⟩,(R u82 Z1107 82),(R u103 Z2039 103),(R (R Z3198 u61 61) u64 64)⟩,⟨Z546,(R (R Z1364 u31 31) u59 59),Z2230,Z3585⟩,⟨(R u78 Z705 78),Z1500,(R u78 Z2371 78),Z3835⟩⟩,⟨⟨⟨Z184,Z4006,Z184,Z184⟩,Z917,(R u98 Z1838 98),(R Z2805 u120 120)⟩,⟨⟨Z403,(R Z4137 u120 120),Z403,Z403⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2111 u97 97) u121 121),Z3321⟩,⟨Z565,Z1399,Z2259,Z3635⟩,⟨(R (R Z749 u31 31) u47 47),(R u78 Z1536 78),Z2448,Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4046 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z974 18),(R u34 Z1916 34),Z2965⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1234 u120 120),(R u98 Z2157 98),Z3417⟩,⟨Z616,Z1426,(R (R Z2302 u47 47) u61 61),Z3722⟩,⟨Z785,Z1646,(R u34 (R u18 Z2557 18) 34),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u78 Z817 78),Z1746,(R Z2642 u119 119)⟩,⟨⟨(R u103 Z333 103),Z4073,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u117 Z1058 117),(R u103 Z2006 103),(R (R Z3092 u59 59) u64 64)⟩,⟨Z525,(R u82 Z1319 82),Z2216,Z3505⟩,⟨Z656,(R (R Z1470 u31 31) u61 61),Z2357,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3985,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z890 18),(R u34 Z1802 34),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z380,Z4122,Z380,Z380⟩,(R u82 Z1114 82),(R u103 Z2046 103),Z3220⟩,⟨Z551,Z1370,Z2235,Z3595⟩,⟨(R u78 Z714 78),Z1509,(R u127 Z2411 127),Z3847⟩⟩,⟨⟨⟨Z194,Z4014,Z194,Z194⟩,(R u87 Z949 87),Z1850,(R u55 Z2862 55)⟩,⟨⟨(R u1 Z411 1),Z4142,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,Z2117,Z3331⟩,⟨Z591,Z1403,Z2266,Z3642⟩,⟨Z761,Z1541,(R (R Z2460 u47 47) u64 64),Z3881⟩⟩,⟨⟨⟨Z244,Z4051,Z244,Z244⟩,(R u82 Z997 82),(R u98 Z1936 98),Z3003⟩,⟨Z455,Z1256,(R u98 Z2163 98),Z3439⟩,⟨Z631,Z1430,(R Z2325 u125 125),Z3735⟩,⟨Z795,(R (R Z1655 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3919⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,Z821,(R u103 Z1778 103),Z2647⟩,⟨⟨(R u87 Z340 87),Z4081,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u117 Z1069 117),(R (R u103 Z2010 103) u119 119),(R Z3097 u64 64)⟩,⟨Z531,(R u82 Z1328 82),Z2220,Z3546⟩,⟨Z663,Z1479,(R u78 Z2362 78),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z903 82),(R u34 Z1813 34),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z391,Z4126,Z391,Z391⟩,(R u82 Z1121 82),Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨Z557,(R Z1388 u95 95),Z2250,Z3614⟩,⟨(R u78 Z719 78),Z1527,(R u127 Z2420 127),Z3859⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4035,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z960 87),(R u117 (R u103 Z1881 103) 117),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z423 1),Z4150,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1205 u23 23),(R u34 Z2128 34),Z3339⟩,⟨Z599,Z1411,Z2270,Z3661⟩,⟨(R Z773 u95 95),Z1548,(R Z2484 u128 128),Z3901⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4057,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R Z3013 u121 121)⟩,⟨(R u78 Z492 78),Z1273,(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨Z637,Z1437,Z2329,Z3745⟩,⟨(R u78 Z805 78),(R u34 (R u1 Z1666 1) 34),(R u55 Z2595 55),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z833 1) 18),(R u103 Z1789 103),Z2682⟩,⟨⟨(R u103 Z344 103),(R Z4095 u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1087 18),Z2028,(R Z3119 u128 128)⟩,⟨Z542,Z1337,Z2224,Z3575⟩,⟨(R u78 Z701 78),(R (R Z1495 u95 95) u125 125),Z2367,Z3823⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3998,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z910 82),(R u98 Z1828 98),(R u117 Z2787 117)⟩,⟨⟨Z399,Z4132,Z399,Z399⟩,(R u87 Z1167 87),Z2086,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z561,(R Z1393 u95 95),Z2255,Z3619⟩,⟨(R u78 Z723 78),(R u78 Z1532 78),(R u127 Z2427 127),Z3864⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4041,(R u65 Z221 65),(R u65 Z221 65)⟩,Z967,(R u117 (R u103 Z1894 103) 117),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u87 Z1214 87),(R u98 Z2148 98),Z3384⟩,⟨Z612,Z1421,Z2285,Z3697⟩,⟨Z777,(R (R Z1629 u31 31) u64 64),Z2488,Z3907⟩⟩,⟨⟨⟨Z302,Z4063,Z302,Z302⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R u127 Z3050 127)⟩,⟨Z512,Z1288,Z2200,Z3488⟩,⟨(R u78 Z646 78),Z1441,Z2335,Z3758⟩,⟨Z809,(R u34 (R Z1729 u2 2) 34),(R u55 Z2607 55),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u78 Z814 78),(R u98 Z1740 98),Z2636⟩,⟨⟨(R u103 Z330 103),Z4070,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u87 Z1051 87),(R u103 Z1999 103),(R Z3068 u121 121)⟩,⟨Z519,(R u18 Z1305 18),Z2211,Z3496⟩,⟨(R u78 Z652 78),Z1446,(R Z2354 u14 14),Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z862 65) 82),Z1799,(R u117 Z2733 117)⟩,⟨⟨Z372,Z4117,Z372,Z372⟩,(R u82 Z1108 82),(R u103 Z2041 103),(R (R Z3199 u61 61) u64 64)⟩,⟨Z547,(R (R Z1366 u31 31) u59 59),Z2231,Z3589⟩,⟨(R u78 Z706 78),Z1501,(R u78 Z2374 78),Z3837⟩⟩,⟨⟨⟨Z185,(R Z4009 u120 120),Z185,Z185⟩,Z926,(R u98 Z1839 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2114 u97 97) u121 121),Z3325⟩,⟨Z584,Z1400,Z2261,Z3637⟩,⟨(R (R Z750 u31 31) u47 47),(R u78 Z1538 78),(R (R Z2456 u47 47) u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z981 18),(R u34 Z1917 34),(R u57 Z2966 57)⟩,⟨(R u65 Z449 65),Z1235,(R u98 Z2158 98),Z3432⟩,⟨Z617,Z1427,Z2307,Z3724⟩,⟨Z786,Z1649,(R u34 (R u18 Z2560 18) 34),(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3964,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u78 Z818 78),Z1754,(R Z2643 u119 119)⟩,⟨⟨(R u87 Z334 87),(R Z4075 u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u87 Z1063 87),(R (R u103 Z2007 103) u119 119),(R (R Z3093 u59 59) u64 64)⟩,⟨Z528,(R u82 Z1322 82),Z2217,Z3521⟩,⟨Z657,(R (R Z1471 u31 31) u61 61),Z2358,Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3986,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z383,Z4123,Z383,Z383⟩,(R u82 Z1115 82),Z2052,Z3223⟩,⟨Z554,Z1371,Z2240,Z3596⟩,⟨(R u78 Z715 78),Z1513,(R u127 Z2414 127),Z3849⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4015,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z950 87),Z1852,(R u55 Z2863 55)⟩,⟨⟨(R u1 Z414 1),(R Z4145 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1199,(R u34 Z2119 34),Z3333⟩,⟨Z593,Z1404,Z2267,Z3644⟩,⟨Z763,(R u78 Z1542 78),(R Z2461 u64 64),Z3895⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4054,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u82 Z998 82),(R u98 Z1937 98),Z3004⟩,⟨(R (R Z484 u2 2) u14 14),Z1262,Z2170,Z3445⟩,⟨Z632,Z1432,(R Z2326 u125 125),Z3737⟩,⟨Z796,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3970,(R u1 Z89 1),(R u1 Z89 1)⟩,Z822,(R u103 Z1779 103),Z2652⟩,⟨⟨(R u103 Z341 103),Z4083,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z1077 18),Z2011,Z3113⟩,⟨Z532,(R u82 Z1329 82),Z2221,Z3560⟩,⟨Z664,Z1481,Z2363,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z906 82),(R u34 Z1815 34),Z2753⟩,⟨⟨Z395,Z4127,Z395,Z395⟩,Z1126,(R u57 Z2067 57),(R (R Z3227 u125 125) u128 128)⟩,⟨Z558,(R Z1389 u95 95),Z2252,Z3615⟩,⟨(R u78 Z720 78),Z1528,(R u127 (R u103 Z2422 103) 127),Z3860⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z961 87),(R u117 Z1886 117),Z2872⟩,⟨⟨(R u1 Z424 1),Z4151,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u87 Z1210 87),(R u34 Z2135 34),Z3341⟩,⟨Z605,Z1412,Z2271,Z3666⟩,⟨(R Z774 u95 95),Z1606,(R Z2485 u128 128),Z3902⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4058,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R Z3015 u121 121)⟩,⟨(R u78 Z497 78),Z1282,(R (R Z2195 u47 47) u59 59),Z3464⟩,⟨Z638,Z1438,Z2330,Z3746⟩,⟨(R u78 Z806 78),(R u34 (R u1 Z1668 1) 34),Z2597,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),(R u103 Z1790 103),Z2693⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4099,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,(R u18 Z1089 18),Z2029,(R Z3120 u128 128)⟩,⟨Z543,Z1341,Z2227,Z3578⟩,⟨(R u78 Z702 78),(R (R Z1496 u95 95) u125 125),(R u78 Z2368 78),Z3829⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,(R u82 Z912 82),(R u98 Z1829 98),(R u117 Z2788 117)⟩,⟨⟨Z400,Z4133,Z400,Z400⟩,(R (R u87 Z1176 87) u95 95),Z2094,Z3317⟩,⟨Z562,Z1394,Z2256,Z3620⟩,⟨Z724,Z1533,(R u127 (R u103 Z2428 103) 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4042,(R u65 Z225 65),(R u65 Z225 65)⟩,Z970,Z1905,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u87 Z1216 87),(R u98 Z2151 98),Z3385⟩,⟨Z613,Z1423,(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),(R Z2511 u53 53),Z3908⟩⟩,⟨⟨⟨Z305,Z4064,Z305,Z305⟩,(R u82 Z1012 82),(R u103 Z1986 103),(R u127 Z3051 127)⟩,⟨Z513,(R u18 Z1293 18),Z2203,Z3489⟩,⟨(R u78 Z647 78),Z1442,Z2337,Z3759⟩,⟨Z810,(R u98 Z1735 98),(R u55 Z2613 55),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u78 Z815 78),(R u98 Z1742 98),Z2640⟩,⟨⟨Z331,Z4071,Z331,Z331⟩,(R u117 (R u87 Z1053 87) 117),(R u103 Z2002 103),Z3071⟩,⟨Z522,(R u18 Z1308 18),Z2212,Z3498⟩,⟨(R u78 Z653 78),Z1447,(R Z2355 u14 14),Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R u117 Z2736 117)⟩,⟨⟨Z374,Z4118,Z374,Z374⟩,(R u82 Z1109 82),(R u103 Z2042 103),(R (R Z3200 u61 61) u64 64)⟩,⟨Z548,(R (R Z1367 u31 31) u59 59),Z2232,Z3591⟩,⟨(R u78 Z707 78),Z1502,(R u78 Z2375 78),Z3840⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4010 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z940 u23 23),(R u98 Z1840 98),(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55)⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,Z1182,(R (R Z2115 u97 97) u121 121),Z3327⟩,⟨Z588,Z1401,Z2262,Z3639⟩,⟨Z751,Z1539,(R (R Z2458 u47 47) u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4049,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z982 18),(R u34 Z1922 34),(R u57 Z2968 57)⟩,⟨(R u65 Z450 65),(R u57 Z1248 57),(R u98 Z2160 98),Z3434⟩,⟨Z618,Z1428,Z2309,Z3730⟩,⟨Z787,(R Z1653 u95 95),(R u34 (R u18 Z2561 18) 34),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u78 Z819 78),(R Z1769 u39 39),(R Z2645 u119 119)⟩,⟨⟨(R u103 Z335 103),Z4077,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u117 (R u87 Z1064 87) 117),(R (R u103 Z2008 103) u119 119),(R (R Z3094 u59 59) u64 64)⟩,⟨Z529,(R u82 Z1323 82),Z2218,Z3524⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),(R u78 Z2359 78),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z901 82),(R u34 Z1811 34),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z385,Z4124,Z385,Z385⟩,(R u82 Z1119 82),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨Z555,Z1375,Z2242,Z3602⟩,⟨(R u78 Z716 78),Z1515,(R u127 (R u103 Z2416 103) 127),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4016,(R u1 Z205 1),(R u1 Z205 1)⟩,Z951,(R (R Z1875 u39 39) u53 53),(R u55 Z2865 55)⟩,⟨⟨(R u1 Z415 1),(R Z4146 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1200,(R u34 Z2122 34),Z3335⟩,⟨Z594,Z1406,Z2268,Z3649⟩,⟨(R Z771 u95 95),(R u78 Z1545 78),Z2479,Z3897⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4055,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u82 Z999 82),(R u98 Z1938 98),Z3007⟩,⟨(R u78 Z486 78),Z1264,Z2174,Z3460⟩,⟨Z633,Z1433,(R Z2327 u125 125),Z3739⟩,⟨Z797,(R (R Z1657 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3971,(R u1 Z91 1),(R u1 Z91 1)⟩,Z823,Z1780,Z2664⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4085,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,(R u18 Z1081 18),Z2025,Z3117⟩,⟨Z539,(R u82 Z1331 82),Z2222,Z3572⟩,⟨Z670,Z1490,(R u78 Z2364 78),Z3818⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,(R u82 Z907 82),(R u98 Z1826 98),Z2773⟩,⟨⟨Z397,(R Z4129 u120 120),Z397,Z397⟩,(R u87 Z1156 87),(R u57 Z2070 57),(R Z3229 u128 128)⟩,⟨Z559,(R Z1390 u95 95),Z2253,Z3616⟩,⟨(R u78 Z721 78),(R u78 Z1529 78),(R u127 Z2424 127),Z3861⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4039,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z962 87),(R u117 (R u103 Z1892 103) 117),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z426 1),Z4152,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u87 Z1211 87),(R u34 Z2137 34),Z3352⟩,⟨Z607,Z1413,Z2273,Z3670⟩,⟨(R Z775 u95 95),Z1617,(R Z2486 u128 128),Z3903⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R Z3016 u121 121)⟩,⟨(R u78 Z498 78),(R Z1285 u121 121),(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨(R Z643 u14 14),Z1439,Z2331,Z3749⟩,⟨(R u78 Z807 78),(R u34 (R u1 Z1669 1) 34),(R u55 Z2601 55),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z838 1) 18),(R u103 Z1791 103),(R Z2696 u120 120)⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z4114,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,(R u18 Z1094 18),Z2031,(R Z3122 u128 128)⟩,⟨Z544,(R Z1362 u31 31),Z2228,Z3579⟩,⟨(R u78 Z703 78),(R (R Z1497 u95 95) u125 125),Z2369,Z3830⟩⟩,⟨⟨⟨Z175,Z4000,Z175,Z175⟩,(R u82 Z914 82),(R u98 Z1836 98),(R u117 Z2789 117)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2097,Z3318⟩,⟨Z563,Z1395,Z2257,Z3632⟩,⟨(R (R Z747 u31 31) u47 47),(R u78 Z1534 78),Z2435,Z3868⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u34 Z1906 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),(R Z4163 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R u98 Z2152 98),Z3395⟩,⟨Z614,Z1424,(R (R Z2299 u47 47) u61 61),Z3718⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),(R (R Z2538 u97 97) u121 121),Z3909⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4065,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1021,(R u103 Z1988 103),(R u127 Z3061 127)⟩,⟨Z515,(R u18 Z1297 18),Z2204,Z3491⟩,⟨(R u78 Z648 78),Z1443,Z2341,Z3760⟩,⟨Z811,(R u98 Z1736 98),Z2624,Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
