import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2571237 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 25841409253391) (lf 133055538430163) (lf 16644964544)) (node (lf 117108525703317) (lf 16443154611) (lf 1810525) (lf 128652524994576)) (node (lf 121508719730837) (lf 106115557187765) (lf 1908841) (lf 15704342563)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 1990771) (lf 16107044931))) (node (node (lf 110511187435657) (lf 26941189365777) (lf 1761367) (lf 3244331)) (node (lf 1253401) (lf 66524279136309) (lf 778331) (lf 126454038577176)) (node (lf 88521357582479) (lf 4228309039) (lf 1925227) (lf 131953073193006)) (node (lf 15503581351) (lf 14832738507) (lf 66528306159669) (lf 15369683030))) (node (node (lf 43433863553039) (lf 106114751783081) (lf 5973401673) (lf 3227975)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 51682952740896) (lf 10469810204)) (node (lf 35736342749201) (lf 12953460897) (lf 1941613) (lf 16643981366)) (node (lf 32438747504683) (lf 61028197523471) (lf 136905641238745) (lf 15705350250))) (node (node (lf 97317584773257) (lf 32439284441139) (lf 136903761928345) (lf 3309935)) (node (lf 120409073885339) (lf 103366643826858) (lf 1941733) (lf 119857371365406)) (node (lf 106113677910169) (lf 56630687948871) (lf 7449960527) (lf 12885540928)) (node (lf 7315267629) (lf 131955422757064) (lf 68727731888189) (lf 136355146301546)))) (node (node (node (lf 1630345) (lf 4058562945784431820814) (lf 6241853525) (lf 3293443)) (node (lf 17044108140563) (lf 12685058197) (lf 6241869853) (lf 9664692240)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 66527500754985) (lf 1015843)) (node (lf 1482925) (lf 1663051) (lf 549502933931802674) (lf 14362001486))) (node (node (lf 2885804043) (lf 35737416622097) (lf 423386749323493398) (lf 3309875)) (node (lf 101715094462613) (lf 66524279136297) (lf 6376087639) (lf 136349643374616)) (node (lf 87971601793174) (lf 35738222010417) (lf 4501501009324950700106) (lf 12482723894)) (node (lf 7046832169) (lf 15906513101) (lf 136905641320629) (lf 133055269191766))) (node (node (lf 43433863667727) (lf 132504104607919) (lf 66526426882073) (lf 3162451)) (node (lf 32437673631771) (lf 67624059232307) (lf 106993846205060452603936802) (lf 131951865233436)) (node (lf 2214830105) (lf 680003) (lf 110016382146554406048989228) (lf 12482887738)) (node (lf 90068884478223274941366282) (lf 4058707078016750108686) (lf 8389615731) (lf 16242221170))) (node (node (lf 7674638247921714299016) (lf 133603213615283) (lf 51133398212635) (lf 83572547584016)) (node (lf 119859250954395) (lf 1548349) (lf 495453140528414790) (lf 128653464518686)) (node (lf 106113677893777) (lf 15503794375) (lf 7449731119) (lf 15369502784)) (node (lf 11611234445) (lf 63228026200147) (lf 563017031415988284) (lf 16107143280)))) (node (node (node (lf 1368215) (lf 97318524477583) (lf 16443416787) (lf 3178789)) (node (lf 30238650327059) (lf 34638441930775) (lf 8389369933) (lf 10200989720)) (node (lf 1302559) (lf 864795044384964764) (lf 132506789404841) (lf 11677491246)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 133605898215603) (lf 15435874382))) (node (node (lf 95118293082253) (lf 62126769446957) (lf 118761685926086) (lf 3309885)) (node (lf 119307280490633) (lf 66524816023593) (lf 6376054815) (lf 95667980976156)) (node (lf 1318945) (lf 292768064666533920) (lf 130307900334283) (lf 14362001462)) (node (lf 15637749927) (lf 15906480269) (lf 1117027413064843444) (lf 126458467762266))) (node (node (lf 96217938927759) (lf 106114751733905) (lf 5973286937) (lf 3162467)) (node (lf 50029859659795) (lf 4501284810151336230954) (lf 128658297356515) (lf 10603487262)) (node (lf 35736342700049) (lf 1745097) (lf 1080994218402152652) (lf 15369453626)) (node (lf 129205167038635) (lf 7583965263) (lf 8255332459) (lf 1876092))) (node (node (lf 1812111379) (lf 1482805) (lf 4501428942383386017818) (lf 9664118800)) (node (lf 121506840682651) (lf 68723839311931) (lf 128108608643271) (lf 10604216350)) (node (lf 864779649745617040) (lf 5436416071) (lf 62129856946225) (lf 133053792796736)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 1007679) (lf 15906349229)))) (node (node (node (lf 10268844169) (lf 96768768655502) (lf 14564368533) (lf 3309861)) (node (lf 10671562903) (lf 279253966913847318) (lf 121510666338508) (lf 10201186328)) (node (lf 3468267126628559273998) (lf 4362592287) (lf 9150666052579048063176) (lf 11677769774)) (node (lf 10847144907794660253730) (lf 1679437) (lf 1099011914909499570) (lf 16643981390))) (node (node (lf 112161730035853) (lf 91882494582086001678942224) (lf 118211594469526) (lf 3227973)) (node (lf 6789122479188201341064) (lf 136902151184565) (lf 5973352481) (lf 10469531676)) (node (lf 2214846493) (lf 12953559217) (lf 129758144512170) (lf 15435874358)) (node (lf 15637881001) (lf 61028331806791) (lf 66528238960696) (lf 136354072559706))) (node (node (lf 44532435656719) (lf 8855301943827497320616) (lf 136903762043081) (lf 3309929)) (node (lf 50031738707987) (lf 103916399648939) (lf 860261) (lf 105563719991326)) (node (lf 88521357631641) (lf 1876181) (lf 7584211047) (lf 133053390143546)) (node (lf 128655344107691) (lf 7583965257) (lf 8255266875) (lf 136354877866086))) (node (node (lf 3422773267) (lf 7852204085) (lf 120960977617098) (lf 9664315408)) (node (lf 103914386186381) (lf 68723839311917) (lf 127558852821158) (lf 12885426211)) (node (lf 417827) (lf 14564270279) (lf 16175177905) (lf 14362001475)) (node (lf 26941189349391) (lf 133605361361107) (lf 67077592039486) (lf 26941189349391))))) (node (node (node (node (lf 1171593) (lf 61026049777679) (lf 133055538446547) (lf 3162371)) (node (lf 116560313385109) (lf 12685090997) (lf 6241869909) (lf 131951059927056)) (node (lf 121508719730829) (lf 106115557187757) (lf 66528037642343) (lf 16107044899)) (node (lf 1417385) (lf 14564270217) (lf 63228563054643) (lf 16241279043))) (node (node (lf 110512261177481) (lf 62125695688749) (lf 48934106488855) (lf 3326251)) (node (lf 3246879176145877778452) (lf 35737953558569) (lf 778327) (lf 128653061865496)) (node (lf 87421577519247) (lf 4228309023) (lf 61030211084387) (lf 133052584837166)) (node (lf 3288670247) (lf 15906480331) (lf 68727597867093) (lf 126458199326806))) (node (node (lf 25840603750411) (lf 97318524493969) (lf 8120901719) (lf 3162443)) (node (lf 7969822190145161560200) (lf 1116998273120764072) (lf 50583441113120) (lf 15369207836)) (node (lf 2214846481) (lf 869298094524989600) (lf 68727060930667) (lf 1015862)) (node (lf 25841543503883) (lf 4058707078566841499718) (lf 16712016089) (lf 16107044965))) (node (node (lf 114910844690577) (lf 32439284424723) (lf 1117012018962530504) (lf 3252619)) (node (lf 120409073901723) (lf 103366643826842) (lf 2007269) (lf 10604027934)) (node (lf 106113677910161) (lf 12027736550504451858498) (lf 7449960495) (lf 117660629778496)) (node (lf 7315365933) (lf 1728595) (lf 68727329235005) (lf 15704490090)))) (node (node (node (lf 1237135) (lf 4058562945234340462606) (lf 6241820693) (lf 3326211)) (node (lf 30238650343447) (lf 16443220149) (lf 68725718605853) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 108807456308923179341512744) (lf 11677384750)) (node (lf 1876141) (lf 50033081294923) (lf 549502383035138098) (lf 14630469710))) (node (node (lf 5033287691) (lf 62126769446959) (lf 423386199232135190) (lf 3326259)) (node (lf 119307280507017) (lf 66524279136281) (lf 6376087631) (lf 10201563160)) (node (lf 87971601793166) (lf 35738222010401) (lf 4501501009324950700074) (lf 12885426230)) (node (lf 7046897705) (lf 14027432077) (lf 134706483601589) (lf 136353804124246))) (node (node (lf 9961448981879765196810) (lf 132503030849681) (lf 8120901717) (lf 3277139)) (node (lf 50029859676187) (lf 33539064422427) (lf 106994141352965631956762658) (lf 133051376877596)) (node (lf 35736342732817) (lf 811075) (lf 132507057873101) (lf 117660227125306)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 8389615723) (lf 16643981413))) (node (node (lf 7674638256168252850316) (lf 12483723443) (lf 4501428942933745877066) (lf 85771570872336)) (node (lf 119859250970779) (lf 35738222026805) (lf 495453140528414758) (lf 131951999451166)) (node (lf 106113677861009) (lf 15503909063) (lf 110620845065368920025317422) (lf 126456722931776)) (node (lf 15906218155) (lf 63228026216531) (lf 563017030879117372) (lf 136355683172466)))) (node (node (node (lf 1630359) (lf 792729753094504590) (lf 14295916693) (lf 3195173)) (node (lf 47830836371475) (lf 31339772698647) (lf 8389369885) (lf 102264782405656)) (node (lf 18144022454287) (lf 4362592315) (lf 136904835915977) (lf 11677581358)) (node (lf 30239724216359) (lf 129207314784459) (lf 134156727894226) (lf 15704342606))) (node (node (lf 112710479126669) (lf 35737416572945) (lf 972895731106496662) (lf 3350935)) (node (lf 119309428007061) (lf 66524816023577) (lf 6375989279) (lf 10469425180)) (node (lf 18144022470681) (lf 292768064666468384) (lf 130307900137643) (lf 14630469686)) (node (lf 12416589993) (lf 44535523139655) (lf 66528306077785) (lf 128657491050586))) (node (node (lf 11745353871) (lf 132504104607913) (lf 8120901657) (lf 3309923)) (node (lf 32437673615371) (lf 4501284810151336230938) (lf 133056343867619) (lf 95668115193886)) (node (lf 2214797329) (lf 1876169) (lf 1080994218402152620) (lf 126456320278586)) (node (lf 129205167055019) (lf 5436465169) (lf 8255332443) (lf 128658296356966))) (node (node (lf 1812127763) (lf 3825639475) (lf 121510733439179) (lf 102264245534736)) (node (lf 86322065875085) (lf 68723570860077) (lf 128108608643239) (lf 11677319203)) (node (lf 864779649611399312) (lf 5973286983) (lf 62129856716849) (lf 136352327729216)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 909407) (lf 15906218125)))) (node (node (node (lf 11342651529) (lf 96218677297294) (lf 16443482325) (lf 3326245)) (node (lf 118208171548823) (lf 279253416822489110) (lf 121510666338460) (lf 117657945423896)) (node (lf 3468267126078467915790) (lf 4228341815) (lf 8855486620552901755048) (lf 15369355310)) (node (lf 11745435815) (lf 6241755211) (lf 133605831098546) (lf 1015886))) (node (node (lf 1171471) (lf 106114751783085) (lf 1777753) (lf 3260741)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 51683221241936) (lf 10469621788)) (node (lf 18144022437905) (lf 12953559201) (lf 129758144315562) (lf 15704342582)) (node (lf 15637749897) (lf 44535523106831) (lf 66528238829624) (lf 14630748250))) (node (node (lf 114910844559503) (lf 8855234388183685070992) (lf 119311441666201) (lf 3244397)) (node (lf 50031738707979) (lf 103916399648923) (lf 893029) (lf 10603749406)) (node (lf 88521357631633) (lf 125358554317000) (lf 7584211023) (lf 136351925076026)) (node (lf 1417261) (lf 7583965201) (lf 8255135803) (lf 15436054630))) (node (node (lf 5570256915) (lf 12416622771) (lf 120960977617050) (lf 117657408552976)) (node (lf 103914654638221) (lf 68723839311901) (lf 1044962122311188646) (lf 639011)) (node (lf 811043) (lf 15638012103) (lf 16175145169) (lf 14630469699)) (node (lf 26941189316623) (lf 133605361377491) (lf 2040049) (lf 26941189316623))))) (node (node (node (node (lf 1237129) (lf 4058562945784431853606) (lf 1744981) (lf 3187075)) (node (lf 116560313417877) (lf 12416622741) (lf 6241869901) (lf 133050571571216)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 62129454243913) (lf 16241279011)) (node (lf 1482921) (lf 15638012041) (lf 549502933931933778) (lf 16643981379))) (node (node (lf 900812294652559497) (lf 35737416622121) (lf 423386749323591750) (lf 3211569)) (node (lf 3246879176145877778440) (lf 35737953558553) (lf 778319) (lf 131951596797976)) (node (lf 720663361889681550) (lf 4228243487) (lf 59930565173323) (lf 136351119769646)) (node (lf 3825541159) (lf 13758980237) (lf 68727597867061) (lf 128657222615126))) (node (node (lf 43432789794827) (lf 132503030849705) (lf 5973401625) (lf 3244363)) (node (lf 1269787) (lf 1116994424494424216) (lf 1859683) (lf 126454307012636)) (node (lf 4362346527) (lf 581699) (lf 68726792478797) (lf 105565599039546)) (node (lf 58827831894059) (lf 4058707078566841499662) (lf 16712016057) (lf 16108003440))) (node (node (lf 6493974569610265067656) (lf 63225878470707) (lf 1117012018828214424) (lf 3187075)) (node (lf 102265185861787) (lf 103366643761306) (lf 1892455) (lf 15369224222)) (node (lf 88521223381137) (lf 127008023060679) (lf 7449927759) (lf 119859653066816)) (node (lf 11879686315) (lf 50033618231379) (lf 563017031416119388) (lf 133057014022256)))) (node (node (node (lf 1368207) (lf 97318524510375) (lf 14564368595) (lf 3350935)) (node (lf 47830836387863) (lf 16443154581) (lf 8389369941) (lf 86871619387416)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 136905372803303) (lf 102266258800686)) (node (lf 1876149) (lf 58829979639883) (lf 134706483716307) (lf 827470))) (node (node (lf 2885902347) (lf 62125695688721) (lf 119311441748167) (lf 3211577)) (node (lf 119309428007063) (lf 35737953542169) (lf 6376087583) (lf 86871887822876)) (node (lf 87971601760398) (lf 35737953509409) (lf 4501501009324950503466) (lf 548918)) (node (lf 11879653543) (lf 15906611405) (lf 1117027414004498644) (lf 14362312790))) (node (node (lf 10671497359) (lf 106114751766673) (lf 5973385241) (lf 3342675)) (node (lf 50031738724379) (lf 67624059232283) (lf 106994141370980030466244642) (lf 136349911810076)) (node (lf 2214830097) (lf 11953940565911115726914) (lf 132507057873069) (lf 119859250413626)) (node (lf 102816082665643) (lf 5436465229) (lf 8389615707) (lf 16644874360))) (node (node (lf 7674638256168252850312) (lf 16241819827) (lf 4501428942933745877018) (lf 86871082516496)) (node (lf 1286173) (lf 35738222026797) (lf 495453140528185382) (lf 133051511095326)) (node (lf 864779649745649816) (lf 126458200129735) (lf 1974385) (lf 128655746220096)) (node (lf 12685025453) (lf 50033618214931) (lf 1007727) (lf 16241361010)))) (node (node (node (lf 1630375) (lf 96768768688294) (lf 14832836821) (lf 3227941)) (node (lf 47832446984211) (lf 279253966913945638) (lf 121510733455517) (lf 105563317338136)) (node (lf 3468267126628559306774) (lf 4362592311) (lf 136904835915945) (lf 117659421818926)) (node (lf 56628540153895) (lf 14631403723) (lf 134156727894194) (lf 16107044942))) (node (node (lf 112711552966797) (lf 62126769446953) (lf 118761685926038) (lf 3178821)) (node (lf 119307817394313) (lf 94300641436780481642561560) (lf 6241853521) (lf 102265050841116)) (node (lf 18144022470673) (lf 292768064398032928) (lf 129207851638955) (lf 827446)) (node (lf 15637815465) (lf 61028331806795) (lf 66528305946681) (lf 131956025983066))) (node (node (lf 95668115996815) (lf 132503030800529) (lf 136903762043093) (lf 3342691)) (node (lf 50029859659787) (lf 4501284810151336165402) (lf 133056612303075) (lf 10603642910)) (node (lf 4362346521) (lf 1745101) (lf 1080994217999302828) (lf 128655343566906)) (node (lf 102266259734699) (lf 62127843434513) (lf 8255332411) (lf 131956831289446))) (node (node (lf 3422740499) (lf 4094074931) (lf 121510733439131) (lf 105562780467216)) (node (lf 103914386186389) (lf 68723570860061) (lf 128108608413863) (lf 442403)) (node (lf 319523) (lf 5436416009) (lf 16175177961) (lf 12885917760)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 909375) (lf 8707709976289488486540)))) (node (node (node (lf 13490135177) (lf 1450033) (lf 14832803989) (lf 3309863)) (node (lf 14429659287) (lf 1515577) (lf 121510666272924) (lf 119856968712216)) (node (lf 88521357615255) (lf 4228341807) (lf 9150634525732254580904) (lf 126455514972206)) (node (lf 127005338443943) (lf 6241787981) (lf 2007157) (lf 119861129461846))) (node (node (lf 25840603766799) (lf 97318524526737) (lf 5973401685) (lf 3293509)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 51683221241888) (lf 117658213859356)) (node (lf 35736342749209) (lf 12953526449) (lf 1062978719843958954) (lf 16107044918)) (node (lf 8560118009301034123400) (lf 61028331806735) (lf 66527433523256) (lf 15436914790))) (node (node (lf 97316510998665) (lf 8855301943827363070096) (lf 136903762043033) (lf 3309933)) (node (lf 102815008792731) (lf 103916399583387) (lf 1876195) (lf 10603839518)) (node (lf 106113677910173) (lf 1630279) (lf 7584210991) (lf 12483264570)) (node (lf 3288703019) (lf 132505178579089) (lf 68727732084829) (lf 131957099724906))) (node (node (lf 5570453523) (lf 12685058227) (lf 120960977551514) (lf 119856431841296)) (node (lf 121508719763613) (lf 68723570745373) (lf 127558852591782) (lf 14362001443)) (node (lf 434221) (lf 14564335817) (lf 16175145137) (lf 15435874371)) (node (lf 61026184060967) (lf 119861130461395) (lf 2040001) (lf 61026184060967))))) (node (node (node (node (lf 1368201) (lf 4058562945784431853582) (lf 6241820755) (lf 3285391)) (node (lf 1237015) (lf 16443187381) (lf 8389369947) (lf 136349106503696)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 66527500755017) (lf 16643981347)) (node (lf 1876137) (lf 8560262142083443769480) (lf 549502933931933746) (lf 1015875))) (node (node (lf 1812062219) (lf 62125695688745) (lf 423386749323591702) (lf 3277107)) (node (lf 84122774184073) (lf 66524816023607) (lf 778271) (lf 133051108442136)) (node (lf 720663361889681550) (lf 1581121) (lf 58830516477995) (lf 11677958190)) (node (lf 3825606697) (lf 14832771277) (lf 136905641320661) (lf 131955757547606))) (node (node (lf 43433863536651) (lf 106114751783057) (lf 66526426882121) (lf 3342667)) (node (lf 17044376608779) (lf 1531963) (lf 63229100089443) (lf 128653330300956)) (node (lf 35736342732825) (lf 614467) (lf 68726792233005) (lf 12482797626)) (node (lf 90067113590792198824411146) (lf 4058707078566841466894) (lf 1121530463204868280) (lf 16241279077))) (node (node (lf 7674566190327676371080) (lf 92487031319405306755432466) (lf 1794139) (lf 3219847)) (node (lf 119857371906203) (lf 102816283967642) (lf 57731273482311) (lf 126454441230366)) (node (lf 106113677893785) (lf 14430052551) (lf 7449927727) (lf 12885729344)) (node (lf 12684992683) (lf 63227757764691) (lf 563017031416119356) (lf 136355548954736)))) (node (node (node (lf 1630351) (lf 97318524510351) (lf 14832804051) (lf 3293455)) (node (lf 47832447000599) (lf 9002857885867424759956) (lf 6241820701) (lf 95667712540696)) (node (lf 8117414157133615890572) (lf 851282596235411612) (lf 132506789404873) (lf 105564793733166)) (node (lf 125356406571176) (lf 50033081278475) (lf 134706483585203) (lf 1876046))) (node (node (lf 5033517067) (lf 35737416605713) (lf 119311441748119) (lf 3277113)) (node (lf 101715094446217) (lf 66524816023605) (lf 6376054863) (lf 10469269532)) (node (lf 87421510402190) (lf 292768064666533936) (lf 4501501008774590709802) (lf 639030)) (node (lf 12416524455) (lf 14832738445) (lf 1117027414004498612) (lf 15369715802))) (node (node (lf 11745239183) (lf 132503030833297) (lf 8120901705) (lf 3318163)) (node (lf 32437673615379) (lf 32439015923739) (lf 133606435250403) (lf 10469998620)) (node (lf 4362346525) (lf 1679561) (lf 130307900154029) (lf 12483076154)) (node (lf 129204361732267) (lf 5436465225) (lf 8389615675) (lf 1015909))) (node (node (lf 7674638256168252833928) (lf 16241868979) (lf 4501428942933745811482) (lf 95667175669776)) (node (lf 88521223397525) (lf 35738222026781) (lf 495452590436827174) (lf 136350046027806)) (node (lf 864779649745649808) (lf 1646665) (lf 62129856946257) (lf 131954281152576)) (node (lf 15906250925) (lf 63228026183699) (lf 1007711) (lf 16644014200)))) (node (node (node (lf 891803995751956616) (lf 96768768688270) (lf 16443449557) (lf 3260709)) (node (lf 47832447049751) (lf 279253966913945622) (lf 121510733389981) (lf 10201096216)) (node (lf 3468267126628559306766) (lf 4362592303) (lf 132506789159081) (lf 119858445107246)) (node (lf 56628540203047) (lf 15705145547) (lf 134156727763122) (lf 16241279054))) (node (node (lf 112161729937549) (lf 62126769446929) (lf 118761685827734) (lf 3195205)) (node (lf 119309428007049) (lf 106115288703129) (lf 6241853473) (lf 105563585773596)) (node (lf 35736342749213) (lf 12953559225) (lf 129758144512202) (lf 1876022)) (node (lf 12416524425) (lf 44535523139599) (lf 66528238960728) (lf 133055537627226))) (node (node (lf 1187857) (lf 132504104607889) (lf 119311441764505) (lf 3211625)) (node (lf 50031738740763) (lf 4501284809600976371738) (lf 827491) (lf 102265185058846)) (node (lf 4362346513) (lf 1876173) (lf 7584211051) (lf 131953878499386)) (node (lf 128654538801323) (lf 7583965261) (lf 8255266907) (lf 133056342933606))) (node (node (lf 5570224147) (lf 4094107701) (lf 120410684874907) (lf 9664225296)) (node (lf 121506572230805) (lf 68723839311925) (lf 127558852821190) (lf 12482723875)) (node (lf 352291) (lf 14027399367) (lf 132507057856689) (lf 639043)) (node (lf 1433647) (lf 133605092925651) (lf 778303) (lf 1433647)))) (node (node (node (lf 92919001391241) (lf 35737416622125) (lf 16443416725) (lf 3162411)) (node (lf 14429708439) (lf 35737953558581) (lf 121510263619740) (lf 15369175064)) (node (lf 88521357615247) (lf 4228341791) (lf 9150666052578913616040) (lf 128654538260526)) (node (lf 15503532199) (lf 14027432139) (lf 68727597867123) (lf 14362124374))) (node (node (lf 43432789811215) (lf 132503030849709) (lf 66526426882133) (lf 3342661)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 51683221176352) (lf 119857237147676)) (node (lf 2214846489) (lf 12953526433) (lf 129207784521898) (lf 16241279030)) (node (lf 1400875) (lf 61028197556239) (lf 16712114409) (lf 15704342629))) (node (node (lf 114910844559501) (lf 1466419) (lf 136903762026649) (lf 3285391)) (node (lf 120407194837147) (lf 102816351084699) (lf 1908965) (lf 117658348077086)) (node (lf 88521357598865) (lf 47834058006599) (lf 7449960551) (lf 12885450816)) (node (lf 4094009387) (lf 132505178546321) (lf 68727732084797) (lf 133056611369066))) (node (node (lf 99516339658901) (lf 12148170901) (lf 120410617757850) (lf 126453501706256)) (node (lf 103914386137229) (lf 95507501207548606221221916) (lf 127008761233574) (lf 14630469667)) (node (lf 827437) (lf 15638077641) (lf 1085497268139327664) (lf 15704342595)) (node (lf 61026184060943) (lf 133055269994707) (lf 1974465) (lf 61026184060943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3a3f8c3fb0861 0x19d23f9c22d046e 0x1fce3f9866f0456 0x156c3fac4a50785) (w 0x156c3c847f787a2 0xdf41ad47f98ab2 0x1ff604e84368ff7 0x1ffe3ea855d0e39)) (q (w 0x1ffc2ac85670e41 0x200601e82068fff 0x13ba401c2290669 0x114c3524805832e) (w 0xa9c2dc48078fce 0x202e26784f69013 0x10e2406c00b086d 0x116c1ad480f813a))) (q (q (w 0x204e28185b69023 0x205618b83150e15 0x205e0a284a70981 0x19fa40cc3190231) (w 0x17e240dc7d507b6 0xa9c14a481d8ab2 0x644275481f862a 0x208e0d8851e9043)) (q (w 0x1302412c3fb08f1 0x74c10d482782ae 0x20ae0cb82049053 0x20aa416c22b0669) (w 0x110c2dd482f8456 0x1b4c0e986d69063 0x20d622188129067 0x130241bc5010b6d)))) (q (q (q (w 0x1c3a41cc3db02a6 0xc8c36c483b863a 0x17643a6483d8e56 0xc54394483f8bae) (w 0x157c3ea48418626 0x35c08b48438aae 0xc5c189870c908b 0x212622184c0908f)) (q (w 0xcba425c1a109f9 0xa1c2d8484d85e2 0x21461158204909f 0x214e1bb837d086d) (w 0x157c42ac50309d9 0x216628185bc90af 0x4fc42dc08b0231 0x9ec135485d8646))) (q (q (w 0x514178833090bf 0x218e19f812c90c3 0x21963ba83050eb9 0x4b2433c2b7031d) (w 0x26c09448698136 0xcca435c6d30e2a 0x12a4370486d8626 0x21c618d86d690df)) (q (w 0x21ce3a685cd0eb9 0x186c1a6860d0c7d 0x219e15e886690eb 0x1c52408c4571021) (w 0x12c43c448778946 0x12bc36f48798dba 0xb4a43cc8790966 0xa9c3d5487b84be))))) (q (q (q (q (w 0x1d0243ec7630e62 0x82243fc7310886 0x199c30948818aba 0x63a316c1810c5a) (w 0x1f4439388838476 0x221e2e485e8910b 0x185c13386070c4d 0x221412087268c0f)) (q (w 0x189e3d0818e8c2f 0x63a442c6350699 0x156c36e48898fa2 0x156c3b0488b8dd6) (w 0x186a447c76f111b 0x1b52306c1810c1a 0x138c2ca461b862a 0x38c097489189ba))) (q (q (w 0x2256190870e9127 0x12fa44bc1d30a75 0x144427e48998946 0x1434390489b833a) (w 0x404042489d8e3a 0x1eca44fc289083a 0x20fe41f87550bb6 0x1b7a450c3c70db9)) (q (w 0x12b43ce486f90de 0x1ba2437c86f0962 0x1b72451c6eb0aae 0x1ba2452c6e70aca) (w 0x1b3a453c6dd0ac2 0x17e2454c2f105de 0xbec39348ab8b92 0xbec3f148ad8d62)))) (q (q (q (w 0x15a43b048af8d8e 0x1b4a459c70f1163 0x1c3a45ac6d9062e 0x22d645a8319064a) (w 0x1e8a450c1191141 0x21245bc7890aca 0x138c2c948b984fe 0xc9410448bb89ba)) (q (w 0x157c2ac87dc917b 0x1f742b18720917f 0x15742ab871e9183 0x110c39248c19182) (w 0x143c1c348c38e2a 0x231e2cf85ba918b 0xb52464c2fb0661 0xb12465c2f5038a))) (q (q (w 0xb4a466c1830312 0x56409448cf84ca 0xb0a469c09b11a3 0x1ec246ac1830312) (w 0x16ea46bc733032e 0x150c2f248d988a6 0x23760dc838691b7 0x237e13d828305c5)) (q (w 0x180a470c1bf0415 0x430888e38cca 0x14042dc48e58302 0x23a62cf86ee91cf) (w 0x212475c2e905c5 0x58434c48ed8832 0xa9c3b648ef8ec2 0x23a437848f18fc2)))))) (q (q (q (q (q (w 0x1814301800091d3 0x181615588d88c07 0x162246cc5430bd5 0xaac14c48f38b3e) (w 0x85c0df82d491eb 0x23e60f281d891ef 0x127a47dc87d0661 0x87419948fd881e)) (q (w 0x240612f829691ff 0x1aa2481c1910531 0x1c3a482c2a5054e 0x1e5a483c70b054e) (w 0x12943974909894a 0x243625287989217 0x11ea487c4a50f35 0x12943c5491181c6))) (q (q (w 0xaac2dd49138942 0x17bc13282d6922b 0x65c10549178bee 0x134e26e84d29233) (w 0x82248dc4a30f11 0xa9c19a491d832e 0x24860cb8294923f 0x248e25284a70db9)) (q (w 0x24960c881bf0435 0x249e2fb82ef0661 0xa52494c1d3042d 0x6fc48b492b84ca) (w 0x24b615386d8922f 0x246a497c22d040d 0x17cc48c491b894a 0x22c14b49318bee)))) (q (q (q (w 0x79c0f682169267 0x24de0d68216926b 0x21f415581610d35 0x24ee12880649273) (w 0x130a49ec24300d1 0x97c14a493f87b6 0x17dc2f982069283 0x251617483329287)) (q (w 0x1e424a3c4a50e91 0x12944774949894a 0x23be48682a70556 0x18d4324c6650c91) (w 0x190e33286429297 0x16f24a6c59f0f35 0x8a4341494f8a02 0x25460fb822b0e42))) (q (q (w 0x1dca4a9c59d0b71 0x12943b049558556 0x25661fd847e92af 0x16e24adc2f50d6d) (w 0x5421c495d8a06 0x10541ad495f8022 0x258e1bc843492c3 0x10d24b2c18904b9)) (q (w 0x167c2c2496788ee 0x25ae1d0847a92d3 0x13aa4b6c40f06b5 0x97c173496f832e) (w 0x4471863492e3 0x98c47248e3869a 0xa2c2d8426184c2 0x25ce262859484c7))))) (q (q (q (q (w 0x6024bac30305c9 0x12a438b487590ea 0x137426849778e2a 0x61c011835a89a3) (w 0x25e625287928047 0x12724bdc4a50e25 0x130224dc49b06aa 0xfec21a449d87b6)) (q (w 0x25fe40887fc92fb 0x11ec4c0c41b0b25 0xbbc436498387f2 0x258e4b18438930b) (w 0x1c2c3928907052d 0x181e3038180930f 0x238a4b5c96b08fd 0x13f24c4c38b071e))) (q (q (w 0xb8a4c5c37f06ee 0x20542fc498d81c6 0x156c1e883c4931f 0x155c2a185289323) (w 0xc7c08a45298b96 0x35c237499381ae 0xfb41f288e2932b 0xe34065846e932f)) (q (w 0xcac2dd49998bae 0xe34297432b897a 0x267601f81169337 0x267e28184530b79) (w 0x26861ad83f50729 0x268e2e6848708dd 0x4b249bc9370435 0x37409549a582be)))) (q (q (q (w 0x26a606f812a934f 0x169c0c7854d0a3d 0x23c21449ab8b56 0x10a24d7c68f135b) (w 0xf4c1e249b1810e 0x26d61e583c29367 0x10a24dbc03f0231 0x122425e49b9812e)) (q (w 0xc8c04b81149377 0x26fe2e68726937b 0x13024e0c51109f1 0x114c25e49c3879e) (w 0x271e24384bc938b 0x12f24e4c3d30981 0xf4c33749cb8902 0x273e09c86b0939b))) (q (q (w 0x10a24e8c13f0d1d 0x121c2f249d386c2 0x275e24984bc93ab 0xd324ecc4870e4d) (w 0x173c2fc463f8c7e 0x277600c80b893b7 0x31407089cf0229 0x277e4dc86d2939f)) (q (w 0x27024f0c3230e15 0x278e0c78555033e 0x13dc4f2c01509f1 0x278c0c189ab13cf) (w 0xd5426785930b56 0x27a640987209357 0x1ffc4f5c50309d1 0x17ec28d49ed8e42))))))) (q (q (q (q (q (q (w 0x9ac42f81850b8e 0x16742a089d493df 0x1c724eac7270b9a 0xc8c49949ed93da) (w 0x27c60aa83309267 0x12ea4f9c5ff0e1d 0x12ac4c749f5890e 0x17342fc49f393e6)) (q (w 0x27e62b289ea93ef 0x17fc4c7c98f0e1d 0x17344fdc4ab0aca 0xd844fc87210e4e) (w 0x27fe26284e893fb 0x12f24f4c9e90e39 0x280e0948a018262 0x281617a80cd05a5))) (q (q (w 0x281e21880130869 0xd7438989f313d9 0x24cc369809f0872 0x1a3c2e6870b0556) (w 0x131422a872508ae 0x105c2cb825f0b26 0x55425e4933940e 0x28262fe870e93e7)) (q (w 0x4b4097815d01d1 0x263e2fe898e9417 0x131438989fd0e4a 0x25dc2e689d50b26) (w 0x1c7438b89330e2a 0x24cc2b287129267 0xd7427449338e3a 0x24ce499872693ab)))) (q (q (q (w 0x27f6387814f0979 0x27e2506c6b10bfa 0x1c84507c71306c2 0x28442ff89fc9423) (w 0x283439284a30d62 0x1b4a4fec4a30e3a 0x205414b80e3012e 0x171c14e870b13de)) (q (w 0x155438781830a36 0x97c38d85fb0bfa 0x1c5426289fd1186 0x106c50385930b2e) (w 0x11e42408495082a 0x27be499835508fe 0xcc24fec9db0e19 0x1b4c4568a0d828a))) (q (q (w 0x205413580e301c2 0x17fc456c70f120e 0x169c39288c313d2 0x105c503859d0b56) (w 0x14c42c9859b1306 0x2452499c93313de 0x26450149e98892 0x280e009812e93df)) (q (w 0x752508c48b08dd 0x27bc4d74a1385be 0x1b4c071847b0902 0x24ca4d7c70b1372) (w 0x1792499c71b1356 0x1c9c2c989ab8b3a 0x285640a8a0893df 0x10c250bc7ff131d))))) (q (q (q (q (w 0x27e425d835d0876 0x1c4c1e88a170e4a 0x1c9250cc71d0e42 0x1c4c1b089f9142e) (w 0x1c743908a190e2a 0x281c21d84ba9433 0x12842e68a189437 0x15044f784c5090e)) (q (w 0x1c9c24385cd0a96 0x27be38d893306b6 0xe8c4f784790e2d 0x1c6c499835b075a) (w 0x28661e884ba93df 0x287e2438a1d9186 0x16c4510c51513cd 0x164c2cd8281031e))) (q (q (w 0xd6c2a789ef099e 0xb42499c71b1266 0x35c23649ef85e2 0x1c9c2e68a169447) (w 0x21aa513c4a1144b 0x12fc19180c50262 0x114c34785f908da 0xf4450f84bb0842)) (q (w 0x128449983e30e26 0x1c9c24385cd0e4a 0x1c8451387ff0e16 0x287e1b0842490d7) (w 0x17ec513c8c30e26 0x152c1ad83f70e2a 0x24cc1f1871b10d6 0x11aa435c4a10e3a)))) (q (q (q (w 0x128c50b4a298942 0xfe41ad854b142f 0x1c5c1fd87150e36 0x1c52515c93310d6) (w 0x4e425f4a17942e 0x38436986b10926 0x28ac2e7870d01c6 0x1c54251871307a2)) (q (w 0x11f42a5872107f6 0xd6c39383ad0746 0x24cc435871707f2 0x1c542518a270e36) (w 0xf8c435871707f6 0x1b4a435c71d1266 0x17e2513c70d01c6 0x199431a4a2b895a))) (q (q (w 0x12f231ac34d0ca2 0x10441fe4a2d9186 0x28c6026812c945f 0x1b4c347866f0136) (w 0x4c40a2815502ae 0xd6c2a7818e9467 0x14fa51ac4110b52 0x284c23e4a3783aa)) (q (w 0xe8c1d6854f0a7e 0x284e26783f906b6 0x263a31cc6390699 0x12842e687130ab6) (w 0x28d24c7c7210e4e 0x1c5c50985951442 0x133c499871b131e 0x147c4f3498f90d6)))))) (q (q (q (q (q (w 0x4c42604a358306 0x13dc41184fe9473 0x119c1fe89329047 0x1c6c267882306d6) (w 0x155251dc98f10d6 0x133c51d8355146a 0x28d64c7886b0e36 0x16c40c2851f13c9)) (q (w 0x1c5c1fc8a130b2a 0x1c6c4c78823146a 0x263e43584cf1266 0x63c1348395146d) (w 0x165426789e70a22 0x152c1ad83f90822 0x24cc38d898f0a9a 0x28a2435c86b099e))) (q (q (w 0x11b2499c5cd090e 0xf4450d498f818a 0x27d625089f49427 0x27443694a1b87a2) (w 0x28d625089f693a3 0x10ec3908a1b0e25 0x289a50dc727140e 0x284a513c31b0646)) (q (w 0x11e4240871312f6 0xd6c50d87170726 0x452509c7210e36 0x5840964a1b8116) (w 0x285e2e68a16946f 0x273a51dc01900cd 0x1c3407186d3012e 0x25ac51385f90b9e)))) (q (q (q (w 0xd6c2518a170e2e 0x1c2c38a87ff0e36 0xd324e7c7271426 0xe4c23c463d8c7a) (w 0x120424387171427 0x25ec503843b1432 0x1c8438d835b0e26 0x289e2e68a2a942f)) (q (w 0x164c2cd82810b61 0x121c50c87129457 0x1c8438a84a91186 0x287251eca17139e) (w 0x11e4240871310ee 0x285c51e87170726 0x273c390871b06b6 0x27c51849cf8e4e))) (q (q (w 0x273c4fd8712942f 0x2876393871d0b9a 0x12f251ec487097d 0x120451fca070876) (w 0x11e424b86b1029e 0x1c5c1c985ff0e1e 0x273c38d835b143a 0x252c1a64a4192f6)) (q (w 0x290443b8a2c9297 0x17fc358870f029e 0xe4c23c8481092e 0x273c50e87170bf6) (w 0x281a43bc71b06b6 0x17ec51249cf88aa 0x21dc4e7846712ee 0x11fc16f89fc92ef))))) (q (q (q (q (w 0xd843fb49fd8a76 0x28961c48713143b 0x165c50a872713fa 0x273c38a84a30b4e) (w 0x1c5c2fd87210ffe 0x21dc38e886b12ee 0x26562ed899492ef 0x273e2ed80cd08dd)) (q (w 0x1c541b089f90e49 0x27864f086d293f3 0x1c824fec31b0e19 0x173438e89f913f6) (w 0x27ee005812a93f3 0x28b606e8a158252 0x2906386831b0e15 0x164c26289f90e25))) (q (q (w 0x5544e349f992ee 0x27e64fc87269487 0x241a522c3950a6d 0x204c2dd87210bfe) (w 0x1c944fc859d1186 0x12ea409c71d12ee 0x27c21c49f988a6 0x271a523c9ed06ba)) (q (w 0x1c9452386d3027e 0x17fc521870e948f 0x10ec408868f148e 0x1c6c2c984c5140e) (w 0x204c4bb887706aa 0x291e20b8a069487 0x1c9c40988771486 0x1314507871c9027)))) (q (q (q (w 0x25dc39287150b26 0x26bc3864a0f8e42 0x15941b085f90b9e 0x205438989af8e2e) (w 0x283c2ff87270e1e 0x204c38e89771186 0x38c4234a0f8e2a 0x26bc3934a43916a)) (q (w 0x17fc3878a430e3a 0x1fdc39088130e2e 0xe2438983611186 0x283c20d847908f6) (w 0x1c5c38e897710ee 0x4524d7c7151026 0x27c36989e1027e 0x27b41ae8439010e))) (q (q (w 0x204423d868f018a 0xd5438d8a07082a 0x1c5c4d789770e4a 0x164c26288771026) (w 0x1c3413488ac941f 0x105423d85f90b9e 0x1c743898a070aca 0x22b638788150e4e)) (q (w 0x22b2521c415140d 0x1c942cb8a0f0bfe 0x204c38b89af12ee 0x21dc4d78a4710ee) (w 0xc14171481392f6 0x11fa456c0dd10ef 0x79c0ea4977944a 0x230c41b49af85b2)))))))) (q (q (q (q (q (q (q (w 0x1674503872513ce 0x133c2c985a7082e 0xd743fb4a0f9026 0x1c8438d8823144b) (w 0x16fc4f34a498e26 0x28aa524c5931492 0x1c6c5078a490bf6 0x204c26785370712)) (q (w 0xacc198481390d6 0x29261ae83c6941f 0x16b2525c2a50669 0x138c2d745ad89c6) (w 0x213e271884e8b5f 0x14622d8c4e30b61 0x137c28d451989be 0x147e26f851e8a37))) (q (q (w 0x15422aac4e10aa9 0x13842a9455189c2 0x147626f851c8aa7 0x722131c41b04c5) (w 0x136428541c982ee 0xd8e1a283628a17 0x72a1c8c3470721 0x5e413341cb82ee)) (q (w 0x136e26d854884cf 0xfc21f9c34907e5 0x5dc0e343f18692 0x6660ba8198838f) (w 0x1322265c17b0995 0x5ec26644c982f6 0x1526253885c899b 0x268a42ec4ad1325)))) (q (q (q (w 0xc4c42649938942 0x24e649c87aa9347 0x232a477c8ef1245 0xc6443048cb8b9e) (w 0x2936191829690c3 0x2622527c4a30851 0x17342354989868e 0x294e25284c094a3)) (q (w 0x271a4cec4b31339 0xd244cb4a558942 0x129e2538114932f 0x11b252bc55909d1) (w 0x11144d64a598942 0x228643c88a0935b 0x2304c6090001 0x18440c040018c16))) (q (q (w 0x184630981808c17 0x602309c6150301 0x18dc1a641818c32 0xd3631d834c8c2b) (w 0x19422b5c6610ad5 0x199430f46198cca 0x184633386108c3f 0x190230ac6670c29)) (q (w 0x198c30946378cc6 0x18e633186388c27 0x183a1a6c65f0699 0x193c304460f8c9e) (w 0x18ee327863c8c13 0x18aa311c6330c45 0x18cc000462b8c66 0x132e1a584ca8003))))) (q (q (q (q (w 0x1332264c34b0991 0x135c26544cd8696 0x132626b84c88997 0x1352266c4d70999) (w 0x138c13144d589ba 0x135e25889bc84c7 0x2642319c31d1195 0x12b44ca463d894a)) (q (w 0x193e0a1899c8c83 0x278a328c4b11371 0xdac1fe465f89c2 0x198e2eb85f88cc3) (w 0x21d2332c38d08d5 0x75a333c5070a12 0x21d617382e303ce 0x21b2165c2cb0a59))) (q (q (w 0x182431448cb85e2 0x264604b84268c53 0x23c21349958da6 0x278e2e585f89373) (w 0x166a4c0c40f1301 0x2932208c5950822 0xe342944a5b812e 0x198e2b0866294bb)) (q (w 0x183252fc5610bf1 0x122c4cc4a6185f2 0x298e1f185969333 0x25ca532c03b022d) (w 0x25c08c497384be 0x29a61b5843894cf 0x16e21f7c3ef1311 0x13142c24a6b8556)))) (q (q (q (w 0x29be1c68a5094db 0x452066c0cd08d9 0x7ac2aa4115810e 0x17e2539c53f14e3) (w 0x287c38e4a758ab6 0x136c31d865c943f 0xf8c212465d83c6 0x29e62ab85f894ef)) (q (w 0x17e253dca750e41 0x27c0964a7d8baa 0x2a06043812c94ff 0x135a541c08d0231) (w 0x297c38f4a85818a 0x2a260078438950f 0x12ea545ca190e41 0xece212846b0766))) (q (q (w 0x162a0d5c1ab0a15 0xf8c2184a8d898a 0x2a3e3fb846b06ba 0x179444381e309b5) (w 0x221c1e6865c83c7 0x28cc2cf84bf0bca 0x1c642ff870f0e4e 0x113c46187210e22)) (q (w 0x13da26dc7250896 0x136a32ec3650a1e 0x221a26dca7514be 0x1c3c393859f0656) (w 0x1c8439284db0bfe 0x13142c3432b94ea 0x18e432d81e289b7 0x1c3c51984bc83c7)))))) (q (q (q (q (q (w 0x2764195465b8bfe 0x28ce267865c8657 0x1ff2548c09b086d 0x159438e87fd86d6) (w 0x114c3478a351527 0x1c9446187270876 0x196a54bca19152b 0x2a5e54b8721152a)) (q (w 0xf2254cc4cf1455 0x2624301846f004e 0xfb425d83cd110a 0x15941b083b307ca) (w 0xdbc54c871d1313 0x1c6438d886b06a2 0xcac39186f30e22 0x2a5c38a83b307c6))) (q (q (w 0xf344cb4a9b952a 0x14b425d802d079e 0x1c7c2b0838d08de 0x1bcc38c85411536) (w 0x2a5454b87150766 0x2624267871c9537 0x204c1a7836f148a 0x119c37987110e32)) (q (w 0x26261d983e30e46 0xf2429783610995 0x194c3018027005a 0xf3c1e6863b110a) (w 0x15841c6846f0976 0xf9454d89890e3e 0x2a5c38a83b307da 0xcac37987110e32)))) (q (q (q (w 0x133c29b432b952a 0xf9610e886c8767 0x13f2195c9d90655 0xac00043ed86ca) (w 0x17e2436c3c70786 0x1dc1f949898aca 0x19324ecc4250852 0x10a403b83f310da)) (q (w 0x143c4054077884a 0x29dc51543f390d6 0x21ac1f9835106ba 0x133c46187150e36) (w 0x2762214c5610e3e 0x19361dc83cf1296 0x192c409836f0699 0x1c6421289d907c6))) (q (q (w 0x204a325c7230e22 0x2a5638d835b07f2 0x2a5428783691015 0x1c7c21483b30726) (w 0x6ac2dd44298ac2 0x6ae30a86570b6e 0x4aa30ac9070b75 0x17fc30a4657809a)) (q (w 0x1c94391859f1186 0x17e438b84290e4e 0x29ec19589890e3a 0x161403e83f08853) (w 0x167c0d5407d8b0e 0xfec519881287e3 0x241e32984c88c2b 0x26262a583930a6d))))) (q (q (q (q (w 0x28ce1b5895f09f9 0x79433783dd0afd 0x38436981d50c9e 0x14ec23e80c501be) (w 0xfd41ad854b0726 0xdbc2db85011466 0x12442cf86b107e2 0x1c4438c871b0926)) (q (w 0x1c7c30a87230902 0x1c742ad87210ac2 0x1c9c24687170aca 0x1856214832b0e4a) (w 0xe42407c36b101d 0xf0e1e383c30056 0x17e2519c3a500cd 0x2744e846158c2a))) (q (q (w 0x1c6c4bf49d1813e 0x2a4c2fc4a978726 0x2a4e229868f0876 0x10a254dc35d086d) (w 0x10a639286151526 0x109230ac3fb140d 0xf3c1e683f107ce 0x1c9c25d85650772)) (q (w 0x17e439287110e32 0xfc62148a750e2a 0xf341e785650355 0x101453b8a988357) (w 0x19320d5c3b90356 0x1c6c1e681ab0b46 0x1c5439287110e32 0x29d42b0871f0e4e)))) (q (q (q (w 0x159438e83f10e46 0xe4c54a41ab8656 0xfcc28783b307e3 0x6ac25d43f39016) (w 0x204a0d5c5f90852 0x101638d8a9906a2 0x6ac214865b1515 0x202c1c084308357)) (q (w 0x281a2d1c81306ca 0x29b432e464d8876 0xfd40f1839906b6 0x1c6c290864d07c6) (w 0x112c22787110e32 0x2a1c2cf856d0e2e 0xd9c54b41e38e46 0x1a3c38d864d1342))) (q (q (w 0x150429b839308a6 0x1f2326c59f0bca 0x1c7c26385451296 0x1c7426985e50c9a) (w 0x1c64391859f03c6 0x110c22787170e22 0x10ec21486150896 0x6ac19587171186)) (q (w 0x1f653d87270e4a 0x6ae39185c90e4d 0xda443541e380fa 0xda454a432b8766) (w 0xcae1f9832b0726 0x21ac0f5834f0aa9 0xfce26783b30a7e 0x44385812f1329))))))) (q (q (q (q (q (q (w 0x2a541b484ff001a 0xf8c1f9839308ee 0x133c4618715080a 0x13fa195c1e30656) (w 0x14044f3440586d2 0x15161e884c08853 0x1c9a326c94f09f9 0xcac32dc71f0b96)) (q (w 0x173c393432b80fa 0x1c2a4a7c70d1297 0x1ac43698139137a 0x11ec06280e101c6) (w 0x253e03e8715129e 0x294a4cac9b10251 0x2654098815b139a 0x1c74385836113be))) (q (q (w 0x38438a88c30656 0x204c1a78351093e 0x253c0f185cb0e3e 0x1f439385cf0e1a) (w 0xa2e14585b0929f 0x1c741b08a77129d 0xcae46187150656 0xcac461c9bf0e2d)) (q (w 0xe84522432b80fa 0x10da4a7c4cf0766 0x9f4136499586d6 0x26f617382e51363) (w 0x274404f84a70da5 0x204c1bc8439010e 0x26fe06285d90e3e 0x204c1bc81150871)))) (q (q (q (w 0x1ac409c80c50c2a 0x11ec07186d301c2 0x26fc386865b07f6 0x78c1fd861508f6) (w 0x1fda08ac32b00fa 0x25c44c3465b8712 0xd9c21c80870bfe 0x127c07089590a6a)) (q (w 0x204c1a783511456 0x1c6c39385cb0e3e 0xaac4cf497187f6 0x10c422d868f130f) (w 0x28ac26289ed06ba 0x204c2d183510e3a 0x1c9c2e5870b0e3e 0x1c841fd87250e36))) (q (q (w 0x252c38681e312e2 0x230c195807d022a 0x31443d407d80fa 0x17a208ac47b0b2e) (w 0x202c38e41e38b6a 0x14dc0e885548657 0x74417245a38a7e 0xe5c23e48c38606)) (q (w 0x25c624984be9297 0x26fe53d85fb00f9 0xd6a4e6c29d0661 0x4a24e8c497092a) (w 0x37c50a49df8016 0x14fc1d68a7093db 0x18840e44a6d8a6e 0x27c4ca46138c26))))) (q (q (q (q (w 0x29ee04f843694e3 0x2212543c3d1097d 0xe6c321c3c30c86 0x159450e844106c2) (w 0x195a204c40907a2 0x5427b4a8b82b6 0x2a5e2fd87209527 0x4bc21b803b1491)) (q (w 0x116422a835a9493 0x14fc2a781d4953b 0x10ec40b4a9f8a6e 0x123421e84ba9543) (w 0x118422f835a9547 0x10541d387fa88bf 0x2a961c48a1c8ff7 0x26fa553c26d05c1))) (q (q (w 0x23452741ab8356 0x182c30f81c69553 0x2ab60ab84be9557 0x2272557c481131d) (w 0xfba44ec5650ab6 0x133c4f343e987d2 0x204c1bd843087df 0x2ac60e882e08863)) (q (w 0xfca218c3fb0861 0x11e21f8c51307e2 0x26aa1f9c3ad0746 0xe9c1ad49ab8a86) (w 0x2ad62e689be9567 0x297e38f85cb14bd 0x1f41fd84591026 0x2ade0d58ab50e2e)))) (q (q (q (w 0xf8c1c983b3143d 0x1c5c409886b152a 0x21ac4f1871e90d7 0x10ec03e8381113a) (w 0x2adc38a81ab156a 0x1b4c071897690d7 0x204c230868f1552 0x173c3868a770876)) (q (w 0x2ad438b843b14ea 0x21ac1f7871d06c2 0x2adc38a81ab00fa 0x16a4134859688c3) (w 0x1f42308a969027 0x21ae551807688c3 0x1186393846114bd 0x1c9a44ec55b152d))) (q (q (w 0xd841954977956a 0x110431c432b86ba 0xcac1e1864b0c8a 0x160438887190a42) (w 0x287c25a864a943f 0x12a25ac5810656 0x12fc3078157028a 0xac52b84cd0ca6)) (q (w 0xd841e88a1d078e 0x183e31a84cc8097 0xfc438e804b1411 0x140444e85810ada) (w 0x1c7c38b84310e2a 0xd84204886a8097 0xfc41e8804b0e3a 0x10c438a85fb0e42)))))) (q (q (q (q (q (w 0x160437987110e32 0x172c38f8717113a 0xc4032404b8e4e 0x1b4c070812a87e3) (w 0x4c40a781450d62 0xf441e3803b097e 0x227419585fd0e1e 0x173c38686150e2a)) (q (w 0x1c5c39385cb0e3e 0x11844bb89bf0096 0x1f454b807d0356 0x123444e84b48657) (w 0xcac30a87150922 0x1c9c2e5871f0e2e 0x11844bb89bf0096 0xcd2025c1ab00fa))) (q (q (w 0x1864305407d8262 0x56c09541ab899a 0x10260f581d48657 0x8e611c86110c49) (w 0x10c621b801109fd 0x12fa230c4451371 0x18461ed84b5829a 0x221a312c9d108f9)) (q (w 0xdfc411464b8b3e 0x8d4306457b8af6 0x65427546f38462 0x15bc2f241958a12) (w 0x25822b7c59f0976 0xe24528470d8742 0xd3c1aa84628e1f 0x1c761c084628e33)))) (q (q (q (w 0x25b238fc27d04d5 0x97c2ca486b8742 0x22762068400910f 0x25b627b83811045) (w 0x109a025c04b0e25 0x2044548497787d6 0x26fe2cf89149373 0x25c2504c48908dd)) (q (w 0x124c2f44a1f87b6 0x295e0a6849c94a3 0x147a52fc0b3021d 0xda53bc381036a) (w 0xf6c25f4a91874a 0x2a5e2678822952b 0x74c10c81a109a1 0x2ade04f812e956b))) (q (q (w 0x130255cc4a30979 0x2aee39884a310fe 0x1acc55ec4930e85 0x2afe1e9867102b6) (w 0x2b0617482e50e51 0x1cea561c4870e85 0x272c23e4ac58bae 0x1cec2b0872e958f)) (q (w 0x271e4e387429593 0x134565c0990259 0x55433886d50d22 0x2b360988157028a) (w 0x2b0619988cb1581 0x173439480e30e65 0x6fc1034acf8b9e 0x17fc3954ac19582))))) (q (q (q (q (w 0x8b4114873d15a3 0x2aee2fe8aba95a7 0x4c455d8ac10e55 0x1aca560c5690252) (w 0x1ca417d8ad581ba 0x2b5e56688cb0666 0x1cac2ff8a750e79 0x10845608acf15ae)) (q (w 0x2b540944ac1895e 0x1ca455d8131029a 0x2b5618b831d0e56 0x2b4c56a8ac10e85) (w 0x1cbc385867107a6 0xec0058053009a 0x26143944ac18842 0x1aca56bc6b315ab))) (q (q (w 0x130256cc15b13ae 0x1d0256dc3d3159a 0x28e40944add8566 0x2c21b843b1216) (w 0xf4c0078ac10e62 0x28e602686710e5e 0x130406e814d0d65 0xf4c53a831d0e52)) (q (w 0x1d0c56785ff0e7a 0x10dc21d8adb0e56 0x19c400787310016 0x2b04485872f009a) (w 0x74c1734a399472 0x28e4029870a9583 0x4b409889709473 0x2b6e3a186b31472)))) (q (q (q (w 0x1d0c3a0845314a9 0x2b7e11b873d0bf6 0x1a4456f88cb0e85 0x56439587330e52) (w 0x2b6c0ae80df01ba 0x2b6e51c812d0262 0x2b7e35980df0e65 0x1c2c570c0110431)) (q (w 0x14fa569c21d15a6 0x26a43594ae3899e 0x1d0c39984bd0926 0x128c0aa8445138e) (w 0x27c398811d1472 0x26ea572c0990d22 0x15742fc4ae7888a 0x2bae123821895d3))) (q (q (w 0x2b3c2518a750e5d 0x1cac2ff87430e7a 0x2b9604f873115ca 0x2aec576c3d10e5d) (w 0x1ca406e86b30292 0x2bac39e870b063a 0x1cba18eca390bfe 0x122c3a14abb871a)) (q (w 0x1cec55d846f15df 0x38c0e986b30e66 0x2054420821b01ba 0x17c42fb831d0e56) (w 0x264008869115ca 0x19c40628a39013e 0x2b3c47b870a863b 0x17ec39e87430456))))))))) (q (q (q (q (q (q (q (q (w 0x31419882b30e82 0x8740af86910262 0x1acc39482ef1082 0x4b40b1872b02b6) (w 0x23de3388a39063a 0x23da55dcabd097d 0x114c56c48f781c6 0x4c42fd87430e82)) (q (w 0x1ccc250815f0d22 0x19c451c831d025a 0xf4455d4abd91ee 0x4c43978abd0e7a) (w 0x1ccc250815b0d66 0x28e418e812d11ee 0x2b3c23648f78ce2 0x1cc421a874307c6))) (q (q (w 0x1a44062843b088a 0x56c3598aef02be 0x19c451c831d025a 0x56c3598aef097a) (w 0xc7409681310ce2 0x38c56a4abb9472 0x56c3598abb0e66 0x19c40b1872b11ee)) (q (w 0x28e418e812d0262 0xf4c397431d9216 0x23dc56d831c91ef 0x23de08e890b063a) (w 0x2ae255dc4530939 0x27c3988ab9888a 0x23dc09680990d22 0x2b5a55ecac31472)))) (q (q (q (w 0x2af439989a901c6 0x28e447b812d15a6 0x121c56f48f7863a 0x2a5439e4abd8926) (w 0x1d0c55e831d0bfe 0x23de48588f70e56 0x1a4255ec2370665 0x4c409681530132)) (q (w 0xc7651c831d11ee 0x23de22284a30981 0x4c43978abf0979 0x128c04c8691088a) (w 0x4ac097809f0e62 0x11142608a39063a 0x4ac09880990d22 0x4bc04f87310946))) (q (q (w 0x1ca251cca39063a 0x172c46c4abf8b9e 0x2b0e115833291b3 0x2b3e06780d30001) (w 0x2b4e15782f70661 0x182a13cc2790bd1 0x86a56ac21f044a 0x2b5e0d084ff0a6a)) (q (w 0x2b6606880d50c11 0x2b6e10f82250301 0xb9456fc27d05cd 0x2bbe07082e495cb) (w 0x2bc62ad85fb0e79 0x15a439c884b0e15 0x1cbc1bc83810aca 0x105c206859295e7))))) (q (q (q (q (w 0x2b342f989c695eb 0x156c39e85ff0e56 0x3145328ad6938f 0x271c399847908f6) (w 0x2b242f985f50876 0x103420a8a390daa 0x15a438585650e72 0x1cf42ff872b159a)) (q (w 0x1cca532c72f0ab6 0x50c4e44acd938e 0x28e436a85f30876 0x13c10c4ad78e5e) (w 0x1ccc4c484f315ef 0x19c412589c70afe 0x159439c843b15ae 0x1cf42a585690e16))) (q (q (w 0x29941ad872f0ab6 0x13ce564873715e6 0x1b542fa80d70c9d 0x205c3954a658e66) (w 0x10ec51c85ff0daa 0x156c39e84f30796 0x205e125821689e7 0x232a56bc1d305c9)) (q (w 0x133c57a4af98452 0x13ce279872e95f7 0xff257ec23f042d 0x23e410d4aff881a) (w 0x2bc439748f98432 0x2c06125821895e3 0x1cac33883d3104d 0x279a413c2490496)))) (q (q (q (w 0x271c39984790a62 0x17cc21d88270afe 0x159439c85610e76 0x15a4385855b0e7a) (w 0xd6c20684150e5e 0x2a824e3c73715e6 0x1cf44e38ad10796 0x1b524e3c72f0ab6)) (q (w 0x271e4e38aa19472 0x209c27a800f0431 0x13cc2f9843b138e 0x156c39e85650e72) (w 0x271e39785690e16 0x15fc27889891599 0x1cf42a585650e72 0x209c2b0873b0ab6))) (q (q (w 0x1cf42b4870b0be6 0x11e453244f18ab6 0x225c33887291472 0x13c43fd839f07ba) (w 0x271c2a58719085a 0x1cec279843b0e6e 0x1c2c2ad873d0ac2 0x10b6578872f0ad2)) (q (w 0xb82278c3d314a5 0xe8c1ca44f384d2 0x271e29f88278a72 0xc2c532c737031d) (w 0x17bc25d4acd861a 0xecc2678a7295a3 0x279c1c0835a94e7 0x1652578c4cf15f6)))))) (q (q (q (q (q (w 0x12ea579c2690b52 0x10da57dc3d1094a 0x2c160968b03801e 0x2992583c19d0429) (w 0x852584c3030602 0x11ba585c217001a 0xaf45324b0d871a 0x5343564b0f856e)) (q (w 0xd6c20a847a9623 0x2c5600884369627 0x162a481c90309fd 0x255a2c5c3e30bde) (w 0x261610e8341130a 0x261258bc1310432 0x245c10b49858262 0xa941984985930a))) (q (q (w 0xc4258dc5f71633 0x2c760f6827d84fa 0x10da58dc2ef1635 0x103c5594b1f913a) (w 0x9aa559c47f08fa 0x2c862cd85930502 0x14c48d8a7f1245 0xfec2cd4b239246)) (q (w 0x164c140859a964b 0x77c4724b2787f6 0x2c9c135859a91cb 0x249c4ab4b2787f6) (w 0xfec4c289089653 0x3145918b1712be 0x37c35d80e30e92 0x128c3c4809f025e)))) (q (q (q (w 0x1294491891300a6 0x2c4e4b58b12930b 0x242a49fc453127d 0xb8c3a54985930a) (w 0x292a58bc2e905e2 0x55434e4b2382aa 0x2cb62ff87b49657 0x4a2597c2651215)) (q (w 0xc041364b31813e 0x14da599c2e505ce 0x14fa204c53f0812 0x6fc0e28979151a) (w 0x12944c287130bde 0x17fc3ca4a8d9212 0x8a41168957166b 0x24245978a8d1286))) (q (q (w 0x10e41f1847707f6 0x1d24026800f0cf2 0x244c49180e30246 0x1c4c25187890076) (w 0x13f2091c4a5130a 0x134c1ad8a8d8702 0x11f429d853f075a 0x48c0948922966f)) (q (w 0xb141a141238016 0x48c09689229673 0x2cee1b2835a8247 0x248c091809f1235) (w 0x13be26284ee8247 0x255a30fc61f0c15 0x8ac5254b3d8bfa 0x13b60cb84ec967f))))) (q (q (q (q (w 0x10da5a0c4a50f1d 0x25225a1c38106f6 0x6440cb801706d6 0x2ca25a2c98512f6) (w 0x2ca62fd88ef0bfe 0x25ec4bc86330f35 0x2ca2319c4a5130a 0x1d2448581230262)) (q (w 0x2162594c4a50d76 0x2d1e091890d11de 0xfcc1c989170a79 0x24242698b47153a) (w 0x10ec3a48b411226 0x13bc59349179292 0x25243198b45122e 0x10d41ae836b0012))) (q (q (w 0x1e5435d85f30872 0x37c3a4890b1652 0x4bc062891301c6 0x1022277c4a51246) (w 0x1aec31983fb09a6 0x13bc23b80c501be 0x4bc07184a50e92 0x13944c289131246)) (q (w 0xe0c5a282948c67 0x249c4ab816108ca 0x48c09885f711de 0x9941fa80df0d76) (w 0x1d2427783fb1212 0x242c48980e3094a 0x4bc3198949132a 0x4c458d44ef9246)))) (q (q (q (w 0x1a6459e890b0246 0x25244ca84ef08ba 0x12943a486bb0c66 0x248c09780e301be) (w 0x13be491809f1226 0x1e52319c51b0b8d 0x129435d4917894a 0xbc417a895702ba)) (q (w 0xb42493c1231246 0x25ec0e285ef0bee 0x249e5978927130a 0x2a22498c9311215) (w 0x48c49181210b16 0x24244a484c709de 0x131c12f8874898f 0x26144848927128e))) (q (q (w 0x248c09184ef023e 0x24c2263c521121e 0xec12f82e7037e 0x25244c2897b023e) (w 0x162e27781231246 0x26144bd803b1261 0x249e27781bf1292 0x24241f185ef11e5)) (q (w 0x2a241fd858b121e 0x48c27789130242 0xeb429e458b9246 0x155229ec39308fa) (w 0x14f429c81f183e2 0xb942c5890d0bf6 0x25e4269811f124e 0x48454483fb098e))))))) (q (q (q (q (q (q (w 0x244c27781231246 0x14f454e8b028b17 0xfec26984c712f2 0x244c5448b41023e) (w 0x48c49184ef0242 0x9944778294898f 0x25ec09185f7032e 0x238426345ef930a)) (q (w 0x251c48581970bde 0xec2f985f70b16 0x24244a4898512f6 0x248c0908a8907f6) (w 0x131e48984ef0246 0x162e006800f09fd 0x2c4a2f7c4a50cf1 0x23be21c843506ca))) (q (q (w 0x265427e843b106d 0x24242cf800d001e 0x48408f88ef07f6 0x2434263890f1682) (w 0x48c27789130bf6 0xe4c4d048379246 0x25e427e8b371686 0xec4a181bf038a)) (q (w 0x3c00683fb07ea 0x1342f7822d132a 0x4845a084c711de 0x248c4898123023e) (w 0x25ec41b891709de 0x6fc4de4909930a 0x17dc4848947040e 0x8b41fd803b0be6)))) (q (q (q (w 0x131c477804d0bde 0x48c08f81211682 0x245c27789231226 0x4864c2897b106e) (w 0x246a091c01309fd 0x103c1ff41218242 0x13be04788f4898f 0x14fa2f7c2290665)) (q (w 0x19b21d1c5390746 0x19e241bc0410092 0x20de41b86dd007a 0x23be3cd8a550f15) (w 0x205640a88950e55 0x225619283210da9 0x1d9247ac0490231 0xcc037490994aa))) (q (q (w 0x1b640a186749217 0x243e1908920921b 0x1d2436e80c90d75 0x15362a685389227) (w 0xe8c29f84770729 0x7c4172491785be 0x27ba0f8c3a30a72 0x12436c491b8b9e)) (q (w 0x245c0f849218ec2 0x14fa48bc5950b26 0x17c4504465b8cb6 0x91c3b849238bee) (w 0x1f240c749278d0a 0x220e12088829263 0x4b24a1c751031d 0x252604c894780a6))))) (q (q (q (q (w 0x27f2438c8710da9 0x17c423749578642 0xc7c39449798bee 0xe34491497b8646) (w 0x261644a89e09247 0xf44337848b0969 0x1c4c02687170d62 0x4a409680e301ba)) (q (w 0x252404c87270e42 0x25244ab44b58bee 0x12d651c8321096a 0x2c2a389c97b10e1) (w 0x1b940c78871839a 0xc8c4388b0e93c3 0x12d44c2871313c2 0xaf419e833f0bfe))) (q (q (w 0xc6430d44b5856e 0x100241ec83d0c37 0x63a4f7c475081e 0x7340c749fd8dca) (w 0x1da63b4818e9413 0x213e2ca8411109d 0x20f2581c1ed1615 0x14c49a4b13896a)) (q (w 0x2ca6029821a9637 0x1d9435b89230ec1 0x2c4c06280e301ba 0x12d4395831b0e8a) (w 0x14c5898099025e 0x2cbe25a8b13102a 0xb0a59bc053025d 0x12fa59ec1af04f6)))) (q (q (q (w 0x20ec3a24b4187a6 0x2d1602988149077 0x20525a3c4b51626 0x133c27f4b49896a) (w 0x1dac1b087629697 0x2d3e26784f8969b 0x2d1e5898b47025d 0x2d463a2831b0e55)) (q (w 0x12d410d8b5383a6 0xa0c170874496ab 0x83439582c30636 0x12d459e81af1692) (w 0x2d4e25a8b528587 0xe243b28a110d6d 0x1d1429d80e301ba 0x1cac3b4831b03de))) (q (q (w 0x17dc2f882c30576 0x85c5898b47018a 0x1db45aa81af16a6 0x14c5a484b5165e) (w 0x2c4c04c8b131692 0xa0e14182e08587 0x28460d981af0429 0xff2597c15f1461)) (q (w 0xb0c3ba4b49881e 0x7405d42c3896a 0x73449a82e4803b 0x2c4c04c8b46896b) (w 0xa0e13d8282926b 0x2c4a5a3c3e314b1 0xb0c18a8935063a 0xf4c1ed87948587)))))) (q (q (q (q (q (w 0x121c24486ce863b 0x141e283860e926b 0x183e36684530d15 0x2d4e3dc84530d39) (w 0x147241dc8471075 0x17dc4e448479686 0x2d464208b509393 0x29fa5aac4531071)) (q (w 0x14c53f4b5780a2 0x26ee2fb89ba96b3 0x2d6e23f896b072d 0x38c5aec09f166d) (w 0x1db418a873a96bf 0x2d8e06e8b5c96c3 0x2c7e0078b1f1511 0x4ba5b2c0e305c9))) (q (q (w 0x1cca5b3c09f001e 0x27125b4c7170642 0x124c3dd4b6b8926 0x1e5a5b6c9350d7e) (w 0x114c463494d929a 0x2dc622489be96df 0x1c8639e83210e41 0x2dce39883210e29)) (q (w 0xe25bac3610e5d 0x2dde032806d0756 0x26144fd81291309 0x19bc190867093f7) (w 0x30447680b88cdf 0x2de604c801b11db 0x2dee2fb81491389 0x26459786110cdd)))) (q (q (q (w 0x1ac43928b7b0d1e 0x28e43908321126a 0x38c5b485ff0bfa 0x20544c289fb01ba) (w 0x110c52b49358bee 0x1a6c35286a90cd2 0x442ff85fd15d6 0xc5434a868b013e)) (q (w 0x17dc51c8949025a 0x265a4fdc93500a6 0xb821c5c38f0716 0x1c10680b904fe) (w 0x86400588ec841b 0x2c241c7c01b0336 0x23b649a83430602 0x23b41238a950ce1))) (q (q (w 0x1cf43a181390926 0x1a4436a8b130bfe 0x20f449a85f70d66 0x124c30848ed93f6) (w 0x91c375866d0de2 0xe3c4fe49978492 0x265c1a183030602 0xc8c356868d1626)) (q (w 0x17dc4fd883d11da 0x14c095438f926a 0xc8c34680dd11db 0x265e1c789350d22) (w 0x29924fdc0531269 0x9fc52bc9fd0646 0xb8400580030172 0xd0c107823b0482))))) (q (q (q (q (w 0x24d44fd883d060a 0x83e4cb82c3071e 0xa3a106c0110419 0x20cc16f86e91356) (w 0x121c03f820d0436 0x1bac37889fd0dc2 0x83607081f7058e 0x50c4d5c3db1479)) (q (w 0x19c4399873d0e86 0x17c4070820d0646 0x91c2ff820f0bee 0xc141a182410476) (w 0x24d44cb82c3071e 0xebc01b420d907a 0x91c10681050212 0x8ec1208a5700fe))) (q (q (w 0x24d416183050686 0x269c1c78997107a 0x24d2106c38f041e 0xe3e06e820f91da) (w 0x130a476c1d3138d 0x124c221814907a6 0x1da418a8a648987 0x1acc18a86b6932f)) (q (w 0xe340628978934f 0x25e4245877492f3 0xc5407187650ec2 0x52457349799472) (w 0x27ee008812c938f 0x25e45b08a3d9052 0xe3c49a8053134e 0x74c29f4979841e)))) (q (q (q (w 0x28f60298a3c952b 0x1f7c531c59d14c5 0x124c5b8860514b2 0xb7c2fe87e10fc6) (w 0x27c00887a51652 0x1cec3d98053025a 0x24d42f88a3d0d8e 0x38c062838f041a)) (q (w 0x271a573c979041e 0x54c47b49c78bee 0x1aec33586c907aa 0x248c35e49c7938e) (w 0x1e2a491c9c70f12 0x1ee43dd879d0986 0x27c49186bf0cfa 0xe3c10685fd025a))) (q (q (w 0x2b9c10780e3018a 0x24d4124824700a6 0x23c527438f92f2 0x4443183428987) (w 0x2c2c10c82dd10c7 0x14c4bc820f071e 0xc543b2420f926a 0x1114527438f8e66)) (q (w 0x25e646c879a9247 0x1baa4e3c8d90f69 0x19b2573c73d0646 0x13142954b099072) (w 0x17f45aa86ee9627 0x19c409f8aba9653 0x17f41238ae70e82 0x24d42fb83430bfe)))))))) (q (q (q (q (q (q (q (w 0xc8c107883d041a 0x20f4180833d1577 0x17c45894b61841e 0x1cfa589c1bf0bea) (w 0x150c5898595118e 0x1d0c0e984530e76 0x2d842ff8b0b15ce 0xae413d82870e82)) (q (w 0x24d41808abb053a 0xc8c107883d041a 0x13f44cf87388573 0x6bc0dc8219001e) (w 0x17f457382c50e82 0xc8c41e80a10bfe 0x83c1068935053a 0x4fc5b542c58572))) (q (q (w 0x17f418287410d66 0x8342fb82c50686 0x1d0c191820f107a 0x90452b42c58646) (w 0x24d415c82c50476 0x2b9a15cc20f107a 0x91c124866d1652 0x20f410689350bee)) (q (w 0x862162c20f0572 0x2aee2c588c78342 0x1ba44cf8b130dce 0x74c374854303a6) (w 0x1bbc18083430506 0x2bda589c6f10bfa 0x7344fe8b298336 0x2d84027821696c3)))) (q (q (q (w 0x114c5898b0916c3 0x17f457386ef0556 0x83449a85f70bfe 0x83c15c86d5107a) (w 0x13c109420d858a 0xb16121819b041f 0x278249ac00b15c1 0x2b860f781830312)) (q (w 0x85a584c1cf0a99 0x176c0664b138076 0x2dae09089f2819b 0xd6a5bdc837040d) (w 0x38423d4b7d87be 0x2e061c0851e96ff 0x1b725c1c4870dc1 0xde44054b858ad2))) (q (q (w 0x145427c4b878702 0xd543308a2a9713 0x133c3728661872a 0x164c2d5826a9717) (w 0x2e2c1c9835b07f2 0x2e2e26786e506d2 0x2e361c9898306b5 0xda433084cf0dca)) (q (w 0x133c3728b8b05be 0xd6c1c983fc8cc3 0x166c208836b06d2 0x198626786e50cc2) (w 0x279c0c1854d0a3d 0xfe42c985ab0cbe 0xe8c1b4835b0a72 0xe5426786e50cc2))))) (q (q (q (q (w 0xe5626786610746 0x198626783fd1455 0x15dc134821903a9 0xecc0f58a730cbe) (w 0x10441aa858b0a7e 0x279c27a8661099e 0xe5426786e506d6 0x164c2d5865e89eb)) (q (w 0x18e22bbc35507f2 0x1094322843f088e 0x1a433683d50786 0x147c51581b507c6) (w 0xec41d486eb1116 0x15dc1ad83991312 0x21e44f3858b0012 0x1b8c36d86e50dbe))) (q (q (w 0x1bbc36e835d0a42 0xe5429f83b303d6 0xdac27a8467099e 0x20dc10e8068872b) (w 0xe521e1c20b040a 0x14544f2439586d2 0x133c1d981eb13fa 0x289436e443f872a)) (q (w 0x10fc1c485fb0dd6 0x169c372835b0746 0x10fe26783950b52 0x10fa223c5fb0aa9) (w 0x1184346443f86d2 0x9fc36a85c3017e 0x164c1f1859504f6 0x9ac2ca44f5899e)))) (q (q (q (w 0x74448b4577899e 0x143427a89fd0aee 0x2400989e70a2a 0x10fc1b586df10f2) (w 0x7c21cac395099e 0x143c1ad443f8bf6 0xd3c53944f58a96 0x75227ac4f50a3e)) (q (w 0x197e57985778342 0x15de2ca82690aed 0x197c2bb85ab09e9 0x1b940f5853313fa) (w 0x202c26784ff0362 0x29ac36a44f5872a 0x2e141e145338dde 0x143c1ad839f074a))) (q (q (w 0x2fc34643c38dca 0x1c1e1896d0a66 0x140436989850b16 0xecc0df81911016) (w 0x44146859d09ea 0x15dc14386e50b56 0xe5427f81890cbe 0x133c27f81a1099e)) (q (w 0x2c5451743c3872a 0x144c2e0835b0726 0x9ac2ca84110b62 0x74427a83b30dca) (w 0x13fc0d883c313fa 0x166c1ca880b099e 0xf0c4fe81d104d6 0x202c26784ff0362)))))) (q (q (q (q (q (w 0x2b8413543c3872a 0xaa430f44f58312 0xa5401481cb0542 0x19b411682050412) (w 0x1b544c2858b00d2 0x1b4c2ae826b058e 0x16c42ca825f09ea 0x147c1a8837f070a)) (q (w 0x148437186d10dde 0x202c27f81b10322 0x76c0c486eb072a 0xe8c2aa81f303de) (w 0x14ce26783c30a72 0xfe437089851469 0x144c1ad85a70b26 0xf0c1d183951016))) (q (q (w 0x1b4c2ae86e5099e 0x144c1ad841109ea 0x1b9437585550a66 0xe8c29c83951016) (w 0x15d437884cf0786 0xf0c29c83951016 0x173c3784395899e 0x112434943c38dae)) (q (w 0xdfc28f44f58eb6 0xb1c51c87128a67 0x1114354431b8636 0x114c34d45758886) (w 0x3322bbc5750f56 0xe343f140cd8912 0x1a6422287888b4f 0x17f422986ee8b83)))) (q (q (q (w 0x1ab230fc6d90d1a 0x5ac0b3866d143e 0xc2c4fe465f8262 0x2740604661861a) (w 0xe5437648798036 0x6d40d88218922f 0x286e0998a1a93cb 0x63a50fc361149d)) (q (w 0x289626e84d1033a 0x28be39883150ec5 0x29ae240847b16d9 0x18e4311817f0395) (w 0x12441c886450c8e 0x173c55184bb005e 0xd7c2fc82070b9a 0x12941e283c7068e))) (q (q (w 0x55c336417f87a2 0x15744ed4639828a 0x2a8e576873c8c8b 0x2992570c3a50215) (w 0xb4a576c24d04a2 0x30a5c2c2f50192 0x1243974b8b80fe 0x106403f8464971f)) (q (w 0x117c15d8b8a8833 0x10be2178afe9723 0x243215cc2b912f5 0x12c44c8490d8c72) (w 0x25de254897692f7 0x1c4a4c8c099165d 0x73c57e4aff80a6 0x28162e68a0495fb))))) (q (q (q (q (w 0x21124ccc4ab1331 0x12c453344ad895a 0x15162528544908b 0x26b2515c8bb1455) (w 0x111455449ad8946 0x24fe0a9893e94cf 0x275a554c315167d 0x2c5444b2f829e)) (q (w 0x2de60c28b78967f 0x11aa5c8c18d1721 0x128425f446b8952 0x2e4e18b82068953) (w 0x246a525c3151495 0x136433343138626 0x12c62588a828ccf 0x2c8a48dc4af0849))) (q (q (w 0xc5c4164a83862a 0x15be2f9856e972b 0x20f20bfc55d02fd 0x128c23045f3968a) (w 0xc7e18f84ac88c3 0x2a1a256c3231089 0x129453a4845894a 0x198e255866294eb)) (q (w 0x29e2543c155141d 0x58432f4b458b96 0x191625186448cbf 0x16525cbc1390d9d) (w 0x27aa5ccc4110b62 0x120423d49eb8ab2 0x1e6c1e986889737 0x19ac1e986ba973b)))) (q (q (q (w 0x2e8617a864a973f 0x29125d1c5f70975 0x2e9626e835709c2 0x1f6a48dc3611235) (w 0x1ada5d3c79b06c2 0x101428f4ba98292 0x17dc4e94bab89f2 0x1f6c28187ee93a7)) (q (w 0x14e41d18554975b 0x1f5c28187ea975f 0x2ece3e6818e9763 0x2ed63d4859f0f59) (w 0x63a01cc3b10071 0x11ea5dbc3030602 0x13740c74bb98ff6 0x1fa42cf87e49777))) (q (q (w 0x77e0ef8aaa977b 0x2aae35683230d65 0x17dc336861f0939 0x17fc5738131064e) (w 0x83441e816702d2 0x17f43a0449d8e26 0x19c43488b55177f 0x5a40b3849d0646)) (q (w 0x8342fb82fd1556 0x20f42ff8ae70e26 0xbfc138826c85fb 0x2dfc31882e307f6) (w 0x1cc4399863b01c2 0x113424084870922 0x20e425f844508a2 0x834098831b0bee))))))) (q (q (q (q (q (q (w 0xf6c39a872d05d2 0x2b9c19386710d22 0x59c0b482fd0bfe 0x1c4c106883d1556) (w 0x20c1aa839685fb 0xbfe548810d04fe 0x2aac17e83230939 0x1b84191873285fb)) (q (w 0xbf624982fc893b 0x18c639783230db9 0x211241cc1d31615 0x1c4c1068bc18262) (w 0xbf441e85ff15ce 0x2efe2298bbe85fb 0x2f0e37483230e75 0x134a17ec2fd0c61))) (q (q (w 0xd0458546318342 0x20f41a0820c978b 0x2c2c4c24bc78e26 0x23645734bc7978e) (w 0x2f0c17e883d0bfe 0x2f2e1fd85929793 0x2f225e6c4931089 0x26143898bc703a6)) (q (w 0x13045df883c9793 0x59c338869107b6 0x2f242498aab02d2 0x2b9c10681310bee) (w 0x2efe389883d0bfe 0xb8a5e4c0e108f9 0x1274070847d05fe 0x20f41828167090e)))) (q (q (q (w 0x2f1c0e681d3041a 0xbfe2408713130a 0x236417f84931555 0xbf441e85ff15ce) (w 0x1c4c5e381d31786 0x236217fc057130a 0x19b40b48aab0926 0x17fc573820d05fe)) (q (w 0x74c5e182fd107a 0xc8c4c28713178e 0x17dc30842fd977e 0x1846027821a85ff) (w 0x16ea573c6f30c7d 0xde44b04bbf91d2 0x13e25e1c4350872 0xdac27e48e791ce))) (q (q (w 0xbf43784bc789a2 0x2ebc0f78538979f 0x2f4e116866c97a3 0x17a25cdc3e31735) (w 0x1b4a531c46d14c6 0x1bba369c6e7160e 0x1b4a5eac5fd0c96 0x228c2ac855d1066)) (q (w 0x1b4e19c85ff0dd6 0x1b9a5ebc241160d 0xb1c3694bd98ab2 0x1b4e181830113fa) (w 0x1da5edc3610db9 0x21e436f407786c2 0x2b4421d861f0886 0x1bbc36e83d10bf2))))) (q (q (q (q (w 0x2f3c19b85fd0676 0xc0c18089fd064e 0x1ab437884930242 0x17fc37586d3060a) (w 0x1bb41ca86e88c3f 0x21e62e485cb0da7 0x161a5eec1d317ad 0x28445dd4bdf8b92)) (q (w 0x8343494a118506 0x1a7c0c74be18636 0x11f406282d697c7 0x1f040c74be58636) (w 0x2fa63c7818e97cf 0x94e129819b0429 0x2fae3c881970e5d 0x12a16ac31b05a9))) (q (q (w 0xc843944a419482 0x17544674bed8636 0x23c2228976919f 0x2fc6020879697df) (w 0x2fce04b808b0d35 0x1a4a5fac265052d 0x19a25fbc121138a 0x43a5fcc14d0292)) (q (w 0xc6c4954037806e 0x1a4404687309257 0x48425d408d97e6 0x2ff602083c497f7) (w 0x1a8a5ffc7bd031d 0x2f0c23d49c5938a 0x1fc25e1c3fb12d6 0x1fc21bdc37b0702)))) (q (q (q (w 0x18521bbc37706fa 0x11ec4ac837b0e1a 0x12cc1e44c0187f6 0x276e18d89da9807) (w 0x159c1b080490791 0x301e04b8298980b 0x25ca604c31b05a5 0x16e440f84eb0b3a)) (q (w 0x302e0cb84ee92e7 0xfec59f895f1051 0x303e0908118981b 0x3046152813d0661) (w 0x304e29c857917a1 0xb44169802d0391 0xec42aa41c98636 0x15a402488bc85a7))) (q (q (w 0x4140198498917b 0xc6c2fc4c158212 0x306609085f8982f 0x1fce4a887f30edd) (w 0x25462b485630f25 0x1d2212cc1b304b1 0xf1a60dc31b041a 0x1aa60ec3610aca)) (q (w 0x86260fc1f303de 0x14dc3d24c218336 0xe2426285410a4a 0x149c29f87a48a4b) (w 0x149e1c484c5037e 0x17f43d388510ec5 0x7dc5b985670bf6 0x812611c731032e)))))) (q (q (q (q (q (w 0x65c0fb8b730ace 0x25045cc4c258e62 0x88c30682710542 0x1bf43cf8c25044e) (w 0x1cc40cb81f716e6 0x16942dc49418f56 0x160426686550c1a 0x30945da85b8984b)) (q (w 0x1eb43d586fd0f3e 0x1954569860c984b 0x17962f285c9099a 0x14942bf89b50f11) (w 0x1b7c0a285e50a82 0x48437e879f1322 0x14962ff87630f5a 0x124425b8ad30ccd))) (q (q (w 0x16cc2bb85250896 0x1eb43d586fd0ef2 0x139c28085ff0ec6 0x18342d285ba89cf) (w 0x139c45584cd0caa 0x1bf43cf887d184a 0x159c3d681210f56 0x139e2ff8763062e)) (q (w 0x1332292c9910dbd 0x199c30c85b70b3e 0x139c33d45418c16 0x1d8c112821f0452) (w 0x2ed2273c21d0bfe 0x16e412f859d0b2a 0x1cc42ff8763103e 0x1eac28481a30562)))) (q (q (q (w 0x6aa2d9c5ff0ec6 0x1d2a0d5c59f0b4a 0x1eb417885a59072 0x6aa2dbc5ff0ec6) (w 0x17962f485eb03c2 0x16d44dac1e10bcd 0x18ec56983310302 0x112c2f28491096e)) (q (w 0x173c2d244b7889e 0x16cc25b45b58f5a 0x1eac37e879f0ef2 0x16dc2ff87630f5a) (w 0x87427387150b6a 0x28bc3d384c50f4a 0x16f225bc7a70bfe 0x1d8c3d585090562))) (q (q (w 0x123431d45b38bfe 0x22de27288b68c77 0x141e2de88ab0a0d 0x1e2426683cf0c69) (w 0x13040f085e70b3e 0x141c157832d0a82 0x22dc2f28491091a 0x1bf43cf87790b66)) (q (w 0x1d8c3d681210f56 0x1c542da85b70bfe 0x28bc3d2821d09ce 0x7863d385ff096e) (w 0x19ec3a581571195 0xcb6609824b03a6 0x1d8c2db887d065d 0x1e94262832d0bfe))))) (q (q (q (w 0x1e9c2ff87630f5a 0x177c2dc432d83c2 0x14241588c19065e 0x17fc3b187ad0f56) (w 0x1c542b381e10f4e 0xbdc53044b7865a 0x21f432a832f09cf 0x1bf43cf85c9099a)) (q (w 0x1e9c2ff87630f5a 0x159c2fc84b703c2 0x28bc090832d0e2a 0x2c2a0f0c7a70bfe) (w 0x1d2c196c1d31826 0x74c60944b785e2 0x141e2e785b50e96 0x4c40a289490dbd))) (w 0x284c1550d36 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098314),(14,7969898751338826875028),(17,954875282531164297),(27,544755279439118145865691332752),(28,130303671894157),(37,95663820357678),(59,1271292217673407947080801596536380030198497314),(62,725115278295760944),(70,117657944973335),(102,423388398255300637),(138,4949509648649100976788615798947899),(144,95),(145,127008760971415),(191,20771479608894411059501318760839897102),(192,14905419600110310195234),(202,4464607518428148195369),(204,1324114368627277863),(213,2535600817310957248905853299654690),(227,10994520702001000833034),(228,737849139562564882072722587692),(229,10994736881380184383498),(239,2028392006581302911773276692037642),(240,74961296527031995814666326),(241,37783433413497285260050489),(248,8855495625550381531290),(262,12550668351),(263,792729753094504593),(284,2271877479334687806636249575604240),(297,1085473624813813929),(300,8855301948225745174700),(304,2028404386284037923462673126932490),(305,136355885326525),(307,11289920815357093109778),(316,4612235508163488981045),(318,864795044317855900),(321,102816753819818),(325,136355885252797),(348,10737934367),(353,12416393279),(354,96218677321873),(357,302090619030650835145106874395),(361,131957301543053),(362,549472143847800858),(382,10604224575),(383,508957339655839761),(393,562985691509047338),(397,516155),(398,16106790929),(399,409860003831472142),(405,716158662750642318),(406,129207784399023),(422,14794739153262386675778),(433,1468229559387750471),(443,1094495120404390089),(445,1094502817254269129),(453,247615514129579598823826194466),(455,119859653066815),(456,12175328519691929477130),(458,1094503917570736158),(465,129207784546474),(473,1094504467595583690),(481,102265185591326),(498,797172872199495712),(500,284756435538809092576119423010),(502,1044962121573015718),(503,133606435258599),(504,53199119357155448965939336),(505,130306826453197),(514,127008761258150),(516,1058470170803519662),(520,133605831123122),(524,9150562451642387767445),(532,15503999081),(534,14563532854),(535,119861331779735),(536,1040455773233799366),(543,9187537018877153460378),(547,136905104130220),(559,1121521666105114777),(560,47834259185689),(565,4501419935184466886730),(589,14832844956),(590,119857371365439),(595,279240771163602966),(596,50583642439712),(598,391843406298734606),(600,3210012709596625575950),(602,842269349196808334),(603,581900130668931617958685843517),(609,396364600662482969),(611,133055739773139),(612,194620672491619),(613,194621209362531),(614,194621209395299),(616,15705358563),(617,16242229475),(618,16242262243),(619,391843406298734618),(621,1022384193407967282),(627,123617277192009961460531234),(630,4058752127206894788655),(631,4464503913093844484121),(632,48383813484561),(633,1094478076094881962),(634,9150422813659485626426),(643,71032730794547316645650518),(644,963866533296611361),(645,13282160193960348811304),(652,1117024664621465800),(653,1080992019110232232),(654,1117020816129196200),(655,1117024664621220008),(658,963854442628300830),(659,963824751854837803),(660,563012083009732682),(665,1117024664621293736),(670,8670987648569556943002),(674,62128313196576),(676,30238650343438),(678,1085496717980573866),(680,131957302051020),(681,131957302050988),(682,131957301805228),(693,122105640351707897185026094),(695,309521886523473356839325499480),(698,136349643120727),(699,136353804386393),(701,74961998039302230899302598),(709,15503999119),(721,8855495625551522644155),(722,8670933581732514545722),(723,1053910488633172043),(726,136355885498580),(727,136355885498548),(728,136355885252788),(731,72846451565363140290592829),(736,117657945448526),(759,2398355985747641892881),(761,12886073407),(769,1751936541212688394),(770,66528238559257),(771,2312442300355490579888528234397714),(772,1823994135250616330),(773,14315123789751604543522),(774,15089887040847405711394),(775,1116978479696125980),(776,96218677297297),(777,2150183021712667094620374800023562),(778,133605361385687),(779,869293696008290350),(780,3187043),(781,10603733055),(783,869298644481982494),(785,3350827),(786,8412701696994047139994),(787,963869287847886934),(788,1382641371768307722),(789,3350835),(790,11548112178695171801122),(792,133056142106791),(793,616567892894588971334980010152),(795,3252551),(796,86871082803233),(797,122408351372410726455509058),(798,62127709175822),(799,15052993570294320398402),(800,414381198463688735),(801,1226685282260015467361762109561884892551757890),(802,4612194973018197811247),(804,3187027),(805,563016481593065532),(806,8523287566047618203704),(807,355818457503318033),(808,396364600662482975),(811,87971601793169),(813,8670987621625347301446),(814,1085494518957662409),(815,58336611337117062203686942),(816,7121294485151041167390),(817,58829979639870),(818,36876185524866912287866959),(819,2454431560583041301546289728946210),(823,95667175809040),(873,1040418382992457758),(889,123616834470152191827386402),(902,1026942225639629000),(903,7489941095562720534610),(905,12483543103),(908,136354006221005),(910,1117020815256895700),(911,12685099187),(912,131953073193023),(948,864790096045736000),(1016,1094495120471548102),(1017,8855301942176215605295),(1018,495439944778072134),(1019,62127709175878),(1020,15435964527),(1021,125359158403281),(1022,127008090284185),(1023,131956831797359),(1024,33247747651866065744683025),(1025,2398355983548618637329),(1026,4058747620858488348719),(1027,1117024659184681049),(1028,544999333566095415),(1029,1094503917638443206),(1030,118761685827727),(1031,127008023134361),(1032,1026940026482163865),(1033,1121529911972421813),(1034,12886327359),(1035,1085463728873414798),(1036,3468280637427441385486),(1037,1080990364070625361),(1038,549501283859152958),(1039,544971292731129894),(1040,752161617890566242),(1041,74962256293719262832951494),(1042,1094495670428688586),(1043,1058470171877400746),(1044,1058448728514674830),(1045,33249260347934903160397866),(1046,4169256928722756689952),(1047,279807698138857391678005043242),(1048,66528238821432),(1049,8670739917045080899614),(1050,544999334170386519),(1051,86871082655759),(1052,129205167063215),(1053,105565599940671),(1054,12886196287),(1055,128657491705979),(1056,12482781247),(1057,131956831281259),(1058,62128581632032),(1059,9150634525731381903510),(1060,544987237797462048),(1061,127558852591791),(1062,4611978786491987329072),(1063,1117026313418776754),(1064,34156212980577554080808998),(1065,118211527385238),(1066,4464621033075656671270),(1067,4464621031426389229606),(1068,544997684231733304),(1069,28412044404924499361996814),(1070,409860003831472150),(1071,12483764403),(1072,562985691509096479),(1073,58337607564902926847828110),(1074,851266649557827642),(1075,1026926830329102489),(1076,968361891486441614),(1077,1026942225236975816),(1078,8295777903114884582873340615868434),(1079,119861130018911),(1080,102816149790893),(1081,119859250683962),(1082,1053945129088696474),(1083,869297544366366874),(1084,1040418383730794526),(1085,6604483851631446155290),(1086,1117010368217661497),(1087,136353803870262),(1088,4169243410226689130510),(1089,1026926829993599151),(1090,14315123807345938333762),(1091,134156727894067),(1092,98967590600828),(1093,131951999442974),(1094,105560700477504),(1095,131954281144384),(1096,16309330098),(1097,986391133402873998),(1098,10603716655),(1099,1062978718233223343),(1100,50583374004256),(1101,1085494517078286505),(1102,133055538471123),(1103,14832607381),(1104,4340826877482283484631736655200270),(1105,1080992564033478686),(1106,126454441304094),(1107,128653464559646),(1108,85766269542459),(1109,563013182722654270),(1110,869297544366383261),(1111,1053928081825734717),(1112,105560565874735),(1113,105564794118208),(1114,105564794503231),(1116,116560246309013),(1117,16309330130),(1118,355810761995763743),(1119,131957099716711),(1120,131957100232815),(1121,1058452027854921882),(1122,72846304000435343800713352),(1123,127005405601934),(1124,4611978786491785805853),(1125,562985691509030944),(1126,136351858401432),(1127,4243030393119402549274),(1128,716158662750707862),(1129,968361341596418201),(1130,136352328261805),(1131,1035947767102824487),(1132,563012083009683516),(1133,4612235521361185693788),(1134,65289669010057027776749704),(1135,102816753819802),(1136,6309281903255692296206),(1137,247613398103517356855681761290),(1138,2028404386888390116774549011972106),(1139,8523413666837184806968),(1140,1116979576859156510),(1141,102816283836477),(1142,1058470171877269679),(1143,119852673646624),(1144,9150639008432972570679),(1145,4612235524110098776114),(1146,28412671625756449282711574),(1147,47834124779545),(1148,1053944579131490446),(1149,614082944100835068621523222560),(1150,121510196510876),(1151,797172872333721632),(1152,806178421918326806),(1153,69823804902812966394978326),(1154,1116976274834137143),(1155,222108463186019),(1156,8043645175991202480160),(1157,62871706577752443885592712),(1158,105563720646689),(1159,463901551636135983),(1160,990912328639144095),(1161,837756402579128347),(1162,544999332492271641),(1163,1058472916629209118),(1164,33249260347934903093248014),(1165,463919145969926223),(1166,33249260347934903160397838),(1167,4464404833902042415136),(1168,864777994169081871),(1169,47833453633558),(1170,96216797241383),(1171,8929021365024385925136),(1172,1058448728581857422),(1173,517946396499173414),(1174,7084261359569871495198),(1175,34156212967058508525740046),(1176,1089970077414260850),(1177,68725584314442),(1178,11812593815),(1179,96218677321870),(1180,74961296747737513472761911),(1181,58336906516558436010918024),(1182,62870599741574576577020040),(1183,544997683493019665),(1184,67961811923792700913690741960698355754),(1185,837768498281513018),(1186,851216067862069280),(1187,96218006151318),(1188,96218006151321),(1189,1053963273782263962),(1190,133049028091982),(1191,8966180598543021744346),(1192,15704383535),(1193,134698295427128),(1194,9150449786876590481433),(1195,102266258841655),(1196,1094495120404332698),(1197,7084252354570109820987),(1198,544999334170386488),(1199,14430126247),(1200,1026942225639637192),(1201,118211594494102),(1202,8855301946026721869968),(1203,8080646800015419990166),(1204,4612235524110098907218),(1205,120410617782426),(1206,74962256293719262833090758),(1207,4058752127208773836847),(1208,563001635836788765),(1209,4928925148426160401121841047330854),(1210,869297544030929050),(1211,517963990832963606),(1212,508965587939606588),(1213,396364601467789343),(1214,1094495120471548054),(1215,1026938926232289433),(1216,133605831188693),(1217,1094498968963555482),(1218,11678236735),(1219,544997684231462937),(1220,1085496717980950733),(1221,127007620407462),(1222,986391685037965471),(1223,5719040153687721467986),(1224,10671562897),(1225,68725584248858),(1226,127008090284182),(1227,864790096045735999),(1228,4612167953620597465117),(1229,36876296263881448235851818),(1230,2914864804417272758289),(1231,544997684231471129),(1232,8412683687543608795336),(1233,562985691509096496),(1234,716156463458951310),(1235,105563585765404),(1236,986376289995956366),(1237,4612194976868434444305),(1238,47833453879321),(1239,103915862737067),(1240,16241893555),(1241,4058707078016749674510),(1242,4612235521357628448813),(1243,28412671625748202878320657),(1244,8412683683694915084441),(1245,409875948830457885),(1246,133053457711258),(1247,4612231017210124361753),(1248,1085494518957285542),(1249,423386748786647072),(1250,70727768802648049761091616),(1251,72543592520302671315025980),(1252,396360202146021393),(1253,121502343823392),(1254,833201669352685600),(1255,3468402267055859392541),(1256,1026942225773822109),(1257,3800425643785434161174),(1258,896276805966422114),(1259,563001636373659677),(1260,836881924411169340971496931398),(1261,68726859481147),(1262,6789122479188201341073),(1263,87971601793167),(1264,56523923687580202316316702),(1265,563010433742258238),(1266,128104850071694),(1267,15571149026),(1268,544999332425162777),(1269,544997684231815238),(1270,120407261962397),(1271,133055739748507),(1272,292768064666533913),(1273,423388948413816857),(1274,68725584363600),(1275,563010432869818430),(1276,544987238133006361),(1277,91819959640206),(1278,810742502202261534),(1279,1022377595532795974),(1280,88516995022936),(1281,109412078534798),(1282,4612095880082298912797),(1283,14497276114),(1284,8412557569709665771688),(1285,8043649713130699931790),(1286,292768064666533919),(1287,4464404833902377828377),(1288,8375664084311025746090),(1289,1058466873409683661),(1290,10738720922),(1291,118208238706833),(1292,508958441114107983),(1293,28412044404923949471973401),(1294,508963388580814922),(1295,463919145969901590),(1296,136904701657257),(1297,36875705900513246224801823),(1298,8634098642579275219111),(1299,563010432668254239),(1300,549489738181656650),(1301,1117026313418997970),(1302,102815075917981),(1303,117660629778495),(1304,87971601760401),(1305,62871706699349633019265160),(1306,68726859456574),(1307,869282149525799054),(1308,1302582),(1309,7674566194725924225164),(1310,1058448728514625695),(1311,968389374914560032),(1312,102266259095598),(1313,121510465020114),(1314,1062978719844090060),(1315,134704604553426),(1316,4381532836666137127547448691654735),(1317,292764215570333721),(1318,252231819058208790),(1319,48384350666774),(1320,563017031415726109),(1321,48383880978464),(1322,68725584363552),(1323,810742502202261567),(1324,549489738181656602),(1325,391843957598208031),(1326,4612194984015730270287),(1327,544759208448090440205664985228),(1329,4929066278124774800297141605990426),(1330,98967590600758),(1331,47833453682713),(1332,127008023134358),(1333,115459191160925),(1334,1080993118353596618),(1335,37782879889577884168896591),(1336,127008090284191),(1337,8966198612941531087050),(1338,67077793243198),(1339,1117024664621359281),(1340,549501284127588414),(1341,118761685827743),(1342,517974436595875899),(1343,118208238706830),(1344,87971601694743),(1345,35737819283481),(1346,698105774689484831),(1347,544971293200973849),(1348,118211594076303),(1349,87421711761553),(1350,1040450824424702118),(1351,4381532825482060410886609703657546),(1352,111611974123661),(1353,127558852821159),(1354,1058470170803527855),(1355,614091710584585833374241325254),(1356,74962366992199753001500882),(1357,118761685434439),(1358,1121521666105204940),(1359,8670987640872774353070),(1360,442398),(1361,16106790966),(1362,914292853676105807),(1363,1089974476467503274),(1364,4169256924873861890073),(1365,86871888093212),(1366,423388947876945937),(1367,8154159005598382514258),(1368,1058449279075893421),(1369,8412701700842472407194),(1370,8375664079363223412878),(1371,118208171557006),(1372,50583373611033),(1373,127008761053359),(1374,4169256928723025002513),(1375,102262970998838),(1376,1058448728716075162),(1377,4169256928723025125408),(1378,128651115585590),(1379,8080583716078216740896),(1380,15704383542),(1381,87971601784974),(1382,869298643206905910),(1383,15089733922307694649371),(1384,67626139844688),(1385,4612230989720588820512),(1386,117269494144196338226946082),(1387,1058449279075868826),(1388,14942272563556993196059),(1389,122105197422654854925770786),(1390,1116928445541433369),(1391,851283146058317978),(1392,66498484158208914712928410),(1393,1094503917571096746),(1394,102816485294234),(1395,18777373889419200718953653516160606242),(1396,549501283254911023),(1397,869290946491195534),(1398,869293696008462390),(1399,986391685037899933),(1400,8966176092744169758924),(1401,1121529913046163637),(1402,133605831155925),(1403,96768768655505),(1404,4611978784841914384401),(1405,62128581705807),(1406,1085496714558021774),(1407,102266326605887),(1408,1085463728604979342),(1409,103915594293418),(1410,972895727750733974),(1411,1040428282691272873),(1412,1085496717980590253),(1413,11812593834),(1414,36876185524866912287842330),(1415,869296444452053046),(1416,711654505246343185),(1417,96768768688143),(1418,118761685827751),(1419,64684099083895969310842941),(1420,2398355985748178763801),(1421,103915594293407),(1422,864795044317896860),(1423,1089990971020722319),(1424,133605831098554),(1425,292768064330924057),(1426,1094498968963571890),(1427,1094498968963571898),(1428,96768768680081),(1429,981868287690809377),(1430,119859720355930),(1431,563001636373930013),(1432,118208238706842),(1433,1089977225246490778),(1434,12952928334),(1435,96217939001494),(1436,614076597093131538623662129304),(1437,8523422700980582056135),(1438,1116998273120755879),(1439,14430126223),(1440,423388947809566737),(1441,128107534688406),(1442,563012083009699902),(1443,950326597759229978),(1444,121510666354899),(1445,1094503917571063974),(1446,8486466149785069477952),(1447,1094503917638443174),(1448,12886425663),(1449,1117012564556595289),(1450,544997683627237393),(1451,968370137890807953),(1452,118209245347999),(1453,128657559011482),(1454,118209245339802),(1455,986406528444915871),(1456,56523923687580201645121566),(1457,968376735967207581),(1458,986391685037899935),(1459,118210855952538),(1460,119858445107263),(1461,50583440990233),(1462,14631010397),(1463,563016481592770585),(1464,4612231017210057252889),(1465,117659421818943),(1466,56630687883318),(1467,53199082463666751791022216),(1468,6789163015433742418073),(1469,47757883032501127844585514),(1470,8892357580805304320145),(1471,990912328639144093),(1472,1117024664621359272),(1473,981871588574732318),(1474,37783433147766762685849629),(1475,1094503917571219657),(1476,1121523315976249510),(1477,65288783476248604570755208),(1478,601709891897330404602477609114),(1479,29689968320527),(1480,75263159357832243644145800),(1481,4058576456583313965070),(1482,508942495779250208),(1483,85770228736031),(1484,1117026313418735794),(1485,120406858768467),(1486,9664692305),(1487,85771571306524),(1488,4612231017210392829981),(1489,50583441113151),(1490,15772459226),(1491,126452159406151),(1492,864776894657339417),(1493,9150666051479267508390),(1494,1117019159747502185),(1495,1080993118353195178),(1496,9150675058121249792105),(1497,1116991675178483832),(1499,1026926830597660840),(1500,8412701705241055862938),(1501,124806650757288),(1502,1090003059340124272),(1503,74959230532233083786559518),(1504,88518270091343),(1505,8966144560948835467414),(1506,106114617524385),(1507,1053969871388991654),(1508,990912328102273181),(1509,1099011914909573335),(1510,563012081130143773),(1511,10603716638),(1512,1080993118353236138),(1513,5829819707764255350814),(1514,58336500530546331412299806),(1515,1040437628540108969),(1516,1035914783298019358),(1517,711625371812421662),(1518,8671010152272834715817),(1519,563013732814045234),(1520,87971131285528),(1521,810742502202212376),(1522,66499000662503088290414634),(1523,1053941280395296874),(1524,98967590600782),(1525,126449072070695),(1526,12482764847),(1527,517963990765592601),(1528,1089933785140699151),(1529,963853886832238615),(1530,4243030392569445408790),(1531,6862873409089941487648),(1532,83572547657757),(1533,6174736464),(1534,33248928387619565565501457),(1535,1035926881885814886),(1536,8966167083895043580058),(1537,4058639521273291726862),(1538,31133308234819161901359135),(1539,3210012722792375828511),(1540,549472143847866394),(1541,36573806464468972835561497),(1542,8966176086146227331247),(1543,279240771163570190),(1544,2398355985748178755609),(1545,129207784317098),(1546,539805937133561809179447034001),(1547,67077592039483),(1548,8188182590),(1549,10738057279),(1550,3800452665383265624078),(1551,8744693534779314937998),(1552,96768768680078),(1553,9187442375658234568746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571237,get4 s2571237 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571237 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c36f89910cf5 0xc9c3004541828a 0x5542a0869a8b67 0x48440e81e08a83) (w 0x141e28387ac8b6b 0x1e240e580290c79 0x6fc2938baf03b6 0x188c28387151282)) (q (w 0x173c3d484cd0caa 0x13143d685b50b92 0x7860f0856d0f4a 0xc6c3a5832d16e5) (w 0x78626287a503c2 0x1eb4293c1211689 0x1b7c51686bc8b6b 0x17960988145029e))) (q (q (w 0x268c3a58635866a 0x4844f187ac903b 0xff20f0c1e10abe 0x28ba45bc2e301c6) (w 0x5841064941864e 0x1d2c42c857705fa 0x1e9c3d687ab0636 0x24e410648598bfe)) (q (w 0xc6c3a5873105fa 0x25043b188590f5a 0x22ac3d441e183c2 0xa601481ca90b3) (w 0x1eb40e5c5411195 0x1eb409088588a83 0x7842fd87a70ab2 0x18340ed8bae90b3)))) (q (q (q (w 0x308c14f82a3037e 0x160426686550e62 0x207437e879f10b2 0x1d2c19687150f5a) (w 0x17ec2fe87630a82 0x150626287a503c2 0x72242cc12113b5 0x156460c41c984e6)) (q (w 0xcb43a585cf1273 0x1e9c2a0822b0e2a 0x17f43b187ad0bf6 0x150626287a503c2) (w 0x1e9c3d685cb1271 0x15062a081e10bf6 0x2506248848d0c7d 0x7842fe8a2f0a81))) (q (q (w 0x15062ce888683c3 0x76c443c1bf175d 0x814014820883b7 0x270e22789c28053) (w 0x81231dc4910c75 0x72c3a54a618382 0x183415187308397 0x207419982f705f2)) (q (w 0x72c2f286fd0f3e 0x72e0f084c90caa 0x1e9c196822b0e29 0x14240e4833096e7) (w 0x8ac11886f30e2a 0x1bf43cf85fb0f4e 0x72617885cf0c46 0xc9c38a850911f5))))) (q (q (q (q (w 0x19540e581c905e2 0x1a6a379c1e10992 0x2b4c54381450a4a 0x1bcc1148ad50cf6) (w 0x1e7c17881c90f56 0x132430c86550dfa 0x23ea0e4c1cb03c2 0x2b4c56a87150b6e)) (q (w 0x2dcc2fd87ab0bca 0x1bf43cf81c90e96 0x18643d28327098a 0x72c10e81e10992) (w 0x48453c87a68393 0x14962e581cb8bf6 0x1bce38a85630bf1 0xc9c40ec87d1039))) (q (q (w 0x2aea53cc1c90a4a 0x1bcc0f087a3098a 0x172c53c821d0242 0x2eaa0e4c7ad0392) (w 0x1e22379c4f913ca 0x2dce2fc8a798ab6 0x17fc3d38bb58242 0x7243b187ad0b9e)) (q (w 0xaa4150860c9847 0xaa602486de8543 0x4c09782070f12 0x2ebc16f81bf0b16) (w 0x2eac0c281831732 0x17f40f087a309fe 0x131419687150aba 0x7243b185ff0f4e)))) (q (q (q (w 0x5f403a8266984b 0x64401482950532 0x17243d48731184a 0x188c3d681210bf2) (w 0x78426486550c56 0x1e9419687150aba 0x1e9c2628c230e96 0x1d60e487630bfe)) (q (w 0x1d8c2ff85b50f4d 0x76c102417d8392 0x309439881910542 0x1e7c2fc85c90f52) (w 0x1eac3d681210dfa 0x132432a80750bfa 0xcb438a855d03c2 0x308c3a5817d0f4a))) (q (q (w 0x1d8c2ff87a7098a 0x76c01440758392 0x308c3a54029840a 0x15743d28715065a) (w 0x17fc3d384c50aae 0x239a0bec1c90ec6 0x2e6412f82950322 0x88c30681ab04e2)) (q (w 0x195438a8731044e 0x1e9426487a9065a 0x308c2e585c90e96 0x131437e879f0bf2) (w 0x1eb409081e10f46 0x17f43d585ff0f4e 0x5f403a81c90ec6 0x1cc411182a08357)))))) (q (q (q (q (q (w 0x132419686550e2a 0x6ac2e5874b0f4a 0x1bf43cf85f91846 0x1eb409081e1098a) (w 0x17f43d585ff0f4e 0x5f403a81c90ec6 0x1d42fe8a2e80eb 0x6ae517807482fb)) (q (w 0x72634d8b550cf5 0xbf4106816102c6 0x1d418d874b0bee 0x6ac3d6817d0f56) (w 0x1e9c2ff8a2e82fb 0xcca03ac07502fa 0x5f628487ad096e 0x18d20d5c8cb0f59))) (q (q (w 0xccc17b81df0546 0x1e7c294852b005e 0x14240fb80750dfa 0x1d2c2a185570b96) (w 0x14240be87a50356 0x21ba017c7310f5a 0x6fc17280dd01c2 0xbec35e85f90a56)) (q (w 0x268c3a5832f05d2 0xbe017876282fb 0x31407089930f39 0x6ae29f843f0712) (w 0x173c3a585e50665 0x484574871483b7 0x28843d141db83b6 0x81457981970c4e)))) (q (q (q (w 0x17240df81d10f52 0x1cc438a85f90356 0x1d2c38a855d0242 0x76c17d86bd05e2) (w 0x1d8c2b686010f4a 0x21f40be41ab805e 0x15743b180750a4a 0x150c2e5802f0e2a)) (q (w 0x3062017c7ad0356 0x1af20d5c7ad0b9e 0xbec17281db81c2 0x17343ce833305d2) (w 0x74c09085f90a12 0x1d8c3d681ab0e96 0x6ae3d2871514f2 0x76e17d81db162d))) (q (q (w 0x2d920efc55d1831 0x1242f286df128a 0x81410481bf0f12 0x1d2c26787a3032e) (w 0x17342e787a90f3a 0x1eb439881df0b92 0x6ac2ae802f0ec6 0x1d40be402f8f4a)) (q (w 0x21f42e585430aae 0xbc3b185cb0396 0x21643d6402f8f5a 0x1c5410e85a514f2) (w 0x1e943b1802f0456 0x6ae028812a82fb 0x1d8c1158abb0e29 0x1eb20e5c02f043a))))) (q (q (q (q (w 0x2bda0f0c17d0a4a 0x72c3d185031042 0x8ac38a821d00ea 0x1d8c01782370cf6) (w 0x7843d5817d0aae 0x7860d08af68397 0x1c5410e81cb09a2 0xbc11b867b0456)) (q (w 0xbe0be85210ec6 0x1eb42e585070f49 0x2d143d2417d976a 0x1ea42e48b728397) (w 0x5f43d68121099e 0x72e3d681210396 0x8ec17082690c4d 0x64410a83390482))) (q (q (w 0x276c3a581d309d6 0x134426985590a06 0x1d40be81cb0f46 0x17f43d587ad0242) (w 0xe14036417d805e 0x13dc41181630af6 0xec024835d0dbe 0x15b43d0863d0fee)) (q (w 0xaa410341cb8bfa 0x2ebc16f81bf025e 0x60c2c580131732 0x15b45d584ff030a) (w 0x5f438a855d0bfa 0x88e0178789099e 0xdbc32d863706c5 0x6c428f81bf0c42)))) (q (q (q (w 0x6444f382050052 0x1c542ae856d0446 0x1d2c272852102fa 0xbc3c484cf0bfa) (w 0x2fcc02488a08053 0x4bc098816b0dbe 0x2ebc4d782df0686 0xd742c580131732)) (q (w 0x13fc0c281830372 0x1cc42ae84f91756 0x19ec3c483d10bfa 0x133c2b68029045a) (w 0x173c2e487a90e96 0x1c5401787ad176a 0xe240e5422382fa 0x89e2678a928397))) (q (q (w 0x147c1a781cb14e5 0x19ec11182270362 0x133c3c48029045a 0x2ed42e485cf0f52) (w 0xbc3d685fd0ada 0x1cc20d8c17d0e2a 0x157403a81cb92de 0x1e8c281817d0e2a)) (q (w 0x6c401785fd0f56 0x88e09089e28363 0x1e940d8821d0051 0x173c2e487a90b6a) (w 0x72a014c7ad176a 0x1d401487a30a06 0x157401785fd0f56 0x2072014c17d0e2a))))))) (q (q (q (q (q (q (w 0x1eb42ff87630bf6 0x23ea017c0290f4e 0x1eb417880758bf6 0x1e9c2ff87630a12) (w 0x1e220bec74b0052 0x17e40d8c7150ad2 0x1eb43a585cf0242 0x179403a417d82fa)) (q (w 0x1e9c2ff876302fa 0x15843c440758052 0x1d42db87a50397 0x87401487a70362) (w 0xa8660c8227805e 0x65c3d184cf1381 0x744313881f0322 0x97c13482e50e62))) (q (q (w 0x17343ce81db01c2 0x1e942db87150542 0x5f410e85fb0f56 0xbec35e802f05d2) (w 0x1eb42ff876300ea 0x89c4f180290f4e 0x6c20bec7ad0242 0x1e9410e80750b6e)) (q (w 0x17e401487a7005e 0x5f43d485c90242 0x72c2fc40298f5a 0x5f43d485c90052) (w 0x832014c7ad0242 0x2852017c1d3178a 0x1eaa03ac0dd02ba 0x58c0b087a70392)))) (q (q (q (w 0x28bc10685ff0bfa 0xc6c3a585f705fa 0x2e22014c7ad0052 0xc6c198417d833a) (w 0x17a20e4c2f10363 0xe4c29d41cb8902 0x10441fe41db8a96 0x31460442278b36)) (q (w 0xaa615381c88543 0x2e12109c1910425 0x2b9a196c5cf0636 0xc6c467436387ae) (w 0x104611588ca87af 0x24aa0cac4cd0329 0xc6c16841fd83fa 0x10fe2e782d485a3))) (q (q (w 0x12ea25bc0910c05 0x12410544bb889e 0x13242d0858689d7 0x1b7a264c6530302) (w 0xb2440f4507811a 0x121c06b8a628593 0xc6c06b887b0b9e 0x7bc29d45098b9e)) (q (w 0xf745be41ef83ca 0x15ee18d8a7c8a4b 0x21122d0c5d9182d 0xbc421f45a58902) (w 0x2ae0558066887f 0x16d6365859f0d9d 0x1f4a2dbc3150bf1 0xcc22f2c843117e))))) (q (q (q (q (w 0x15843cb4621854e 0x17343d9462b8fbe 0x24243ba46358b96 0x196e15386b28c6f) (w 0x110c3cc83d31131 0x17243db467b897a 0x99e31482668d37 0x18a63f784870f71)) (q (w 0x2fa36fc03f0959 0x295439946fd800e 0x1e76114891e8e63 0x298a3cfc4d70e7d) (w 0x16d42dd47a18b9a 0x7ec10c804a8b6b 0x207610e803b0322 0x1e60bc807904cd))) (q (q (w 0x228c375839517b1 0x20862a7853a84cf 0x1f7a34dc5cd0d35 0x1aea3efc5cb0b92) (w 0xd84402484385f6 0x229c1ca88a490df 0x18460e98610872b 0x12b243dc1911051)) (q (w 0x1104527487d8092 0x744410435f86be 0x12c49081189133 0x110c34341198db2) (w 0x1e5233dc67b097a 0x2122450c5610aae 0x212245fc6cd173e 0x22fc24987ef173a)))) (q (q (q (w 0xf44341467b8cf6 0x1d0a18ec31d0cf2 0x212617e8bcf0646 0x1a6c3dd85d30fd9) (w 0x15a42b387908d37 0xbfe24982fe917f 0x1d0a467c51509f9 0xf4c3c548e78b96)) (q (w 0x23ee25e84c1090e 0x24260e6823d042d 0x1a424a2cb8f0da9 0x1a524c9c90515ba) (w 0x1a324aac90512aa 0x268e210808d011e 0x1caa398c7310e85 0x24724e0c6d909ae))) (q (q (w 0x67c202491d8ace 0x93c12a818e93b7 0x278e153882c849f 0x82a45dc8bb0f91) (w 0x12b439e4a218076 0x1e2c2eb8792945f 0x15a42ae879494c7 0x1a1c153867094f3)) (q (w 0x2a4e33186e894fb 0x19f2254c4870951 0x1bc256ec689090e 0xbec3f44ae79706) (w 0xa9c4644ae98d92 0x1b5431086ee9193 0x13b61b084ec95ef 0x1b9a58bc5e11089)))))) (q (q (q (q (q (w 0x173c3dd4b458da6 0x2dce0df8b9296ab 0xcc25bec5cd0e85 0xc408545e18bc2) (w 0x2e162218a549707 0x2ba25c4c01f00c9 0x2502416c331105a 0x173c3ab4b8f89ce)) (q (w 0x35c3944bb58fd2 0x2f6603f80b8978b 0x22f25aac5db16a9 0x4406048bd832e) (w 0x308e18b85f897e7 0x19aa612c3af00cd 0x12ea613c14f02ae 0xfa423644bb879e))) (q (q (w 0x172c3ee43e988de 0x175c3f14c298fd2 0x17e231ac6350f76 0x110c2de4c2b92a2) (w 0x9a41714c2d854e 0x1fa42e687b4985f 0x30ce02681249863 0x6fc5104c358132)) (q (w 0xc2418389fc9443 0x1e4c2a18794986f 0x30ee2e68a749873 0x1e6232dc65b0d99) (w 0x2eca61ec72f054e 0x2f7a532ca65054e 0x2f7e26288e904be 0x1eca61fc14f1089)))) (q (q (q (w 0x1822620c7e3090e 0xad206cc0d901b6 0x4e435b40db8c5a 0x310e2ea87448c5b) (w 0x1ad2622c1e5031d 0x17443f14c478272 0x110c1b086508ba3 0x312e18286c69893)) (q (w 0x31361b08443149d 0x313e09c81430cd5 0x31463f085d70f71 0x314e3e985d70f61) (w 0x82408b8bd30dd5 0x31562e7875497a7 0x315e2ec85cb0eb9 0x1bc262cc40d08c5))) (q (q (w 0x176439d4c5b972e 0x7143ee4c5d8e52 0xc7c37841c58eae 0x172c378431f8eba) (w 0x62412d4c5f8dd2 0x2c443364c61830a 0x12436b4b11989e 0x8b433c4c4f8e92)) (q (w 0x2fb45204c638f2a 0x31964c28161041a 0x21ca633c5d50dd9 0x176c370487396aa) (w 0x173c4444b558dae 0x173c3f64c699286 0x17243ac4c6b8baa 0x19e2635cc6b0eba))))) (q (q (q (q (w 0x19f2636c6dd0286 0x17343d84c6f8b9a 0x31be637868898e3 0x31ce35281550edd) (w 0x31d62e985db0eb1 0x31de0a2813f0d29 0x31d43a685d50f6d 0x5140aa868c98eb)) (q (w 0x1a742ed869298f3 0x19a41268be298f7 0x1a2a63ec143027e 0x1ab263fc13f0272) (w 0x31fe63f868d0292 0x1f52640c7c5031d 0x1242584c8386c2 0x1a642298798990b))) (q (q (w 0x2c362eb8b0c990f 0x1d6a644c7af031d 0x114c3344c8b88a6 0x12fc64383d30d0e) (w 0x54c3354c8d897a 0xeca5fccbf90d16 0x1fba647cae303d6 0x1a4a648c6ab08a6)) (q (w 0x124c3664c8b9916 0x1aec249879a9927 0x12f42438b9c992b 0x124c3644c978982) (w 0x121c6484c998fd2 0x11143d64c9b991a 0x95c6404c9d8d56 0x324c3f74c81849a)))) (q (q (q (w 0x326e64d8c969927 0x12fc64383d1100d 0x54c3464c9f897a 0x4fc3344ca18286) (w 0x1a82650cca10cda 0x10433e4ca3888a 0x52435d4ca58f16 0x5243644ca78d32)) (q (w 0x5243614ca98d4a 0x17aa5f1c18f17c6 0x20a61cc79b1872 0x32ae082810b083a) (w 0x5a4656c24d0685 0x32c61858930995f 0x322262acc5718a9 0x1e2a659c30d0616))) (q (q (w 0x32d647a874910ba 0x17463ef85d10fd9 0x11f423f859114d9 0x315c62a87e28fbf) (w 0x2bd657a8a2a98ab 0x23ea65bc4871089 0x326c56e87bb16a6 0xc7c3dd48fb991a)) (q (w 0x32be1868cae863f 0x32d260ac0eb1829 0xd542324cb5912a 0x32ee26f84f69973) (w 0x32f618281690685 0x32fe3a485db0f15 0x17e2660c1690211 0x17fc3524cc38ace)))))))) (q (q (q (q (q (q (q (w 0x331e2e48888998b 0x1eb2664c6c3031d 0x59c1a14ccb8b92 0xc0c6564ccd860a) (w 0x2e742498b9e995b 0x1a9422287a6999f 0x1a2c22286bc99a3 0x15441d48c1e99a7)) (q (w 0x29d465345518aa6 0x2cfa2a9c4bd1952 0x2dbc3ad4c1f87f6 0xc6c349875d0eb2) (w 0x2fc65f8868496df 0xb4a01cc1f30071 0x7dc3f941f383e6 0x1fce26f8c0085a7))) (q (q (w 0x2052600c2511901 0xc6c16b4c6598ca 0x281618d8a0485af 0x33260ec4af1839) (w 0xc8c50d40cd8942 0x30162578c049437 0x270a608c3151821 0x12844d549c3894a)) (q (w 0x200e18b88029357 0x21ba63ecc7d18ed 0xc5c3ce486f8aca 0x2476190891c8f3b) (w 0x278a276c56509d9 0x15a410349e38642 0x247e18a891e9903 0x82a130c17904c1)))) (q (q (q (w 0x12cc47a4ca78642 0x23d6190829a8967 0x452251c4a30cf5 0xc6c32241158636) (w 0x19ee2ea8be48c8b 0x2f4a57bcbcf15ed 0x174c1f44bd3912a 0x1286250850887d3)) (q (w 0x164a03bc4af00ed 0x58443444af899e 0x2f962ff883c8a13 0x301a2fbc5f718c9) (w 0xc6c5fa4c078646 0x129625284ba97eb 0x321225dc4ab1619 0x17b42b74b0d864a))) (q (q (w 0x283618c8a0c8adf 0xfa2632c3250965 0xd544a543e98956 0xffe5ad83ff081e) (w 0x2852255c1e503ad 0x1224335494b81c6 0x7ac0c74ca98cfa 0x335e06282d499ab)) (q (w 0x1b9a66cc0411839 0xd843a44bdb97b6 0x172c3404cdb8ea6 0x19ca66fc68919bb) (w 0x176c33e4ce18baa 0x13d43a54ce38ce6 0x1bc409986ce89eb 0xc0c1808bb299cb))))) (q (q (q (q (w 0xc0c180893099cf 0x2bbe1828aee99d3 0x3072675c30b0685 0x1d2a1eac04107aa) (w 0x15943ca474b8886 0x17e43fcc7f90faa 0x1f8c2af87da99db 0x33c62b2879a99df)) (q (w 0x1b1a679c4430f59 0x1fa267ac6c50abe 0x17243f74cf78b92 0x33ee2a2879a99f3) (w 0x3192400c22d1001 0x15843c84cfd810e 0x33c667887da99ff 0x2eca0ecc1d90429))) (q (q (w 0x1b5a680c6270886 0x110c3d34c6798ce 0x1d2c3ad47a78fce 0x341612883429a07) (w 0x30724f5c35d13d5 0x31e436c4d0787a2 0x54c33a4d0998ee 0x1b407d80689a17)) (q (w 0x1d140aa869281f7 0x343e1788a869a1b 0x1a524d2c0511349 0x10d40144d0b9a16) (w 0x1b62688c43b0886 0x594082462d8c5a 0x13042b983349a27 0x1d142ed87648ae7)))) (q (q (q (w 0x15ce2b985f89a2b 0x18b40a781450d59 0x1d840a286dc8c5b 0x1dac0a286e69a2f) (w 0x104620887ee9a33 0x346e3b5855f0ed9 0x34763a985650e91 0x1f4a68fcb4d0ec1)) (q (w 0x8c1c34cff99fe 0x173c66d40238a2e 0x186c3a24387974e 0x124c35b45178636) (w 0xbec528461b8eea 0x157c2b2879299b7 0x173c3cd4cff99fe 0x55c0aa86689a43))) (q (q (w 0x1ba425d86dc9a47 0x349e4c084989a4b 0x309c35b814d0ce9 0x128617884a0984f) (w 0x2822694c2b31005 0x34ae10c821b0366 0x2e52696c8030cf9 0x104c05d4d2f8262)) (q (w 0x25b665d896c9a63 0x2fd265dcb150809 0x268c2834d338116 0x268e1fb8a068a0f) (w 0x2604515886b14d9 0x34d604d89a490d7 0x2c1259dcb3b0fe1 0x23c5fa4d37813e)))))) (q (q (q (q (q (w 0x21269dc2ab1a73 0x34f605d80c1050a 0x1caa69fc0990251 0x12ec3dd4d4192aa) (w 0x1f726a1c7e30f36 0x1d6a6a2c8a10ab6 0x271c3d94d47923e 0x2036007880c938f)) (q (w 0x35260a081370cd5 0x2a4e3708a930db9 0x1a22511c1211445 0xf8c5114d4b807e) (w 0x1a745a98b6a9a9b 0x2ab43ba4b6b8eca 0x2d0433e4aad8242 0x1cec45e87d29a9f))) (q (q (w 0xa9c43048bd8dd2 0x354e0a2876c9aa3 0x1a726aac1450ec9 0xc6c3dc87651a1e) (w 0x1d841788c389a1f 0x1d840ab86789873 0x19f40ab87649aaf 0x356e0ab86809ab3)) (q (w 0x1ba26aecd550dc1 0x247c3f74d5f9aa6 0x1b626b0c8cb0e86 0x4ce35b86950266) (w 0x273a6b1c13d0d15 0x48460b49cf8242 0x359e4c886809acb 0x1a8a595cb2b0ec9)))) (q (q (q (w 0x12f26b4c76d02aa 0xbc44e34d6b8242 0xb2c25d49c78eca 0x264433942cb871a) (w 0x35b63a28d0d02ae 0x27da481c2ab1205 0x1cca4fbc1210636 0x35c63dc8d6f8552)) (q (w 0x12626b9c9930391 0x2c126bac34f06a2 0x35de0ac8b058136 0x17ec3cc8a870d32) (w 0x126c18d876105e2 0x35ee4c886a29af3 0x2d726bec1211681 0x25246b94d7f81e2))) (q (q (w 0x25226bfc49b1afe 0x360e24d8d8182b2 0x35926bfc5fb1afd 0x21cc6bf8a4112a2) (w 0x348a6bfc121058e 0x36160988d8316ae 0x2c160988b051a45 0x343a6c3c1311429)) (q (w 0x254458289f71322 0xb1c6bf8d851482 0x27da582c1210bf6 0x2c143b687650ac2) (w 0x35dc6b94b059af2 0x34da687c5fb0936 0x1a52687cd0f0262 0x4844fc8a490136))))) (q (q (q (q (w 0xf4c545867493f3 0x159423680c513f2 0x12641d6894f0ed6 0x1dcc50383e3081e) (w 0x343c3b287610bf6 0xb1c4398481160a 0x27e62ff81210936 0x1a22524c6630f35)) (q (w 0x3145458b9d155a 0x120450383e308da 0x1eec24d82c710e6 0x1a224fcc12113f2) (w 0x4843cd8b9d17fa 0x27e62ff89f89517 0x2ab63b085610ed9 0x2c163d985610f15))) (q (q (w 0x4843b08b410ce9 0xe542508aac9683 0x12f40f18a0c97fb 0xeb469341e38242) (w 0x19024a7c94f099e 0x12046a743b7876e 0x1d842b2876a9a1f 0xe546a68a069a4f)) (q (w 0xb1c439848113ee 0xbc40f14d3793f2 0x1b843b28d5d0f72 0x21cc24085fb1a6e) (w 0x34de2ff89f9058e 0xb1c25f83b7063d 0x51409086f10f76 0x1bc43cd84810eea)))) (q (q (q (w 0xc7e2ff8d3713f2 0x17a21dbc12114dd 0x1e4a2a0cc090a82 0x27dc4fcc8a11a8a) (w 0xb2e2a182ca94df 0xb1c43989f91ac9 0xf8c3874d37863e 0x133c4c08a2b14da)) (q (w 0x1c3e09084810ff2 0x305e1638873182d 0x34dc18f870f0242 0x34de3fc89f68e1f) (w 0x1e2c60bc55b182d 0x484387831f0f6a 0x253c18f8a6e8e1f 0x1db2537c31f1a6e))) (q (q (w 0xbc43b0876f0596 0xcae029832a8597 0x12fa69bc13f1089 0x203451d4d4d8242) (w 0x4c46ac8b2b1477 0x12641d383af1a9a 0xf442408a07081e 0xc7c53787b50f16)) (q (w 0x2a3a387c70f0bfa 0x305c3cd4a6f8242 0x1c3c18f81210fd2 0x1c3e09b8d62863f) (w 0x2a3e5fe8d811481 0xb1c3c989f70ac6 0x15a45474bfd8242 0x126c1638bfd13ee))))))) (q (q (q (q (q (q (w 0x35d420a8465129e 0x35c2547c121063e 0x26c096804d1ab2 0x78a5fec76502b2) (w 0xbc45fe86e11aba 0x119454787b90eca 0x126c16388730902 0x2a3e18f84151aea)) (q (w 0x2ff66b588d918e5 0xb2c5fe8a190fb9 0x17ec4fc8c39138e 0x12044a78a8f08ba) (w 0xc7c21d82c710e6 0x263c09442cb8242 0x2a4a4e3c1590242 0x21cc4e3831b1446))) (q (q (w 0x31461949c7858e 0x4c46ae8d590a82 0x271c3b282f1097a 0x134451583e3085e) (w 0x119421d82c710e6 0x235405c442f8242 0x3dc029800303aa 0x56429d8129025a)) (q (w 0x119416381d58136 0x12844524541882a 0xeb42a089f71a4e 0x357425e44a18742) (w 0x119421784a103aa 0x126c21d82c70902 0x12641d083ad1aea 0x484165831f082a)))) (q (q (q (w 0x1d844f986988597 0x342425e442f8242 0x17ec53a8c728943 0x10ec18d84811ad6) (w 0x10ec22e842f08ba 0xc7c165848110e6 0x17fc4fc42cb858e 0x1e2c53a8b2c8a83)) (q (w 0x21cc18d89c793ee 0x27de16382cb0a82 0x271c50cc5ff0ff1 0x253c16388730636) (w 0x350a165c2cb13ee 0x56404d8129018a 0x1f8c1c686410de2 0x1bc2320c7bb0f36))) (q (q (w 0x190425e814503aa 0x10ec163848108ca 0x1f446ba870d0936 0xc7c20a8499075a) (w 0x75609082cb0eea 0x75422e89f30d55 0xb2c21d84810eea 0x1fa20eac121063e)) (q (w 0x21cc18d8a750bfe 0x754165879b058e 0xb2e1b3897e83ab 0x48433189c50fc1) (w 0x4845a984bc863f 0x137426f89e68c83 0x2716240831e8e1b 0x2dac4e286631ad1))))) (q (q (q (q (w 0x48464f49c58902 0x6c617781b0938f 0xbbe36e83d10dd5 0x27ce3b2814f0d7d) (w 0x129a4fbcd231a15 0x20ec3314a238116 0x1a340a386ac9077 0x1e6a099c1330e1e)) (q (w 0x29743ab470f9086 0x210e3a487550eba 0x33b252ec3171585 0x29243f14a8f8242) (w 0x2b0e55486aa9493 0x19c248cc0491231 0x1192596c67f032e 0x29c46ba84150bf6))) (q (q (w 0x28225fec49b02b2 0x1ff40b84a0984d2 0x305e49a899482e3 0x30ce5fe81710496) (w 0x5c2217cc87085d 0xc7c217417197fa 0x12040b88165063f 0x22d424d85fb0262)) (q (w 0x34b20b8cc3317fa 0x1ccc32082a702ca 0x12c0b887650f72 0x12042fd8c33116a) (w 0x4845fe849b0262 0x10ec09889ca82e3 0x19ca0b8c12102e2 0x198a320cd7d16ae)))) (q (q (q (w 0x1d5424086410a2e 0x1b5c69a86728a2f 0x145c686814502ae 0x7540b887490e8a) (w 0x19066be866c8a2f 0xb8a47dc12111f5 0x23ea4e5c2e51412 0x10ec64b4a098ffa)) (q (w 0x28262fd81211412 0x2ff631a883d1831 0x2824619c24b03c1 0x2824619890c9413) (w 0x126c0b88517145a 0x484687878a8a2f 0x1d345168d5d1866 0x5c424d81d50a2e))) (q (q (w 0x45e09081168a2f 0x20ea504cd7d0ce9 0x7543a487550a2e 0x22d4615804a9873) (w 0x325e01881d69857 0x30e40b88a2d1855 0x48431a849b0a2e 0x30ae0908c2282e3)) (q (w 0x1d9438b87b30ac2 0x145c31a81710f16 0x1d14420866282e3 0x308228bc7490eaa) (w 0x3f44e58053048a 0x2ff207ec0dd145a 0xd5c28b80fd19fe 0x26040ea849b0932)))))) (q (q (q (q (q (w 0x354a28bc17109a2 0x1d52420ca930cc6 0xc7a41dc7491076 0xc7e06e881511a6) (w 0x22d467f86351831 0x2714217431f863e 0x345a217c48111a6 0x31418f842f1082)) (q (w 0x145c41d881508da 0x7542408a2b07c6 0x13444c086350936 0x28fa18fc12102e2) (w 0x10be1c68a2907c6 0x11b63978a830d31 0x145e68b88b51081 0x1aa18fc5fb063d))) (q (q (w 0x19f40b2824b009e 0xebc6ae84bf07a6 0x3f424c8b6b074e 0x3f609087af0902) (w 0x260407e8c230e2d 0x3f609087650e9a 0x3f241dc0dd11a5 0x134418f878b0bf6)) (q (w 0x126c0ea817119fe 0x17e207ec5ff0c6a 0x18020b8c12113f2 0xb425d431f81fa) (w 0x132c32a8623038e 0x150c17c85290a5a 0x1d143ab838d11b2 0x27e43a487550eba)))) (q (q (q (w 0x2eea0e3c1f709ca 0x7342e28515051e 0xb841b5884b01ee 0x3de2c6859105c6) (w 0x63c0d08515178d 0x137407b83070612 0x12042c081c7140e 0x71e1b5884a81ef)) (q (w 0x190207bc0f70b86 0x67446744cb822e 0x17160d084fe8a5b 0x75407b862386d6) (w 0x126c18f80fd0c6a 0x21060aa8aa881ef 0x1d843ca872f0d32 0x233e5008caa916b))) (q (q (w 0x19c48688370995 0x233c24080c501e2 0x27c002804b116a 0xdac59f8439102a) (w 0x117454e87fb075e 0x13744098a070876 0xc7c07b84c51086 0x12040ea80fd0936)) (q (w 0x48455740f78242 0x3dc1f1859105c6 0x3f426288430c6a 0x67c27e40f783aa) (w 0xc245dd851506d6 0x131442180f7060e 0x126c18f80fd03aa 0x343422e8a6e81ef))))) (q (q (q (q (w 0x1d543ab838d108a 0xdac21844cb8e92 0x10ec06e84a08863 0xebc24088cf0242) (w 0x48422e843b15e6 0x14540cf84fa8943 0x1284184836b031e 0xd5c2658af30862)) (q (w 0xc7c07b89810932 0x18d424d81d50902 0xe3c53a40f781fa 0x12863da86350863) (w 0x21146ae883b1655 0x3dc250878a89f7 0x2fb433140f781fa 0x4843a487551482))) (q (q (w 0x14a426286228943 0x1d543ae8757071a 0x164459f48138e92 0x6e41a180f105c6) (w 0x13f428f824113ca 0xc141b581a10c46 0x27423240f19026 0x204e5038439082a)) (q (w 0xf8c2408635131d 0x4846ba836b1026 0xb8c2c888229087 0x75425083051086) (w 0xd5c6ba836b1026 0x3c4409840f0932 0x3f407b849b1aea 0x2c2a078c36b03aa)))) (q (q (q (w 0x14ac12084a1837e 0x188c5e384c50a3e 0x2da453a48438342 0x1ed42a18d751086) (w 0x3c43c587bb0f66 0x3dc07e89f90c6a 0x210e062811681e3 0x3c607b85fd01e1)) (q (w 0x1d243aa83b70eb9 0x16dc39740f78902 0x22f411587dc876f 0x22f606e8ab68b6f) (w 0x17e2467c2bd1999 0x1d409089f91092 0x126c0ea80f7063e 0x28ac1f180fd0c6a))) (q (q (w 0x3de07884d11302 0x2bec5a9883b0939 0x1e2c3a687b514ea 0x126c0ea848101ee) (w 0x132a07bc0fd0c6a 0x1db218fc5fd0902 0xedc3b0449d8b6e 0x2a4a1dbc12113f2)) (q (w 0x2d8c41e8a49144e 0x3dc0ea831f13f2 0x132e24d863501fa 0x198c3ee8d691089) (w 0x10bc24e45b79076 0x12c31a85b70a2e 0xedc2658121102a 0x18d407b831f0902))))))))) (q (q (q (q (q (q (q (q (w 0x3f407881d50936 0x1e2a078c0f70bfa 0x3c43da85fd0862 0x3c631a80fd01ee) (w 0x12046b68d8317ed 0x139a07bc1d50eb6 0x221431f8619032a 0x12fc25e83cd0896)) (q (w 0x3dc36b8145141a 0x120439482a7094a 0x1d2437b85210b02 0x1d743ad87470e9e) (w 0x253c3a98d1d0e8a 0x3de09081d501e2 0x252434940fd8bfe 0x5745ab8673127e))) (q (q (w 0xbf451341958eae 0x156c3ae81950dae 0x120407e80f70eae 0x7543ad87490936) (w 0x15a45f685f881ef 0x1d2443980f71482 0x2c2a07bc12103aa 0xe8444b40fd843a)) (q (w 0x103c5214195875a 0x3c40ca849905fb 0x22fc2fc431f81ee 0xa9c4b943b78242) (w 0x1bc2218c197085f 0x203445e849d89d6 0x127225ec79b117e 0x65c25e84651076)))) (q (q (q (w 0x17343cd87db0e86 0xe8429d81bf076e 0x126c17e8499075a 0x12c45f8d7501ee) (w 0x3c44a7831f102a 0x12762ff83b78242 0x233c033821d16f5 0x204c232800902ce)) (q (w 0x16440c78a07167e 0x21ac44c853b037e 0xe9c17e80750ff2 0x9a41d083af075a) (w 0x1d44c28cec875f 0x238417044bd8242 0x1bc40cb83af0092 0x17343cd87db0e86))) (q (q (w 0x35d417e8499097a 0x3c44a7849d0ff2 0x1d44c2804b060a 0xc7c24d80f7076e) (w 0xd6424c40f78242 0x267207bc0f706ae 0x2d442fc431f8282 0x253c0ea88731a3a)) (q (w 0x1cf21acc12101e2 0x30621d7c7d5032e 0x55442243b7902a 0x1cf448c86ea893b) (w 0x22fc1db44bd8faa 0xede09088150096 0x1dd43ed882f0e85 0x6fc1db85cd1862))))) (q (q (q (q (w 0x12c45f85fb0a76 0x3dc1ac8195102a 0xbf424c83a1075a 0x17f409080f1129e) (w 0x119440640f781ee 0xd6617e883b117a 0x65c1ac84eb0dc1 0x65429d8717037e)) (q (w 0x159424c83ad0742 0x35d44a787b105fa 0x1e2c078849b071e 0x3dc39981d50e9a) (w 0x6544b7871686b3 0xbf428184c50932 0x1fe43da886b0f62 0xd642ff8d75129e))) (q (q (w 0x1d343d780f10f72 0x3c607b873303aa 0x120427d85fb0f69 0x7543c5849b0e9a) (w 0x3c207bc0f101ee 0x286a078c0f70bfa 0x12408b40f78242 0x756090885a832b)) (q (w 0xbf604d8a890259 0xd66356814b0cd9 0xcd21c7cb950f29 0x53c36440fd81fa) (w 0xede0a286ee8743 0x1a72232c1450da9 0x1cca24cc6a30bae 0x2674338449b958a)))) (q (q (q (w 0x4842eb86648997 0xd666a4835889f7 0x1f8228bc94d0f31 0x1f8a2dbc7990ac2) (w 0x12fa2fcc79b0ac2 0x4842378121076a 0x10960908424876b 0x46a237c1210981)) (q (w 0x484215411b8242 0x109e09084268857 0xf12238c12108e1 0x4841e343c58242) (w 0xf2609083c8878f 0x22aa25fc1211031 0x48443644c18242 0x199609089d88c33))) (q (q (w 0x190a409c12112e1 0x4842bd46438242 0x12e090804a8af7 0x168240cc121165d) (w 0x48432f45a18242 0x20be0908a408cbf 0x20723d0c1210f41 0x48408c481d8242)) (q (w 0x216e09089b68233 0x326a435c1211919 0x4845e9486d8242 0x22ae0908cc29133) (w 0x275a45ec1211365 0x48465a49198242 0x154e0908552927f 0x2b1a2b9c1210ae5)))))) (q (q (q (q (q (w 0x6cc49841218242 0x253e10b804a929b 0x23604685070da9 0x273a283c3e30849) (w 0xf8c213496f8916 0x25be1c6896e92e3 0x10aa4b9c2190095 0x296c36e498186c2)) (q (w 0xf124c7c7890e5e 0x2c58f49b38712 0x27162fd87e4936f 0x18fa25fc049097d) (w 0x1d62226c44d08a2 0x4ec60744518392 0xec60749cf807e 0x276646587ec93af))) (q (q (w 0x3532500c049078d 0x1f9250dc3cd090a 0xe7c1f04a3f8bfe 0x226044800087c3) (w 0x238a0f2c1e51299 0x238a03dc40700f6 0x2392038c40b00e2 0x81c039802d034a)) (q (w 0x9dc60781170412 0x101e2fd87ea80e7 0x1ce19a80730665 0x102e3cb8bf11901) (w 0x238e06e815b0251 0x11ba472c04900e5 0x2644342494d8876 0x5540ab86ed0d4e)))) (q (q (q (w 0xf2c5fd4a41828a 0x29262b48c189487 0x110c5fd4a6f8f2e 0x2abe53a87969527) (w 0x31d42ff8ac58fca 0x3743ac831b1352 0x24ec4984ac78256 0x24ee186830b01f2)) (q (w 0x1dc4098804d158d 0x1a9c0a986851482 0x2a4c3f54ac78132 0x1a9a57dc5fd0796) (w 0x2b1c36581490132 0x32bc1288930958f 0x29c054807f00ca 0x2a615b8930814f))) (q (q (w 0x1fec12682510186 0x29c0338065021e 0x1a6c5574b1f8f92 0x105c2d64aaf88ce) (w 0x1edc070826f051e 0xadc5c880c3155e 0x95c12887e51262 0xc449d86ed0572)) (q (w 0x2abe36580f30066 0xd0c054c2bd0151 0x24ec58f8031155e 0x1a9c3b8800b000a) (w 0x1eda49dc6cb0d0a 0x118c206847b13ea 0x30c21d845f06fa 0x1404e806d0796))))) (q (q (q (q (w 0x3fc08187ed0f92 0xc405480330686 0x1e5c024817e88c7 0x9bc5998c970a42) (w 0x1ea43f685ad051e 0x330421d84151022 0x1fc1858b911716 0x1c8c3f28931064a)) (q (w 0x91c12b825100ba 0xcc0548463043a 0x1b2c37687c90062 0x24c41288b8884df) (w 0x29c082830d0616 0x24ec00586cb04de 0x50c09c86a70d0a 0x4c456386ed027e))) (q (q (w 0x1ea2053ca410ee2 0xe9c1ad88531526 0x2bc3f5806f0796 0x41415f8481083a) (w 0xc41868caf0216 0x2b12137c7c9049a 0x1bc18d852518d6 0x944467801f0eb2)) (q (w 0x1f24040807f1262 0x7c658428f84de 0x2a414780b9020a 0x3414498428f84de) (w 0x2a403f80ff082b 0x174675893088c7 0xa3c23180b9003e 0x1a14365826f0152)))) (q (q (q (w 0x4a437681430272 0x29c52087710262 0xd0c02e80b884df 0x29d202ec0f901e6) (w 0x274434d87970572 0x84498830b021e 0x1f943e480b9003e 0x1052147c0a90bfe)) (q (w 0x17414780f500fe 0x2ec42de405d8152 0x343d484fd0886 0x1bc299880d001e) (w 0xa7405780b300ca 0x1ba147c7eb0fca 0x46a15cc0bb0ff6 0x25c57d806b0076))) (q (q (w 0xae405b84350f52 0xa3c087848113de 0x17fc2fe82c30e7e 0x934018830d195e) (w 0x3143e4805d0306 0x50c09c86850d96 0x29c52087710262 0x29bc391405d84de)) (q (w 0x1d6463a80530636 0x1ae09680dd01be 0x1b2c0a6804d0d09 0x174376812d00d6) (w 0x176053813104de 0x54c3768a310d09 0x29c02e86a7027e 0x17c087405d8262))))))) (q (q (q (q (q (q (w 0x29e024811a80d7 0x8343ac426f864a 0x2c4037428f8636 0x17fc3b84107820e) (w 0x10560cb88548587 0x2392231c0491805 0x17c42f6822b00ba 0x16b63e387830e0a)) (q (w 0x29b2429c2fb14b9 0x584094485588e6 0x24ee554873e91cb 0x44444a855d1001) (w 0xcc40d184e69003 0x17c423549ef866a 0x27d6071847c88d7 0x38c3b284451375))) (q (q (w 0x20f418d87450262 0x1a540af883c9377 0xd7421549bb9376 0x17c41f58a289463) (w 0x11aa514c76d071a 0x6fc4cd438d871a 0x17d42f884c50436 0x1dba235c0110eda)) (q (w 0x24d44cb824511b6 0x47440a85f1096a 0xc6c3a2820d090e 0x164c134859d107a) (w 0x121c1c683e30b36 0x11ac2f9831b0e8a 0x17cc2438a290ee2 0x20543b087650eda)))) (q (q (q (w 0x1184395438d8eea 0xf8c41e80990d2a 0x8341c6811d16b6 0xe3641e831b0e8a) (w 0x17cc1c680111051 0xe3618d8745102a 0x4ba230c4450a89 0x1d94071846b8be6)) (q (w 0xe3441e831b0e8a 0x12244dd8a088be7 0xc6c3a280dd0d6e 0x4bc09885f3107a) (w 0x1d1441e838d041a 0x205441e80530636 0x27c41e438d8ec2 0x257a2f9c38d0ec6))) (q (q (w 0x17cc23548db968e 0x12ec3b0446b907a 0x37435b8489018a 0x20f423580e30eca) (w 0x20a22f9c31b0e8a 0x12242f9876d11b6 0x38c08f86b70eca 0x205423580c501ba)) (q (w 0x20f41c68763041a 0xe3618d85f10e8a 0x4ba235c5d31831 0x2bf40c745d3926a) (w 0xb0415d818e8be7 0x236e1418aa6907b 0x266e34a808f0e55 0x45a4ddc9931a81))))) (q (q (q (q (w 0x275c10c4a09807a 0x28a640a804a93af 0x290629b839f1489 0x292a537c23f10e1) (w 0x31c43ed4aaf827a 0x3f60e980fc958b 0x1fe2563cc3d0ec1 0x18c257dc9f9099e)) (q (w 0x45a318c61104d2 0x12046b54afd8282 0x2cae01d8116963f 0x1b4079800b0175) (w 0x1ba597c01900de 0xb921eec03307ba 0xf6c6a64b47860a 0x73411d8b0a96a3))) (q (q (w 0x9d613a860696af 0x3062303c5571831 0x2dae2e58b698ac6 0xa52415c5671055) (w 0x8343944b7b854a 0xfec1364b898636 0x2ec648c87429723 0x303a245c48b0975)) (q (w 0xa9c3a244bb827a 0x10b460c4bc78eb6 0x1dcc09b86cc97a7 0x1bb402e84ac97ef) (w 0x35c3ab4bfd8e7e 0x11242614c238f6a 0x31c61c986249873 0x12a63ac4431ad5)))) (q (q (q (w 0x25c2154c8d83be 0x327e1918bce9937 0x34da519c39f1465 0x110c2a24cab8902) (w 0x32d62808c2c9963 0x74c10b81ad1051 0x33ae2448b509987 0x2e405e838312c1)) (q (w 0xe0e098812c817b 0x11ba031c06300d5 0x17c4607406b8886 0x874115897292c3) (w 0x33b60b5806e92e7 0x11fa31ec63d0f35 0x303a47ec47d11fa 0x8fc0c74d05864a))) (q (q (w 0x343e3ff8c189a17 0x109a696c4450cd1 0x1a9a69acd6b1736 0x35aa6a0c6ab0b92) (w 0x33444bb4d4394d6 0x1dbc57483329a93 0x1fa4115877495d3 0x1bac42286dc9a9f)) (q (w 0x1243734d6395ce 0xf861bf83e09adb 0x14e26b8c2fb0cd5 0x35ce3e0853983a6) (w 0x1f6a6bac55910b1 0x46a6bbc7530b9e 0x35326bcc111193e 0xd0410c4d7f96da)))))) (q (q (q (q (q (w 0xc542fe838c9b03 0x47c0d088289b07 0x360c643846e9b0b 0x5840b18131063a) (w 0x17fc18a838d1836 0x306e18a838d179e 0x306e60d8a39179d 0x21226c1cb6d1ad5)) (q (w 0x306e60d8d898222 0xa26c5c15308dd 0x17c46424d8d80d6 0x363e16e8b0a990b) (w 0x10126c8c0970965 0x17c43104d938342 0x33562708cd49b2b 0x365e12882bd0685))) (q (q (w 0x1adc36c81350ce9 0x172c5f3435986b2 0x185e0fb86170482 0x316c2e581390d8d) (w 0xb8c4a580e118be 0x366662a86350262 0x4e43518b7918bd 0x366e09886c70292)) (q (w 0x366c2e5894b18b5 0xc1419b8b991776 0x17f46cc83010606 0x18d462a81310ba2) (w 0x1aac4c886889b33 0x51c0a586f11b37 0x277c4d44d9d826e 0x277c0a28c5e93bf)))) (q (q (q (w 0x1dd46ce86cf01c2 0x366431a8c550262 0x277c6a98c5e9b3b 0x18d462a813101c2) (w 0x277e6cc8d9d0b96 0x52c62f8d670d45 0x277c3638137028e 0x36646ce85cb0eda)) (q (w 0x52e0a28774828f 0x31da4efcd530b96 0x7442a64c778142 0x354e0b58d968a9b) (w 0x20aa500c5691401 0x15a4231482b8642 0x27264e48c1a88c7 0x2142165c34f0595))) (q (q (w 0x5044014851862e 0x274e4e98c1a9acf 0x24fa192c325040d 0x5dc309493f8222) (w 0x2cbe0b28b2e8c27 0x12ca011c3510045 0xd2403d44b38646 0xc5e18b882c80f7)) (q (w 0x27ba08cc38d0231 0x159403b482d82ea 0x12f62b484bc80ef 0x23ca039c31900e5) (w 0xd4c16543198b92 0xd4e2ae88508597 0x3062011c3df0045 0x225425e43df871a))))) (q (q (q (q (w 0x214626b8028897b 0x2c9421c836b09a1 0x129c014808707f6 0x51c2e885f109ae) (w 0x23ce22e8614912b 0x18d406288950e75 0x172c44a874293df 0x27be31a80c513de)) (q (w 0x1cea44ac0c51129 0x98c23d48e791ce 0x31542e8859705c6 0x33cc4bd4d978c6a) (w 0x1fbc6cb83e30842 0xa6a6cbc8e713de 0xccc14f8079103a 0xb1c2c085fd0eea))) (q (q (w 0x12b40138787012e 0x17c417182e909ae 0x17442e58d97028e 0x366662a88e713de) (w 0x366419885fd0ee9 0x51c2e58d970be2 0x31544f782e305d2 0x31540f088749b2f)) (q (w 0x31544f788749b33 0x365e6cb87e29b3b 0x31526cfcc9d0a89 0x7dc6ce4da190ea) (w 0x1f8446486c69b3b 0x17442f88af3060e 0xfc3c948c98b96 0x239c04b814712c2)))) (q (q (q (w 0x36624b0cd970b96 0xb8c174814711fe 0x1db42f88c5513de 0x365c2e589610d02) (w 0x368e4c087929b33 0x369602782431841 0x13446d288c917cd 0x1db44b086811b32)) (q (w 0x79c6cb85cb028e 0x239c4f782e705c6 0x17c46ce804b18aa 0x166c1f18da29193) (w 0x25c2e884d10fa6 0x25864738d970b96 0x185c4b0819d13ad 0x79c4648301031e))) (q (q (w 0x367402582e305ce 0x25c6cb85cb0f82 0x31540a385f113de 0x29dc10c48c991ce) (w 0x68459f8615038e 0x13441fd85ff0bfa 0x36842e88635164a 0x18d44738895912a)) (q (w 0x16ea4b0c8c90052 0x2a743f089d792aa 0x106c59d843b1022 0x25844f7896b08f6) (w 0x2c94268889111ce 0x18d41fd85970b3a 0x25862e888c90052 0x204454e89d70fdd)))))))) (q (q (q (q (q (q (q (w 0x11ec20d8b3b0876 0x224447389ef12d6 0x165c2ce8b2509a2 0x2324014863507f6) (w 0x22544b085cb0ba2 0x239c31a88c90052 0x1aac58c87748837 0x232604c8b36912b)) (q (w 0x315431a896181c6 0x317c071887513af 0x27be62a86350836 0x172c3518a4b0ed9) (w 0x24d410e85f1112a 0x38c029812f0bfa 0xba462f863518aa 0x51c47389ef03ae))) (q (q (w 0x38c173898d03ce 0x315431a841b18be 0x172c198876c93df 0x22562f88955112a) (w 0x1fba131c2630b2d 0x21d24aac7e10b96 0x18d420d8c5f01c6 0x185c2e94b1998aa)) (q (w 0x275c44a80530602 0xba40f389ef1632 0x317c071898d05ce 0x315431a88e70836) (w 0x37c4684147828e 0x106e49686d483cf 0x301a2e9c5450e79 0xfec5344617903a)))) (q (q (q (w 0x1b1c2eb86be903b 0x3be07780be8baf 0x1bc244ac0870235 0x204c66948d19a96) (w 0x1a22496c46f193a 0x12402086f102c6 0x11bc6678d6a93af 0x3274243869c93df)) (q (w 0x10842378d4d088a 0x29162aa8a4494d3 0x1cca58ccbd1042d 0x65259bc69d0116) (w 0x35c3a44c07818a 0x2c2a667c6dd0f16 0x17343ba4d4b839e 0x21143b04d978eca))) (q (q (w 0x1d943ba84871b33 0x169c3dd4d9d8ede 0x1b845738d248b4f 0x1fa42d3863c9a4b) (w 0x289c3c545a78f36 0x22c632463d8dba 0xede1db87729b43 0x1ca26d1c41b0ddd)) (q (w 0xa9c3f34bc7978e 0x1ee26d2c73d0ede 0x1baa6d3c75b10ba 0x1b54377868d130e) (w 0x15143f34da98dce 0x105c2d84dab8f32 0x1b745738640882f 0x2b9e1e883c68c83))))) (q (q (q (q (w 0x1a626d6c4870f35 0x1e52554c72f1552 0x1d726d7c6eb0092 0x22a645486b505f6) (w 0x2b140cb8b7d11ad 0x1b842e686f091af 0x36ce0d088f89b63 0x1e2a6dac0eb0211)) (q (w 0x9146854dad9b5a 0x1e642b287d89a17 0x11f4263847e9b6f 0x14dc66a853e898f) (w 0x1dbc2ac876a99ab 0x36ee00a88289b73 0x1b9a641cc830f29 0x1cfa6dec739012e))) (q (q (w 0x2c326dfc7290baa 0xec0ea4b0d827e 0x2afe55f87429b83 0x164a6e1c5cf0ee9) (w 0x173c349485590aa 0x27fc42a4dc58d56 0x35dc28085fb0bda 0xdec0148c55070e)) (q (w 0xdee289887318d6 0x21563e785cf0e9d 0x35da1bdc5bf06f5 0x17b426284cf09d2) (w 0x5546e144e998aa 0x1d822dfcdc51a1a 0x1fc24ffc76f07a2 0x202c1c3802908b2)))) (q (q (q (w 0x31544398c6b06ba 0x3486690874888b3 0x371e2f68ae70fd1 0x371c2e78ae70ead) (w 0x26a41e14ae78bda 0x21144398131028a 0x12043ab87451b8f 0x371c3ba4dc98076)) (q (w 0x12046e485cf0fd2 0x17f424f8ae70076 0x11641a8834f0bf6 0x1dd21bdcd2106f6) (w 0x274436785fd187e 0x21cc24085cf0fa2 0x34842fd8bb506f6 0x34844228bb4893f))) (q (q (w 0x53c2fe874495cf 0x1d444e886b515ce 0x21cc2fd8481093e 0x22a4198437b86f6) (w 0xe1c3f88028893f 0x1d5a3f8c87306ba 0x62c6344ae787a2 0x13a261fc18d030e)) (q (w 0x246c6bb44e98a02 0x31541c9847907c6 0x371e690887306f6 0x31ac6e385c307dd) (w 0x117c21d845d0052 0x34826e3cc55187e 0x17ec5da843b0a8a 0x16fe6e385fd0b7e)))))) (q (q (q (q (q (w 0x1a22642c13f1909 0xa26e3c6730b9e 0x34841c48615143a 0x31ac2df84cf1aee) (w 0x2ed26e4c87318aa 0x2ed26e4cdc90bf6 0x34841c485fb0fee 0xe1c28984589b97)) (q (w 0x21cc2df86150052 0x3724590445998d6 0x11646e5451398d6 0x31ac28983f906b6) (w 0x21cc62a8c3f0726 0x1164283847888b3 0x16fc30a8029088a 0x3714635837b10e6))) (q (q (w 0x1ad42e786ce8a27 0x29cc2e28a9e9b93 0x1436267880b0a1a 0xd7422c85c58fe2) (w 0x31ac62a85bf0a26 0x16fc1ae85c48a27 0x171622c8c6b18aa 0x31a42d4827f0b29)) (q (w 0x5f40048013017e 0x323c2868409107a 0x30fc62a8c6b099e 0x143622c85130b7e) (w 0x14dc223c1eb088d 0x16fc30a836d069e 0x21cc635845918aa 0x16a42e3436d8a1a)))) (q (q (q (w 0x16fc6358c690a36 0x26402980168a37 0xfc49e8dc68b53 0x3bc06047f18076) (w 0x3943f8811b010e 0x66c00d85a90786 0xea44c483b10a36 0x7ac223883d069e)) (q (w 0x17c41b685370812 0x144c62a85bf187e 0xdec22c847d018a 0x3962868d2110e6) (w 0x17142df84e90b8d 0xdec22c84790b1a 0x12a077cc6b10e6 0x20f455f81cf10de))) (q (q (w 0x17c407284c501de 0x16fc30a8029187e 0x21cc2898c6b18aa 0x3962868d771a42) (w 0x7ae00c815f0175 0x1fd41cd83470c85 0x110421e83d31a9a 0x2140f58dc7184e)) (q (w 0x21c04b83c301be 0x315c2f684250856 0x1854014846710aa 0xf8c23e85c50b7e) (w 0xdec22c847907f2 0xaec690887318d6 0x3bc2898abf057e 0x116462a80e50a7e))))) (q (q (q (q (w 0x34540aa8c7a81cb 0x1e5460e87d481df 0x25ec5ba8dbc83d7 0x10945ed8427084a) (w 0xdee18e846e86db 0x25021d4c1591351 0x111e6b5846f079e 0xb4401681dd0c25)) (q (w 0x90c4fe41dd9812 0x13a65b08459847a 0x1baa286c61f1aa5 0xc1463f45139272) (w 0x2f3c60c451b9a12 0x34242ff85128b1b 0x7843738bcf18be 0x1bac29386f08a27))) (q (q (w 0x2f3c37485130496 0x1b540c88b7a8a27 0xb8436c825f0c22 0x144c4198839048e) (w 0x1a341638bcf03ee 0xadc4f045138a36 0xc0c4fe451b8686 0x91c286851b0602)) (q (w 0x13a60c284e88a1b 0x163228dc1a10435 0x143431645a99116 0x2f42286c1310a26) (w 0x92c22c82e10c62 0xb1c0fb88331072 0x163662f858c8b7f 0x30dc2df85c59146)))) (q (q (q (w 0x3492309c50d09d2 0x2f2318c0c501c2 0x237c0848033126a 0x184c1258631020a) (w 0x144c372813100fe 0x13a42868c370b7e 0x29bc0278550820b 0x27f40e6803103ea)) (q (w 0x16fc098810508b2 0x41628684e9186e 0x13c22cc01907e1 0x30414280ba89d3) (w 0x25c265872e850b 0x15845f344cb894e 0x144e5e287328a1b 0x1a1a2a8c2ab0d65))) (q (q (w 0x154434545bf82ae 0x124c42286828aa3 0x198a309c1310bfe 0x19ca309c613041a) (w 0x182a309c61312de 0xa7c1518ad514c2 0x174413481468c63 0xfdc22b84348cc7)) (q (w 0xd945c38cba87ef 0x53c34a47f1899e 0x21ec3a248558d16 0x152414c8bf50076) (w 0x26ec395808b071a 0xdd4038487b8d2a 0x129c05280a30086 0x11bc6b5839d0a92))))))) (q (q (q (q (q (q (w 0x1be43af8767071a 0x12c0458c7708a6 0x1dcc34a838d10f6 0x26da021c9bb0e56) (w 0x15a426040718b02 0x2960a68d4c8147 0x79a1bac5cb0ee9 0x54c61386950016)) (q (w 0x13424086751afa 0x2d341e4487b8ec2 0x22cc006800f09fe 0x21ec23e838900a6) (w 0x1caa43dc7610076 0x14c025876b10de 0x13142678761071a 0xf7a43dc76310f6))) (q (q (w 0x1d12451c0531166 0x307c43d493d9b86 0x21ec071893c90f7 0x1daa43dcd971146) (w 0x21ec1c6804b1156 0x14c006800f1696 0x1d9451a877490f7 0x340078b4b1a4e)) (q (w 0x12b439548a3871a 0x1d8c43d86d90076 0x326a455c8a3183e 0x12e460e496f87c6) (w 0x347c3958097149e 0x307c3b188ab0ec2 0x1dac43d86d91146 0xec006800f1696)))) (q (q (q (w 0x21ee1808c2e8ec7 0x25b2279c30109e5 0x2a4a27bc4f70b86 0x1ac3b948a3890e) (w 0x26a649a812c9157 0x13ea4dbc45308dd 0xf4c6c544fb890e 0x8a401e807294c3)) (q (w 0x2d3620680ba953f 0x343a212c4430849 0x7cc29b4b6183ee 0x104c5a641f39522) (w 0x1a742e686aa969b 0x2dee29386c696eb 0x22a4025821d10e1 0xc5e1988317066a))) (q (q (w 0x1b3a438c5fd134d 0x2e1e2fe86b71196 0xb5418980d304c1 0x19ac0278217037e) (w 0x8dc11a82310096 0x1b045c3821d0456 0x21c42fd86c90d72 0x1b3c17885cf0d66)) (q (w 0x4ba118c5fd0d6e 0x85c0df893519ae 0x8dc025866b00a2 0x17ec364821d0456) (w 0x1b3c17885cf10e2 0x8c435685fd0d6e 0x8d61ae89ac8463 0x2152118c231170d))))) (q (q (q (q (w 0x55461382619322 0x1adc11882d58c5a 0x9f456b42318bfa 0xbdc1b1427d9582) (w 0x2a0c198848d07b2 0xa940aa8d6b08de 0x1b0421d845d0d16 0x17ec36486b90d5e)) (q (w 0x21c42fe86b70d9e 0xf4435d43638d66 0x12a5c3c6c91507 0xcd410e822b126a) (w 0x18b404e868b054a 0x1adc3648a7b086e 0x17ec35988710bfa 0x614146863294f7))) (q (q (w 0x1a2a319c413010a 0x25cc31980bf1646 0x5400983670012 0x17f435b86c914f6) (w 0xd8c40686b310e2 0xdac53d46338bf6 0x1aea1b1c3630c66 0x130436546338ab6)) (q (w 0x306253dc1a11696 0x309c3358abd162e 0x1ab258bc6b70d92 0xa9434589911b22) (w 0x8ac3598871066a 0x17f435b85fb0d92 0x18b40aa82609647 0x12c53d8b7a84c3)))) (q (q (q (w 0x1aec58b82611646 0x1b3c2fd86c90c66 0x1af443885fd0d6e 0x326c3564a7b86c6) (w 0x26b434583e31322 0xd8c35e86b306c2 0xb842c88402962f 0x20e40e980e31826)) (q (w 0x12c35686c715ae 0x336436f852705d2 0x2c5c613866b157a 0x17f435b86cf07a2) (w 0x8c435a86b310e2 0x17ec36483630d7a 0x100e53d86c50d76 0x18440258b230d75))) (q (q (w 0x1b3c13085270d8e 0xd8c35e82310d6a 0x1adc4388403002a 0x9862fd86c90bfa) (w 0x21445c8289116d 0x30405f816f0826 0x2413089ad0d16 0x17f4201835d0026)) (q (w 0x1af411886b50d66 0x17ec5c3416f86c6 0xb540b7843b08de 0x25320b7c5fd0d6e) (w 0x9862fe86b705aa 0x244406284d70d59 0x35342408b6d14d6 0xb5411886b50d66)))))) (q (q (q (w 0x1af40b785fd0d6e 0x2a0c0b78261140e 0x253a0b7c5fb0d92 0xc5a118c21d0456) (w 0x17f4130c6b70bf6 0xc5e438816f053a 0xc5c61380531211 0x14c69543178bfa)) (q (w 0x5bc3618cc9035e 0x51c30386c686c7 0xd8c141827b03a6 0x5bc2fd86c9062e) (w 0x288c345431790e2 0x237c15d80c50d66 0x98215dc87102de 0x18b4438816f053a))) (q (q (w 0x34aa130c5fd062e 0x6bc359868b1b82 0xaec1308cc90582 0x1b0c18b86ad0c5a) (w 0x986438816f0bfa 0x5bc14e82d50669 0x12c2fe86b70456 0x17ec364887104c2)) (w 0x21c44e6816e84c3 0x9842fe86b71152 0x5be2fe86b705aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098314),(14,7969898751338826875028),(17,72845750544066088493457553),(20,1753174),(23,1058452027854938175),(27,544755279439118145865691332752),(28,15906078861),(33,74962071650596351377932319),(37,11677450286),(46,16241279009),(49,66498631664601462463430801),(53,66526292607008),(56,119861197004915),(57,18278913346430690420807794767205490702),(58,106115422740637),(59,18943588250980033960444703679491620898),(60,34456821090472030252523530),(61,247616118444883924500303011850),(62,725115278295760944),(68,123615100178952994213257226),(70,117658348617751),(81,563013180642017327),(82,50582903824401),(83,2914864812663609966614),(84,8929093428119875035250),(85,537328847096122237376208683148),(94,564567458592767445992035500180),(102,50033282474013),(108,14942272563558670942235),(109,2434136759790973803798492227059736),(114,16711630971),(119,8043645209530602577953),(120,133605495619799),(123,247715023881977881),(125,62871116281940435107168392),(126,71031291772808704465240096),(130,6899870500373311791134),(131,36558171682005433899783182154179158156),(138,604188189532360959080641560635),(139,279240771163602958),(140,7084333437505344110614),(141,279240221072211982),(144,986399379404029984),(145,127008760971415),(153,864778000343957537),(163,15704932475),(165,105561438035999),(183,16711385116),(184,131957099806782),(190,1121523315976298665),(191,20771479608894411059501318760839897102),(192,14905419600110310195234),(202,2914864812663677116442),(204,1324114368627277863),(213,788217906391629969),(216,292766415130460189),(226,8855491099955487432747),(227,127558852731055),(228,562985691509096480),(229,995364245313847356),(234,2287643980713756401678),(236,8633913992795529773222),(237,1085496717511073962),(238,20272877118744098060168285864786772008),(239,67077793103919),(240,127005405601937),(241,309521886523369747656193867807),(242,8929057396574412693618),(243,986375740105891990),(245,8855473044873370271758),(247,129206173704365),(248,8855495625550381531290),(249,8855495625549374685325),(254,34760712756848120325087279),(262,12550668351),(263,792729753094504593),(265,792729753094307879),(273,68726859587646),(275,1094498968896454834),(280,6272532558335103713329),(282,109407245885465),(284,2271877479334687806636249575604240),(295,1085492866602901649),(297,1085473624813813929),(300,8855301948225745174700),(305,9150679556779517911218),(307,1094506661450473502),(311,355810211166109718),(314,2312442301262406305528384630046738),(316,4612235508163488981045),(318,71031476294353117611524250),(321,102816753819818),(322,7969808679346279465096),(325,136355885252797),(327,133051645313087),(336,698125016478736434),(340,4612230989720387510304),(348,37887480728195765903539943364824760456),(353,133057081131072),(354,96218677321873),(356,37178933357983199677308966),(357,14430052505),(360,549472143847866410),(361,1080969473349263407),(362,105563585781793),(363,549471593488007194),(375,131951999197214),(382,968389379344294041),(383,563012080056377361),(393,562985691509047338),(396,563016481592983602),(397,516155),(398,16107307089),(399,2914878331708829286417),(402,4058499894839557218318),(405,788217356501598353),(406,562982392370028573),(422,14794739153262386675778),(425,508942495175229478),(428,864778000343892001),(431,47834058006550),(438,1035914781620101202),(442,105561371533376),(443,1094495120404390089),(445,131951059730464),(449,87421241901089),(451,1035930177131700295),(453,247615514129579598823826194466),(454,12885426239),(455,8854788471889406058528),(456,12175328519691929477130),(458,133601266884638),(464,1080949679992610849),(465,129207784546474),(468,986375740105891982),(471,1080990361922691111),(473,1094504467595583690),(474,36876333089811752148008986),(475,1116998271308333089),(481,102265185591326),(482,495439944778072078),(483,495439944778039310),(484,495439394686681102),(490,4169428079254035619857),(491,517946946456313882),(494,72845344589573134576918664),(495,105561304449088),(496,131957033410763),(498,797172872199495712),(500,284756435575738609520355852314),(502,1044962121573015718),(503,133606435258599),(504,53199119357155448965939336),(505,130306826453197),(507,1094492921246458006),(511,1089999767382704282),(514,127008761258150),(515,133057081180274),(516,1058470170803519662),(517,73145325262422739022897194),(520,74957828543627195104747552),(522,36574175502955779451183151),(523,136355885293748),(524,9150562451642387767445),(525,864777997994369054),(530,66526292623430),(531,48384350765078),(532,15503999081),(533,47834259308566),(534,14563532854),(535,601675433157490283340068479014),(536,601675433157490283340068479023),(543,562985691508981786),(547,123315045737118949758746656),(550,15052993573043099418649),(552,73146874838493114969554976),(556,53199119357155449502834830),(559,1121521666105114777),(560,508954591950536729),(561,355825057190502431),(562,86865781112865),(565,63229301317694),(566,83568118734896),(567,5906235424),(568,549489187821797402),(581,4612167953620597448730),(588,1053962169773678616),(589,128657491189814),(590,508957340729876505),(591,6862891392700112109600),(592,11812593707),(593,1116978479159238688),(594,66526628143177),(595,279240771163602966),(596,68725584298016),(597,128654740144299),(598,391843406298734606),(599,1099011915513651410),(600,3210012709596625575950),(601,2914833287466285522966),(602,842269349196808334),(603,117570471175457090184601610),(605,2398355969803246813198),(606,72544035390781975953793066),(607,2914878323462559227926),(608,68727195156542),(609,396364600662482969),(611,1089991520709853338),(612,549916578125628597215060713394414268252194),(613,5313054140482940297242),(614,194621209395299),(616,15705358563),(617,16242229475),(618,16242262243),(619,391843406298734618),(621,1022384193407967282),(627,123617277192009961460531234),(628,53199193202680189032800401),(629,33248374904214966652682271),(630,3837386685927263756335),(631,4464503913093844484121),(632,48383813484561),(633,1094480824873951402),(634,9150548933144977547322),(635,1080990919330308294),(637,563008783400976463),(643,116004383023174),(644,968380033428299918),(645,13282160193960348811304),(646,8633886968998272032847),(649,981886976972283931),(651,136355683147854),(652,1117024664621465800),(653,127005338452110),(654,1117020816129196200),(655,1117024664621220008),(658,1085492868750647441),(659,68727060914238),(660,563012083009732682),(662,1121523314097250473),(665,1117024664621293736),(668,1062978719843836079),(670,8670987648569556943002),(672,15705055343),(674,62128313196576),(676,30238650343438),(678,1085496717980688557),(680,702645112874147868),(681,72541305245642967606820926),(682,131957301805228),(693,122105640351707897185026094),(695,37783396492999086425473112),(697,36876406858759353684918304),(698,136349643120727),(699,136353804386393),(701,7718420539),(709,15503999119),(710,128653464551454),(720,7382851643),(721,8855495625551522644155),(722,121503618818080),(723,1080992568060117006),(724,131951999533086),(726,599200157689443801897040732191),(727,136355885498548),(728,136355885252788),(729,16644964417),(730,8928926759743652298780),(731,136355146301551),(735,1116971880478679073),(736,117657945448526),(738,131957100101662),(744,16242262139),(745,1080912294382583840),(747,1053962170042114076),(752,37783470180869797893832736),(754,131957100691567),(759,2398355985747641892881),(761,72846451628415734097707150),(763,11678195775),(764,15704490095),(769,1751936541212688394),(770,66528238559257),(772,1823994135250616330),(773,14315123789751604543522),(774,15089887040847405711394),(775,1116978479696125980),(776,1058448728514674833),(777,477888381105830866381948821520),(778,133605361385687),(779,26296424225115143525359631),(780,1012668200547315341821214998546),(781,105563586011200),(783,869298644481982494),(784,4464404833902378016800),(785,127008761372847),(786,8412701696994047139994),(787,963869287847886934),(788,136354072559709),(789,133056611369071),(790,105563720744993),(792,528136512374640449199211136474513553014818),(793,85769491177500),(794,15705260155),(795,981890277789138976),(796,86871082803233),(797,14942425704639981224002),(798,8043492053605348393022),(799,15052993570294320398402),(800,981871589849301022),(801,149741855744620889021833260342896732192834),(802,563012081667235887),(804,3187027),(805,563016481593065532),(806,8523287566047618203704),(807,355818457503318033),(808,396364600662482975),(811,87971601793169),(813,1116978473857392668),(814,1085494518957662409),(815,7121168376112922632222),(816,7121294485151041167390),(817,128655411290235),(818,102158438020457321854566470),(819,2454431560583041301546289728946210),(823,95667175809040),(829,66499000662499239999717418),(845,16242131067),(873,1040418382992457758),(879,3210089283434741751825),(889,74962256293718159898493070),(894,7969822193993452273812),(902,1892581),(903,85767141990461),(905,12483543103),(908,136354006221005),(910,1117020815256895700),(911,12685099187),(912,131953073193023),(920,119852673450016),(933,963872582959571002),(945,1094503914953367616),(948,864790096045736000),(974,4464404830053214715921),(975,8928737589863846764570),(976,73448811145479500027363354),(979,1117024663345430617),(1007,73451099037210425460940954),(1016,1094503917571203273),(1017,1094502817254269082),(1018,495439944778072134),(1019,62127709175878),(1020,16108011631),(1021,125359158403281),(1022,127008090284185),(1023,131956831797359),(1024,508932599234945041),(1025,292764765259038737),(1026,4058747620858488348719),(1027,1117024659184681049),(1028,544999333566095415),(1029,1094503917638443206),(1030,14497276047),(1031,127008023134361),(1032,1026940026482163865),(1033,68724845707293),(1034,12886327359),(1035,1085463728873414798),(1036,68725382848541),(1037,1080990364070625361),(1038,1094501717742641302),(1039,544971292731129894),(1040,1058458625931321514),(1041,74962256293719262832951494),(1042,1094495670428688586),(1043,1058470171877400746),(1044,1058448728514674830),(1045,463901001410535466),(1046,1012672734756945604835501465632),(1047,12483674158),(1048,66528238821432),(1049,8670739917045080899614),(1050,544999334170386519),(1051,86871082655759),(1052,129205167063215),(1053,968376734893449369),(1054,1121521663957368985),(1055,128657491705979),(1056,508942495712141337),(1057,698092029250625550),(1058,62128581632032),(1059,9150634525731381903510),(1060,1294399),(1061,127558852591791),(1062,4611978786491987329072),(1063,1117026313418776754),(1064,963800558974787610),(1065,4612194960922563051549),(1066,864776900562919448),(1067,4464621031426389229606),(1068,8389509179),(1069,2914864804417272725521),(1070,409860003831472150),(1071,12483764403),(1072,562985691509096479),(1073,58337607564902926847828110),(1074,851266649557827642),(1075,1026926830329102489),(1076,968361891486441614),(1077,1116976280136024096),(1078,1116976280136015904),(1079,3800470679781707800623),(1081,14631256187),(1082,1053945129088696474),(1083,869297544366366874),(1084,1040418383730794526),(1085,1094480824873951386),(1086,3210089283435748392991),(1087,136353803870262),(1088,4169243410226689130510),(1089,1026926829993599151),(1090,14315123807345938333762),(1091,1080993118353195051),(1092,98967590600828),(1093,131951999442974),(1094,105560700477504),(1095,131954281144384),(1096,16309330098),(1097,986391133402873998),(1098,680077630673993742),(1099,1062978718233223343),(1100,4868169537454203083427150177714190),(1101,1085494517078286505),(1102,133055538471123),(1103,14832607381),(1104,16107036779),(1105,563016479982411856),(1106,126454441304094),(1107,128653464559646),(1108,102265050898493),(1109,9150449799522517778464),(1110,869297544366383261),(1111,1053928081825734717),(1112,105560565874735),(1113,105564794118208),(1114,1080969473886371887),(1116,116560246309013),(1117,15369650290),(1118,495439394686246926),(1119,15435948079),(1120,131957100232815),(1121,1058452027854921882),(1122,72846304000435343800713352),(1123,127005405601934),(1124,96217939001497),(1125,562985691509030944),(1126,136351858401432),(1127,7121285482350571135129),(1128,711647914283884559),(1129,968361341596418201),(1130,136352328261805),(1131,1035947769317416999),(1132,563012083009683516),(1133,1089974476467544234),(1134,65289669010057027776749704),(1136,6309281903255692296206),(1137,842260552030011537),(1138,869282149592932502),(1139,15704481846),(1140,1116979576859156510),(1141,102816283836477),(1142,1058470171877269679),(1143,119852673646624),(1144,9150639008432972570679),(1145,1121529912576630937),(1146,247725470450499606),(1147,47834124779545),(1148,1053944579131490446),(1149,1117012564557037600),(1150,986400482137440410),(1151,797172872333721632),(1152,806178421918326806),(1153,571996609764109536384212213782),(1154,1116976274834137143),(1155,222108463186019),(1157,62871706577752443885592712),(1158,105563720646689),(1159,463901551636135983),(1161,837756402579128347),(1162,544999332492271641),(1163,1058472916629209118),(1164,68725382578205),(1165,463919145969926223),(1166,463901001410535438),(1167,544971292731113504),(1168,864777994169081871),(1169,47833453633558),(1170,96216797241383),(1171,8929021365024385925136),(1172,1058448728581857422),(1173,517946396499173414),(1174,963856092365455392),(1175,34156212967058508525740046),(1176,1089970077414260850),(1177,68725584314442),(1178,11812593815),(1179,96218677321870),(1180,67077793439806),(1181,73144218453276366022639641),(1182,105565599522880),(1183,8043618111508726407190),(1184,15053106169082238533698),(1185,837768498281513018),(1186,86865042857999),(1187,96218006151318),(1188,96218006151321),(1189,120409073909919),(1190,14563278880),(1192,15704383535),(1193,134698295427128),(1194,136355146326136),(1195,102266258841655),(1196,1094495120404332698),(1197,7084252354570109820987),(1198,544999334170386488),(1199,14430126247),(1200,986391134476689561),(1201,118211594494102),(1202,8855301946026721869968),(1203,8080646800015419990166),(1204,4612235524110098907218),(1205,120410617782426),(1206,9150666051479267909830),(1207,950307354829053983),(1208,116004383023126),(1209,6124958605745427300401),(1210,869297544030929050),(1211,517963990832963606),(1212,508965587939606588),(1213,396364601467789343),(1214,1094495120471548054),(1215,1026938926232289433),(1216,463918595878543382),(1217,1094498968963555482),(1218,11678236735),(1219,544997684231462937),(1220,1085496717980950733),(1221,127007620407462),(1222,986391685037965471),(1223,963857186910830642),(1224,10671562897),(1225,136349642924089),(1226,127008090284182),(1227,864790096045735999),(1228,4612167953620597465117),(1229,864774697177841687),(1230,2914864804417272758289),(1231,544997684231471129),(1232,8412683687543608795336),(1233,133605160050901),(1234,788217356233130129),(1235,105563585765404),(1236,792729752423358606),(1237,563012081935450129),(1238,47833453879321),(1239,103915862737067),(1240,16241893555),(1241,914291202865094670),(1242,4612235521357628448813),(1243,66525822451737),(1244,8412683683694915084441),(1245,136352327991353),(1246,133053457711258),(1247,4612231017210124361753),(1248,7084261340878643396634),(1249,66525755678752),(1250,136905438937200),(1251,1117024659184517152),(1252,48382739742737),(1253,73450656103665879947215002),(1255,2914864803867114258449),(1256,1026942225773822109),(1257,463919145969770518),(1258,896276805966422114),(1259,7121168360166916481039),(1260,8928737577771030937632),(1261,127008761258153),(1262,6789122479188201341073),(1263,1053947874175623199),(1264,56523923687580202316316702),(1265,4464621008333423632416),(1266,128104850071694),(1267,15571149026),(1268,544999332425162777),(1269,896282853884354658),(1270,120407261962397),(1271,85771571363872),(1272,292768064666533913),(1273,981890282352754721),(1274,990912328102273183),(1275,105563317993505),(1276,16108044399),(1277,91819959640206),(1278,810742502202261534),(1279,131954280898624),(1280,360331405596942367),(1281,109412078534798),(1282,562999985160208413),(1283,14497276114),(1284,2287607951916737445905),(1285,8043649713130699931790),(1286,35738154893343),(1287,4464404833902377828377),(1288,8375664084311025746090),(1289,1058466873409683661),(1290,10738720922),(1291,118208238706833),(1292,15436619887),(1293,50033081294880),(1294,508963388580814922),(1295,463919145969901590),(1296,6309430548432681295910),(1298,8634098642579275219111),(1299,563010432668254239),(1300,12886327342),(1301,1117026313418997970),(1302,102815075917981),(1303,8854941606369753817102),(1304,109407246106646),(1305,7564079388915934544008),(1306,68726859456574),(1307,869282149525799054),(1308,1302582),(1309,65289927295978364233457804),(1310,1058448728514625695),(1311,133053859905648),(1312,1062978719844090065),(1313,14026506328),(1314,8855495625552462184620),(1315,134704604553426),(1316,67075511402543),(1317,292764215570333721),(1318,252231819058208790),(1319,48384350666774),(1320,563017031415726109),(1321,48383880978464),(1322,68725584363552),(1323,810742502202261567),(1324,549489738181656602),(1325,391843957598208031),(1326,508942496047685664),(1327,544759208448090440205664985228),(1328,48383813427217),(1329,128657491189838),(1330,9150395803062139101241),(1331,47833453682713),(1332,981868287489605664),(1333,115459191160925),(1334,1080993118353596618),(1335,132503701938349),(1336,127008090284191),(1337,8966198612941531087050),(1338,67077793243198),(1339,1117024664621359281),(1340,16107036719),(1342,1116971876787626000),(1343,118208238706830),(1344,87971601694743),(1345,85769490931740),(1346,698105774689484831),(1347,544971293200973849),(1348,118211594076303),(1349,648586523444854831),(1350,1040450824424702118),(1351,131956831371326),(1352,111611974123661),(1353,66526628208720),(1354,1058470170803527855),(1355,614091710584585833374241325254),(1356,74962366992199753001500882),(1357,118761685434439),(1358,1121521666105204940),(1359,2231312664359215134748017422491665),(1360,442398),(1361,16106790966),(1362,914292853676105807),(1363,1089974476467503274),(1364,5608319148050912501792),(1365,86871888093212),(1366,128655746261056),(1367,292764215570325529),(1368,1058449279075893421),(1369,8412701700842472407194),(1370,8375664079363223412878),(1371,118208171557006),(1372,50583373611033),(1373,127008761053359),(1374,4169256928723025002513),(1375,12483256374),(1376,1058448728716075162),(1377,45943756446828684319776800),(1378,126458467934310),(1379,136352327385145),(1380,15704383542),(1381,87971601784974),(1382,869298643206905910),(1383,15089733922307694649371),(1384,67626139844688),(1385,4612230989720588820512),(1386,117269494144196338226946082),(1387,1058449279075868826),(1388,14942272563556993196059),(1389,122105197422654854925770786),(1390,119856431865872),(1391,851283146058317978),(1392,66498484158208914712928410),(1393,1094503917571096746),(1394,102816485294234),(1395,1080966170586767418),(1396,72542633429225173632286752),(1397,869290946491195534),(1398,869293696008462390),(1399,986394433816969373),(1400,8966176092744169758924),(1401,1121529913046163637),(1402,1117026313419038930),(1403,9150296665039216836638),(1404,4611978784841914384401),(1405,133606770761839),(1406,2398355969803313881102),(1407,102266326605887),(1408,1085463728604979342),(1409,103915594293418),(1410,128657491091546),(1411,1040428282691272873),(1412,1085496717980590253),(1413,11812593834),(1414,391856601444900889),(1415,869296444452053046),(1416,86871888756769),(1417,96768768688143),(1418,118761685827751),(1420,8855495625549576224910),(1421,103915594293407),(1422,864795044317896860),(1423,14831779872),(1424,133605831098554),(1426,1094498968963571890),(1427,1094498968963571898),(1428,96768768680081),(1429,644048833722179610),(1430,1035907082286850064),(1431,65289668897444495090720913),(1432,118208238706842),(1433,1089977225246490778),(1434,12952928334),(1435,981868287690530839),(1436,614076597093131538623662129304),(1437,601708682971479263127449272524),(1438,1116998273120755879),(1439,14430126223),(1440,864770299466874912),(1441,128107534688406),(1442,711631420401696798),(1443,869297543829495962),(1444,121510666354899),(1445,1094503917571063974),(1446,7859263322892843270280),(1447,1094503917638443174),(1448,62128581246993),(1449,1117012564556595289),(1450,981886983952359454),(1451,106115422871725),(1452,118209245347999),(1453,128657559011482),(1454,118209245339802),(1455,986406528444915871),(1456,1080990362593902639),(1457,968376735967207581),(1458,986391685037899935),(1459,118210855952538),(1460,67077390450735),(1461,68726657892399),(1462,14631010397),(1463,9150675033934543708216),(1464,4612231017210057252889),(1465,6309281904905026920462),(1466,119856968982552),(1467,53199082463666751791022216),(1468,6789163015433742418073),(1469,8633778856765000499228),(1470,8255135798),(1471,990912328639144093),(1472,1117024664621359272),(1473,66497856833787026402918545),(1474,563016479982411808),(1475,131951864979484),(1476,10737934390),(1477,65288783476248604570755208),(1478,601709891897330404602477609114),(1479,2535548816574497813508442351271970),(1480,986406530055569587),(1481,4058576456583313965070),(1482,508942495779250208),(1483,85770228736031),(1484,1117026313418735794),(1485,120406858768467),(1486,9664692305),(1487,85771571306524),(1488,4612231017210392829981),(1489,50583441113151),(1490,15772459226),(1491,126452159406151),(1492,864776894657339417),(1493,9150666051479267508390),(1494,1117019159747502185),(1495,1080993118353195178),(1496,48382135762973),(1497,1116991675178483832),(1498,131953878589552),(1499,1026926830597660840),(1500,8412701705241055862938),(1501,124806650757288),(1502,1090003059340124272),(1503,74959230532233083786559518),(1504,88518270091343),(1505,8966144560948835467414),(1507,1116998273186873401),(1508,990912328102273181),(1509,1099011914909573335),(1510,563012081130143773),(1511,10603716638),(1512,1080993118353236138),(1513,119305199403062),(1514,58336500530546331412299806),(1515,1040437628540108969),(1516,55617266144289887205113992),(1517,1035914781552861214),(1518,8671010152272834715817),(1519,74961776444147676075679774),(1520,87971131285528),(1521,6641602578040793268257),(1522,16174530623),(1523,1053941280395296874),(1524,98967590600782),(1525,126449072070695),(1526,12482764847),(1527,517963990765592601),(1528,1089950282311655439),(1529,7969822193993922060424),(1530,517946396499173398),(1531,9150449837458353037343),(1532,85772108693537),(1533,6174736464),(1534,1089957978893377550),(1535,1035926881885814886),(1536,869293696008462448),(1537,4058639521273291726862),(1538,3800421135787424604191),(1539,5718846481308538109983),(1540,549472143847866394),(1541,36573806464468972835561497),(1542,8966176086146227331247),(1543,279240771163570190),(1544,292766964819157017),(1546,4422090236999097585002861508591761),(1547,1040450275608232111),(1548,8188182590),(1549,639039),(1550,463918595744325646),(1551,133605361377423),(1552,96768768680078),(1553,8855419042361449373723),(1554,66800826302568819349110920),(1555,105563586428961),(1556,131957099815024),(1557,67077591801903),(1558,544992735355478071),(1560,131956026073200),(1561,132506654728337),(1562,720663361889706129),(1564,544983388365709337),(1565,563012081935835198),(1566,136344676868153),(1567,15369453691),(1568,128657491050589),(1569,864793391291850816),(1570,1026919682966642856),(1571,837755296490463263),(1572,4464575984433388511263),(1573,8633945525140551712796),(1574,544992185599778838),(1575,837756396002205711),(1576,1117021365079072888),(1577,1053968771272630374),(1578,15704998011),(1579,12483256427),(1580,1117012018962522312),(1581,86871888592929),(1582,128655343706166),(1583,128653464657950),(1584,1080963428250927248),(1585,1080943080641011759),(1586,355810211233259542),(1587,1089973375009251358),(1589,16241868923),(1590,86871082909729),(1591,119856432111632),(1592,71032804604058107328569498),(1593,1080969473886650401),(1594,66526628208672),(1596,86871619674145),(1598,6641625096038660710431),(1599,86871888822305),(1600,2914864813214439653390),(1601,1080990361923018823),(1602,4538290898733994598425),(1603,136349643120718),(1604,981883686357368922),(1605,1116994972370542650),(1606,95665699823678),(1608,136349643407449),(1609,136349911810141),(1610,10469744718),(1611,8633859946850014077069),(1612,131951865233501),(1614,117657945735257),(1615,10603716663),(1616,86871620321313),(1617,1035911484024758359),(1618,981863889644150799),(1619,4058531420036948869134),(1620,981870490338172944),(1621,995357645357703193),(1622,7121285486748886106257),(1623,869295894763380881),(1624,544997683157917728),(1625,8043649714780571410522),(1626,1049405239469809719),(1627,563012081935835168),(1628,1117012018358452376),(1630,7121285486749087408273),(1631,119859250683982),(1632,66498041368780108440174737),(1633,1058448728514699406),(1634,106113073545240),(1635,810742502201974899),(1636,810742502202245148),(1637,117655999504470),(1638,7121285486749087408281),(1639,981886983951990811),(1640,1080981568514555993),(1641,963856092365529116),(1642,1058470170803470504),(1644,3800421136337515962385),(1645,563017031415767069),(1646,1053921486031511568),(1647,128652525133840),(1648,837748703783444496),(1649,981886983012835344),(1650,711654511353274393),(1651,9150454359204419666040),(1652,8929093430319905046642),(1653,508956787819651089),(1654,62871263855890825760309384),(1655,128658296504431),(1656,15436054639),(1657,117656066662489),(1658,1053968767111782428),(1659,131949650665584),(1660,136347697217651),(1661,68177304944672),(1662,680086977596620831),(1663,15705358447),(1664,9150548929847785488473),(1665,1117010367815032890),(1666,211686776753012750),(1667,508963388580814862),(1668,105563720712225),(1669,1085492866602901679),(1670,864793393237540897),(1671,1080990366084055102),(1672,115458788237401),(1673,56825306493165181198278796),(1674,981890284366291008),(1675,105563720106017),(1676,1035933478015516705),(1677,1053968769527701568),(1678,126456320352314),(1679,1035945574924869696),(1680,12483256398),(1681,83572547919905),(1683,126456723005504),(1684,4464404825654161514513),(1686,684626314170916880),(1687,725141666776154159),(1688,65289853522512868277403784),(1689,4243016880121228550169),(1690,8080367507011749019670),(1691,508957340729597977),(1692,4243142982560129671193),(1693,4464630027627574779929),(1694,65289816399338940839149704),(1695,87971601793177),(1696,133051108515864),(1697,945841693990256672),(1698,131957099716687),(1699,74960263297668294092652576),(1700,594275901996660088556036481046),(1701,129204428857517),(1702,6174670880),(1703,1080969472007086127),(1704,4612230989720387510303),(1705,869298093518168209),(1706,981890277923102751),(1707,105562780581921),(1708,981890281547448353),(1709,1053921484755968033),(1710,981890282486972449),(1711,1053947876525031457),(1712,1116928445675601952),(1713,1080983767939809310),(1714,8188182587),(1715,292764765259030545),(1716,1053947876122378273),(1717,6174736416),(1718,8486213898727913283599),(1719,65891069400000754707030048),(1720,5756032738067560767504),(1721,8707894651362940936298),(1722,68727060881467),(1723,126456320450662),(1724,247715023680618510),(1725,1053929733710757912),(1726,50582836740113),(1727,119857237065760),(1728,869290946491326606),(1729,119857237131296),(1730,71032915140390866218377371),(1731,10671570977),(1732,516127),(1734,117655864999968),(1735,851283145722814619),(1737,127008761258159),(1738,4538444013425616412704),(1739,119859653337152),(1740,864753257036644384),(1741,87419496103952),(1742,1080983770221772832),(1743,7895891078868353277984),(1744,2914833287466285522969),(1745,1116998271307816990),(1746,1117024661869035577),(1747,74961444434258649732603926),(1748,9150666050924948160542),(1749,1117024657037000736),(1750,14630494286),(1751,1080950779504091151),(1752,119857371635742),(1753,1053969318881386638),(1754,544759510679549847462653173908),(1755,136354877866095),(1756,1080990367291924544),(1757,1058455326389821582),(1758,1035914782559625239),(1759,133053390217270),(1761,105561371181115),(1762,102264782938136),(1763,102264246067216),(1764,102265051373596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571237 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2592130cd7d0cd5 0x281c01442bb830a 0x8642be84f8862f 0x20c21b1c1a10b16) (w 0x1b342ff86b70cb6 0x178c6b5440382de 0x100c4d3865b0662 0x1b3c0b786cd0886)) (q (w 0x100e2ff86b705aa 0x199c31f882d085d 0x1aec36283990aca 0xb2c1fb899506b6) (w 0x183c227844b013a 0x1abc36086c30876 0xe660b786cd0d72 0x35aa209caf5140d))) (q (q (w 0x1acc4d3865b0732 0x1adc16a82f705f2 0x104c1fd8b6d0bfe 0x1b3c201802902de) (w 0xe644d383308733 0x196c2ff86b705aa 0xe660b785ff0d6e 0x48a201c16f0cb5)) (q (w 0x7a45bb41238022 0x8dc118866b00ca 0xcc41978131043a 0x1b24201800d000e) (w 0x13c35842318732 0x25cc11b822b0cd6 0xe643648231065e 0x267c34542318806)))) (q (q (q (w 0x196c19a45e38aa2 0x181e0b7832705aa 0x199e2c581a10de5 0x88e41482230d8d) (w 0x97c35e8a5b0d59 0x88c2ca880d00a6 0x16f40c8859d0876 0x1b14281842f12ba)) (q (w 0x1b3c45486330cce 0x5bc36686b30cb6 0x269c11883990d92 0x10c43594223864e) (w 0x269c111804b0aba 0xe643648503064e 0x2eaa118c16f0d9a 0x213a0dcc4f90372))) (q (q (w 0x16520dcc1b9167a 0x2fc04288b9051a 0x265435e84ef0d16 0x54411896d06a2) (w 0x1b343618191000e 0x48c0dc86b3134e 0xe6419382310d8a 0x34bc060443182de)) (q (w 0x16f421d84490d16 0x241b585010d7a 0x6e421884ff09f2 0x8c436281230cb6) (w 0xc9c4d382230096 0xe64364816f0d9a 0xb7c5c687de8373 0x2e645d786bf04d6))))) (q (q (q (q (w 0x1af40c281831146 0x541b583691756 0x2e1c36786cd0d86 0x21f2111c39902de) (w 0x4bc69e86ad0262 0x13bc23b86bb0d16 0x29cc51583fd0d7a 0xd3c1a88b430322)) (q (w 0x88c411896d09fe 0x1b3436185270d8e 0x48c2c586cf0d92 0xe6433386b10642) (w 0x88e4f386b302de 0x25c3458a370d59 0x1b342218a4f135a 0x1afa118c16f0d66))) (q (q (w 0xfec35d84319876 0x8c4224c0290826 0x1b240dc86b70d9e 0x4c1ae816f0732) (w 0x36043584231801e 0x8c44248321025a 0x1acc00a8013001e 0x3602118c1b90d6e)) (q (w 0x1ad4358820d00a6 0x1acc18d88490642 0x1b3404e85e28d5f 0x1aea2f1c6c902de) (w 0x5bc3668443143e 0x1bcc2f180288de7 0x2fea2f1c017010e 0x307c379c43b16da)))) (q (q (q (w 0x178c0058b87086e 0xe6411186c50462 0x1b2449c86c48bc7 0x2b442ee88349047) (w 0x110c36486c51046 0x2a0c2eec16f0d9a 0x1b2435785e30d7a 0x6e435b86cf0732)) (q (w 0xbc36345e38446 0x1ad41b086b110ae 0x177418d8c1b0642 0x5bc35986c90d9a) (w 0x1bca017c6c50d9e 0xa4209843707f6 0x6440088a83005e 0x5bc11182310bc6))) (q (q (w 0x6e435b83990d92 0x1abc2ee8448805f 0x240038a8309fe 0x6e435b86cf005e) (w 0xbe0b783990d92 0x1abc21c83fb0861 0x1b120dcc6bb000a 0x6e40b786cd13d6)) (q (w 0x147a0dcc02f098a 0x13f20ddc3850376 0x88e0b781bb0012 0x181a0dcc1b90d9d) (w 0x1adc4d3800312e6 0x1c36482230372 0xfec52a86be8373 0xb5421b84390876)))))) (q (q (q (q (q (w 0x1adc3678009000a 0x1b3a002c1b90bfe 0x196c35b86af0bba 0x13f436285030b7a) (w 0x242b68a830376 0x1b3435e8443000e 0x2c044f741b982de 0x5bc36686bd0886)) (q (w 0x1ac443786ba8447 0x1af400186b30446 0x1b242ff86b705aa 0xbc26280050372) (w 0x19343624223800e 0x17fc35b84030446 0x1c22181b90d92 0x1435e86cd0012))) (q (q (w 0x185c256400582de 0x10ec56841b9866a 0x1afc41284810c2a 0x15442de42238b9a) (w 0x1b0c30a843b1022 0x88c1c9816f0d9a 0x1b1428185cd0d7e 0x1774014816f0d9a)) (q (w 0x1aec1e8802f099e 0x1aec2ad8c190ada 0x1ada111c6cf16f6 0x2aaa118c16f0cb6) (w 0x8c41c2c20d02c2 0x1ad40b786cd0aa2 0xe1435a42318636 0xe664d383858636)))) (q (q (q (w 0x267c35781a10d89 0x269c35983210d62 0x1b3411883990d16 0x1ada111c22302de) (w 0x88c36485ff05aa 0x196c2dd86cc8463 0x1b242ff86b702de 0x10c62cb859d0446)) (q (w 0xc5e21d8443062d 0x11260b786cd0862 0x5bc32d89a7093d 0x88c36485ff0d6e) (w 0x2db42e68a5889ff 0x1af22eec6cf0d7e 0x38c1fd86ad0372 0x196c35989a70bba))) (q (q (w 0x1b242ff86b702de 0x17761f180c50446 0x1126118844909fe 0x269c19888eb093d) (w 0x17fc35b816f0cb6 0x112411882230d92 0x34441188d428893 0x1b3401784490b22)) (q (w 0x72435a44ff82de 0x1ab46b58b6d01c6 0x1b3c27f80c509ae 0x17fc35b865b0d66) (w 0x11242c88d110462 0x1b3411186c9005e 0x93c03644ff82de 0x38c1e58b9f02da))))) (q (q (q (q (w 0x127c529881104d2 0xdac35d84d10726 0x2db45358479167e 0x144d386c30902) (w 0x8c42ff86b70cb6 0x1b3411186c91a22 0xa421c843502de 0xbc224859109fe)) (q (w 0x11242c88d111ad6 0x5bc01786cd0462 0x1acc4d38900800b 0x17fc35b816f0cb6) (w 0x1404382230d92 0xb8c2ee8430805f 0x17fc35b82e91152 0xcc401782230d92))) (q (q (w 0x1adc0b7865b134e 0xbe11186c90bfe 0x110c307809d0051 0x1b340028231005e) (w 0x1244321400582de 0x149c3568a271a9a 0x1b041c285090d9e 0xcd2017c3d10d72)) (q (w 0x1ac410c821d134e 0xbc35b8403172a 0x3062017c6bb0aca 0x17fc36785c9134e) (w 0x1aec2b2802f0d92 0x20344ca80150d8a 0xa404e843706ba 0x110c307844b089e)))) (q (q (q (w 0x5bc36680050d96 0x2654362402f8876 0xb54017416d8ab2 0x5bc3074223864e) (w 0x2740b68c188463 0x1b242e484430052 0x88c35b85ff0d9e 0x1b3400286cb0462)) (q (w 0x1ad20b6c43b02de 0x4c40b6831b041a 0x15442da402f805e 0xbc0b786cd000a) (w 0x142da416d8732 0x196c017816f0d9a 0x1b22017c6b702de 0x130401785ff0c66))) (q (q (w 0x14365816d0d9e 0xbe2b885ea800b 0x23920b6c71f04c5 0x11544d1416f8136) (w 0x8c60ad8a168447 0xc54131ca391091 0x255c5c442d5871a 0x2fb44174385841a)) (q (w 0x2db46be866e8733 0xe14098815d02c6 0xb5460d884908ce 0x10c60a48ab88807) (w 0x14c04c80e90249 0x119c18d869302c2 0x49626788ec81d3 0x119c092843101d1))))))) (q (q (q (q (q (q (w 0x121c20182d51092 0x5346b540e981da 0x25dc04389a50ce6 0x121c21886930806) (w 0x340a224c8490636 0x1d6422484558bfa 0x112621082d50636 0x2e945db8d8505c9)) (q (w 0x112410681d317ba 0xb54424846701d2 0xec49440e98806 0x58421886a08893) (w 0xc6c0748753041a 0x3a624382d51092 0x58c0b085fd10d9 0x212416a820d0262))) (q (q (w 0x5843028692893f 0xaac5b744ff8e52 0xc6c3ad872917c2 0x16d657f85088ae3) (w 0x1d6c2cf84ff0ae2 0xc6c3ac88490bfa 0x188a27fc40305aa 0x127c3a984ff099e)) (q (w 0x100c18d80e90052 0x4945f786ca81d3 0x58436286b30d16 0x2124233820d02ba) (w 0x16ec1488976824b 0xa43ad8d030b3e 0x1d642fe831b0e52 0x199a148c2d50636)))) (q (q (q (w 0xa4426785fd0bfe 0xc6c01481250ea6 0x496074840305aa 0x1ad40ae8aff14fd) (w 0xc6c0748125093e 0x3a620182d51092 0x119c57f809f1415 0x49620182d51092)) (q (w 0x121c1e984551745 0xb5460d81250636 0x91c0b189a8824b 0xc6c57f81250ce6) (w 0x49620182d51092 0x220c58c84f309a5 0xa460e989290492 0x13940928ba500a6))) (q (q (w 0xb54424846701d2 0x2db45e040e98806 0x83460d846702ba 0x100e16a8849024a) (w 0x3a460d86130d01 0x2124092820d02c6 0x4c460d8d7d05aa 0x494106815d16da)) (q (w 0x98423382d51092 0x2db40b181311836 0x2124092820d02ba 0x1f92074c46705aa) (w 0x2f4441c412594ea 0x1744ce426183a6 0x86c02986ed1092 0x249c06281a10f2e))))) (q (q (q (q (w 0x2f74674883905ca 0x98426981d3064e 0x127e199877088ab 0x13fe3b883150e7d) (w 0x1c8c22a8b5f07fd 0x1edc27f873f0642 0x15b43f688490806 0x1eda1ffc31b0eb2)) (q (w 0x38c365868519d6 0x327c098815d02c6 0xc6c3ac873f051e 0x1ea21ffc4ff07fe) (w 0x124c3db8b5f0862 0x1a9c36587ed01d2 0xc840b0815d0e46 0xc6c3ac873f051e))) (q (q (w 0x13fc1ff87e517ca 0x24ba1ffcc19051f 0x1574147868517e2 0x100e39185ff0fca) (w 0x2cca218c94b0d35 0x1a6c0718403037e 0x157460c843102c6 0x1c8c14785ff0fca)) (q (w 0x10c61478c0e8807 0x22c02e8c650f2d 0x1c8c20186ed0e7e 0x13fe221891888ab) (w 0x28fa218c05d0861 0x88430545718aba 0x6fc10582070326 0x45c0638b33096e)))) (q (q (q (w 0x1e0c38284310ae2 0x17439f828f0f8e 0x1bb4342803d0d96 0x1e5a01ec16b02ce) (w 0x157410380c78092 0x17fc4de87e5037e 0x1a9c01e8343043a 0x1bb4391828f08aa)) (q (w 0x9ec13889b10806 0x31c08b403d84da 0x174062828f0327 0xf420186ed0e46) (w 0x4d609a8a08807b 0x1c8c147805d0325 0x2e422b80848327 0x303c3d480870182))) (q (q (w 0x174088828f17fa 0x1a1400f8b770076 0xcdc19c81bf1002 0xc0c67483010676) (w 0x21dc17182e70fca 0x1c8c0c980c50bfe 0x2644724193807a 0x1f94116840a8443)) (q (w 0xa3c17081bf0bfe 0x9c6342803d0e46 0xc0c67480a916f1 0x88406e827102c2) (w 0x2a60c986ed1322 0x1a9c39f828f03a9 0x1b2c48c87ec8327 0xf43f58453115a)))))) (q (q (q (q (q (w 0x2a40c986ed0d4e 0x2fc201ec05d0bfa 0x1a6c071812b02c6 0x1f942ae83ff0076) (w 0x1bb2054c03d0e46 0x1c8c01e80a9018e 0x2a60708876807b 0x216201ec5ff0079)) (q (w 0x1f943f680c78aba 0x1c8c01e87590bfe 0x2a1c2ef87ec807b 0x1e5c2b483ff0b76) (w 0x1c8c14782b308a6 0x64e01e87710d4e 0x1dc40aa893b0e45 0x1fac35389c5007a))) (q (q (w 0xf3c31f41938326 0x11346b5846f0906 0x55469441d59436 0xf42d687708443) (w 0x157460c87970e46 0x41a138c723051e 0x8c498410782ca 0x1bc1ad800f0062)) (q (w 0x1f2400c83dd00da 0x15a43cb402382ca 0x8a19cc723066f 0x2044060828503ca) (w 0x11f4263840f02ca 0x643e4847f11fa 0xa3c29f88430326 0x1c8c3cb804900ba)))) (q (q (q (w 0x1a6c2e884d31312 0xce41ff82710fca 0x64c3e4897e8047 0xd9c4d08a0682cb) (w 0x64c3e4881102ca 0x8c1c48c050f52 0x26243eb87230f2e 0xffc34d85d109a6)) (q (w 0x33f413887e50672 0x8e391879700ba 0x1743cb8c650e45 0x35aa0f2c08702cb) (w 0x2652201c2a70bc2 0xa3c3f684030876 0x1ea401e877100ba 0xffc0f2873f012e))) (q (q (w 0x8e01181650672 0x1741fa806b0f51 0xf2c19c83ff0d36 0x1f9401187c90a4a) (w 0x26cc23f416584e2 0x594201c84303cb 0x8c1e587970092 0x1a6c02e8723051e)) (q (w 0x1f94203833907fe 0xcdc54f402384e2 0x1c8c3e387830e0a 0x1a1401e877100ba) (w 0x26440c940238046 0x28b20b2c0230dda 0xbec3ac86cb02b2 0x64c01e877105e2))))) (q (q (q (q (w 0x1a12011c0230dda 0x1c8c14781650bde 0x8c01e877100ba 0xf651e80238fda) (w 0x1744147862b1831 0x44005882882cb 0x9c601181650327 0x206219bc249093d)) (q (w 0x87419b43398886 0x102e2248116866f 0x1dc4174828f11fd 0x4c414786ed0816) (w 0x23b2205c023018a 0x38c10d81a109a6 0x8c0e9840b023e 0xa3c2ff8124823f))) (q (q (w 0x173c3cb843f0ee2 0x8c1478336824b 0x49609287ec866f 0x110c203440b8eb2) (w 0x10fe147864e8863 0x8c11e82431261 0xa3c07e84508893 0xa9c228c05d0046)) (q (w 0x31ac41c802288ab 0x249a29fc3ff0ba2 0x8c14780570666 0xba429f821d00ba) (w 0x614180825c8ae3 0x90424f45ad83da 0xa3c2b685ad1262 0xba410e805d0046)))) (q (q (q (w 0x127e29f857103da 0x17424f83370fc9 0x1e7a19bc53f05d2 0x2d9437680c500ba) (w 0x174419b8ad703a6 0x127e1ff869b0046 0x2d9437680c5087d 0x174419b8ad703a6)) (q (w 0x10fe1ff869b0046 0x1a9c3f5845d017d 0x6440038aaf103e 0x8c34289270c22) (w 0x1cfc138821d0ba2 0x1a14224828304fe 0x127c3d48797087e 0xb845b2825f0dda))) (q (q (w 0x174401181d3066e 0x31ac29f83ff0d36 0x1744ec433787fe 0x9244ec877087ff) (w 0x8c3cb855b0fca 0x10fe10e833700ba 0x112618380dd15ad 0x2064414843b0df9)) (q (w 0x9fc3f6805302e6 0x1dc413882e1007a 0x112436581d30506 0x47c4a3403d8046) (w 0x24c4224803d04fa 0x924122823f0496 0x1e5a01ec2710046 0xf408fc7e50ab6)))))))) (q (q (q (q (q (q (q (w 0xf619b862b066e 0xf601e843f0eb1 0x9243b8821d07fd 0x8c19b855b0fca) (w 0xa9422887ec84e3 0x18ac35385ff0ee2 0xcdc3cb855b0fca 0xffe01188c90e7e)) (q (w 0x8c58581d30c55 0x112601e843f866e 0x8c06284a10249 0xffc2248759007a) (w 0x1f942188a4e807b 0x2ff43cb855b0782 0xf43768337012e 0x6fc20541258e7e))) (q (q (w 0x8a1e0c2171252 0xffe09287a9182e 0x35c3658c710f6d 0x116c21f87590192) (w 0x45c2a486a71022 0x1bb402e828f0f92 0x1ea439f8165007a 0x11ba064c3ff024a)) (q (w 0xcdc02e8125877a 0xffc21d80c90f2e 0x1cfc22a87ec8193 0x1f9416187e5080e) (w 0xcdc06487d70ab2 0xf0401140c982ca 0x324062862b1656 0x1bb419b805d051e)))) (q (q (q (w 0xa3c08b40c9807a 0x17601e86ed00ba 0x1bb402e803f0f2d 0x8c1258685007a) (w 0xf619b811f0192 0x2b5a02ec5c314ed 0x47e3ac81d315be 0x47c3cb82710191)) (q (w 0x1f94122823f1262 0xf406287970ab6 0x18ac06483370046 0x6b427e4023866e) (w 0x684308403d836a 0x47e2ad857a8193 0x1a920b2c1f703ad 0x4520d6c6990ab6))) (q (q (w 0x2624578411587f6 0x15a434c423f899e 0x156c34c42718d1e 0x24d412581ac851f) (w 0x9c61388051025a 0x1fd2161cb4b0045 0x10ac22084b90716 0x221219bc361143e)) (q (w 0x3ba1c5c483090a 0x215463c8131145a 0x2f8460c40ef864e 0x119c07782710262) (w 0x3be0988d2318f2 0x4c407789ed0d39 0x3be63c832710aa 0x1852138cb250045))))) (q (q (q (q (w 0x31f459c43c195e2 0x31c34743ff8262 0x2a41a18693048e 0x1a943558281050e) (w 0xa061fd8a46818f 0x17f406385af0b62 0x3bc34a81310bfe 0xa2c14085ae818f)) (q (w 0x1a54063830b0bfa 0x29d434c40c781de 0x165c1348dc50503 0xa02143cbe107f6) (w 0x1a945f082871a82 0x1a5409880c70bfe 0x2dfc42f428181de 0x1fec60f806c850f))) (q (q (w 0xfec2cb8a07050e 0x350460c42878d3e 0x9441a181b7050e 0xa3c14085fd07fe) (w 0x1a345f085ff0d4a 0x3bc34a8131142e 0x5b408a41b7818e 0x2e6a08ac2e907f6)) (q (w 0xf5c3258589018a 0x454011859f04ca 0x1a4c6e285fd0d52 0x31c0db82e9060a) (w 0x3bc34a86ab0d22 0x31c4f68ca0818f 0x285c5fc40c78262 0x4c40638c7f022b)))) (q (q (q (w 0x1a1c01f8798818f 0x306c08b86dc82db 0x1bbc0a18686836f 0x1a94047873c8503) (w 0x1a0c02081ea850f 0xa3e544812e83d7 0x13142c1859b0045 0x25c01443ff87c6)) (q (w 0x7ae0f58794880f 0x2552205cc511831 0x23fc10a800d1252 0x1d0464f82e91832) (w 0xb145d9443185ca 0x2fdc0a083090d0e 0xb9457287730862 0xa0440944318dde))) (q (q (w 0x1fbc12982c5063a 0x10c41828ce70d9a 0x24dc5d9425385ca 0xb9412980531636) (w 0x2eca129cdb715ca 0x74c57282e51606 0x6d45a789bc8863 0x10c41298b07033a)) (q (w 0x22c4e741b583a6 0xc8c5c080bf0d52 0x10fe57e87728863 0x10c442544498bfe) (w 0x1a1c0c987990892 0x6143a0832311b6 0x74c5a58aa704fe 0x31422444318dde)))))) (q (q (q (q (q (w 0x134c1304449836a 0x220c18f877288a3 0xc8c224845104d2 0x1e6406287cd0e82) (w 0x1a1c37781b51072 0x13c00780030862 0xb6c41c821100a6 0x8460da80c50076)) (q (w 0x2c2c2d68883087d 0x3143e6803b0dde 0x74c10882e1036a 0x846029804f0d0e) (w 0x1a1c5858249087d 0x31401d8211009e 0x6d402986ef03a6 0x1d020dac0531092))) (q (q (w 0x3062108c053193e 0x16dc1088c1f0ba2 0x25c3a0431f836a 0xa0418f87ab10b6) (w 0x1bbc108804f0d0e 0x102a18fc79900a6 0xc7c0da85b70422 0x1a8c2e586aa836b)) (q (w 0x1e6c2e587928423 0x1f4a205cc65063f 0xc7c1b08ba70b96 0x23c077899a8863) (w 0x11260778694887f 0x19a2228cc1d1589 0x1a3222ac66d027a 0x50622a81510282)))) (q (q (q (w 0x2eea0a8c2f107ad 0x16ac2574455860e 0xa7c0ee44839532 0x2faa0eec1a704ca) (w 0x1e6a24fcb2d0082 0x29e42bd44a18b9a 0x12e628b85ba895f 0x8a1fdc3fb0045)) (q (w 0x1654011426984d2 0x15c62c980228a7f 0x8a2c1c5970045 0x133c01145898b32) (w 0x13562c084d4899f 0x9b22c8c5910045 0x1604200426d8b02 0xfe61fc80228803))) (q (q (w 0x8a2c7c58f0045 0x1604269459392b2 0x16564c1802289a7 0x8a2cbca2b0045) (w 0x202c01145999532 0xece1d980228b37 0x8a2d5ca970045 0x2bcc01145ad964e)) (q (w 0x17762c08b328b5f 0x8a2f1caf10045 0x2e6401145ef909e 0xfbe1f780228c0b) (w 0x8a303c6150045 0x16045de460b9796 0x184e59080228c23 0x8a30acc0d0045))))) (q (q (q (q (w 0x1fcc011461792fa 0xdde1bb80228c57 0x8a319cbc30045 0x1e840114227844e) (w 0x19a657180228cb7 0x8a1cac3950045 0x1604635426784ce 0x1a863ef80228d0b)) (q (w 0x8a353c58118cd 0x209401140f181e2 0x1af64e580228d5f 0x8a360cb3b0045) (w 0x160428b442f885e 0x1b0e2c08aa68a2f 0x26f2365cb4f0045 0x160444e46ed8b02))) (q (q (w 0x1a6e2c0869a8de7 0x8a2e8c5810ba1 0x16046a046fd91e6 0x1c8e44880228e0b) (w 0x36fa263c581098d 0x1fc4011473f8b02 0x1dc643d80228eb3 0x8a279c4f30045)) (q (w 0x1d8c0114783903a 0xfde1fb80228ec7 0x8a209c4130045 0x307c01142238446) (w 0x8fe11f80228f2f 0x8a1e0c3c10045 0x120c011479f95f6 0x120e2c084b88047)))) (q (q (q (w 0xb8225cca7d0ce9 0xc541c645818b22 0x10ec0988d6a862b 0x2c54029809f025a) (w 0x38c5b18b6d002a 0x15f40e3438d96ba 0x29da3d0c9f919fe 0x1e8460c47a98afa)) (q (w 0xe3410c88290c6a 0x2d740718a39062a 0x1e862ff838d80a6 0x14240988b6d138d) (w 0x4b43d085fd16c6 0x27c1c68b5d01c6 0x3a43a1438d80a6 0xfec5ad45098e66))) (q (q (w 0x1eae0298db28f43 0xf405a80610049 0x86400b84fd0702 0x6841b58a71025a) (w 0x1d52012c09f00a6 0x3062030c7490ac2 0x158c02540b58d36 0x3a438b45638bea)) (q (w 0x42a2fac7270096 0x4e4374471781d6 0x13043a147b78d8e 0x1f260a489188f8f) (w 0x1f4e131842d0f8d 0x32e21ecc3d908dd 0x124c5d047d7869e 0x98e13187c68fbf))))))) (q (q (q (q (q (q (w 0x2f4a3e3c5c90e85 0x2a823f2c7c71712 0x14410c47eb827e 0x2a823f6c19d0486) (w 0x26409347f18286 0x28e409c86d4824f 0x107405e47f38d66 0x191439440bd86aa)) (q (w 0x2514293817e883b 0x91c39e870b0e5e 0xa4232872b04ae 0x2e421d88110132) (w 0x4c45c487370186 0x1caa322c21d0e86 0x2bb4093880188ca 0xcc322807f01e6))) (q (q (w 0x1fcc098806700da 0x1cac61a8464824f 0x4c407f80f30686 0x3e45dc46458fe6) (w 0x103439587330686 0x1d041ad84651146 0x117c1be80990052 0x191406180b91022)) (q (w 0xf2c3a181310e6e 0x17e02f87f30756 0x1192405c30b15d9 0x202c40ec72b0132) (w 0x30c05c87fb00c6 0x18e3f981310e6e 0x2bb4395899108c9 0x17c032806300fe)))) (q (q (q (w 0x17e3f98131024e 0x1ccc1f184fb0e75 0x146435784390b56 0xdfc1f0871d0fca) (w 0x3c00581bd0182 0x1cbc3a18737001a 0x1cac1a187f3159a 0x17f4080813108ca)) (q (w 0x134232872b0686 0x17c02d80810a4a 0x16e39b81310fe6 0x16c031c00b0171) (w 0x18a02dc05f0262 0x1ba031c05f0262 0x18c02d81310c8a 0x16c576880080b7))) (q (q (w 0x17c031807f009a 0xae4087405b8fe6 0xadc15e8aed159a 0x2b43f981310e6e) (w 0x2afc60c405f8166 0x2e2423288e300c7 0x2b421687f30262 0x17a056c72b00b6)) (q (w 0x1fcc0568b0f0062 0x3cc61a405f80b6 0x17c09880990176 0x2c3c39584650fe6) (w 0x2b602d87f30062 0xadc576800b00c9 0x2b402d881d0262 0x238c426872881e7))))) (q (q (q (q (w 0x2e24032821d08ca 0x2b402d829d0e86 0x4063f9813101e6 0x406080804d08c9) (w 0x29d2093c41d0e85 0x49c07088c311ce 0x1c2c01488a30e66 0x1d0c5c484e9101a)) (q (w 0x16c58782bf0e82 0x149439e80650796 0x1cac576806f0e5e 0x1cdc05682850202) (w 0x4c407980bb0102 0x16e00c87f300be 0x16e02d87f10ce1 0x16e02d87eb0d21))) (q (q (w 0x1aba02fc8590e85 0xe4c5e440ad8726 0x406267826081e7 0xa2093c0c507ad) (w 0x16fc3b942b9895a 0x34540ab8ce286ff 0x10762a385ea87c3 0x219c232c0190185)) (q (w 0xde61bc8a8c89d3 0x2ea227dcd490f69 0x1db22a3c44902aa 0xa34042437586ea) (w 0x2ec4359441f883e 0x10ec1fd805b16fe 0x129e6c484a68b7f 0x16fc30345eb818a)))) (q (q (q (w 0x181c21680628b7f 0x18e2df87290636 0x120421d805b1ad5 0x2112031c60700c6) (w 0xac32383910736 0x1bd43fb83c70c32 0x1484233805b0e5a 0x1992015c3d10ab6)) (q (w 0x1d0a1c8c8850c92 0x11bc1ce8391091a 0x1cb439a8c751386 0x18c014846700b6) (w 0x18c2fd874110fe 0xa4049802b0e7a 0x17c394402b80c6 0x184a02fc73d0ab6))) (q (q (w 0x2624287835b07f2 0x1ce4267859b00be 0x1cdc015835d06c2 0x9b2015c0630052) (w 0x17e171810904fe 0x35321c8c55b0ead 0xc84284442d863a 0x1e6c5c287988a13)) (q (w 0x2e7405245bf8f16 0x174c39740a58d12 0x13043dd45d380b6 0x1aaa30cc08f12ee) (w 0x27a2051c6990146 0x18642b487990a2e 0x191e2ad873c8c8b 0x1b222e9c87f0ba5)))))) (q (q (q (q (q (w 0x2e2066c757019a 0x110c2db401b8036 0x146e029851a8e17 0x14345f4471d83a6) (w 0x5c2286c9f9048a 0x38c34d820d0492 0xd0409681930256 0x306a0b8c053118e)) (q (w 0xc5451c43418a8a 0x1a6c071827c8fcb 0x1c74556427d8ba2 0xb7616e851a8fd7) (w 0x9f460c83330fd5 0xba418388c7043a 0x1f9416e812b0262 0x63c507869e84fb))) (q (q (w 0x306234fc7691766 0x6742e882190a1a 0xc440ac869f1986 0xb74095813104fa) (w 0x306213ec7e505d2 0x2c1216ec5d10fca 0x161412f83eb131a 0x167c29185d10b0e)) (q (w 0x17442f385b70bf2 0xc462db85f90b3e 0x16dc2cf870b0b75 0x17e4188873b11e2) (w 0x9f438e802905ba 0xc4638e82dc84fb 0x1c3a286c0991375 0x1f2291c8af0ac2)))) (q (q (q (w 0x374097812b0a1a 0x8741888aad0a46 0x1c743f281a10432 0x1f60b8805304fa) (w 0x1c7416e85fb13f1 0x24620b8c17100fa 0x4c434786b1088a 0x28a41c285f700ea)) (q (w 0x5c402587150e4e 0x22a44ad877482e3 0x6340c3899684fb 0xc4660c82dd8316) (w 0x14363d785cd0fa1 0x224a291c0d707ad 0x12414d86e5010e 0x2ffc60e81970076))) (q (q (w 0x97c39b804b07a2 0x14e43c783ef0c4e 0x331c61f860b0e46 0x138426f84e309ba) (w 0xb740c5818d030e 0x246c5ff44e38f8a 0x65c40f87cc8b0b 0x138e271850c8bcf)) (q (w 0x138c3e085cb0fa1 0x61c0c68cc689c7 0x17ec2f3450d8316 0x1f0439b85390096) (w 0x97c4448c3f0b96 0x1c345ff850d0e46 0x1da427084dd09c6 0xb740c5818d030e))))) (q (q (q (q (w 0x1e3a188c31109c7 0x15843c7450d8ad2 0x137429c87c10622 0x143460c45e789c2) (w 0x138c16e85e70096 0xc442b2878e8a1b 0x63413587228623 0x1cdc532892b0c17)) (q (w 0xc443de84f90322 0x1d4426f84dd0bf6 0x62c0c387690a1a 0x110c2b94311831a) (w 0x221c18944f9854e 0x22243a883110ed2 0x13740c6818b030e 0x14363a8873704ca))) (q (q (w 0xb7428685270f81 0x61c44483110f8a 0x179c305818d0316 0xb7418887c5191a) (w 0x159c5ff42dd89c6 0x13740c6804b13ce 0xc4626f818b030e 0x137418885571ae5)) (q (w 0xc463e28c1909c2 0x34043c7870d0b09 0x1ebc1f18b910c4e 0x331c2e687231176) (w 0x222416e85fd0622 0xc460c6818b030e 0x14e4071839711f9 0x83438d87af02ba)))) (q (q (q (w 0x137452b832101d2 0xb7439b84e106ae 0x6340c581871112 0x47c3c740e98622) (w 0x1f1407487510c16 0x1dba074c2dd0bfe 0x33cc3f7411f828a 0x9f44548744830f)) (q (w 0x6360a186808317 0x9f636b813f0d25 0x3c216ecaf70db1 0x2fac10443118802) (w 0x1a1460c4357878e 0x5a412b83dc872f 0x81424f820682d3 0x16c39843dd917e))) (q (q (w 0x28e28480a30c8a 0xd6a24fc66318a9 0x3a4408435b81d2 0x137e074897e89bb) (w 0x1662270c0e91341 0x3a40c744e381d2 0x14360748a9c831f 0x27422abc0e90ff5)) (q (w 0x3a422f458581d2 0x166607485aa88bf 0x2aca2d5c0e91371 0x3a444145e781d2) (w 0x178e07485e28c17 0x1892313c0e90c65 0x3a435e462581d2 0x93e074824e8c67))))))))) (q (q (q (q (q (q (q (q (w 0x17ca322c0e90d81 0x3a441e45f381d2 0x149607485248d3f 0x219a358c0e91889) (w 0x3a468546bd81d2 0xa4607482908d83 0x8a1e0c0e90781 0x3a411f402381d2)) (q (w 0x2f607480bc847f 0x17ba074c0e909d1 0x159c5a2427b84f6 0x13a65e7804b0ac6) (w 0x9842798bdf05c1 0x1bc429386e91066 0xc043758bcf03ee 0x90411d89fd0dae))) (q (q (w 0x18e2372c5fd0492 0xd2c4b44639820a 0x10943c2470d8692 0x6fc58983c88e2b) (w 0xd2c1a383450a5e 0x17ec3c2471b8ac2 0x1c8e2e587868e3b 0x247c38e471b8e36)) (q (w 0xd141e487f500b2 0x15842ff875f068e 0x1c6c10e824b0cee 0xa640988a8080b3) (w 0x17ec3c282a7123e 0x1b6c01d81f90402 0xd1429784630792 0xc543af834b068e)))) (q (q (q (w 0x17fc02c8a290ac2 0x1de202cc7230eee 0x7243a341f9884a 0x1724386420181fa) (w 0x1e1c15382008697 0x17fc2fd875f0f0a 0xc8e19180590efe 0xc8c0a285ff0ebd)) (q (w 0x133c4c483c08647 0xd1c1a284628783 0xc8e19187110eee 0x1c521e4c40506b5) (w 0x1de41a483450bf6 0x28d42b48776884b 0x2054388877b0f0e 0x10941c683c10bfe))) (q (q (w 0x1643bf83230db6 0xd1c49987868647 0x133c2d6877b0692 0x109419180590efe) (w 0x1e141a5878680b3 0x1dda02cc0590bf6 0x1dec51a83238aca 0x10ec3c3809b0c2e)) (q (w 0x17ec3c284530d2e 0x159c1008710884b 0x8063c385ff0ebe 0x80451a86070ef5) (w 0x10ec21286db028a 0x8063c385ff0ebe 0x2fec12783d30ced 0x14c43bb8ae50afe))))) (q (q (q (q (w 0x164c1bb85970a6a 0x12042c284950c56 0x93e1fd8b7f01c2 0x55406f88d30d2d) (w 0xbc450683310db6 0x28d43bd824f0e8e 0xc8c3c388190d72 0x17fc3af85fb0402)) (q (w 0x93e1fd84128403 0x13442af8a350ef6 0x17ec3be82010efe 0xa9c1a581f90f0e) (w 0x1d7c18a87850f0e 0xd241a285ff0bf6 0x14044a9405980b2 0xd1c1a287f683f3))) (q (q (w 0x1663bb80590f02 0x80626781010b59 0x86202cc0590e59 0x138423d4245848a) (w 0xff427143158726 0x45a1a2c3510647 0x222022c04501aa 0x674122408980b2)) (q (w 0xd1e22a8632848b 0x13f2107c23d041d 0x265400884e10a1e 0x1bc21a4ca0706d6) (w 0x12438285c90a92 0x1d0c0c9809d0096 0x17c453889950de2 0x10ec3cd85d10d0a)))) (q (q (q (w 0x32ac382434b8b92 0x27c04e847d0de2 0x1a6c1fa835b0726 0x34121a8c5c90ba2) (w 0x1bc43828049027e 0x21c2e4809f013a 0x134c130804b0f36 0xd2c2f886850ba2)) (q (w 0x10ec21a43778b92 0x1bb4510812e884b 0x12c0cb85ed08ab 0x1a142e884d304c2) (w 0x1d0c1a587db0be2 0x238429e44638b92 0x12421b836706b6 0x10ec2f684630de2))) (q (q (w 0x12c0cb842507ea 0x1a142e884d304c2 0x1d0c1a587db0be2 0xddc3cd869b0b92) (w 0x6469e43778b92 0x4d435581310d12 0x4d636780f7022e 0x172421d85f106aa)) (q (w 0x17243cd80490b46 0xd2c26982610096 0x10962f886850ba2 0x11dc219835d1805) (w 0x10ec2f684250712 0x1e6c02480e1018a 0xd2c26982610096 0x38c37885f10ba2)))))) (q (q (q (q (q (w 0x22542e4869b0d0a 0x38c378879b0092 0x9840258377018a 0x1a142e8869b0be2) (w 0x17243a1834b09a6 0x1e6c67284b286ef 0x64c04e804b0e0a 0x3842e885f1010e)) (q (w 0x1a6c34280e30de2 0x259c54a44258b92 0x2e5c603879a8867 0x1bc421284330096) (w 0x1a142f880e101c6 0x17442e487430876 0x10961a584d30d36 0x17c437681bf09d5))) (q (q (w 0x10943cd86850bda 0x1d0c1a587db032e 0x115437844338b92 0x17b42f881970866) (w 0x1d0c1a587db0d0a 0x1bb21a5c4250b92 0x12ca219c5d103a6 0x17fc3ba413d827a)) (q (w 0x1bc43cd813d08ab 0x21c04e809f0e0a 0x1094219804b0696 0x17243a186850be2) (w 0x1bb4342413d86ee 0x316c6d087048697 0x33da1bbc04b09ba 0x1c142a28c1108aa)))) (q (q (q (w 0x4f450384dd18b6 0x1a6c3cd83930e86 0x11dc2e486f10ba2 0xba41a580e101c6) (w 0xdda1a5c69b0d0a 0x257c59f8a071052 0x1d0c2f880e108ee 0x1bc42e8879b0726)) (q (w 0x1a6c342834b16ca 0x1a141a582e50b92 0x177425d87748697 0x1c1434285c90be2) (w 0xddc06280a686ef 0x27c02586f10092 0x10dc3cd80870326 0xfd41ad83670596))) (q (q (w 0x17442e485f1140e 0x1bc2053c69b0d0a 0x38407186cf01ee 0x1a142e4869b018a) (w 0x137438286ed06ef 0x1a142e48743014e 0x1e6c62d8544814f 0xeb467b80f313ea)) (q (w 0x14ec2e4813d03b6 0x1a6c342834b0ba2 0x8843ba40a7814e 0x23f467c868900ea) (w 0x4bc382850d009a 0x2d9c04f85ab086e 0x17c40e9804b01c6 0x174434285c90d36))))) (q (q (q (q (w 0x4fc6b54221814e 0x1c1423e8481027a 0x11fc1fa835b0596 0x172411086f10d36) (w 0x281c1fa835a8443 0xddc35584dd0596 0x172434d87430442 0x1c146728c648443)) (q (w 0x74c0258087013a 0x29c2e886850be2 0x12409a85c90de2 0x17c40e9804b0e86) (w 0xd5405385d10d0a 0x3842e486f10442 0x1a1434d879b018a 0x1a6c23e89f50b92))) (q (q (w 0x134c29b41358d0a 0xd3c67b8351132a 0x1a6c50384750f36 0x4d41d685d10b92) (w 0x1dd209ac5fb0442 0x12c3a185fd1082 0x174434285f103a6 0x4d422e87050b92)) (q (w 0x4d605385fb19ee 0x4c462d80e31661 0x9b4054879b0a8a 0x17fc28f8cf7030a) (w 0x65c3ed836b09fa 0x12c3a1813d0322 0x172434d85f103a6 0x8841a780a70ba2)))) (q (q (q (w 0x1bc2110c685026a 0x1244eb8689142e 0x884105879b0082 0x74c02581bf0bda) (w 0x174434285c90be2 0xec6534221814e 0x17b4071809f025e 0x17c40e9804b037e)) (q (w 0x29c2e886850d36 0x82a1a5c5c90e86 0x1bc21a8c5ed0be2 0x6fc1a880490696) (w 0x1a1405381d30096 0xd2e2e485f10ba2 0x4ba1a8c0e3156d 0xeb604f8377809a))) (q (q (w 0x65c3ed836b0c99 0x12c09e834b0322 0x174434285f103a6 0x8843ba82a7014e) (w 0x4d467c85c90e86 0x1a2209ac5c90f36 0x1241c485ed117a 0x1a1405381d30096)) (q (w 0x174409a879b0be2 0x13741a442218b92 0x65c35587db0693 0x1e6c024820b1b42) (w 0x4f42f6854519ee 0x12c1c981bf0e86 0x17c434280a703a6 0x174434d81350f36))))))) (q (q (q (q (q (q (w 0xa1413640a78b92 0x21dc26e809d0032 0x2e5c355877501c2 0x29c098813f028a) (w 0x4d41c985c90d0a 0x29e11085d10d36 0x17b41e2804d1739 0x4bc09a879b0712)) (q (w 0x1bc434d868501c6 0x4bc01d85c9014e 0x29c37880e3013e 0x29e2e4869b0d0a) (w 0x63a09acd6d17d5 0x74c66184b515ca 0x886165835a827b 0x1d6c3a989870ead))) (q (q (w 0x9b618d87290d26 0x1a5433a813b0db1 0x110c31b413b8282 0xd2e26786048283) (w 0x2963678b6d0149 0x2cc2212c1490d9d 0x10ce439813101ba 0x10cc22ac13f0de1)) (q (w 0x7e429f4425884a 0x6440a384cf0d96 0x7e614b829904be 0x31ba219c7830c69) (w 0x81410e80690452 0xe942f685f10c6e 0x2e41d98a410262 0x17bc2a585ff051a)))) (q (q (q (w 0x9a43eb85990a7e 0x21cc0e8818f0b5e 0x1d6431185f10096 0x1c0c8858b0876) (w 0xe8c0df82c3033e 0xfec26789950bc6 0x23ba102c36b0872 0x2432114c5091492)) (q (w 0x8a40988a33025a 0x16642a583b30bfe 0xfec10285c30bea 0x166c1618439000e) (w 0x188c3ac843b0bc6 0x133c4ca836b0b16 0x13dc2c88438840b 0x12da114c99506d6))) (q (q (w 0xb602c8195005a 0x17dc34783210d21 0xece1908740874b 0x28e419082ff0e4d) (w 0x58c0ae866f000a 0x17fc4c28721070a 0xbfc1c6884885ff 0xe162da87128643)) (q (w 0x17f43ad8c8b137d 0x1ca43ae83850d26 0xbfe18d82ff0642 0x1d742fe8b710eb5) (w 0x1ca417f80290d26 0x5844a443218636 0xc8642483990642 0x306c1a08bcd19a5))))) (q (q (q (q (w 0x1a0c66889c88683 0xe141a08d9e870b 0x58c09885ff1836 0xd06106815d02c2) (w 0xbfe17f88490642 0xd02190c5fd0ccd 0x1c921a0c849071a 0xc742fe89b70766)) (q (w 0xd044c283a502c6 0x8362ff820d0262 0x17f42ff84cf0ccd 0x1eac10682ff0732) (w 0xbfe10687130732 0x27c01484f513a5 0x1d4c4a4812d010e 0x14c18d85fd05fe))) (q (q (w 0xc6e10683990e26 0x17f418d816104d9 0x83438985ff05fe 0x9b660c820d85aa) (w 0x83451a42d599fe 0xc6e65187a285ff 0x24b44f783d31a59 0xe1618e806a8683)) (q (w 0xf3c02284b70715 0x83402c846f1ad6 0xec062813c8733 0xa5a1d2c4ad09ae) (w 0x2d0c1f64297841a 0x441b582c28767 0x351460c42c3840a 0x1e5410682c31862)))) (q (q (q (w 0xfb652a87e8879f 0x10640588c0100dd 0x3141f480f08833 0xcc20c8d13021e) (w 0x1bac09c86c9060a 0x12945fd83cb1322 0x1f0c38187e9090e 0x137422d843b0f6a)) (q (w 0xfa6098845d0fce 0x534375883b0d91 0xfb41f486830286 0xfa63ca843b0f6a) (w 0x3842c28ae10c49 0x116c182816707d2 0x193c3ca43e989ba 0x83441d86eb018a))) (q (q (w 0x289c5c887b487db 0x10dc00487f9050a 0x83404e8a07132a 0x59c41d86eb10ee) (w 0x1a0c1f687e907d2 0xc240e886c287d3 0x1066123876e87db 0x1baa231c56704d9)) (q (w 0x1baa23ac6c90272 0x204c3f4447f827e 0x12ee6d78a2e894b 0x34ca270c6110fcd) (w 0x179413644eb854a 0x13de1068a8e89eb 0x25c23783b9149d 0x13ee14384fa8773)))))) (q (q (q (q (q (w 0x9b2284c20d1815 0x834310452f9862 0x82610682088a63 0x82a103c20d040d) (w 0x83419a420b841a 0xcce1068332866b 0x303a197c20d065d 0x83408b4537841a)) (q (w 0x46e106811a822f 0xcc214cc20d0531 0x83414a4331841a 0xa6e106829a852b) (w 0x193a260c20d0981 0x83453a453b841a 0x152602c86088a7b 0xd32000c0590001))) (q (q (w 0x164442434d80b2 0x164e02c863e8acf 0x190a2ccc0590c05 0x834543459b80b2) (w 0x12e106804a8b47 0x2b4a2d5c05915b1 0x16456745b5841a 0x12c610684b08bbb)) (q (w 0x27c2293c20d0a4d 0x8340bf45f1841a 0x13be10684ee82ff 0x32022fac0590c75) (w 0x16403b45f7841a 0x180e02c894080ef 0x1e225bc059096d 0x83442d407980b2)))) (q (q (q (w 0x36602c80d88c13 0x15ca2a9c20d0aa5 0x8344814573841a 0x188610688808c23) (w 0x11aa039c05900e5 0x164226446b841a 0x3f610680fc889b 0x2ba2311c20d16d5)) (q (w 0x83431e462b841a 0x132e10684ca8c77 0x111a31ec20d1579 0x834318444780b2) (w 0x77e10681de8c63 0x75231fc20d1a1d 0x8340dc41d580b2 0x178610685e08373))) (q (q (w 0x2da2201c20d0805 0x8340ca4643841a 0x193602c8b8e832b 0xf7202cc0590715) (w 0x8341ab438b841a 0xf7610684f886af 0x2d21cbc20d072d 0x83430c40b5841a)) (q (w 0x116106804489f3 0xb20fcc20d03f1 0x8345b0402d841a 0x1866632804a841b) (w 0x1abc1d3c3a71849 0x14ec341816b1466 0x1e54303879709ba 0x193e1fd84390012))))) (q (q (q (q (w 0x1cf432780f70d49 0x3dc04384a681ef 0x31436480e708ea 0x30c427b40e78222) (w 0x39c07080f7879e 0x30c41c6863e81cf 0x39c37580e3079e 0xf3e12f829681cf)) (q (w 0x1204352847f1ad5 0x11ec21d809d013e 0x3dc1fd86070c4e 0x2c7c23d40e781ce) (w 0x514303843b07f6 0x1b2440c87e881ef 0x39c3b780f701c2 0x1baa073c6070876))) (q (q (w 0x39e3cb80e706a2 0x31cc0a2883b0dd5 0x27e207bc76f0742 0x14ba1a8c7f90202) (w 0xe861a880e781ce 0xe84025856901cd 0xc445a440e78f2a 0xe860c483ec8623)) (q (w 0x5fa03ec38d00f9 0x1584136417f8a4e 0x11fe2e5826c87db 0x9b231fc5d104d9) (w 0x50c1e1464f98aa 0x394136466f9b8e 0x14dc1dd8a4e8cef 0x1a3e1fd847a8777)))) (q (q (q (w 0x1a2435780191465 0x137462d81430b0a 0xfec3cb861712c6 0x115435586f10262) (w 0x222435e8bd88d2f 0xcc0328251049a 0x51434487750032 0x1bc40988c5b0286)) (q (w 0x1aac1fb82cb06b6 0x15a413646b988aa 0x219452f8cbc8db7 0x87436d85db10e6) (w 0xb0c3ed81970c42 0x3c43a187e90b4e 0xcc0b4804b0f36 0x5143448775009e))) (q (q (w 0xc26e8c5b0286 0x1eec35c803b101a 0x4c422a86ab0d2e 0x14f43f441698de2) (w 0x1bc40a287750bfe 0x5a63cd8169014e 0x45a2d3c87304d9 0x327450f4697818a)) (q (w 0x1eb4355808f0f5a 0x1c364a4804a8d73 0x1ae43d683d319b2 0x56402b80a48e23) (w 0x15942d087e2814b 0xe6c6a645a18eba 0x1f3c220843d0b36 0x15943d683610fea)))))))) (q (q (q (q (q (q (w 0x25842d0852108de 0x336402580a508ce 0x1eb41e986b90e22 0x29436f86f0814b) (w 0x1ea052c7430f5a 0x1fa21cdc371073a 0x33c4136439d8ab6 0x2e740ab846e8b37)) (q (w 0xec08b45a180ae 0x1b7e2b2826c8d73 0x9b2388c8bf04d9 0x34741364713914a) (w 0x1c6e10e82088e2b 0x2c0238ec95104d9 0x27e41364721809e 0x308c1eb87568e47))) (q (q (w 0x1e6415586988e4b 0x1cb629e8cc48e4f 0x328239bc44916ea 0x19e23a3cb2900a6) (w 0x1a0a3a8c9fb00a2 0x1d443acc55b0bfe 0x54c050813113ee 0x14418588628ea3)) (q (w 0x1d7c0f08d268ebf 0x31cc3f685f28ebf 0x5540508aad1a4e 0x1f522f9c55b00a2) (w 0x35120cec19d0bfe 0x6740c785ff039e 0x4c410b875f0be6 0x15943a8805102aa)))) (q (q (q (w 0x92c20c419d8ab6 0x73c0ce8004839f 0x1d440aa81490ab6 0x1d840d08a18833b) (w 0x73a0cec155033a 0x14410c8247111a 0x73c0a98678839f 0x27dc3ac8155033a)) (q (w 0x54c050819d039e 0x17fc445419d82aa 0x2840ce8d09039f 0x15a459a419d827e) (w 0x67420cc04b0aba 0x6760ce81551166 0x2b2c34c855b1989 0x17cc02984188be7))) (q (q (w 0x19e220cc19d0262 0x222c0a186830ab6 0x1baa20cc4190bfe 0x25222f9c6830286) (w 0x19e23a8c90d0262 0x11243a8804b0ad2 0x22ca3a8c419033a 0x55c48681311292)) (q (w 0x67420c84490ea2 0x6744c884488ea3 0x133c30947598ea2 0x47e08f86ea8c27) (w 0x15a42ad804b1866 0x1d7e3ac87511a2e 0x1da63a281450dad 0x30a0a5c14b0de1))))) (q (q (q (q (w 0x100a160c2c108be 0x117e024840387a2 0x7823bbc03b0255 0x156c2704779848e) (w 0xed43b044e18a2e 0x1ed23bdc2f101ae 0x1e6a3bec78b0ab6 0x36b23bfc7e90ab6)) (q (w 0xe763be8487073a 0xb5e40f892505ad 0x1e063b08ac70669 0x1144e184b700b1) (w 0x1e1624387090f9e 0x1d6c64589150d25 0xef425b85368f0f 0x112c50d8d4d0ace))) (q (q (w 0x344000478f889e 0x1cd40ea8089094e 0x1ca044c0450dea 0x166402c41d58456) (w 0x34423487f506e6 0x112c2b34059808a 0x11602284b70732 0x34611e823b1219)) (q (w 0x8f604e80190509 0x9b21b9cc470dad 0x130422a4399833a 0x14d42094455833a) (w 0x38417283fb0d42 0xf0c6d88c5f0152 0x115463f85ff0732 0xf0c1364413827e)))) (q (q (q (w 0x31fc209830508ab 0x452209c13f033a 0x1afa08ac13113da 0x109443985cd00ea) (w 0x104c0a481150732 0x104e0cb8298822b 0x32ba08ac5fd0229 0x31c5ba4425919a)) (q (w 0x1cb434c40c7822a 0x1a62063c115018e 0x29c13641158e6e 0x12de31a826c88d3) (w 0x12c2b3ca7904d9 0xe7c2f380708b33 0x1374019806500de 0x9b2396c01f08b6))) (q (q (w 0x21cc29f87378f3e 0x14942f3872d082e 0x117422d84dd073e 0x20444f80ff020e) (w 0x27405c80f50182 0x7c15e88cf04d6 0x31c0c282511aa6 0xc444441078262)) (q (w 0xe7e1a1810b056e 0x179e185830d1111 0x41c2f380eb073d 0x1c5a1cfc131018e) (w 0xd0c15b8c890062 0x31c1cf84871966 0xe7e24081070262 0xc408780b31019)))))) (q (q (q (q (q (w 0x1cb61a186bd0e2f 0x1cb422c86bd018d 0x31c09883430902 0x99418c8bb288b3) (w 0x11ea18cc3e30bfa 0x250c2d68319024e 0xc2c18685e71776 0x12041cf845905d2)) (q (w 0x2eca093c10700b6 0x2eec2d685fd0c96 0xba4185830d0bce 0x63a18cc127020e) (w 0xc641a182b7020e 0x1c5a1cfc0c70262 0x6416583f10b0a 0xd0c063839f08b3))) (q (q (w 0x305218cc1310632 0xe7e6da8435081e 0x137405b85571215 0x2eea1cfcdb5073e) (w 0xc4430280eb1706 0x20405984350802 0xadc42f82bf073e 0x4c4063809d0686)) (q (w 0x196a1cfc319020e 0x179c4a180d70a46 0xc343308cb30e3e 0xc641cf82e90616) (w 0x49e083805b024e 0x1c600c807107e1 0x641f880f10e2d 0x11641828ccd00e2)))) (q (q (q (w 0x333418282b7031e 0x41c09880c7024e 0x49e04e89dc80e3 0x4c40c782b700fe) (w 0x31c038824d020e 0x332409c89fc80e3 0x34f46988434820f 0x4e403880048633)) (q (w 0x23646a586e8873f 0x124c4f0837305ea 0x97c14a42f58d5a 0x35d436b81d105c2) (w 0xa5648b86e7032e 0x11a414a86230f6d 0x1bac62d82f50096 0xd0c02d829d0bfe))) (q (q (w 0x4c41cf81cf049a 0x1c40638d53020e 0xa5638f8604839f 0x2f5413685ff04cd) (w 0xc0c62d83c30926 0x1c435681cf05d2 0xbd430f830e85eb 0x73e1cf81cf00e2)) (q (w 0x1bba093c28d024d 0x99c136428d8fbe 0x142ff86d7051a 0x4e40388c5b0bfa) (w 0xf0a146c071000a 0x1c41468dc90272 0xfec0938582851b 0xadc0538db104d2))))) (q (q (q (q (w 0x91c025855d04da 0x11d409883010686 0x73c15b828d0bfe 0x1409c8071018e) (w 0x17fc12d407180e2 0xc2c1a18189030a 0x1c45888131056e 0x2421c4127818e)) (q (w 0x2e405e85850622 0x63205ec09d0596 0xfa444b86e50a4e 0x2740b48343058e) (w 0x43c1d88a910bfe 0xadc09380bd006e 0x4c40c480c700fe 0xde0388b110616))) (q (q (w 0x23e435784d303e5 0x71c548803701d6 0x42408780070006 0xb2c05e80b90a3e) (w 0x49c2ff85fd013a 0x62415b807f0616 0x2c440638131030a 0x6c0c7403780e2)) (q (w 0x10da00dc09d0d7a 0x137405d80098012 0x43c04e801b006a 0x1c458880c70262) (w 0xc3400d4035806e 0xdc0388b11006a 0x7201ac131018e 0x4c42c2845b013a)))) (q (w 0xd40388b11018e 0x17cc29e863a803b 0x74078869b0832 0x31c04e803502d2) (w 0xec5ff00e2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224852409729034),(2,1277980),(4,118761685434505),(13,64986884058241271692730516),(14,968380033361149985),(17,9150643533480057020530),(18,127008022847647),(20,1753174),(21,581898014015454879361710415895),(22,7890052946971171092316472484290583),(23,37783433377478933802876977),(27,968380034904735777),(28,15906078861),(30,127006882013353),(33,74962071650596351377932319),(34,164713282785576419195440857789105092943895),(37,1425454),(44,149740858681649660500602734775714600706075),(45,442401),(46,131957033476273),(47,66497856896837421186105459),(48,128655343607866),(49,120410952581174),(53,66526292607008),(56,968380033361125409),(57,2231312664056356490545854004060174),(58,106115422740637),(59,2312449737668461176812097617125410),(60,4206118886174890352650),(61,247616118444883924500303011850),(62,74961924054138411774369907),(68,3357663235474662350873),(70,117658348617751),(81,74961444281133517381492783),(82,7895764966531632726033),(83,14429413491),(84,986394433817034909),(85,537328847096122237376208683148),(86,8670960626972464095346),(90,14630674542),(99,118210453241889),(100,1058472918575866001),(102,8855274910680699592786),(104,797233352923136033),(108,1824007880823816219),(109,2434136759790973803798492227059736),(114,16711630971),(115,1080982120619196528),(116,65289115477109534427873425),(119,83567246057496),(120,121510666362994),(121,8670960626971792859293),(123,8855405534866135973921),(125,62871116281940435107168392),(126,8670811983985437507616),(128,8855495628299160641650),(130,6899870500373311791134),(131,6641602578040927518753),(138,119856968245272),(139,17594266632206),(140,7084333437505344110614),(141,17044175241230),(143,1080969474289303585),(144,986399379404029984),(145,15503999127),(146,499947942451609615),(153,864778000343957537),(154,8486213898725765734415),(157,864778000075456545),(158,1058448728514576526),(160,8043645173792112115744),(163,15704932475),(165,105563720482849),(168,4612203968122623287322),(178,128654404575279),(180,968360791370596385),(182,1116971880478400527),(183,968380033428308121),(184,69823362131476081516896302),(190,1121523315976298665),(191,309519165222767995573359730702),(192,14905419600110310195234),(195,136353804157017),(197,105565599793213),(199,12081004712),(201,129205167054999),(202,355810211233259546),(204,1324114368627277863),(206,7449354265),(213,788217906391629969),(214,131951596789784),(216,292766415130460189),(218,1116995523670302840),(219,711611624225718286),(220,3210026233591257890847),(221,136355549880457),(226,8855491099955487432747),(227,127558852731055),(228,562985691509096480),(229,995364245313847356),(234,2292184662246825320349705143836686),(236,8633913992795529773222),(237,1085496717511073962),(238,166076904860040403977992385416869901115438),(239,8188207151),(240,127005405601937),(241,309521886523369747656193867807),(242,66196436950026726450782222),(243,986375740105891990),(245,72544035327731581707747375),(247,129206173704365),(248,8855495625550381531290),(249,8855495625549374685325),(252,69820004526785198222139414),(254,34760712756848120325087279),(256,72544220187044318847295602),(258,1058472920454709362),(259,495422350444281870),(260,495422350444249102),(261,495421800352890894),(262,131956831371311),(263,788225053955506321),(264,128653062004760),(265,792729753094307879),(272,118211728736409),(273,136903627808882),(275,1017933376915914866),(276,8855477605104021061746),(280,118208171581585),(282,109407245885465),(284,2271877479334687806636249575604240),(286,7969961813278951940241),(287,8892389116448727572594),(290,1085494515534733454),(295,1117016967100424306),(297,74961887160650264221007992),(300,8855301948225745174700),(304,1080993118353318063),(305,7718420534),(307,1080950779638833182),(308,102816485367922),(310,999534),(311,355810211166109718),(312,1017933926738837618),(314,2312442301262406305528384630046738),(316,4612235508163488981045),(317,1117016964818444402),(318,837756402310529057),(320,1116979578671136801),(321,102816753819818),(322,7969808679346279465096),(323,1080947480969535511),(325,136355885252797),(327,968389379277144214),(328,8671005648673207345294),(330,9150602977992055881842),(331,30790016974870),(332,30790016876566),(333,30239925518358),(336,698125016478736434),(340,4612230989720387510304),(348,963800558974787598),(349,1080969475833340048),(352,75263159303789047847223432),(353,129208120172658),(354,96218677321873),(356,37178933357983199677308966),(357,14430052505),(360,549472143847866410),(361,1080969473349263407),(362,15705358458),(363,3549773292486901275267282929860634),(366,9150449838553838125086),(375,131951999197214),(382,968389379344294041),(383,8389509211),(393,562985691509047338),(394,71032509456158425735561370),(395,14093852761),(396,65289927079803383096459400),(397,1035945572240769113),(398,16107307089),(399,15704481870),(400,1080990919330111663),(401,74962071826273027374088306),(402,4058499894839557218318),(405,788217356501598353),(406,562982392370028573),(407,35738154893360),(408,35738154893344),(409,35738154827808),(410,35737886392352),(411,2231320102276279724614571939602454),(412,563016479713796125),(416,64683287418159972263518240),(418,74962071826273027373998194),(419,562081301574764766021884788850),(420,8892371093253118320793),(421,9150643533478043730034),(422,1805998431794724936),(424,1080966726651101295),(425,508942495175229478),(427,69517293271863849965182990),(428,864778000343892001),(429,14228750536),(431,47834058006550),(433,132506655146159),(438,1035914781620101202),(442,128655746359360),(443,87421510402193),(444,127008157278374),(445,131951059730464),(447,1116998270368808993),(449,87421241901089),(450,1080943083527004192),(451,1035930177131700295),(453,1035907082354024490),(454,118210050777247),(455,8854788471889406058528),(456,1080966172600033338),(458,86869069914142),(459,12483190894),(460,8187551769),(461,247616118444906441948684050442),(462,131956025974877),(464,1058448728380383347),(465,129207784546474),(466,71031291772820798623186975),(467,8154384206473894936712),(468,986375740105891982),(470,118208171557009),(471,1080990361922691111),(473,1040449724912812182),(474,36876333089811752148008986),(475,1116998271308333089),(476,33550938513119534460960799),(477,26599578129825669979562006),(480,8892389116448727556210),(481,102265185591326),(482,495439944778072078),(483,495439944778039310),(484,1040455772965273766),(487,98410049232918),(490,4169428079254035619857),(491,517946946456313882),(492,62128313147424),(494,36876702119266618551230496),(495,105561304449088),(496,8043645209530065707041),(498,797172872199495712),(500,594276205741072290173856907376),(502,8188158031),(503,129208187412594),(505,130306826453197),(507,968391028141899890),(508,120410819158130),(509,120410953375858),(511,97863179329587),(513,542281209981985928487714938894),(514,127008761258150),(515,117651435413527),(516,1058470170803519662),(517,8633630195090907717654),(520,74957828543627195104747552),(521,463901551636111382),(522,36574175502955779451183151),(523,136355885293748),(524,106112536666145),(525,864777997994369054),(526,4612235508164629856301),(527,16442949781),(530,9150454350406313246865),(531,48384350765078),(532,15503999081),(533,47834259308566),(534,131951059763232),(535,299615947951673170663626432550),(536,1053968764896993351),(537,8634116676217560064114),(543,7084234319280275202071),(547,15053106169081903046688),(548,105563317084184),(550,1837523629521862681),(552,69521277962247903201845262),(554,102265185484830),(559,542281209981985928488721580063),(560,508954591950536729),(561,8188125231),(562,7969822190145161560209),(564,14429347950),(565,7718420571),(566,83568118734896),(567,5906235424),(568,549489187821797402),(570,1080950782457413665),(575,8389509227),(577,9150130059342674247736),(581,4612167953620597448730),(588,1053962169773678616),(589,128657491189814),(590,508957340729876505),(591,15704957051),(592,8255135822),(593,1116978479159238688),(594,1080925488589045789),(595,17594266632214),(596,68725584298016),(597,128654740144299),(598,391843406298734606),(599,131949113335855),(600,391830761847857166),(601,2914833287466285522966),(602,842269349196808334),(603,15705260142),(604,1116998270368292880),(605,72541378852456032876363807),(606,72544035390781975953793066),(607,2914878323462559227926),(608,8389550190),(609,396364600662482969),(611,986405979695562867),(612,549916578125628597215060713394414268252194),(613,648566177244897306),(614,194621209395299),(615,129208120270962),(616,15705358563),(617,15436898419),(618,15705333875),(619,391843406298734618),(621,1022384193407967282),(622,119311441690777),(623,118211191816345),(624,1117024656835895407),(625,9150643533480191475826),(627,123617277192009961460531234),(628,783713204232380446),(629,4243043903368260214809),(630,3837386685927263756335),(631,544983387358937113),(632,48383813484561),(633,869297544567799922),(634,131957100691578),(635,16108011642),(636,65890700415578586579656729),(637,72543592921147778706309207),(639,563016479713525789),(643,116004383023174),(644,4464575984431777832985),(645,13282160193960348811304),(646,136903762043084),(649,981886976972283931),(651,136347294523470),(652,1117024664621465800),(653,127005338452127),(654,1117020816129196200),(655,1117024664621220008),(658,132505379938449),(659,8389533803),(660,563012083009732682),(662,1121523314097250473),(663,131956025983086),(664,544971293066715168),(665,1117024664621293736),(667,17594266599438),(668,1062978719843836079),(669,43432789884945),(670,8188207183),(671,134155586650226),(672,15705055343),(674,62128313196576),(675,105563586494497),(676,222653386473482),(678,1085496717980688557),(680,702645112874147868),(681,8855139800493526319192),(682,131957301805228),(683,14832836817),(689,11677851755),(691,16107126831),(693,122105640351707897185026094),(695,37783396492999086425473112),(696,134155586912370),(697,4501514509125897617440),(698,136349643120727),(699,136353804386393),(701,7718420539),(704,8375772172352155369586),(705,134154512908402),(706,121510733349021),(708,1099002567986659442),(709,15503999119),(710,128653464551454),(711,134704335839346),(712,124808731189362),(713,1837523629186318408),(714,1017933926604423282),(715,1117016966630621298),(716,16107552890),(717,15436054650),(720,68175627034641),(721,66524816048153),(722,121503618818080),(723,14631256174),(724,131951999533086),(725,1824007879146070043),(726,1017933926738903154),(727,1121520564580032626),(728,136355885252788),(729,16644964417),(730,563016478237302816),(731,136355146301551),(735,1117012560194420768),(736,117657945448526),(738,131957100101662),(744,15704481907),(745,136355549724726),(747,1053962170042114076),(750,1842004685469507611),(752,4612240012313207701536),(753,1058472920589369458),(754,131957100691567),(757,85214298890262),(759,1117016964818419826),(760,35738154893337),(761,1080950781652107297),(762,1824026575273435208),(763,355810761995796494),(764,15704490095),(769,1837537374155546696),(770,1117016964482875506),(771,120411020517490),(772,355801964828868625),(773,106114953126063),(774,15089887040847405711394),(775,1116978479696125980),(776,69823804902845401920643094),(777,1058472920119459954),(778,8670956121171934175346),(779,986407080079573106),(780,783669768019501078),(781,105563586011200),(783,869298644481982494),(784,508933149326360590),(785,8389484591),(786,986399382491603098),(787,986406526230118514),(788,136354072559709),(789,8855301932278463463456),(790,105563720744993),(792,64469789108232476598198605441363394594),(793,6936818041063652671602),(794,15705260155),(795,981890277789138976),(796,6899870500367943082014),(798,508942496047562769),(799,15704416366),(800,981871589849301022),(801,8188157999),(802,69823546729544850863652978),(803,131948845064246),(804,3187027),(806,309515236398254127075517857826),(807,15704997998),(808,396364600662482975),(811,87971601793169),(814,1085494518957662409),(815,7121168376112922632222),(817,128655411290235),(818,102158438020457321854566470),(819,1117024664487215279),(820,1058472919582457970),(823,837756401774190625),(827,16711630958),(829,66499000662499239999717418),(834,12483256435),(839,990912328974418034),(843,85214298890254),(845,14630740083),(847,136901614207129),(848,72544220132991775053922418),(851,837756400364838942),(855,990912328974811250),(856,98967926169768),(860,78617229123610),(862,106115288629401),(864,132503232192687),(865,846779546363838579),(869,1058473471284396146),(873,1040418382992457758),(877,8187928623),(879,8188125263),(886,102815746965619),(889,119861331779699),(894,1121516718168154226),(898,83571139043352),(901,1117021357898145879),(902,87971601784878),(903,85767141990461),(904,15436038191),(905,126454441394206),(906,126456320442426),(908,136354006221005),(909,797197610338533390),(910,15704473647),(911,12685099187),(912,132502896558225),(913,16108044410),(914,594277112176858300195380060191),(915,1116976275706552375),(920,119852673450016),(923,131956630044786),(927,102262836715574),(931,6494042136799486271521),(933,963872582959571002),(936,9664585761),(940,105563787485217),(943,127006478819361),(945,1058451475145834560),(948,864793393640194081),(952,869297544567668850),(955,87971601793039),(956,127006546452625),(957,31904007502129358080232226555835973663),(958,131956025974874),(959,16107143279),(960,1116998265939034144),(961,1040451924875460722),(962,299609600390031302678318145559),(963,9150422813661297328183),(967,1349346186499231751067661723056432827058085898),(971,120410952818802),(974,4464404830053214715921),(975,131956629979247),(976,1053962723757604978),(979,1117024663345430617),(980,136355079987377),(987,1053929184693141537),(995,8255332406),(996,68725382553625),(1001,14563565622),(1007,563016481592795165),(1020,16108011631),(1022,127008090284185),(1023,131956831797359),(1025,292764765259038737),(1026,4058747620858488348719),(1027,1117024659184681049),(1028,544999333566095415),(1030,14497276047),(1031,127008023134361),(1033,68724845707293),(1035,1085463728873414798),(1036,68725382848541),(1037,1080990364070625361),(1039,544971292731129894),(1040,1058458625931321514),(1043,1058470171877400746),(1044,1058448728514674830),(1045,463901001410535466),(1048,66528238821432),(1051,86871082655759),(1053,968376734893449369),(1055,128657491705979),(1058,62128581632032),(1059,9150634525731381903510),(1061,127558852591791),(1064,963800558974787610),(1065,4612194960922563051549),(1068,8389509179),(1070,409860003831472150),(1072,562985691509096479),(1074,851266649557827642),(1076,968361891486441614),(1077,1116976280136024096),(1079,3800470679781707800623),(1081,14631256187),(1082,1053945129088696474),(1084,1040418383730794526),(1086,3210089283435748392991),(1087,136353803870262),(1093,131951999442974),(1095,131954281144384),(1097,986391133402873998),(1099,1062978718233223343),(1100,4868169537454203083427150177714190),(1101,1085494517078286505),(1104,16107036779),(1107,128653464559646),(1109,9150449799522517778464),(1112,105560565874735),(1114,1080969473886371887),(1116,116560246309013),(1119,15435948079),(1120,131957100232815),(1121,1058452027854921882),(1122,72846304000435343800713352),(1123,127005405601934),(1124,96217939001497),(1125,562985691509030944),(1127,7121285482350571135129),(1128,711647914283884559),(1130,136352328261805),(1131,1035947769317416999),(1134,65289669010057027776749704),(1139,15704481846),(1140,1116979576859156510),(1142,1058470171877269679),(1144,9150639008432972570679),(1146,247725470450499606),(1147,47834124779545),(1148,1053944579131490446),(1149,1117012564557037600),(1154,1116976274834137143),(1155,222108463186019),(1158,105563720646689),(1159,463901551636135983),(1161,837756402579128347),(1163,1058472916629209118),(1164,68725382578205),(1166,463901001410535438),(1167,544971292731113504),(1168,864777994169081871),(1169,47833453633558),(1173,517946396499173414),(1178,11812593815),(1179,96218677321870),(1182,105565599522880),(1183,8043618111508726407190),(1186,86865042857999),(1188,96218006151321),(1189,120409073909919),(1190,14563278880),(1192,15704383535),(1194,136355146326136),(1199,14430126247),(1205,120410617782426),(1207,950307354829053983),(1208,116004383023126),(1210,869297544030929050),(1211,517963990832963606),(1212,508965587939606588),(1213,396364601467789343),(1216,463918595878543382),(1219,544997684231462937),(1220,1085496717980950733),(1221,127007620407462),(1222,986391685037965471),(1223,963857186910830642),(1224,10671562897),(1225,136349642924089),(1226,127008090284182),(1228,4612167953620597465117),(1229,864774697177841687),(1231,544997684231471129),(1234,788217356233130129),(1237,563012081935450129),(1239,103915862737067),(1242,4612235521357628448813),(1245,136352327991353),(1248,7084261340878643396634),(1249,66525755678752),(1258,896276805966422114),(1261,127008761258153),(1262,6789122479188201341073),(1263,1053947874175623199),(1265,4464621008333423632416),(1266,128104850071694),(1267,15571149026),(1268,544999332425162777),(1270,120407261962397),(1271,85771571363872),(1273,981890282352754721),(1275,105563317993505),(1276,16108044399),(1277,91819959640206),(1279,131954280898624),(1280,360331405596942367),(1281,109412078534798),(1282,562999985160208413),(1283,14497276114),(1286,35738154893343),(1288,8375664084311025746090),(1289,1058466873409683661),(1290,10738720922),(1291,118208238706833),(1294,508963388580814922),(1295,463919145969901590),(1298,8634098642579275219111),(1302,102815075917981),(1304,109407246106646),(1305,7564079388915934544008),(1308,1302582),(1309,65289927295978364233457804),(1313,14026506328),(1314,8855495625552462184620),(1317,292764215570333721),(1318,252231819058208790),(1319,48384350666774),(1320,563017031415726109),(1322,68725584363552),(1324,549489738181656602),(1325,391843957598208031),(1326,508942496047685664),(1328,48383813427217),(1329,128657491189838),(1331,47833453682713),(1332,981868287489605664),(1334,1080993118353596618),(1335,132503701938349),(1336,127008090284191),(1340,16107036719),(1346,698105774689484831),(1349,648586523444854831),(1353,66526628208720),(1357,118761685434439),(1360,442398),(1361,16106790966),(1362,914292853676105807),(1364,5608319148050912501792),(1366,128655746261056),(1368,1058449279075893421),(1370,8375664079363223412878),(1373,127008761053359),(1375,12483256374),(1376,1058448728716075162),(1377,45943756446828684319776800),(1378,126458467934310),(1379,136352327385145),(1380,15704383542),(1384,67626139844688),(1386,117269494144196338226946082),(1387,1058449279075868826),(1389,122105197422654854925770786),(1390,119856431865872),(1394,102816485294234),(1395,1080966170586767418),(1397,869290946491195534),(1399,986394433816969373),(1404,4611978784841914384401),(1408,1085463728604979342),(1411,1040428282691272873),(1412,1085496717980590253),(1413,11812593834),(1414,391856601444900889),(1416,86871888756769),(1422,864795044317896860),(1423,14831779872),(1428,96768768680081),(1431,65289668897444495090720913),(1435,981868287690530839),(1439,14430126223),(1440,864770299466874912),(1443,869297543829495962),(1446,7859263322892843270280),(1448,62128581246993),(1449,1117012564556595289),(1450,981886983952359454),(1451,106115422871725),(1452,118209245347999),(1453,128657559011482),(1454,118209245339802),(1458,986391685037899935),(1462,14631010397),(1465,6309281904905026920462),(1466,119856968982552),(1467,53199082463666751791022216),(1470,8255135798),(1477,65288783476248604570755208),(1481,4058576456583313965070),(1482,508942495779250208),(1483,85770228736031),(1491,126452159406151),(1494,1117019159747502185),(1498,131953878589552),(1501,124806650757288),(1503,74959230532233083786559518),(1507,1116998273186873401),(1510,563012081130143773),(1515,1040437628540108969),(1517,1035914781552861214),(1521,6641602578040793268257),(1523,1053941280395296874),(1525,126449072070695),(1529,7969822193993922060424),(1530,517946396499173398),(1532,85772108693537),(1535,1035926881885814886),(1540,549472143847866394),(1550,463918595744325646),(1552,96768768680078),(1555,105563586428961),(1556,131957099815024),(1557,67077591801903),(1558,544992735355478071),(1560,131956026073200),(1561,132506654728337),(1562,720663361889706129),(1564,544983388365709337),(1566,136344676868153),(1568,128657491050589),(1569,864793391291850816),(1572,4464575984433388511263),(1573,8633945525140551712796),(1574,544992185599778838),(1575,837756396002205711),(1576,1117021365079072888),(1577,1053968771272630374),(1578,15704998011),(1579,12483256427),(1580,1117012018962522312),(1581,86871888592929),(1582,128655343706166),(1583,128653464657950),(1584,1080963428250927248),(1585,1080943080641011759),(1586,355810211233259542),(1590,86871082909729),(1591,119856432111632),(1594,66526628208672),(1599,86871888822305),(1601,1080990361923018823),(1602,4538290898733994598425),(1603,136349643120718),(1608,136349643407449),(1609,136349911810141),(1610,10469744718),(1611,8633859946850014077069),(1612,131951865233501),(1614,117657945735257),(1616,86871620321313),(1618,981863889644150799),(1620,981870490338172944),(1622,7121285486748886106257),(1623,869295894763380881),(1624,544997683157917728),(1626,1049405239469809719),(1627,563012081935835168),(1630,7121285486749087408273),(1631,119859250683982),(1632,66498041368780108440174737),(1635,810742502201974899),(1637,117655999504470),(1638,7121285486749087408281),(1639,981886983951990811),(1642,1058470170803470504),(1645,563017031415767069),(1646,1053921486031511568),(1647,128652525133840),(1648,837748703783444496),(1654,62871263855890825760309384),(1655,128658296504431),(1656,15436054639),(1658,1053968767111782428),(1659,131949650665584),(1661,68177304944672),(1663,15705358447),(1665,1117010367815032890),(1667,508963388580814862),(1668,105563720712225),(1670,864793393237540897),(1672,115458788237401),(1673,56825306493165181198278796),(1674,981890284366291008),(1675,105563720106017),(1676,1035933478015516705),(1677,1053968769527701568),(1678,126456320352314),(1679,1035945574924869696),(1680,12483256398),(1683,126456723005504),(1690,8080367507011749019670),(1691,508957340729597977),(1692,4243142982560129671193),(1693,4464630027627574779929),(1695,87971601793177),(1699,74960263297668294092652576),(1701,129204428857517),(1702,6174670880),(1703,1080969472007086127),(1704,4612230989720387510303),(1705,869298093518168209),(1706,981890277923102751),(1707,105562780581921),(1708,981890281547448353),(1709,1053921484755968033),(1710,981890282486972449),(1711,1053947876525031457),(1712,1116928445675601952),(1713,1080983767939809310),(1714,8188182587),(1715,292764765259030545),(1716,1053947876122378273),(1717,6174736416),(1719,65891069400000754707030048),(1720,5756032738067560767504),(1723,126456320450662),(1724,247715023680618510),(1725,1053929733710757912),(1727,119857237065760),(1729,119857237131296),(1731,10671570977),(1734,117655864999968),(1735,851283145722814619),(1737,127008761258159),(1738,4538444013425616412704),(1739,119859653337152),(1740,864753257036644384),(1741,87419496103952),(1742,1080983770221772832),(1744,2914833287466285522969),(1745,1116998271307816990),(1746,1117024661869035577),(1747,74961444434258649732603926),(1748,9150666050924948160542),(1749,1117024657037000736),(1750,14630494286),(1752,119857371635742),(1755,136354877866095),(1756,1080990367291924544),(1757,1058455326389821582),(1758,1035914782559625239),(1761,105561371181115),(1762,102264782938136),(1763,102264246067216),(1764,102265051373596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571237 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a01ac41904d9 0x50c37840bd86ca 0x27406340eb8d12 0x4c400480c0824f) (w 0x5a004c127018e 0x1064104819100aa 0xc7441b8356802f 0x17fc1ae836b0ffe)) (q (w 0x5a02ac04b00e2 0x2c40938055106e 0x344025821d0012 0x63c18681310686) (w 0x1c45888037003a 0x19bc01a4017818e 0x77c1f4403580e2 0x17fc0388b11018e))) (q (q (w 0x1562c280ac806f 0x2b60538c5f1b62 0x50c63780550d01 0xdc05385cb015a) (w 0x2426e803508b6 0x260388b11018e 0x12c1208ccd0069 0x2c4406380170012)) (q (w 0x203410c400980e2 0xd5c1e38c62802f 0x17fc4ca831d106e 0x10dc1ae80710832) (w 0x31c00e80090166 0x2cc00b804b024e 0x2419e80c7003a 0x2cc0938437002a)))) (q (q (q (w 0x3ac063801d0012 0x137430b400980e2 0xfec1f984dc802f 0x20ec2d3401d8c2e) (w 0x29e43cb801b010a 0xfdc2ff80530096 0x2ac200dc8690136 0x13442cc88730606)) (q (w 0xe8c25b40358c0a 0xd4135859105be 0x6c0c1851f09fa 0x137c59f804b14f2) (w 0x3400787970596 0x21a42ff85fd00a6 0x31c004813102de 0x2e414483428037))) (q (q (w 0x285c029800318c2 0x21a400d82b70bfe 0x31c004809b0262 0x21a402985988037) (w 0x2409885ff014e 0x9b2004c01b018e 0x15a40f3883b07c2 0x27c0048d57184e)) (q (w 0x13409889490096 0x10dc37984388037 0x1dac0ab867e806b 0x1b41d58064806f) (w 0x1c6102843280ab 0x27c098801b0259 0xe0c02689f68037 0x6e04f801b0012))))) (q (q (q (q (w 0x2372026c8f90095 0xc41ad818f06ce 0x4c451d40858066 0x342400d8009121a) (w 0x3422056c01b0012 0x212058c01b0012 0x8f406080bb0102 0x2c404e890d0032)) (q (w 0x6c0048131015a 0x27400c8318810b 0x4c4042813306b2 0x3462042c01b0012) (w 0x12c10e803b123a 0x6c004890d009e 0x11743d484fd00b6 0x19c037800f001a))) (q (q (w 0x137401981310032 0x6c042890d0c5a 0x6c0048d090012 0x6c004890c80cf) (w 0x21400c8d08810b 0x1ac2042c01b0012 0x2b610c821b0366 0x149c07b81c50979)) (q (w 0x1ac44108d5f02d2 0x2b40d9804b04b2 0xd6c519801500aa 0x345c165880d086e) (w 0x30405d80810a4a 0x19c098823d132a 0x274486862d010a 0x156004801b1a12)))) (q (q (q (w 0x115c292845d0c01 0x6c6848055121a 0xa6a004c0670012 0x92c025401b834a) (w 0x19e152829880ab 0x752042c43b1535 0xb6c46440ad8aba 0x182c46783430f6e)) (q (w 0x198c0a38b5717ce 0x312a058c13118aa 0x182c35183430292 0x9b462a86630162) (w 0x3082058c1310a82 0x2d5c5f382bd0e8e 0x2c462a849f067a 0x357c4a48d688163))) (q (q (w 0x356a058c1310162 0x1db46af8d691322 0x293c4c584308167 0x42c0328585001a) (w 0x325c00c84ab19da 0xc14070868105ca 0x1ba43db80970286 0x110c39d80b10262)) (q (w 0x2401485fd0fc2 0x252c0598c550c6a 0x2c631a8c550262 0x52437480750d8d) (w 0x315405886a3027e 0x2d341fe40b18166 0x1f72063c0090262 0x34629287930a7a)))))) (q (q (q (q (q (w 0x1bc00580b90102 0x94400f80b100ca 0xc341858be7057a 0x1eca07bc1310166) (w 0x103423d858312ee 0x2c07d837d06b6 0xc1400480290e3e 0xc341858be704a2)) (q (w 0x105c043843b0166 0xcc06180b90582 0x3dc08180ff01f2 0xc345f382bd003e) (w 0x7e05981310616 0x1f74058853d0f25 0x2f9c15b834304ae 0x7c6a981310062))) (q (q (w 0x2c05540318166 0x32bc07440ab93ba 0x30c2ab80aa8187 0x32bc5f3807f021e) (w 0x2cc00f8d530262 0x2dc67640ab8062 0x290c59740b78aae 0x344c0878481016e)) (q (w 0x1f8422180310262 0x9340048029057e 0x354c05582b717ce 0x1ba05bc0b3003e) (w 0x2dc04080af01a2 0x2ac15b8be7049a 0x7c6a980b10262 0xe6200fc0310166)))) (q (q (q (w 0x7e00f86a30162 0x2c400f875104d9 0x1a040a48d7a803f 0x7c36387b7029a) (w 0x1ecc2448d4d003f 0x11bc1e987928063 0x1be4c88681003e 0x1f8204dc09b1329)) (q (w 0x2be22180ab8bfa 0x10ec04d80b18f4a 0x3154136806f19fe 0xc4363406f858e) (w 0x1d5409480dd01c6 0x1e4c1e9809900de 0xc64c8868102c2 0x1e4a037c5410c7d))) (q (q (w 0x7c3ee809b8a8a 0x10ec04d40b38bfe 0x1f7400f809d0c2e 0x129a037c06f0bfe) (w 0x35342428059008a 0x27e42a283d1089e 0x7c3df87010f26 0x17fc03787b30fba)) (q (w 0x1ba439d85fd0fc2 0x29543f140598062 0x1e9405787b3003e 0x7c26b406f80b2) (w 0xc437480590f4a 0x10741a6409b8e76 0xad406d862f05e6 0x2bc13b8278815f))))) (q (q (q (q (w 0xf9c21e8426815f 0x7c2208d6a816f 0x2ba061c0590f4a 0xc9c05080c30036) (w 0x1d5413287e3016e 0x1643d280970ba2 0x1efc39d80310dd2 0x1643d28c750e02)) (q (w 0x1d541328a5b003e 0x1e9401886e90e76 0xdc403d401b80b2 0x164058407b88de) (w 0x25ec03d8a4e8143 0x7c05084d701a6 0x1ba402c87a5012e 0x1d543df87010062))) (q (q (w 0x1f8c00d84910e76 0x7c0508d6a8037 0x2be2cf883080f7 0x17a058c01f1ad5) (w 0x124c3638167060a 0x26c062807b0902 0x233a00dc01b0fc6 0x7a45f381d70482)) (q (w 0x38413482e50216 0x1ee0b380a9060a 0x26e15e82410685 0x2f9c11d81e91615) (w 0x129a04dc1670136 0x31943c940b78bba 0x1fc04d80c38096 0x25c00f81090216)))) (q (q (q (w 0x1ba439d80590f4a 0x124c36381670062 0x7c061409b8902 0xa52061c7a5012e) (w 0x9042fe81d9144a 0xc341858be70186 0xc4374873b0136 0x124c363807b00b2)) (q (w 0x17ac037801b0902 0x1643d28097003e 0x6e01886e90e76 0x1f8a018c0c51a69) (w 0x6e05080b10036 0x6c35184530155 0x1661e781468037 0x16200dc01b0165))) (q (q (w 0x2d5c02540598556 0x1ee0e6804a80df 0x12a04dc3610635 0x14b402540a1896a) (w 0x2c623587648157 0xffa059c3a50095 0x65c437829b04be 0x3466d8826c8187)) (q (w 0x1bc2021c0430db1 0x199c02540db8392 0x168c2ef883081ef 0x184207cc26d0566) (w 0x12a07dc4cf046a 0xeec23740ff81fa 0x42609e804a8207 0x42e1a383090c65))))))) (q (q (q (q (q (q (w 0x1b5a093c1f904d9 0xec29b40fd81fa 0x49609285368267 0x12a09ec5e11ad5) (w 0x1bec1cd41018202 0x40c6b5846f0f1a 0x109c2538537004e 0x64414c4169949e)) (q (w 0x6ce4cc86b2831b 0x18720e2c23b1a95 0x7720ccc1990a92 0x13c433841cd8652) (w 0x4943a441cf8e5e 0x1ed2092c0971a06 0xbc19941d787ba 0x368c2b986ea805f))) (q (q (w 0x157c3f041d98db2 0x15143ea41dd8fb2 0x14f43c841e78f22 0x5dc0ba820a8413) (w 0x8d6304868682ef 0x3f211dc0971b4d 0x159439c40fd8552 0x73e43f81ce847b)) (q (w 0x16dc56482a900c1 0x8d43cc424b955a 0xf1a11ac06b0dde 0x108c377879902da) (w 0x5b611a846f00d6 0xae04b802b0e5d 0x8d626680010ca9 0x1e2a10bc2170095)))) (q (q (q (w 0x133c1b142578942 0x96e413866884b3 0xed213bcd6f0f75 0xed213cc5ed0c52) (w 0x3543c742899882 0x167c24383b50b76 0x1d6c3948bc70eba 0x3562f6874f0dee)) (q (w 0x9941538785052d 0x17b41da84870e86 0x121c1da428d81ae 0x9e41468775052b) (w 0x169c2f680d501ae 0x11c41df811a81ab 0xfac06b805b012e 0x35400480290ed2))) (q (q (w 0x3562d385ed0222 0xb0c092c1250051 0x3542b087550e52 0xa543a142798b4e) (w 0x814014428d8bda 0x129c14ac087012e 0xa22159c0d70557 0xa3415985610bda)) (q (w 0x169c06a827901ae 0x9ec62c846484f3 0x14440c7802300fe 0x133c584834507de) (w 0x240988d091abe 0x35413c890d0c5a 0x15a402585610222 0x9dc3a640d58b4e))))) (q (q (q (q (w 0x3543b28d550f72 0x1cbc154879a81ab 0x9de3b087490f32 0x1cba0dbc111036d) (w 0x9ee3cd82f107ae 0x345a144c0d504ed 0xa2406a82b38222 0x46e01d811a81ab)) (q (w 0xa263a4853d0ead 0x1fa215ac77d04d9 0xa2406b873d02a2 0x1a6c29e80d50d36) (w 0x35414480d704f6 0x1a6c06a82b50d36 0xade2ae846a84f7 0x1a6c15fc53d0ec1))) (q (q (w 0x35413d82c18ede 0x20fc14a81f884f7 0x9b415589f885b7 0x9e46678cbf0e5e) (w 0x9e606a827b0222 0x1ccc15382db04d9 0x35413c877d0f72 0x313c0ea427984f6)) (q (w 0xa40fc83dc83ab 0x1dbc68a82be83f3 0x51406a827904f7 0x9e406a827a84f3) (w 0x9e661c869481ab 0x9ee1e684911a99 0x1834155c44d088d 0x1e6a156c27b055a)))) (q (q (q (w 0x353215fc67915f2 0xb6e2dd844f0c9a 0x17a428585f50cb1 0xcd411982db1012) (w 0x1d742cf85bb089e 0x1bdc3a784e50d0a 0xf4c5e387290eb6 0xb6e2b686730e92)) (q (w 0x732179c0cf0a91 0x1d043f788610baa 0x34c29d42f58f96 0x293404884c90a92) (w 0x994153822f0466 0x1d0c38487cf0d12 0x73a117c5d509ca 0x19c43048087132a))) (q (q (w 0xbd41178d510fa6 0x73e29082db1ac2 0x5442b580d305e5 0x1bec397879b04da) (w 0x15b429084e5039e 0x1b6a0a8c2db0baa 0x54415f81cf8baa 0x180c6a6415185b6)) (q (w 0x8e40d485b8845f 0x1bdc3a780570ada 0x15a43ae82f905ee 0x167c6a383970662) (w 0x1d6c3948bc70eba 0x7320d4c1510e92 0x232c43085d50a42 0x7363a087ef0f96)))))) (q (q (q (q (q (w 0xc4c149802d0c61 0x7342b48c650662 0x1d043f7826505e2 0xb63e587070f32) (w 0x7361de85dd045d 0x7240d389b50471 0xbc42cf85b51196 0x175439a86f50e86)) (q (w 0x8be18a8624834f 0xbac11c81a31255 0xa9c02b856d05da 0x247c29887cf0e12) (w 0x73c0d382a710c2 0x54402b81a9005a 0x1f9a016c2770ada 0xb430040578822))) (q (q (w 0xac0928126805b 0xf040148729178e 0x4963ad802d01aa 0x1bdc3a7811103a9) (w 0x340c23741278ab6 0xf44093804b0402 0xb406a81250eae 0x14dc0e684d6824b)) (q (w 0x1c1c3a087ef10b2 0x40a093c35f0f96 0xa401581270886 0x49401680d50782) (w 0x96402541258c02 0x2b602480ac824f 0x19242fa83710cc9 0xabc2468ad515b6)))) (q (q (q (w 0x1ac50688cb03c6 0x1e643cd844305e2 0x49c233878d0df6 0x3541e08d210052) (w 0xa540fc41518e92 0x1e543978ac70b5a 0x133c092879902a2 0x1972016c0d5005a)) (q (w 0xcb435b858509b6 0x99462187750b3e 0x882092c7450e56 0xfd433d81bf03b6) (w 0x1dcc06a812508f2 0x4963a2872b04ca 0xa4221809702d1 0x1cac021812502a3))) (q (q (w 0x49601687730222 0x1cac021834902a1 0x35408881250726 0x40a021c02d0ee6) (w 0xf0401484430056 0x1d843b980d50086 0x310c6b2402b805a 0x1dbc2ad80438e8a)) (q (w 0x49601687610056 0x27fc16188ab0051 0xae092802d0056 0x1cba016c18b0a61) (w 0xfe430941258c8e 0x5a60a2802a82a3 0x14940d1c3691189 0x8fc4c4815106b6))))) (q (q (q (q (w 0x3543008019099e 0x356088890d1a12 0x5a43a2875f0af5 0xae01580d50056) (w 0x111a06ac8590fdd 0x9ec4e185930896 0x1204062868e82d3 0x12a0d3cd6b094e)) (q (w 0xac32741a99866 0x73412585f8839b 0x189c01441cd8056 0x345c2ec83ec839f) (w 0x4440e687691abe 0xc425341cd8056 0x1dba0eac4430063 0x84c02541e38a7a))) (q (q (w 0x84e2f2863e83f3 0x1ce2119c0a50d11 0x9dc17885650a62 0xe5c68e8cf11b6e) (w 0x349c0218239839a 0x73a11cc1cd0472 0x2afa0e7c087012e 0x1e6211fc7ef1b2a)) (q (w 0x1aa125c0971302 0xb3411f42599546 0x181a11fc26d0eba 0x214213bc5450876) (w 0xa4e2688c5d0b5a 0x13741c98b1f0d5d 0xa435586170876 0x129c04380970116)))) (q (q (q (w 0x169c13682930e86 0x8fe11c81cd047e 0x168a027c04f0095 0x2746e287870bbe) (w 0x189c394875b04da 0x31411c85a7047e 0x16ec2ef85308527 0x25c6818030857f)) (q (w 0x1ca42d382930052 0x1ad2149c4a70063 0xe4c40c86af092e 0x185c349843b09ba) (w 0x134414980870116 0x8fc11c81cd0b5a 0xc442887290b4e 0xc611f88590e52))) (q (q (w 0x8e601881cd1a39 0x8f6153823d158d 0x8fe0e68cf10061 0x722149c5650d75) (w 0x8e411f8db7047a 0x9b2018c1cd0062 0xc41ef42399a4e 0x8f601887451b86)) (q (w 0x8fe03582770051 0x7340188d270479 0x1d6c2e787ee8063 0xc60a28030847b) (w 0xc43a288590ee9 0xc60e680311a4e 0x1d72039c17700e5 0x19dc01841778952)))))))) (q (q (q (q (q (q (q (w 0xb365738748839b 0x5da039c22b00e5 0x11f20bbc74d059a 0x8bc48942db94da) (w 0x5d40cc422f818a 0xfd405e4175834a 0xa205ec435086e 0xe5c04380970f06)) (q (w 0x8045ad41998b4e 0x3520d2c5ff07f6 0x69401481030886 0x3562d384a7018a) (w 0x314240868f1a05 0xb342538d4d08de 0x18642d385ff01aa 0x191206ac199072e))) (q (q (w 0x1a3c4b5843b092a 0x75401483fb034e 0x44425380c51226 0xe5c0cc80d50f32) (w 0x5d414d40d58b4e 0x33e1328bf5019e 0x9b206ac5fd01a9 0x174a081c0d50e7e)) (q (w 0x40c03181758bfe 0x3562fe85a701aa 0x99425682030535 0x40e2b4872f012e) (w 0x139426b80d3019d 0x5d406a8103012e 0x340c1dc40cf8052 0x35406787490e52)))) (q (q (q (w 0x1e7c07b40cf8052 0x40e2ff8a7901a7 0x8bc2ee836f0b25 0x5d637d878d0222) (w 0xdac4ca87a91095 0x5d40db803b118e 0x15bc2408491091a 0x12c4fc87950f36)) (q (w 0x36ac08180cf14f2 0x1a0a0bac0d5010e 0x5a42ee853b0ef2 0x156c38187c30fd2) (w 0x36ac53c804b02ea 0xb2c117417581aa 0x44452681b70e4e 0x90428f419993f2))) (q (q (w 0x231c1b582cb1096 0x66401d85bb0e4e 0x1e543cd856f0902 0x33c53c804b09c2) (w 0x36ac081812504ca 0x5a20ccc17501aa 0x1c0c3e187e9016e 0x36ac0ba81990ab6)) (q (w 0x1ff464340b781aa 0x1ff440341758876 0x2dc21d81750ab6 0x2de06a8103019e) (w 0x2dc067c3910e91 0x137405e40b781aa 0x2de2ff80b6817b 0x178a081c87f0e61))))) (q (q (q (q (w 0x144c14641758e32 0x66606a872f0e66 0xed43ca856f0f35 0x35c2f68dab073a) (w 0x69605b80d50efa 0x281a0d3c4430475 0xa41ce8a5907c6 0x35c0d2843b034e)) (q (w 0x3543be81990bda 0x17fc06a80cf016e 0x1cbc14a893e81af 0x17fc069856912a2) (w 0x17f405b80d501ae 0x1d5c342853c816f 0x35625780d38e92 0x2dc1cb87790831))) (q (q (w 0x1e6206ac0d50096 0x7a06bc7e70ab6 0x17fc06a41998ac6 0x6962ec801a81ab) (w 0x190c00f41a784da 0x69605b81a50096 0x64414d82cf0415 0xb6c1c9835b080a)) (q (w 0xa404b80c50226 0xa745f941138012 0x101401081910532 0x133c1c985e306b6) (w 0x4fc34c8409036f 0x44c6bc826f106e 0x12c04b81310222 0x16c0048029099e)))) (q (q (q (w 0x3540d280b702a2 0x133c19041138b4e 0x44e06a8113034e 0x106402582471575) (w 0x2dc089879f14f2 0x26241ad411381aa 0x44a0d2c4cf02a2 0x315429e41138bfe)) (q (w 0x44c3ab81130e92 0x6dc16d41a78bfe 0x184a0dbc4cf012e 0x5440db840908ee) (w 0x16c00480290262 0x44413e81430ce6 0x3540d384cf016e 0x15742d340d58226))) (q (q (w 0x44c06a804b0eae 0x50c33987790bfe 0x13dc05bc0b70226 0x261c04e8dc481ab) (w 0x189c6bb8bb5047a 0x33ea088c0e5016e 0x4443f480e5030e 0x173c2ea8873018a)) (q (w 0x44606a8abf01aa 0x17b404389d50871 0x2eb4253811387f6 0x16b42628d77176a) (w 0x21cc42880e5016e 0x1d0412c8028834f 0x4440d3873300c6 0x175407285db0b9e)))))) (q (q (q (q (q (w 0x5ec11a411181aa 0x69e22783d882f7 0x8f20dbc2090fa9 0xe1c52741d581ca) (w 0xa404b81d50886 0x35405b805b0012 0x1b7c39741118222 0x4462ff811083ab)) (q (w 0xa6c14c827300f1 0x352013c027032e 0x131408940798bfe 0x1e206ac8730b5a) (w 0xa406a81138d0a 0x1d5c2818729012e 0x3943ad80b70ea6 0x21ca06ac11100f2))) (q (q (w 0x44403c874904ee 0xa46818a1e8403 0x1d2406a81130402 0x39405b87530eae) (w 0x14da06ac11100f2 0x1d22013c4a7004e 0x1d6c05b8753189a 0x24014809701ca)) (q (w 0x1e408880d50e52 0x5e0ed801680f3 0x2a8403cc5ff00f1 0x17fc3fc8396816f) (w 0x4460288aea81ab 0x23a42fa89070b0d 0x9940d38d4d0de2 0x1a9c37786eb05de)))) (q (q (q (w 0x139403c86e30dae 0x96012804a8227 0x15dc1bd41a794f2 0x69c0d089490222) (w 0x44c1cb8a790096 0x17fc06a85fd0a42 0x44e393848281ab 0x1e40d3c6a70b51)) (q (w 0x8062e8872283b7 0x2d5206ac5ff01aa 0x1b741ca826d047e 0x80e03c82ef0dd6) (w 0xe5410186770ddd 0x80e2ff807901aa 0x37146c683fb05f9 0x2ed46bb83d1130e))) (q (q (w 0x3546908873047a 0x82633b826d0406 0x82e091858b0259 0x354104822f899e) (w 0x82a104c5ff0406 0x82410187f90f3e 0x1c8a06ac5ff01aa 0x19b206ac0d518aa)) (q (w 0x17fc06a42039356 0x826254873281ab 0x2a8211accb70e65 0x324206ac07901aa) (w 0x32642fe8005179a 0x5844f78d4d192a 0x76c0b1831d02ba 0x245c6d441db81aa))))) (q (q (q (q (w 0x1b342a8899e8477 0x8ea11fc68b0d8a 0x35437586f10cbe 0x324211dc07903b6) (w 0x9b212cc46f1026 0x8fc12c83db1b8e 0x1fa440387c884df 0x57413786a50d92)) (q (w 0x35411d816102c6 0x1418e82588477 0x245c0b0816302ba 0x1e40ed80d50476) (w 0x8fc40987da8477 0x201c48c423f8ab2 0x8fa12cc6c90fd2 0x8fe12c85591036))) (q (q (w 0x1294267855d01ed 0x57411f831d000a 0x8ec133816102c6 0x17f40ed80d500f2) (w 0x3544fc864f01ab 0x57614986c481ab 0x76e4f783410b81 0x8ee3558d3b0fdd)) (q (w 0x1aea02cc08f00b1 0x1a2c335860f14c2 0x3244249886a847f 0x35211fc9ef047e) (w 0x91c02540d58bfe 0x74e0e9804a848f 0x12a0d0c1a10095 0x212c025419b8336)))) (q (q (q (w 0x14e029804a84b3 0x12a10ac2150095 0x92402542198432 0x86e10d804a8493) (w 0x12a133c1f70ffd 0x14402542418482 0x90e121804a80a3 0x12a137c1f71181)) (q (w 0x7dc4d74273926e 0xa3644d804a84fb 0x12a149c8970095 0x182c02542cd956a) (w 0xbae583804a859f 0x12a162c2c50095 0x23b402542ed9616 0xbd6414804a85e7))) (q (q (w 0x12a17cc8170095 0x279402542fd926a 0xc36610804a8617 0x12a187c6150095) (w 0x7dc08c43119422 0xc4e319804a8233 0x21d20bec17d0095 0x784025431583ee)) (q (w 0x71e0e3804a83c3 0x12a0d5c1ab0095 0x2b04025431995ae 0xca629c804a8643) (w 0x12a196cd8f0095 0x23240254341934a 0xd1e6c9804a868b 0x12a082c1050095))))))) (q (q (q (q (q (q (w 0x2ca402543498d82 0xd5e6dd804a869b 0x12a1afcabb0095 0x98402543659602) (w 0xa46148804a84c3 0x12a1b1c3630095 0x2d7402541938326 0x326064804a86cf)) (q (w 0x12a129c2530095 0x29bc02541b5836a 0xdbe28d804a86d3 0x12a1b8c38d0095) (w 0x7dc274407d80fa 0xdee31c804a86e7 0x12a122c2450095 0x83c025410b8216))) (q (q (w 0xcae195804a841f 0x12a1a8c3510095 0x2f5c02540fd81fa 0xe0e390804a86fb) (w 0x12a0e2c1c50095 0x7dc0cc438796b2 0x446088804a8333 0xa2025c2d70095)) (q (w 0x156422a41f78012 0x17fc03c86e70dd6 0x287c04c857485af 0x307401d812d010e) (w 0x27ea1c6c1f70262 0x3712088c11100a2 0x264427b823d09de 0x7dc0988111032e)))) (q (q (q (w 0x371a088c2d701aa 0x1c3427b8dc502a6 0xf546e341538262 0x6da1c8cbb51a42) (w 0xe4427b41b79aee 0x3540fb811102a6 0x17f42ff81b705ae 0x4c43868bf88223)) (q (w 0x6de549868682a7 0x16a216bc44509f1 0x1e62ff80790786 0x154a1c8c13113d9) (w 0xc740db43998aee 0x366c24983991322 0xe440028149029a 0x17f42ff81f70012))) (q (q (w 0x6dc342822e836f 0x44406a81310036 0x2284136407980f2 0x169c03c8c570bfe) (w 0x1d4412381e080f3 0x17fc06a807914f2 0x60203cc0b70222 0xf0c38940b781b2)) (q (w 0x3ba06ac0790062 0x36609881550e1a 0x21ba088c0df1869 0x21c21c417b82f6) (w 0x1e4300418186ba 0xd765ca8bb4836f 0x1d143ba85cf0471 0x314025423980f2))))) (q (q (q (q (w 0xe463a582be8097 0x8e438a82a90b35 0x344440c8dc88737 0xfec1b3811d01be) (w 0x1d744398685070e 0xe461538390823b 0x65c14c81811009 0x16b41fd84c5023a)) (q (w 0xa9c06a875d0722 0x35dc34285ed0472 0x371a08ec39b10e6 0x344400a83830b42) (w 0x1a1404f83fb0872 0xe42bf401590e6 0x1b4034850102b6 0x1441b280070b7a))) (q (q (w 0x11bc6e383cb00aa 0x348400a8187014a 0x14c200ac5cf1aee 0x47400a81970592) (w 0x6dc06a839b1aee 0x19d200ac239054e 0x21c21f83d30682 0x7dc3b08a1f071a)) (q (w 0x173c23140398ed6 0x1d143b587750072 0x7dc22180d500f2 0x1c4406c4039802a) (w 0x15606a80150072 0x21cc6e481111b8d 0x55c0aa80ef00aa 0x4c406a8039029e)))) (q (q (q (w 0x4c43864015802a 0x1560e487ee8073 0x8f4034cdb704d9 0x6c43644015802a) (w 0x35668f8278814b 0x5206cc0791279 0xa9469c40ef8cee 0x4760728d648223)) (q (w 0x3572077c7f901dd 0x1c34686415788d6 0x4aa0c0c13100f2 0x564386412b80a6) (w 0x1b6404b8336830f 0x3ba0d8c1f70ece 0x1c3200ac0150bf6 0x21c09440ef82be))) (q (q (w 0x1bbc22181d8836f 0x75e0eb87b883b3 0x87411b81e119c1 0x2f1c3ab8289066a) (w 0x16a20f0c0790e8a 0x175403c80150056 0x71c02e8218846f 0x17653881a100a6)) (q (w 0x86600a857b03c1 0x8da11cc159070d 0x17600a81e100ba 0x1dcc3b78cb10ec1) (w 0x86403580d6846f 0x76406f832b063a 0x5401581e10baa 0xf74052423d80f2)))))) (q (q (q (q (q (w 0x8f410c80d7054e 0x7842ea8029046e 0xcaa052c079002a 0xe1406b80510096) (w 0x764132821901ae 0x7842ea8029046e 0x12e00a80790056 0x86406b83dd0199)) (q (w 0x2940eb83eb0096 0x7842ea8029046e 0x12e02e801500f2 0x1e400a802b034d) (w 0x2962bd80d280bb 0x1c3427089e90359 0x4c402e80a501ae 0x36a025c04b03ee))) (q (q (w 0x17636c86ef0836 0x1740fb8443177d 0xac36b86ef0836 0x1e1a02ec079002a) (w 0x294435a40a5830e 0x167c05286850316 0x29603c875b0eba 0x943ba80af0051)) (q (w 0x2bc0c389ba815f 0x1f7c3ba40af8ee6 0x543b980af0d6e 0x2be02e80a500f2) (w 0x8e447d80df06cd 0x61c11d40cd8462 0x33401482a70392 0x1740528079005a)))) (q (q (q (w 0x61c482402d815e 0xf4c3cc405580aa 0x241407786871a9a 0x1543f78c930392) (w 0x17405280af005a 0xe40d489f6805b 0x12c00a8079005a 0x7f46b2402d80ba)) (q (w 0xb415385d5066a 0x12e0ef87568073 0xb445880790085 0x37c312404380f2) (w 0x1d2401c879880ab 0xb41cb85690086 0x1da43ac83968073 0x1d6436c404380f2))) (q (q (w 0x15a43ac8d1680bb 0xe401680430af6 0x49c07b402d80f2 0x1e411b4039899e) (w 0xa9c1ae826c8087 0x29e416180290086 0x10e00a802d0072 0x10c3ad80570ee5)) (q (w 0x1e400a802d0072 0x15e135834a8087 0x133c0d2850f13cd 0xb0c0a08028814b) (w 0x30b2057c0a500f2 0x133c16180290852 0x10c057802d002a 0x2da057c015005a))))) (q (q (q (q (w 0xa7c1688c090382 0x1e6205bc1c90546 0x21cc057826d0ad2 0xb401c8043014a) (w 0x6ec4f34043802a 0x6bc0c740af899e 0x336060828511aa 0x32d436540998132)) (q (w 0x4c40aa84490132 0x9b204cc0af03ee 0x1e401580d900ba 0x26202ec0150086) (w 0x174021800902ea 0xb403c802b122e 0x2e2c02b4099802a 0x1124366832f053a))) (q (q (w 0x8ac0aa814f05e2 0x2643ad87e70fde 0x1e401c8131015e 0x54021800902ea) (w 0x9b201cc05d005a 0x1e401589170eb2 0xe405288730086 0x19dc015c015005a)) (q (w 0xe6072804a805b 0x10e03c818b05a1 0x12e03c81cd0dad 0x223c27587fd0359) (w 0xb406780251116 0x54015850d00f2 0x15e01580e50ace 0xccc10e8133042d)))) (q (q (q (w 0x51404b82d1037e 0xdba02ec2f104ca 0x6b40c38043037e 0x99402e888b0222) (w 0x1e43bf80cf111e 0xa400a802b01ca 0x15c021c02d14f2 0x1ad202bc02b0bf6)) (q (w 0x1d240258bcd00aa 0x3946b287570eba 0x11743fe40558056 0x223c44584eb035a) (w 0x2402a8025019e 0x10c00a802b00f2 0x159c02b8393069e 0xac2fd802b01ca))) (q (q (w 0x5dc08e802a8087 0x1dec017872480ab 0x1dfc447888b073a 0x39403c80550efa) (w 0x12017c1770056 0x44450281ad030e 0x33c0c0804a80ab 0x9b402a877e8097)) (q (w 0x940148d9d056a 0x1e40bb802f04ca 0xbe01580e5002a 0x222a02ac0790581) (w 0x1e402a8157028a 0x3564150832a80ab 0x11ac3dd89f305e2 0x1543ac82650162))))))))) (q (q (q (q (q (q (q (q (w 0x39403c802f0096 0xaa017c0430056 0x99405b40398072 0x1dbc3f487b505e2) (w 0x9b42ae87030f86 0xac07280790072 0x55c2ae811e8073 0xadc3a6404b80f2)) (q (w 0x1d642bd40558eae 0x1e401c804b00aa 0xac2fd8043005e 0x1e406781cc805f) (w 0xe4c2f582da8073 0x10c1a3835a8087 0x1b4c14a84cf02a2 0x10e00a802f0a42))) (q (q (w 0x10c0e6885d0ef9 0x1b4c01c829500f2 0xe600a802f0a42 0xe601c8a790059) (w 0x1a52016c0cf0059 0xa435b84450752 0x945e685450ec6 0x1dd43b787611b3a)) (q (w 0xbc41f2835e804b 0xb4012826d0efe 0xac26780e500f2 0x159c01c802f002a) (w 0x78a012c02b01ca 0xac0128d1701ca 0x1484369814500f2 0x82c0128015005e)))) (q (q (q (w 0x4c40178015099e 0x5601585fb004a 0x963b785270ed9 0x4b4043818d0099) (w 0xae098801500a6 0x27e4016c0150c9d 0x61c367402f802a 0x3bc1bf40398296)) (q (w 0x1e401582a7120a 0x1d4407786948057 0x229a021c6d9033a 0xae0cc80430056) (w 0x1e401680151559 0xb400a80608087 0xb400a85f88097 0x13415485b6809b))) (q (q (w 0xb400a80430096 0xc401680150056 0x5601785fb00f2 0xae03c80310daa) (w 0x1dd2016c0151471 0x732017c76d0c46 0x5403c86d5024a 0x10e1fd84028063)) (q (w 0xc2025c2090e85 0x1b7200ac0151472 0x17ec01540318db6 0x9ec1554015802a) (w 0x1aec48c879a8057 0x560168014809b 0xb63b984ff0ee9 0x15661389910a8d))))) (q (q (q (q (w 0x5202bc2330fb5 0x134c130405d858e 0x66c10a4061802a 0x13cc5dd824100f3) (w 0x5413081d300de 0x18b430d8d988133 0x1dbc3b1810901c2 0x16cc00a80610132)) (q (w 0xc3c31688508133 0x1b6408480c501c2 0x29600a87630e56 0x13c174863d0cf1) (w 0x2c600a81090632 0x38410e870f0665 0x74c3ca80b105da 0x18404c85fd014a))) (q (q (w 0xc740f240b1802a 0xc8401d804f0b22 0x2de00a87f90212 0xccc1f982e90b01) (w 0x74c14981ef0aaa 0x33e00a821d04c2 0x28743738dbd094d 0xa431580cf0712)) (q (w 0xbb4070821d061e 0x74c05880b7018a 0x2642fe80a504c2 0x422030c01500c2) (w 0x18b448680e1009e 0x5404c85fd00c2 0x2c4409c810480c3 0x29657780148133)))) (q (q (q (w 0x5204cc0990029 0x9a400a40b18dda 0x33e1808014816f 0x52069c3070029) (w 0x74c00a40d783a2 0x36e070801481b3 0x5206fc0e30029 0x37400a40e185be)) (q (w 0x38e182801481bb 0x52072c2e10029 0xb8c00a411185ca 0x4961738014823b) (w 0x5203dc07b0029 0xb6400a41278606 0x50618480148267 0x520a7c05d10c9))) (q (q (w 0xb3400a41519186 0x5de0f8801482af 0x520c0c5af0029 0x25d400a418796ca) (w 0x63617980148317 0x520cdc2f50029 0xa0c00a40a18142 0x6961878014833b)) (q (w 0x520d3c61f0029 0x32f400a41a98622 0x6be6568014835b 0x520ddc3130029) (w 0x233c00a41c1945a 0x73641d80148393 0x5203ac0750029 0x1b0c00a41d1862a)))))) (q (q (q (q (q (w 0x75e190801483a7 0x520ecc94b0029 0xca400a41e1968e 0x3fe07f801483c7) (w 0x52037c06f0029 0x153400a41e5865a 0x7c64c6801483df 0x52082c1050029)) (q (w 0x1dc400a41fd86ae 0x82e27980148413 0x5210bc2610029 0x2a400a42198522) (w 0x64e0c980148153 0x52064c0c90029 0x2b9400a423384a6 0x6d60da8014846f))) (q (q (w 0x5202fc05f0029 0xdc400a423986d2 0x1f603e80148477 0x520b8c1710029) (w 0xdec00a40f381e6 0x4060808014847b 0x52085c10b0029 0x42400a42539126)) (q (w 0x2ce05980148213 0x52130c3a10029 0xd4400a40e781ce 0x99602e8274802b) (w 0x63a013c05d004d 0x17611b80a104e6 0x13d2050c0610425 0xa9c3ba421380c2)))) (q (q (q (w 0x3843d042698b96 0x90c1a6426b84e2 0xc7c658895484e7 0x9d601484f51852) (w 0x18426880a104d6 0x171c01d830a84f3 0x10ec2c7869f095a 0x299c5278b5b0422)) (q (w 0x51c218809701c2 0x63c27a88e718be 0x9ac01482790302 0x28403084d100f6) (w 0x1e5c4af821a84f3 0x9ee13c80a107f6 0x12b414d803b03f1 0x940a741f9812e))) (q (q (w 0xba410e8b1d0666 0x2a14088825f03f2 0x239c62f81470bfa 0x9ec01482750426) (w 0x1b32012c06104f2 0x9042ba84430392 0x8241f1818f06da 0x120a7c07b16b6)) (q (w 0x53e0fb814f01b6 0x53c04cc0ed0131 0x286050802500c2 0x4141b0896f16b5) (w 0x243468c8d1701b6 0x7dc050814f8c5a 0x286012806100b6 0x1794052847f18b5))))) (q (q (q (q (w 0x11fc01c41f9803e 0x7e43168d0901da 0x18400f85e50142 0x11fc0a54039804a) (w 0x9401c801f0bfa 0x9b200fc0610bca 0x92c3ec4025828e 0xdb443f84430dde)) (q (w 0x167c66d40398052 0x7746778cf51a36 0x36c00f85ff04da 0x3640a382d480c3) (w 0x3b606c863e8143 0x3b20dcc2a70371 0xe2076c0d919fe 0x3b45ad826b07c6))) (q (q (w 0x36426880a101c2 0x78c2bc82ec8073 0x28601c801f09a6 0xa4076c3331381) (w 0x79410e8249034a 0x39409282e9018a 0x2dc1a482ec834b 0xe400f80a1034a)) (q (w 0x174403080b08143 0x3b2030c0a10072 0x314014821d0492 0x49413882e903ca) (w 0x63a076c4d101ca 0x3b405b834900f2 0x8e401c80a100c2 0x13c17c4039803e)))) (q (q (q (w 0x1e62ff8061921a 0x53a050c01f01b2 0x7dc02d80a10bfe 0x1e6a01cc01f0072) (w 0x17ec00f405780ae 0x18d427a401f8072 0x28600f80d90073 0x12025caa30095)) (q (w 0x63c076c2410392 0xc720a7c07b0412 0x2db40c78d4d058a 0x8dc00f81e10316) (w 0x14c46ce41a58142 0x8cc00f804b034a 0x696050811105d2 0x26430081e10009))) (q (q (w 0x3fa050c0a1034a 0x1ae46d840ff854e 0x180406286350432 0x28600f80a109ee) (w 0x110c1b086510209 0xedc68c8d17121a 0x3b45dd410583ee 0x71409f820b16ea)) (q (w 0x18d46d880d9031a 0x26408284f70d36 0x28600f80a100b6 0x2e2059c0b30051) (w 0x3b606c8193033a 0x10da082c7f90169 0x2dd20cec80d03fa 0x69622e84a70116))))))) (q (q (q (q (q (q (w 0x6760d281930339 0x4240eb8591167d 0x3140ce41a5842e 0x41402584f7034a) (w 0x12c05980a1003e 0xec08440b3803e 0x4162538537018a 0x7c6b180b30071)) (q (w 0x1be40d88d168073 0x51468c8d5d1b72 0x17f436c40b38bfa 0x16c059819d847a) (w 0xe6050801f0072 0x1dd2050c0ff0ec9 0x3f436c40b381fe 0x134c0c640fd9b46))) (q (q (w 0x1d0c05987ee834b 0x28605087b88167 0x113c1e680450209 0x1be431b87610952) (w 0x28403480ff0ece 0x75439c40458166 0x1bba022c5ff008a 0x11405986d501fa)) (q (w 0x11600f80390bfe 0x2cc2e680a10e65 0x7c01c85ff008a 0x17fc03080390bf6) (w 0x1daa01cc03901b2 0x1dcc39587611892 0x33fc00f84b6808b 0x364058401f8072)))) (q (q (q (w 0x174416a403981be 0xb5201cc01f0072 0xe601c869b034a 0x16c16b870d0229) (w 0x6940988cff0052 0x14c08440618476 0x8ec1a2857680d3 0x1a416a40a181be)) (q (w 0x141a07ec01f01be 0x3f405085970862 0x134411d80290b2a 0x7c01c80df00d2) (w 0x3f6098812a8143 0x349c6db833902b9 0x1fba059c0b304da 0x31d407fc7b90b9a))) (q (q (w 0x14c5b682190166 0x8ec014806901ba 0xb54059c0a1003e 0xf4c37f8076820b) (w 0x31d46548489091e 0xd1406e85d71322 0xd842218c390932 0x126c5318c5318a2)) (q (w 0xe411d8029020a 0xe600f80b30142 0xe6203bc01f01fa 0x8ec386801106ca) (w 0x14409680dd16da 0x14409681930c6a 0x28403b80dd02a6 0xe600f80390262))))) (q (q (q (q (w 0x1de00f80df00d1 0x10ac69a809b0b81 0xf8c043809b8052 0x14c1a28b5b04a6) (w 0x7c06f823b00ee 0x1a467f84b680ef 0x1cda034c077003e 0xe40d2818d0bf6)) (q (w 0x18f2050c2d500ee 0x2ce637805705f6 0x2cc4c88a4b16e9 0xbb46ce8005043a) (w 0x30c402580d90bfa 0x37405085fb0c6a 0x7c11d803900d2 0x37c095406980ee))) (q (q (w 0x1de0348131003e 0x28600f80fd00d1 0x1c34008820f17c5 0x60411380e1058a) (w 0x144096819309a2 0x184098823b02a6 0x37401c806900ee 0xc3200fc01f0142)) (q (w 0xe6104818f059e 0x12b401f8cdd11a1 0xfe62f831f11ce 0x146099828b0a7d) (w 0xe00180070335 0x4ea003c26911e1 0x6a45dd80b90486 0x4c406980f50282)))) (q (q (q (w 0x1ec139818e80c3 0x1de06a877280d3 0x1d9435b848b0ee9 0x92050c76d0ec2) (w 0x2ce0eb802593f2 0x135405cc0f7003d 0x363207ac0d901ab 0xc742c881b5167e)) (q (w 0x2dc07b803900d2 0x2cc03d801f01ea 0x53c1398ca08073 0x1405c84d50216) (w 0xe606c80390132 0x8a41b5803d05f9 0xa44fc816c8133 0x1a404c890d063a))) (q (q (w 0xe407a80b70376 0x2cc00f80d90266 0x1d9204cc0b10073 0x68410a40b98196) (w 0xe408881ed0197 0x3c01e40f5803e 0x3d40c7805d05d6 0x7c04c80b3016e)) (q (w 0x16dc13640398072 0x1adc05c80a08133 0x6cc39940a18db2 0x1b5439d87430e5e) (w 0x2e626a83628167 0x2c406c801f0072 0x3f60438a4c81eb 0x55c2be8a3104b1)))))) (q (q (q (q (q (w 0x41604b84ad0076 0x4143a1887f1231 0xba416e810b000a 0x41601485ff023a) (w 0x426122800f0519 0xf8c1fc8051020a 0xe400f8b5b0f42 0x14607a811d01b2)) (q (w 0x262082c109031d 0x26605080b30a62 0x14404c80d30209 0x17fc0a3811d05d2) (w 0x1ec06c8039003e 0x4cc08481ba80a3 0x34c0344099803e 0x474028862d121a))) (q (q (w 0xe407a85ff0132 0x8dc1a480ca80a3 0xe600f803900a2 0x36401c80e10049) (w 0x9406c80b8804b 0x541364051803e 0x71c2be8156802b 0x2062034c3630f2e)) (q (w 0x9b455685f90e16 0x36c00280690052 0x36401c80e1028e 0x7c02880250bfe) (w 0x9b408b839480d3 0x71c2be81570076 0x3840a380c506c6 0x14401280d90072)))) (q (q (q (w 0x132c3204051803e 0xe406281a10706 0xa4034801f004a 0xe0c486405180a2) (w 0x1440d080250bfe 0xf428f4025803e 0x64c0d083b304b2 0x1a6265802880a3)) (q (w 0x266378887904d9 0x3c02880691116 0xbb406481a10436 0x9401c80c5003e) (w 0x1bc0678bba80a3 0x146028820080d3 0x86c007857d04b1 0x144050c2ed0342))) (q (q (w 0x3b2028c01f004a 0x91c13f8ca10006 0x6a4034834301ca 0xdf403782171776) (w 0x74a034c131003e 0x64c00182bb00c2 0x36c0c682ed0192 0xd62001c069003e)) (q (w 0x7c03480030192 0x35402880250072 0xe012805100f2 0xdf4105806f031d) (w 0xc0128601003e 0xc050801e8007 0x3641004003804a 0x1bc410186e0804b))))) (q (q (q (q (w 0x7b40e940398dd6 0x2ac2fe825d0576 0x86c10a804f001e 0x7c00180250342) (w 0x1460a38014804b 0x182456e40618b22 0x12c6a680971b5a 0x2d6a01cc31d0072)) (q (w 0xdac014803900c2 0x63c0be80ab04e6 0x94080800300f6 0x7b45dd4039803e) (w 0x3c2c582150156 0xe4088805d0342 0x14201cc01f0006 0x94080805181c2))) (q (q (w 0x171202ec039003e 0x170c40680290996 0x86c007804f04b2 0xe4062805d0342) (w 0x7c01281010006 0x27e44ef826c801f 0xc2fe800f033a 0x3e00f80250202)) (q (w 0x40400ac49f0029 0x94007801f0073 0xf2001c0030bf6 0x3dc09781570026) (w 0x7c03d818f00a6 0xc00f836f0006 0x62403e8038801f 0x3e001801f001e)))) (q (q (q (w 0x7c009c07b06dd 0x1441b740258006 0x9403e80398202 0x3e001801f001e) (w 0x8ec00f801302e1 0x14c50140138006 0x7c007818f0156 0x309a007c07b0006)) (q (w 0x3a012c1310356 0x7c0098101002a 0x3e001801f06de 0xc00780130071) (w 0x1ec082400f803e 0xc1b7800f003e 0x3bc2514015803e 0xba401683311376))) (q (q (w 0x6140dd80d3000a 0x17fc00a823b0052 0x3c00180130bf6 0x17fc0dd80d3004a) (w 0x61400780030026 0x309c2514013802a 0x4c06e81a10706 0xa400785fb0bfe)) (q (w 0xe001823b003e 0xd4c103882b0269 0x1c44001400f8456 0x29c2568cca8027) (w 0x54024879a802b 0x4a00ac5c90006 0x54378401f8f8e 0x5600985c9003e)))))))) (q (q (q (q (q (q (q (w 0x17fc00fc5c90295 0x1e6a012c013002a 0x33dc16d87db154a 0x134c106869b0b92) (w 0xc012801503ee 0xc01282670c7e 0xb60fd8298804b 0xa01cc1df0005)) (q (w 0x29e4234403d98ca 0x26415c804f8006 0x14600a800314f2 0x1442ff84c10ee9) (w 0x14c2ff88b080a7 0xae2029c0510006 0x1c3c0e5405d88d2 0xd3c1c9862508fa))) (q (q (w 0xcd2030c79b017a 0x121c2f482f715b6 0xc030878b0b56 0x145c3cd86fb0f1a) (w 0x1a642038117018a 0x30f429b80870116 0x14c02e85ed0ad2 0x14400a80030bf6)) (q (w 0x15a404c801480a3 0x14600180510dba 0x17ec029c5c90acd 0xc02880490f36) (w 0x124029879a80bb 0x1e6a029c0510006 0x14400180490982 0x7fc2ff878080c3)))) (q (q (q (w 0x12402e805300c2 0x1b6a028c00300a2 0x14437886dd10f2 0xa00ac0150006) (w 0x542e880518e3a 0x1cbc2b48262802b 0x21200ac0150006 0x31942a28a01010e)) (q (w 0x139c198405387a2 0xac10f8225055a 0x1762e486f08057 0x1fc0c8837901d1) (w 0x17c66388f50b0a 0x36c6a9826104be 0x1a2435580a901c6 0x4e40a18775000a))) (q (q (w 0x16c04b8131027e 0x1724001801503ee 0x2d40018a7904da 0x17da02fc00314f2) (w 0x353c02480b1037e 0x36c00185c90f36 0xc9c00180050ace 0x2d400a805f026e)) (q (w 0x29e431f800314f2 0x7c136405f8006 0x5400188b1003f 0x7a02fc05f0bfe) (w 0x17c19382b30ad2 0x2e5a00fc003002a 0xc45f80db0982 0x2d400a801f004a))))) (q (q (q (q (w 0x5600f8003117e 0xc4001401f80ba 0x5600a801f004b 0x37c1b5809f0069) (w 0x2c40df838a803f 0xa41d680148063 0x1d845e68774806b 0x1742608ac280bb)) (q (w 0x17426384fa80bb 0x56c09180050a6a 0x28541bb89910162 0x108400a80031472) (w 0x29c201ac63f006a 0x1a6a02ec015129a 0x17e1368535098e 0x17c09140618b16))) (q (q (w 0x1740588061025e 0x18fc01a831d002a 0x1d0c64e84c2806b 0xa42e48705174e) (w 0x544c883ad04da 0xb4c018405d806a 0xc6001803500ba 0xc401ac0df0169)) (q (w 0xc60018a79002a 0x1760988a150029 0x37402a405f8062 0xc400a805f00ab) (w 0xba40df81868063 0x285202fca5d040e 0x156098801500aa 0x1a62030c5fb0061)))) (q (q (q (w 0x1a42034cbeb00ce 0x170418d84450186 0x1be014809b1a6a 0x264404385771a69) (w 0x2a2a03cc02906ee 0x131c1c480790982 0x18400a800308d2 0xa42bb80a280c3)) (q (w 0xd403080b480f3 0x200c33c4035802a 0x17ec0018c3d075a 0x18600a801f002a) (w 0x17ec3cc8c3d0905 0x22c403087890886 0x22fc01885fb0f32 0x15400180350ad2))) (q (q (w 0xd618e8d7e8063 0x1d402785fb047d 0xc400a816f075a 0x1560b18656809f) (w 0x1862f685c91515 0x15a439781130f31 0x131c1c4806104da 0x13c2fe80790aee)) (q (w 0xc02a8a1502c2 0x4a027c0150062 0x13c00f80df0d36 0x17fc2164013802a) (w 0x17f403c401f9322 0x4c5b6801f00ab 0xc02780df01ba 0x6a009c031002a)))))) (q (q (q (q (q (w 0x174009401f8c86 0x1afc0a6867c809f 0x1544c8875108d6 0xc00480df01ba) (w 0xc40098015009e 0xcc46b886888027 0xf543b740159006 0xa43b0876b0cea)) (q (w 0x1cac6d087608063 0x12ea027c6950db2 0x2c3434a4055972a 0x154014405d8ec2) (w 0x1a64152872e80ab 0x17402a803d00c3 0x23401489170006 0x17ec68480130586))) (q (q (w 0xa402a805c80f3 0x46400140559a12 0x63c28883ee80bb 0x133c0f7802300f7) (w 0x15dc02a89710047 0x245c00180791376 0x4c161808d0052 0x17401e838e80ab)) (q (w 0x17600989170006 0x34240018b95009d 0x1a3a03cc01301ce 0x120430d8d9d01b6) (w 0x1b643b086951a6e 0x1f600980e71a12 0x2dd459b82a516f9 0x124009803d0086)))) (q (q (q (w 0x39c45f826d0006 0x21603080030026 0x26634682a50da9 0x15403c807d010a) (w 0x342402740799a12 0x36c40c868a80fb 0x2dd430b86270876 0x4c04586ab04da)) (q (w 0x22459b4085810e 0x4c042869100c6 0xc45f8003097e 0x2fac0458298810b) (w 0xc04286990e5e 0x1b8c368802a810b 0x1b7419a80030de2 0x9b2015c0850d1a))) (q (q (w 0x17ec4c9408596ea 0x1f468480790056 0x1e42015c00300aa 0x12fc3978079804e) (w 0x1b9a04dc0030026 0xc04d86d50826 0x18401e80988137 0x1f4015808d0136)) (q (w 0xae02a80031a12 0x39a027c04f0005 0x34240274055972a 0x97c07e8062809f) (w 0xa940a3863500e2 0x4c13688e70422 0x9b2030c00312a2 0xac0304071863e))))) (q (q (q (q (w 0xc7c6154061809e 0xc4a8807d98ca 0x34240158061011a 0x22c0134061809e) (w 0x26e108826c8133 0x28600184bf0116 0x1a4403180890e65 0x254403880130142)) (q (w 0x13c68480030056 0x286046803c8113 0x23405080690e5d 0x342400180610112) (w 0x188c378404f809e 0x13c001802b0dd2 0x1db423f87748057 0x18600982c2809f))) (q (q (w 0x1a606f809f0c4d 0x37c6a684810d1d 0x4c4ff80091b3a 0x37c2d2868e8113) (w 0x28e2fd80888143 0x2400980690c6d 0xac051877308a6 0x23dc34a40a38d2a)) (q (w 0x2ae06e8d86814f 0x17ec4ff40b18a8e 0xa401580b1014e 0x3ec02740a78146) (w 0x266c053877300ee 0x22c400980a30052 0x13e39586950006 0x4bc092803b16e5)))) (q (q (q (w 0x12745ba40778006 0x29e406e8b6d04da 0x5cc0f9810c8147 0x5dc1bb80d704fa) (w 0x1dc2c880b70106 0x88c53c8129051e 0xc02780e70456 0x4c015806901e2)) (q (w 0x13c001809f0146 0x4c015806901ce 0x13c073822b08da 0x63a03bc0130006) (w 0xe4c06b835b13b6 0xb6c0bb81810b2a 0x112204fc013099e 0x1bc00140a382aa))) (q (q (w 0xac06f8d8701be 0xebc033406f810e 0x17e115805e80cf 0xec001813114f2) (w 0xee06f812904a6 0x1cf4352828700cd 0x13c001806f0076 0x37c04f802b0052)) (q (w 0xfba01dc02b00ee 0x60406b818f0a2a 0x19e267825b099e 0x13c05183d114d1) (w 0x22d40018a790a5e 0xc03b80290076 0x4c00480548077 0xec4dd8003009e))))))) (q (q (q (w 0x89c070825a80ab 0x162c0918253025e 0x1f9a037c013099e 0x1cf43528c831872) (w 0x1bc0518003172a 0xec4dd804f0056 0x28201dc0550052 0x2e5202ac0090026)) (q (w 0xa9402540778012 0x32dc34e40a18012 0x15403b80a10d56 0x4c07380090006) (w 0x24554802b009e 0xc027801301ce 0x1c4230809a80ab 0x29e4614826c80ef))) (q (w 0xec01580b100ee 0x154014800314f2 0x2db202ac5fb0077 0x32446b588fb0462) (w 0x177c2dd40778012 0x17343dc8b530b46 0x1a41368b7500ee 0x778026))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224852409729034),(1,46),(2,1277980),(3,74962034757092261442822199),(4,1761313),(7,569500174810609296661186732074),(9,115),(10,5756032705081607839776),(11,596758131408097923638817374322),(13,15705055338),(14,8744743097464490475634),(15,128655813460015),(17,9150670557278254022770),(18,10604199966),(19,34458186136019935823126550),(20,1753174),(21,12886196376),(22,2066283061176164335631),(23,128655745876015),(24,72544035643027539913867311),(26,1080983767806509088),(27,1035933477075992609),(28,999537),(29,16107700376),(30,43432857034774),(31,8633787874410286997536),(33,4442380051875163854979636360634382),(34,9150620994033188077599),(37,131956025507872),(38,85767813185568),(39,12886147136),(40,1917050),(41,7932608901886863736863),(42,16711680152),(43,1035945571704078368),(44,8633630235776529129497),(45,442401),(46,594282251772145431463038550038),(47,542265796177785834270162681870),(48,15772475607),(49,120410952581174),(51,1121525515335450738),(52,120410952949874),(53,66526292607008),(55,129208120164511),(56,15704375374),(57,279807698028176918987866890254),(58,12953313437),(59,74961333632214614957105208),(60,569486875335073742703942688790),(61,8892389116446109958258),(62,70726219023911839271739414),(66,119856968876056),(68,1080982120955109440),(70,117658348617751),(76,34458186136019935823126553),(79,9187559541826045829274),(81,105563317346337),(82,120409476645021),(84,120409476710557),(85,10671595553),(86,279804674938864631319263182879),(87,9150666053678626054258),(91,12148170866),(99,8043730759781446647841),(102,614083548564109719738837549192),(104,119857371529246),(107,15772000427),(109,14698127515),(110,10671595675),(111,14698143899),(112,12013887643),(113,12953559197),(114,12617924778),(115,131955824672880),(117,86871083286561),(120,121510666362994),(121,1058466873409642653),(124,4612231014461278265369),(125,581901638394836998065106395158),(127,136354072584312),(129,1117012568717049888),(131,6641602578040927518753),(138,119856968245272),(140,7084261328233118826518),(141,78617161973782),(143,1080969474289303585),(144,986399379404029984),(145,15503999127),(146,11946770586),(147,12953559213),(158,4612240009564428632096),(163,15704932475),(168,129205569691802),(178,128654404575279),(180,15053106180627580444704),(186,9150643533480527052914),(189,2312457169237668873308402257903626),(191,309519165222767995573359730702),(195,120409141100703),(197,106114483306650),(199,12081004712),(202,355810211233259546),(204,128650309918753),(209,8892371093803142553736),(211,106115556950046),(214,869295894964707473),(215,869295894763405457),(219,87971601793047),(220,4464503914743111876639),(224,10738720925),(228,869291496448434329),(230,118208171581593),(231,8080367521303252688919),(232,128654807089199),(236,14698152095),(237,7895909108662105989152),(239,8188207151),(243,1080990361251938336),(245,72544035327731581707747375),(247,132506923581613),(248,120409141166239),(251,704545),(258,1058472920454709362),(260,106115020046450),(261,106115020177522),(262,131956831371311),(264,128653062004760),(272,118211728736409),(275,1017933376915914866),(279,1058472916763795570),(282,8043343428218494828576),(295,1117016967100424306),(297,120407194779790),(299,14630740046),(306,282280554353289553171869614098),(307,131956831281199),(310,999534),(311,131957099716655),(315,8080642240884414996512),(320,1116979578671136801),(322,7969808679346279465096),(331,30790016974870),(332,30790016876566),(333,30239925518358),(348,963800558974787598),(351,309522188754806636914709815328),(353,129208120172658),(357,14430052505),(375,131951999197214),(383,8389509211),(395,14093852761),(398,16107307089),(399,15704481870),(401,74962071826273027374088306),(402,4058499894839557218318),(408,35738154893344),(429,14228750536),(438,1035914781620101202),(441,711631420736790558),(442,128655746359360),(467,8154384206473894936712),(475,1116998271308333089),(482,495439944778072078),(484,1040455772965273766),(487,98410049232918),(490,4169428079254035619857),(503,129208187412594),(507,968391028141899890),(508,120410819158130),(509,120410953375858),(514,127008761258150),(517,8633630195090907717654),(522,36574175502955779451183151),(527,16442949781),(530,9150454350406313246865),(535,299615947951673170663626432550),(552,69521277962247903201845262),(559,542281209981985928488721580063),(570,1080950782457413665),(593,1116978479159238688),(596,68725584298016),(598,391843406298734606),(600,391830761847857166),(601,2914833287466285522966),(603,15705260142),(604,1116998270368292880),(614,194621209395299),(615,129208120270962),(616,15705358563),(619,391843406298734618),(622,119311441690777),(625,9150643533480191475826),(630,3837386685927263756335),(634,131957100691578),(635,16108011642),(639,563016479713525789),(644,4464575984431777832985),(652,1117024664621465800),(654,1117020816129196200),(658,132505379938449),(660,563012083009732682),(665,1117024664621293736),(667,17594266599438),(671,134155586650226),(683,14832836817),(696,134155586912370),(699,136353804386393),(705,134154512908402),(708,1099002567986659442),(709,15503999119),(710,128653464551454),(712,124808731189362),(714,1017933926604423282),(715,1117016966630621298),(728,136355885252788),(735,1117012560194420768),(738,131957100101662),(745,136355549724726),(759,1117016964818419826),(760,35738154893337),(761,1080950781652107297),(762,1824026575273435208),(770,1117016964482875506),(771,120411020517490),(774,15089887040847405711394),(779,986407080079573106),(784,508933149326360590),(785,8389484591),(787,986406526230118514),(790,105563720744993),(794,15705260155),(843,85214298890254),(848,72544220132991775053922418),(862,106115288629401),(877,8187928623),(894,1121516718168154226),(903,85767141990461),(904,15436038191),(909,797197610338533390),(955,87971601793039),(971,120410952818802),(974,4464404830053214715921),(976,1053962723757604978),(979,1117024663345430617),(1031,127008023134361),(1036,68725382848541),(1039,544971292731129894),(1051,86871082655759),(1058,62128581632032),(1059,9150634525731381903510),(1065,4612194960922563051549),(1079,3800470679781707800623),(1086,3210089283435748392991),(1100,4868169537454203083427150177714190),(1112,105560565874735),(1116,116560246309013),(1119,15435948079),(1131,1035947769317416999),(1139,15704481846),(1158,105563720646689),(1159,463901551636135983),(1163,1058472916629209118),(1167,544971292731113504),(1168,864777994169081871),(1169,47833453633558),(1186,86865042857999),(1192,15704383535),(1194,136355146326136),(1205,120410617782426),(1212,508965587939606588),(1219,544997684231462937),(1220,1085496717980950733),(1223,963857186910830642),(1224,10671562897),(1245,136352327991353),(1263,1053947874175623199),(1265,4464621008333423632416),(1267,15571149026),(1283,14497276114),(1289,1058466873409683661),(1290,10738720922),(1295,463919145969901590),(1308,1302582),(1314,8855495625552462184620),(1325,391843957598208031),(1340,16107036719),(1353,66526628208720),(1378,126458467934310),(1379,136352327385145),(1384,67626139844688),(1414,391856601444900889),(1416,86871888756769),(1440,864770299466874912),(1448,62128581246993),(1453,128657559011482),(1462,14631010397),(1466,119856968982552),(1467,53199082463666751791022216),(1481,4058576456583313965070),(1517,1035914781552861214),(1535,1035926881885814886),(1550,463918595744325646),(1555,105563586428961),(1556,131957099815024),(1557,67077591801903),(1560,131956026073200),(1581,86871888592929),(1583,128653464657950),(1586,355810211233259542),(1590,86871082909729),(1591,119856432111632),(1599,86871888822305),(1602,4538290898733994598425),(1610,10469744718),(1616,86871620321313),(1618,981863889644150799),(1627,563012081935835168),(1632,66498041368780108440174737),(1642,1058470170803470504),(1647,128652525133840),(1667,508963388580814862),(1675,105563720106017),(1676,1035933478015516705),(1690,8080367507011749019670),(1695,87971601793177),(1705,869298093518168209),(1707,105562780581921),(1713,1080983767939809310),(1715,292764765259030545),(1724,247715023680618510),(1727,119857237065760),(1729,119857237131296),(1739,119859653337152),(1742,1080983770221772832),(1744,2914833287466285522969),(1745,1116998271307816990),(1746,1117024661869035577),(1752,119857371635742),(1758,1035914782559625239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2571237 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc03b82c3117d 0x15a417f40778026 0x18d406f87a08137 0xc4a8826d0143) (w 0x13c015801300ee 0xfba03bc0551376 0x16544c4835b0a1e 0x29e00984cf01be)) (q (w 0x29c11380b700f5 0x1ee00984cf03de 0x17c417483cf03e1 0xafc35440a7811e) (w 0x13c05180a70d56 0x1dc2bb80291376 0x1d0a051c02b00aa 0x28c348874101f2))) (q (q (w 0x1ec45f8029009e 0xac01d805500ee 0x23c14c404f8006 0x26ec00188d716ea) (w 0x15403b807b0052 0x28e4027802b0076 0x1ec45f826d0056 0xc015803b00ee)) (q (w 0x255402c82108077 0x154014826d009f 0x1dc01d800312a2 0x762015c02b1472) (w 0x188c3a1403b8262 0x17340ef40558e76 0x2b1202cc7330e86 0x1de0098003004e)))) (q (q (q (w 0x1ee39982ff0e85 0x3fa051c1df01cd 0x29e5628b750a12 0xc373845f0f21) (w 0x2ce63287988163 0x3ea05acc650d31 0x319439740b98026 0x23405980b50172)) (q (w 0x17f448b82c30052 0x2ce01580130006 0x26600180130131 0x17fc07382770db9) (w 0x1a6205ac0130056 0x2c405a809908be 0xc05988bf07f6 0x4c01585ff01ce))) (q (q (w 0x4c63280788133 0x22c05980798006 0x2d663282568117 0x17fc04c808b1ac5) (w 0x22fc04c80850056 0x12a045c0030166 0xac2ff808b00c6 0x2f6c491408b8026)) (q (w 0x12c434840998d1a 0xc04c8079128a 0x2cc045808d0052 0x32dc021869c8117) (w 0x10e00180490026 0x2c3401480630469 0xaa046c0130006 0x10c35540998bfa))))) (q (q (q (q (w 0x17fc4a880e71b42 0xae4001802b0026 0x1c404580030092 0x10e001808b12a2) (w 0x1a443a1808d0e79 0xac2ff80430e5e 0xc04589510b1a 0x3fc4c38b748087)) (q (w 0x9c0014071958a 0x23c07d40278026 0xa412980ff16ea 0x133c161858b0246) (w 0x1c4618408b8026 0xac00980690bfe 0x1c602180990116 0x23c302825f0535))) (q (q (w 0x61c19d8a14811b 0x37c104808d0a6a 0xc0f381970026 0x10c06f81210056) (w 0xac014808b0bfe 0x10c04c80710aee 0x1aa427f868a811b 0xa403a808d0d56)) (q (w 0x10c04c80710056 0x22c0388029014e 0x1c604c80430006 0x1c4050804f0051) (w 0x13e00980430132 0x4c00185ff0145 0x6da027c04f0056 0x1d40ed8d3502c6)))) (q (q (q (w 0x10c06f802b0052 0x26402785771b06 0x13e015804300ea 0x7e001801f0055) (w 0x10e021804f1471 0x16541c9819f0791 0x36c05b86a1031e 0x4c267802b0152)) (q (w 0x29141aa8322809f 0x2400984cf009e 0x11cc660404f8086 0x14d42ca80830b2e) (w 0x29406d80b70d42 0x1c607185ff0152 0x36c408a8c8504ad 0xc02784f700e2))) (q (q (w 0x10942ff81f70026 0x10c63f8ca10bfa 0x4fc108404f8056 0x29e4027826d18be) (w 0xac02185ff0006 0x1c6009822e809f 0x20e02780430262 0x1413381490109)) (q (w 0xec03a80030bfe 0x20c0158043009e 0x13c01d80428057 0xec31a801e8077) (w 0x20643cd401f8056 0x194c2fa88448057 0x10e24b80f28077 0x13e00986fd003d)))))) (q (q (q (q (q (w 0x1e2041c0130c0d 0x22e0148085812e 0x1ca046c1c31725 0x1cd4395873d128a) (w 0x245c04f80c509ae 0xa40018a790026 0x2b43974073809e 0x1bd439a872b0e7a)) (q (w 0x1cc02780030116 0x1334282803a811f 0x1b74378886f09da 0x1b8c36a86e70dd6) (w 0x13c0148073011e 0x180400185210026 0xc49085368077 0x4f2027c013122e))) (q (q (w 0xf43cc40738886 0x13c04b85fb0372 0xa40098917012e 0xd6a01ec03b00c2) (w 0x8c00c83f90346 0x1ac1e583d30ce2 0xa401e87410e5e 0x133c03081751312)) (q (w 0xec2fd801f0026 0x2484024802a8047 0x14742bf821d064a 0x160c2ab85b1030a) (w 0x6fc0708a13000a 0x5c21d84dd01b6 0xb2c31383f7003a 0x4c1fd809d140e)))) (q (q (q (w 0xc45f85fb003e 0x183410f808c802f 0x5a415882af0002 0x3194136809300e6) (w 0x1d0439789450e86 0x22c37a87350e56 0xc45f80170052 0x601d85fb0046)) (q (w 0x189c40c80db0d59 0xa41fd809d062e 0x1bbc378802500e6 0x4c00086d91b46) (w 0x601d85fb003e 0x14c00bc25704d9 0x39c00182670006 0x9a00ecd630026))) (q (q (w 0x4c0334023812e 0x400e40278002 0x25c03b401d804e 0x1ec001826704da) (w 0x99c000801d0052 0x99c0688003004e 0x760008003004e 0xa2013c0530005)) (q (w 0xc3b0802710fa 0x1dbc3958013122e 0x21c05a81de804f 0x4c001820501ce) (w 0xc4f180fe8057 0x74013800303be 0x245c01581030002 0x9e000801d0026))))) (q (q (q (q (w 0x1cf46d2809700b9 0x40158029004e 0x9e0098917003a 0x1cf43ea80230051) (w 0x8e00986eb01ce 0xae3b282ff0ee9 0x9b201dc00304ce 0xc4f1803d81fe)) (q (w 0x16401d800304ce 0x7401380230006 0x22fc015401d8002 0x9e2fd801c8047) (w 0xa404b8c650b7d 0x9c000800300c2 0x1cbc04d87428057 0xc015803b8e66))) (q (q (w 0xfdc110402b8002 0x10ba027c013003e 0x13c2a5857f0a02 0x149456282550026) (w 0x7c259808707ee 0xa9c6b38c6f0026 0x15fa029c00311ae 0x13c001854b0e36)) (q (w 0xfdc2928053108e 0x1242598c6f010e 0x4c46b82571ace 0x22fc01e82a7003e) (w 0x1b6c3c8404f8006 0x13640bc826480a7 0x14c0cb842f103e 0xcc4048821f044a)))) (q (q (q (w 0xa9c0278079123e 0x4c00188bf007a 0xc011803b0116 0x9c015801d0002) (w 0x746d88024803b 0x36c04f40018002 0x746cb8038803b 0x17ec000862d023e)) (q (w 0x8400880cc803b 0x10c2ca835b080a 0x18b4098801f01b6 0x240ba84cf121a) (w 0x9b2008c0130002 0x740088d971162 0x248468340118006 0x34640fb80031a2e))) (q (q (w 0x47a00ec0010022 0x76000801d0bf6 0x74000804503ed 0x4600081450022) (w 0xdcc09281bf001d 0x4c48b80db0006 0x1b9c0cb829b04be 0x3e00989170006)) (q (w 0x11c007809502f5 0x148408f82ef183a 0x245c37386d903ee 0x4316800300b6) (w 0x468b85fb0026 0xc1b980d10022 0x1622007c0130022 0x21bc2ce83e3098a))))))) (q (q (q (q (q (q (w 0x4c00185bb06da 0x1b6468b881f04be 0x4c48b86e7032e 0x110c6d1800300b6) (w 0x40fb800f076e 0xc01780018022 0x4622f8002801f 0x1e4c3878c9512f1)) (q (w 0x4c1fd80e70022 0x102a008c00304de 0xa41368003012e 0x17ec001826f0022) (w 0xc137807c8023 0x4400980db039e 0x154000800f0bf6 0x3674007c0010006))) (q (q (w 0xc1378c2a8023 0x3c00880010c6a 0x17ec00085c50bf6 0x2b1c016891e801f) (w 0x4663285370f32 0x73a003c00712a9 0x4c08c89210d2e 0x654026401d8006)) (q (w 0x185c06280db0876 0x740088087039e 0x86001800f0026 0x25c00180110039) (w 0x15400780210052 0x142007c0010006 0x400780118c6a 0x462f8024801f)))) (q (q (q (w 0x44ef400f801e 0xc0cc826d001e 0x6642c6800f0002 0x60008003001e) (w 0x3e2fd80df013d 0x31bc0ac8b6d16a1 0x3c618807102be 0x3e000801f0bf6)) (q (w 0x337c00ec04100bd 0xc7c4c886350bda 0x7c00183751852 0x3e00785fb0002) (w 0x86000806100dd 0x4a40af879d19bd 0x1c06f8297010e 0x239c31a837512aa))) (q (q (w 0x3c010814704be 0x1e000801f0006 0x702007c991003d 0x84028402382b2) (w 0x26446134007800e 0x7c00381310382 0x3c00040078002 0xc04480308043)) (q (w 0x9600380210002 0x7c0e680691afd 0x19aa013c0130002 0x7c01186bb003a) (w 0x1e2a00ec00310a6 0x743d88ca5183a 0x9c01480570952 0x9400182670002))))) (q (q (q (q (w 0x760038021063a 0x7407381eb0051 0x1c0108013063a 0x3743bb401d8006) (w 0x309c6ab831d183a 0x4c40fb8021006e 0x760038001003a 0x3fa00ac4b90029)) (q (w 0x5413680238f3a 0x1a45b68a391682 0xc45f801f039a 0x8400080130bf6) (w 0x128a00ac007003a 0x8400a80290bf6 0x37c50a8159003a 0x31ba00ac001003e))) (q (q (w 0x28e41368d970046 0x7400085fb002a 0x1c00188bf0042 0x1c0558c26800f) (w 0x1e62000c0010042 0x1e3ec87e707aa 0xfbc00ac53300d9 0x5ac06082bd067a)) (q (w 0x4c2ff80af003e 0xf144c7401d8002 0x17bc66a825f0712 0x304142829d057a) (w 0x17fc0578a79003e 0x48c2c5801d106e 0xc0008013099e 0x15c41fc88b88043)))) (q (q (q (w 0xcfc05f841f0a7e 0x400f801302ce 0x162c00e831d0042 0x17f40ba80af0246) (w 0x42ff84cf00c2 0x17f400040218026 0x4c1fd880e8047 0x21f44734025803e)) (q (w 0xa4013cc5f063e 0xae01080250006 0x16440f4858b00c9 0x4c0e88b5b0316) (w 0x7c00c816b0006 0x2dda016c001049a 0x5942c58251014a 0x2d6c0168591031e))) (q (q (w 0x4c001820903a2 0x7c00c800102d6 0x29e4015826c805b 0xae00080030bfe) (w 0x1bbc24083d11525 0x164452d84790dba 0x6fc1c480e504be 0x16c262852b0a52)) (q (w 0x316c2e584750a86 0x6c01680db0056 0x17fc53c80290046 0x8401280130006) (w 0x5ac0d7829d024e 0x279a017c01f0002 0x934017858b002a 0x8c00c816b0306)))))) (q (q (q (q (q (w 0x5600f80010bfe 0x69c5bb80970235 0x82c0838d5304a2 0xac02d801502ca) (w 0x6401680c501b6 0x7c0b580250052 0x400180210026 0x29e401f826c802b)) (q (w 0x3aa015c0290006 0x54012802b0c46 0xc2ff80210036 0xe9c50940158002) (w 0x20c3cb801909ba 0x40b5801307f6 0xe0428c4021803e 0x3400581bd0182))) (q (q (w 0x6b45bb400b803e 0x1af40c782510016 0x7c000816b0032 0x4c0a882090017) (w 0x2f6c20a400d8002 0x1b5437386ef0dd6 0x6600a8003117e 0x8c00c80850ba5)) (q (w 0x8400cc029002a 0x2b42012c0010bfe 0xbbc24986ef0886 0x243c6de402b8272) (w 0x14015826c805b 0x1662d8003117e 0x54011800d01b6 0x17fc01280210052)))) (q (q (q (w 0x9c001400d8002 0x8c127802909ea 0x34009801509a2 0x97c01682968043) (w 0x6240d78605053a 0x7c0b580130006 0x59410540258002 0x8402d80250016)) (q (w 0x8c12780290006 0x34009801509a2 0x3600085ff0002 0x13744b580c51131) (w 0x39c0588083032e 0x4c004806307f6 0x3441b88bf003e 0x64010c0150006))) (q (q (w 0x63c10e81c88033 0x2940bf80b701ae 0x17cc63684430152 0x6407582811622) (w 0x7c00980210052 0x8c001800d106e 0x6600085ff0002 0xc006862300ad)) (q (w 0x1344011824f0036 0x400c8013002a 0x172c2ff820c8043 0x6400d802101d6) (w 0x40018015001a 0x48c2c5801c801b 0x133c2fe806102ea 0x95a00ac0010026))))) (q (q (q (q (w 0xc45f826d108a 0x7d200cc00d16da 0x2c12680d70a9e 0xd6c019810f00fe) (w 0x38c04e82cb07ee 0x4c07380f10032 0x54011801f02d6 0x12c0458001001a)) (q (w 0x2e00a800d1ac6 0x160fb80230009 0x341c0a8820917fd 0x40098d79018a) (w 0x1e9c50f4019812e 0x25c02480190faa 0x16c0fb80090006 0x38c6a9801701a2))) (q (q (w 0x22fc00f800b000a 0x5400680230006 0x1600085ff0002 0x20dc00684ad0095) (w 0xa448b80050006 0x138a004c01300c2 0x2c4406380bb0102 0x5d409180090262)) (q (w 0x133c2fe80af00c2 0x34000801f0026 0x8b43104009800a 0x1c440018c6f11ae) (w 0x1441b801301ce 0xae400680030012 0x20dc0068d630096 0x9b2005c0050006)))) (q (q (w 0x2c0fb801708a2 0x3453c831d0012 0x160018005106e 0x4400285ff0001) (w 0x37c69f4005801a 0x1400f800102c2 0xd400780048013 0x400280750012)) (q (w 0x58403884b68017 0x40018a79003e 0x1a1a006c0050012 0x340118a93000e) (w 0x245b6800f063a 0x1d4001800b03ee 0x42ff8001000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h59 h67 h69 h91 h95 h103 h112 h126 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2571237 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1141,(R (R Z2115 u73 73) u97 97),(R u128 (R (R Z3316 u112 112) u126 126) 128)⟩,⟨Z498,(R u82 Z1323 82),Z2329,Z3913⟩,⟨Z716,Z1527,Z2647,Z4007⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),Z2912,Z4095⟩⟩,⟨⟨Z185,Z1185,Z2170,Z3521⟩,⟨Z565,Z1398,(R u63 (R u48 Z2385 48) 63),Z3934⟩,⟨Z755,(R u63 Z1571 63),Z2700,Z4030⟩,⟨(R u67 Z962 67),(R u98 Z1936 98),Z2969,Z4117⟩⟩,⟨⟨Z310,Z1213,(R u48 Z2228 48),Z3645⟩,⟨Z616,Z1440,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3953⟩,⟨Z785,(R u128 Z1652 128),Z2753,(R Z4048 u91 91)⟩,⟨Z1025,Z1977,Z3111,Z4144⟩⟩,⟨⟨Z396,Z1236,Z2269,Z3824⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3971⟩,⟨Z809,Z1763,(R u63 Z2820 63),(R Z4067 u103 103)⟩,⟨(R u18 Z1089 18),(R (R Z2058 u103 103) u112 112),Z3187,Z4160⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z1154 u151 151),(R u34 Z2128 34),Z3325⟩,⟨Z513,(R u82 Z1331 82),(R u48 Z2333 48),(R Z3917 u126 126)⟩,⟨Z720,Z1534,Z2656,(R Z4015 u126 126)⟩,⟨(R u82 Z910 82),Z1852,(R (R Z2935 u59 59) u185 185),(R Z4103 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),Z1190,(R (R Z2195 u59 59) u171 171),Z3560⟩,⟨Z594,Z1403,(R u63 Z2394 63),Z3938⟩,⟨(R (R Z773 u95 95) u111 111),Z1617,(R Z2721 u181 181),(R Z4034 u91 91)⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2995,Z4121⟩⟩,⟨⟨Z320,Z1217,Z2233,Z3697⟩,⟨Z621,Z1454,Z2511,Z3957⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1668 1) 34),Z2776,(R Z4053 u103 103)⟩,⟨Z1046,(R Z1984 u167 167),(R u63 Z3125 63),Z4148⟩⟩,⟨⟨Z402,Z1268,Z2285,Z3895⟩,⟨(R (R Z669 u69 69) u73 73),Z1500,(R (R Z2615 u59 59) u179 179),Z3976⟩,⟨Z817,(R u67 Z1782 67),(R u63 Z2826 63),Z4072⟩,⟨(R u82 Z1108 82),Z2070,(R (R Z3200 u64 64) u190 190),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1161,(R u98 Z2151 98),Z3488⟩,⟨Z524,Z1347,(R u48 Z2343 48),(R Z3923 u91 91)⟩,⟨Z724,(R Z1552 u126 126),Z2680,Z4020⟩,⟨Z917,Z1877,Z2958,(R Z4108 u103 103)⟩⟩,⟨⟨Z287,Z1197,(R (R Z2217 u111 111) u123 123),Z3603⟩,⟨Z606,Z1412,(R u63 Z2401 63),Z3943⟩,⟨Z777,(R (R Z1629 u64 64) u160 160),Z2732,(R Z4039 u91 91)⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R Z3017 u126 126),Z4127⟩⟩,⟨⟨Z334,Z1225,(R u48 Z2241 48),Z3765⟩,⟨Z631,(R Z1469 u157 157),(R (R Z2537 u81 81) u97 97),Z3961⟩,⟨Z794,(R u98 Z1736 98),(R Z2800 u126 126),Z4058⟩,⟨Z1058,(R u48 Z2019 48),(R u63 Z3135 63),(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z411 1),Z1288,(R Z2302 u173 173),(R Z3901 u91 91)⟩,⟨Z701,Z1504,Z2623,(R Z3980 u126 126)⟩,⟨(R Z828 u112 112),(R u34 Z1800 34),Z2863,Z4076⟩,⟨(R u82 Z1120 82),Z2086,(R u63 Z3240 63),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3495⟩,⟨(R u67 Z543 67),(R (R Z1366 u59 59) u155 155),(R (R Z2376 u112 112) u126 126),(R Z3928 u103 103)⟩,⟨(R Z749 u143 143),(R u63 Z1563 63),Z2694,Z4026⟩,⟨(R Z940 u3 3),Z1905,(R Z2963 u125 125),(R Z4112 u103 103)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1205,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z612,Z1433,(R u48 Z2453 48),Z3947⟩,⟨(R u48 Z781 48),(R u128 Z1647 128),(R (R Z2748 u119 119) u125 125),(R Z4044 u91 91)⟩,⟨(R u82 Z1011 82),Z1964,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4131⟩⟩,⟨⟨Z362,Z1230,Z2257,Z3799⟩,⟨Z637,Z1478,(R u34 (R u18 Z2557 18) 34),Z3966⟩,⟨Z804,(R u98 Z1742 98),(R u63 Z2811 63),Z4062⟩,⟨(R (R Z1074 u69 69) u81 81),(R u48 Z2028 48),(R u63 Z3139 63),Z4156⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),(R Z3906 u103 103)⟩,⟨Z705,Z1515,(R (R Z2642 u119 119) u123 123),Z3987⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R u128 Z2900 128),Z4081⟩,⟨Z1132,Z2096,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1148,(R (R Z2116 u73 73) u97 97),Z3317⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1325 82),(R u48 Z2330 48),Z3914⟩,⟨Z717,Z1528,Z2652,Z4009⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z2932,Z4097⟩⟩,⟨⟨Z186,Z1186,Z2179,Z3525⟩,⟨(R Z588 u140 140),Z1399,(R u63 (R u48 Z2388 48) 63),Z3935⟩,⟨Z761,(R u63 Z1572 63),Z2701,Z4031⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2977,Z4118⟩⟩,⟨⟨Z314,Z1214,(R u48 Z2229 48),Z3661⟩,⟨Z617,(R Z1442 u91 91),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3954⟩,⟨(R u48 Z786 48),(R Z1653 u95 95),Z2755,(R (R Z4049 u91 91) u126 126)⟩,⟨Z1026,(R Z1979 u167 167),(R u128 Z3114 128),Z4145⟩⟩,⟨⟨Z399,Z1247,(R Z2270 u112 112),Z3854⟩,⟨Z660,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3973⟩,⟨Z811,(R Z1770 u3 3),(R u63 Z2821 63),Z4068⟩,⟨(R u18 Z1094 18),Z2064,Z3196,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1155 u151 151),(R u34 Z2135 34),Z3327⟩,⟨Z518,(R u82 Z1332 82),Z2339,Z3918⟩,⟨Z721,Z1538,Z2670,(R Z4017 u91 91)⟩,⟨(R u82 Z912 82),Z1854,(R (R Z2938 u59 59) u185 185),(R Z4104 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),Z1191,(R (R Z2196 u59 59) u171 171),Z3561⟩,⟨Z600,Z1404,(R u63 Z2396 63),(R Z3939 u126 126)⟩,⟨(R (R Z774 u95 95) u111 111),Z1618,(R Z2722 u181 181),(R Z4035 u91 91)⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),Z3001,Z4122⟩⟩,⟨⟨(R Z321 u3 3),Z1218,(R u48 Z2235 48),Z3703⟩,⟨Z622,Z1455,Z2512,Z3958⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),Z2782,Z4054⟩,⟨Z1048,Z2011,(R u63 Z3126 63),Z4149⟩⟩,⟨⟨Z403,(R (R (R Z1282 u73 73) u81 81) u91 91),(R Z2297 u173 173),Z3896⟩,⟨(R (R Z670 u69 69) u73 73),Z1501,(R (R Z2616 u59 59) u179 179),Z3977⟩,⟨Z820,(R u67 Z1792 67),Z2829,Z4073⟩,⟨(R u82 Z1109 82),Z2076,(R (R Z3201 u64 64) u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z1176 u95 95),(R u98 Z2152 98),Z3489⟩,⟨Z525,Z1349,(R u48 Z2345 48),Z3924⟩,⟨Z726,(R u63 Z1557 63),Z2681,(R Z4022 u103 103)⟩,⟨Z922,Z1886,(R (R Z2959 u123 123) u125 125),(R Z4109 u103 103)⟩⟩,⟨⟨Z288,Z1199,(R Z2218 u111 111),Z3613⟩,⟨Z607,Z1413,(R u63 Z2402 63),(R Z3944 u91 91)⟩,⟨Z778,(R (R Z1630 u64 64) u160 160),Z2736,(R Z4040 u91 91)⟩,⟨(R u82 Z1007 82),Z1959,Z3085,Z4128⟩⟩,⟨⟨(R u67 Z343 67),Z1226,(R u48 Z2242 48),Z3773⟩,⟨Z632,(R Z1470 u157 157),(R (R Z2538 u81 81) u97 97),Z3963⟩,⟨(R u48 Z795 48),(R u98 Z1737 98),(R Z2801 u126 126),Z4059⟩,⟨Z1064,(R u48 Z2020 48),(R u63 Z3136 63),Z4153⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1290 18),Z2307,Z3902⟩,⟨Z702,Z1509,Z2624,Z3981⟩,⟨(R Z829 u112 112),(R u34 Z1801 34),Z2869,Z4077⟩,⟨(R u82 Z1121 82),Z2089,(R u63 Z3244 63),(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3496⟩,⟨Z545,(R (R Z1367 u59 59) u155 155),(R (R Z2378 u112 112) u126 126),Z3929⟩,⟨(R Z750 u143 143),(R u63 Z1566 63),Z2696,Z4027⟩,⟨(R u67 Z949 67),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨Z300,Z1210,Z2223,Z3637⟩,⟨Z613,Z1436,(R (R (R u48 Z2456 48) u64 64) u176 176),(R Z3949 u103 103)⟩,⟨Z782,(R u128 Z1648 128),(R (R Z2750 u119 119) u125 125),(R Z4045 u91 91)⟩,⟨(R u82 Z1012 82),Z1965,(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4132 u126 126)⟩⟩,⟨⟨Z389,Z1231,Z2258,Z3813⟩,⟨Z638,Z1479,(R u34 (R u18 Z2560 18) 34),Z3967⟩,⟨Z805,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2814 63),Z4063⟩,⟨Z1076,(R u48 Z2031 48),(R u63 Z3140 63),(R Z4157 u126 126)⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3907⟩,⟨Z711,Z1516,(R Z2644 u123 123),(R Z3993 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R u128 Z2902 128),Z4083⟩,⟨Z1135,Z2102,(R u128 (R u127 Z3295 127) 128),Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1151 u151 151),Z2117,Z3318⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1328 82),(R u48 Z2331 48),Z3915⟩,⟨Z718,Z1529,Z2653,Z4011⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R (R Z2933 u59 59) u185 185),Z4099⟩⟩,⟨⟨(R Z193 u66 66),Z1187,(R (R Z2191 u59 59) u171 171),Z3546⟩,⟨(R Z590 u140 140),Z1400,(R u63 (R u48 Z2390 48) 63),Z3936⟩,⟨(R Z771 u95 95),(R u63 Z1573 63),Z2706,Z4032⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z2978,Z4119⟩⟩,⟨⟨Z315,Z1215,(R u48 Z2230 48),Z3665⟩,⟨Z618,(R Z1444 u91 91),Z2488,Z3955⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1663 1) 34),Z2761,Z4050⟩,⟨Z1038,(R Z1982 u167 167),(R u128 Z3115 128),Z4146⟩⟩,⟨⟨Z400,Z1248,(R Z2275 u112 112),Z3866⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1497 u95 95) u125 125),Z2594,Z3974⟩,⟨Z814,Z1780,(R u63 Z2823 63),Z4069⟩,⟨(R u82 Z1103 82),Z2065,(R (R Z3198 u64 64) u190 190),Z4162⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1156,(R u98 Z2145 98),Z3328⟩,⟨Z519,(R u82 Z1334 82),(R u48 Z2341 48),Z3919⟩,⟨Z722,Z1540,Z2678,Z4018⟩,⟨(R u82 Z914 82),Z1866,Z2946,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),Z1192,Z2198,Z3582⟩,⟨Z601,Z1406,(R u63 Z2398 63),Z3940⟩,⟨(R (R Z775 u95 95) u111 111),Z1623,(R Z2724 u181 181),(R Z4036 u91 91)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R Z3012 u126 126),(R Z4123 u126 126)⟩⟩,⟨⟨(R u67 Z331 67),Z1222,(R u48 Z2236 48),Z3706⟩,⟨Z628,Z1457,Z2513,Z3959⟩,⟨(R u48 Z792 48),(R u34 (R Z1729 u2 2) 34),Z2783,Z4055⟩,⟨Z1051,(R u48 Z2013 48),(R u63 Z3127 63),Z4150⟩⟩,⟨⟨Z404,(R (R (R Z1285 u73 73) u81 81) u91 91),(R Z2299 u173 173),Z3897⟩,⟨Z671,Z1502,(R (R Z2619 u59 59) u179 179),Z3978⟩,⟨(R Z826 u112 112),(R (R Z1793 u97 97) u103 103),Z2859,Z4074⟩,⟨(R u82 Z1113 82),Z2077,(R u63 Z3238 63),(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3491⟩,⟨Z528,(R (R Z1363 u59 59) u155 155),Z2362,Z3925⟩,⟨(R Z747 u143 143),(R u63 Z1560 63),Z2682,Z4023⟩,⟨Z926,(R (R (R Z1900 u69 69) u97 97) u103 103),(R (R Z2960 u123 123) u125 125),(R Z4110 u103 103)⟩⟩,⟨⟨Z293,Z1200,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z609,Z1420,(R u48 Z2446 48),Z3945⟩,⟨Z779,(R (R Z1631 u64 64) u160 160),Z2745,(R Z4042 u91 91)⟩,⟨(R u82 Z1009 82),Z1961,Z3087,Z4129⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z1227,Z2252,Z3774⟩,⟨Z633,(R Z1471 u157 157),(R (R Z2539 u81 81) u97 97),(R Z3964 u91 91)⟩,⟨(R u48 Z796 48),(R u98 Z1739 98),(R Z2805 u126 126),Z4060⟩,⟨(R (R Z1070 u69 69) u81 81),Z2021,(R u63 Z3137 63),Z4154⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1293 18),Z2309,Z3903⟩,⟨Z703,Z1510,Z2630,(R Z3983 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),(R u128 Z2896 128),(R Z4078 u126 126)⟩,⟨Z1126,Z2091,(R u63 Z3245 63),Z1126⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z1182,(R u98 Z2161 98),Z3505⟩,⟨(R u67 Z547 67),Z1394,(R (R Z2379 u112 112) u126 126),Z3930⟩,⟨Z751,(R u63 Z1568 63),Z2697,Z4028⟩,⟨Z950,(R u34 Z1916 34),Z2965,Z4114⟩⟩,⟨⟨Z308,Z1211,(R u48 Z2224 48),Z3639⟩,⟨Z614,Z1437,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3950⟩,⟨Z783,(R u128 Z1650 128),(R Z2751 u125 125),(R Z4046 u91 91)⟩,⟨Z1021,Z1968,(R (R (R Z3096 u59 59) u64 64) u188 188),Z4142⟩⟩,⟨⟨Z391,Z1234,Z2259,Z3816⟩,⟨Z647,Z1481,(R u98 (R u82 Z2577 82) 98),(R Z3969 u103 103)⟩,⟨Z806,Z1746,(R u63 Z2815 63),(R Z4064 u126 126)⟩,⟨(R u18 Z1077 18),Z2053,Z3183,Z4158⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3908⟩,⟨Z713,Z1520,(R (R Z2645 u119 119) u123 123),Z3995⟩,⟨(R u18 Z894 18),(R u98 Z1836 98),(R u128 Z2903 128),Z4091⟩,⟨Z1136,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3297 127) 128),Z1136⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z1153 u151 151),(R u34 Z2122 34),Z3324⟩,⟨Z512,(R u82 Z1329 82),(R u48 Z2332 48),Z3916⟩,⟨Z719,Z1532,Z2655,Z4013⟩,⟨(R u82 Z909 82),Z1850,(R (R Z2934 u59 59) u185 185),(R Z4101 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),Z1189,(R (R Z2193 u59 59) u171 171),Z3559⟩,⟨Z593,Z1401,(R u63 (R u48 Z2392 48) 63),Z3937⟩,⟨(R Z772 u111 111),Z1606,Z2719,(R Z4033 u126 126)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2994,Z4120⟩⟩,⟨⟨Z316,Z1216,Z2231,Z3670⟩,⟨Z620,Z1447,Z2499,Z3956⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2773,Z4051⟩,⟨Z1044,(R Z1983 u167 167),(R Z3121 u123 123),Z4147⟩⟩,⟨⟨Z401,Z1260,Z2276,Z3868⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1499 u95 95) u125 125),Z2597,Z3975⟩,⟨Z815,(R u67 Z1781 67),(R u63 Z2824 63),Z4071⟩,⟨(R u82 Z1107 82),Z2067,(R (R Z3199 u64 64) u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1158,(R u98 Z2148 98),Z3388⟩,⟨Z522,Z1337,(R u48 Z2342 48),Z3922⟩,⟨Z723,(R Z1551 u126 126),Z2679,Z4019⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1867,Z2948,(R Z4107 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),Z1196,Z2200,Z3585⟩,⟨Z605,Z1407,(R u63 Z2399 63),Z3941⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1628 u64 64) u160 160),(R Z2726 u181 181),(R (R Z4038 u91 91) u103 103)⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R Z3013 u126 126),Z4126⟩⟩,⟨⟨(R u67 Z332 67),Z1224,(R u48 Z2240 48),Z3756⟩,⟨Z630,Z1464,Z2525,(R Z3960 u126 126)⟩,⟨(R u48 Z793 48),(R u98 Z1735 98),Z2789,Z4057⟩,⟨Z1053,(R u48 Z2016 48),(R u63 Z3128 63),(R Z4151 u126 126)⟩⟩,⟨⟨Z405,(R (R (R Z1287 u73 73) u81 81) u91 91),(R Z2300 u173 173),Z3900⟩,⟨Z698,Z1503,(R (R Z2620 u59 59) u179 179),Z3979⟩,⟨(R Z827 u112 112),Z1799,Z2862,Z4075⟩,⟨(R u82 Z1115 82),Z2083,(R u63 Z3239 63),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3493⟩,⟨Z531,(R (R Z1364 u59 59) u155 155),Z2364,Z3926⟩,⟨(R Z748 u143 143),(R u63 Z1562 63),Z2692,Z4024⟩,⟨Z935,(R (R (R Z1901 u69 69) u97 97) u103 103),(R (R Z2961 u123 123) u125 125),(R Z4111 u103 103)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1202,(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨Z611,Z1432,(R u48 Z2448 48),Z3946⟩,⟨Z780,(R u128 Z1645 128),(R (R Z2747 u119 119) u125 125),(R Z4043 u91 91)⟩,⟨(R u82 Z1010 82),Z1962,(R (R (R Z3092 u59 59) u64 64) u188 188),Z4130⟩⟩,⟨⟨Z353,Z1228,Z2253,Z3794⟩,⟨Z634,(R Z1473 u157 157),(R u34 (R u18 Z2551 18) 34),Z3965⟩,⟨(R u48 Z797 48),(R u98 Z1740 98),(R u63 Z2808 63),Z4061⟩,⟨(R (R Z1072 u69 69) u81 81),(R u48 Z2025 48),(R u63 Z3138 63),Z4155⟩⟩,⟨⟨(R u1 Z421 1),(R u18 Z1299 18),Z2320,Z3904⟩,⟨Z704,Z1513,(R (R Z2641 u119 119) u123 123),Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z2898,(R Z4079 u103 103)⟩,⟨Z1129,Z2093,(R u63 Z3246 63),Z1129⟩⟩⟩,⟨⟨⟨Z184,Z1184,(R u98 Z2163 98),Z3517⟩,⟨(R u67 Z556 67),Z1395,(R (R Z2381 u112 112) u126 126),Z3933⟩,⟨Z752,(R u63 Z1569 63),Z2699,Z4029⟩,⟨(R u67 Z953 67),(R u98 Z1932 98),Z2966,Z4116⟩⟩,⟨⟨Z309,Z1212,Z2226,Z3641⟩,⟨Z615,Z1439,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3951⟩,⟨(R u48 Z784 48),(R u128 Z1651 128),(R (R Z2752 u119 119) u125 125),(R Z4047 u91 91)⟩,⟨Z1023,Z1974,(R u128 Z3108 128),Z4143⟩⟩,⟨⟨Z395,Z1235,Z2265,Z3823⟩,⟨Z648,Z1490,(R u98 (R u82 Z2583 82) 98),Z3970⟩,⟨Z808,Z1751,(R u63 Z2817 63),Z4065⟩,⟨(R u18 Z1081 18),Z2056,Z3184,Z4159⟩⟩,⟨⟨Z497,(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3912⟩,⟨Z714,Z1521,(R (R Z2646 u119 119) u123 123),Z3997⟩,⟨(R u18 Z896 18),(R u98 Z1837 98),(R Z2908 u119 119),Z4093⟩,⟨Z1139,(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3299 127) 128),Z1139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
