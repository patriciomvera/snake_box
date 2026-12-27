import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 13825253454) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 32439284424723) (lf 66526963769417) (lf 3293509)) (node (lf 792721505079378056) (lf 4362592315) (lf 1908965) (lf 3187075)) (node (lf 14765236372) (lf 7047028745) (lf 64329148424243) (lf 16107405424)) (node (lf 15637881001) (lf 132505178595533) (lf 3227907) (lf 133052584837166))) (node (node (node (lf 2617368583) (lf 14630559834) (lf 2617368583) (lf 2617368583)) (lf 12148170901) (lf 1794139) (lf 3424599)) (node (lf 14161191059) (lf 12953518240) (lf 136905372803241) (lf 100065222246416)) (node (lf 53330676293649) (lf 120410416455883) (lf 16443662517) (lf 1875998)) (node (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 3375385) (lf 136351656640566))) (node (node (node (lf 110511187435657) (lf 15704342629) (lf 110511187435657) (lf 110511187435657)) (lf 12282388631) (lf 121510733455517) (lf 3162467)) (node (lf 47830836371475) (lf 11953940565911115726914) (lf 129207784521898) (lf 10200793112)) (node (lf 1466531) (lf 15906480331) (lf 2039929) (lf 13825064995)) (node (lf 97318524477583) (lf 7852499029) (lf 3162407) (lf 113262583201856))) (node (node (node (lf 9961593097067841052678) (lf 136355683172466) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 136901614280857) (lf 6375989279) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 113812943986823) (lf 62129454063665) (lf 133051108442136)) (node (lf 96218610196615) (lf 114363102478534) (lf 1933532) (lf 16643981347)) (node (lf 132503030849705) (lf 12617996333166656897046) (lf 3522871) (lf 1597536)))) (node (node (node (node (lf 1597575) (lf 133054732320846) (lf 1597575) (lf 1597575)) (lf 102816619602099) (lf 136903762043093) (lf 3293511)) (node (lf 7674638256168252850312) (lf 4228341815) (lf 15638257831) (lf 3383707)) (node (lf 18144022421519) (lf 13490512009) (lf 1666395090623021106) (lf 1335326)) (node (lf 1342130966965346338) (lf 132505178595473) (lf 3326211) (lf 12214362166))) (node (node (node (lf 9597689991) (lf 131956025983066) (lf 9597689991) (lf 9597689991)) (lf 1098979476296319124) (lf 12765570287955625001034) (lf 3359067)) (node (lf 945853788350218387) (lf 1597507) (lf 9150666052578913616040) (lf 113259361976336)) (node (lf 106113677893777) (lf 120410416439435) (lf 9150688575524852891828) (lf 16241279006)) (node (lf 15906250925) (lf 133605361377491) (lf 3359007) (lf 117660227125306))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 66524816023607) (lf 14832803997) (lf 3211625)) (node (lf 47832447049751) (lf 1745097) (lf 1639371844329701452) (lf 102264782405656)) (node (lf 1417385) (lf 1062970472298815690) (lf 13872528070710125199448) (lf 14631067738)) (node (lf 96768768655502) (lf 14832804051) (lf 3359023) (lf 12885729344))) (node (node (lf 113809185431687) (lf 9150418326558640242840) (lf 106390194929471084095471648) (lf 3424627)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 13577380161131920359472) (lf 11678220334)) (node (lf 127005338427527) (lf 1712209) (lf 778303) (lf 105564793733166)) (node (lf 106114751766673) (lf 14564384967) (lf 3277117) (lf 1884355)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 133603213631667) (lf 136903762043033) (lf 3359055)) (node (lf 3422724115) (lf 4228309023) (lf 1908841) (lf 3506559)) (node (lf 18144022437905) (lf 14564270217) (lf 16309182643) (lf 12885426206)) (node (lf 129205167038635) (lf 1080978823225868432) (lf 3514795) (lf 119858981978166))) (node (node (node (lf 13355835527) (lf 1876064) (lf 13355835527) (lf 13355835527)) (lf 34638441930775) (lf 14765744330) (lf 3277149)) (node (lf 99516339626131) (lf 811075) (lf 1630362445917470762) (lf 9664503824)) (node (lf 105563922071696) (lf 8634004080183119200394) (lf 2039991) (lf 12214255651)) (node (lf 26941189316623) (lf 8929188018558074372242) (lf 3522847) (lf 15369453626))) (node (node (node (lf 17043571204103) (lf 15705358442) (lf 17043571204103) (lf 17043571204103)) (lf 106115288719541) (lf 6510338135) (lf 3457387)) (node (lf 118207768879251) (lf 1026937276964864194) (lf 15906726093) (lf 113259898847256)) (node (lf 1876141) (lf 12322848423588720623686) (lf 16712114393) (lf 1884195)) (node (lf 62126769446959) (lf 16443449557) (lf 3506479) (lf 131954281152576))) (node (node (lf 783705509597364358) (lf 3959840811) (lf 8634112179769926238370) (lf 3277173)) (node (lf 6107160595) (lf 8486466154191170060422) (lf 132506789224625) (lf 1597596)) (node (lf 11879653543) (lf 62128917192783) (lf 8658034753) (lf 117659421818926)) (node (lf 132504104607913) (lf 53332287348821) (lf 3440961) (lf 16107724912)))) (node (node (node (node (lf 1006706695) (lf 131955757547606) (lf 1006706695) (lf 1006706695)) (lf 8929043885775664726162) (lf 977398781112287384) (lf 3293523)) (node (lf 417811) (lf 35737953509409) (lf 136905372803303) (lf 9663922192)) (node (lf 53328528793617) (lf 58829979623499) (lf 1675403390463279188) (lf 14362001438)) (node (lf 129205167022219) (lf 63228026200147) (lf 3244303) (lf 15436529718))) (node (node (node (lf 40133852274697) (lf 16241279072) (lf 40133852274697) (lf 40133852274697)) (lf 11437260579666835849238) (lf 53332555817045) (lf 3440993)) (node (lf 30238650343447) (lf 1859779) (lf 130307900137643) (lf 131951059927056)) (node (lf 417827) (lf 6241787981) (lf 1892567) (lf 12885426211)) (node (lf 11142112670088899641358) (lf 7852433491) (lf 3227941) (lf 133053390143546))) (node (node (node (lf 43433863553039) (lf 131957099724906) (lf 43433863553039) (lf 43433863553039)) (lf 136902151184567) (lf 6376087631) (lf 3342701)) (node (lf 963870386017198214) (lf 12027628456416746422278) (lf 132507057627309) (lf 15369175064)) (node (lf 30239724199943) (lf 114912858300615) (lf 16443613405) (lf 16107044899)) (node (lf 97318524526737) (lf 9003002018649834406036) (lf 3359031) (lf 14362001475))) (node (node (lf 97317584773263) (lf 1532074) (lf 860261) (lf 3375481)) (node (lf 10738704532) (lf 7047028807) (lf 132506722107568) (lf 1278048)) (node (lf 12416589993) (lf 62128917192777) (lf 3162371) (lf 15369355310)) (node (lf 8855301943827497320616) (lf 53332287348761) (lf 3547567) (lf 16644595832))))) (node (node (node (node (node (lf 1138823) (lf 15436726350) (lf 1138823) (lf 1138823)) (lf 63225878470707) (lf 53332287234073) (lf 3342661)) (node (lf 936836693155233928) (lf 4362592311) (lf 1941733) (lf 3219847)) (node (lf 120957017759892) (lf 14027399367) (lf 1666395641519816786) (lf 16241623154)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 3252619) (lf 136351119769646))) (node (node (node (lf 4764852231) (lf 15369715802) (lf 4764852231) (lf 4764852231)) (lf 16443154611) (lf 6241869907) (lf 3490135)) (node (lf 12013723795) (lf 12953452704) (lf 9150666052579048063176) (lf 102264245534736)) (node (lf 10625612834976808763408) (lf 129206509478091) (lf 16712114389) (lf 1884190)) (node (lf 8633913991695749628042) (lf 102158438020455122562727954) (lf 3424537) (lf 105565599039546))) (node (node (node (lf 110512261243017) (lf 15705350250) (lf 110512261243017) (lf 110512261243017)) (lf 828762948696850582) (lf 14832853197) (lf 3309923)) (node (lf 47832446984211) (lf 1646787) (lf 1941613) (lf 10939990040)) (node (lf 1859747) (lf 14832771277) (lf 66528306077785) (lf 14362001443)) (node (lf 96218744414351) (lf 6241820693) (lf 3211559) (lf 117660629778496))) (node (node (lf 96216999387275) (lf 106115288604825) (lf 53332555800657) (lf 3506545)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 13577380161132188991568) (lf 136349643374616)) (node (lf 127005338443943) (lf 114363102478478) (lf 16376496348) (lf 16644333688)) (node (lf 106114751783057) (lf 12617996333166656798742) (lf 3178809) (lf 1597541)))) (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 102816485367955) (lf 119311441764505) (lf 3342663)) (node (lf 936845490254913672) (lf 4228341807) (lf 128108608413863) (lf 3408255)) (node (lf 2080563215) (lf 14564335817) (lf 16443662515) (lf 11677319198)) (node (lf 102816082665643) (lf 132505178579089) (lf 3350935) (lf 13087719478))) (node (node (node (lf 13355786375) (lf 133055537627226) (lf 13355786375) (lf 13355786375)) (lf 1499191) (lf 121510733439179) (lf 3391835)) (node (lf 151738241949714) (lf 581699) (lf 1925227) (lf 117657408552976)) (node (lf 106113677861009) (lf 129206509461643) (lf 2040051) (lf 16643981342)) (node (lf 129754184655018) (lf 120410953375891) (lf 3440927) (lf 119859250413626))) (node (node (node (lf 13624270987) (lf 16242221170) (lf 13624270987) (lf 13624270987)) (lf 66524279136281) (lf 14832738461) (lf 3309929)) (node (lf 47832446984199) (lf 1745101) (lf 16175177963) (lf 105563317338136)) (node (lf 1482921) (lf 1695823) (lf 13872528070710125068344) (lf 786467)) (node (lf 96218677297294) (lf 16443416787) (lf 3408175) (lf 15369502784))) (node (node (lf 113811198713999) (lf 1531963) (lf 106390194929471083827036192) (lf 3473779)) (node (lf 7969822190145161576584) (lf 127007486173319) (lf 132507057856721) (lf 12215091254)) (node (lf 6715398561535624495238) (lf 53331750412365) (lf 210015311609918) (lf 11677491246)) (node (lf 132504104607917) (lf 14430134423) (lf 3309885) (lf 15704342595)))) (node (node (node (node (lf 1597587) (lf 15369683030) (lf 1597587) (lf 1597587)) (lf 133603213598867) (lf 136903762026649) (lf 3457359)) (node (lf 188435) (lf 4228243487) (lf 66528037642313) (lf 3539327)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 1099011914909499570) (lf 548894)) (node (lf 102816082649227) (lf 1728595) (lf 3547567) (lf 12214599734))) (node (node (node (lf 13355901063) (lf 1884256) (lf 13355901063) (lf 13355901063)) (lf 31339772698647) (lf 120960977617098) (lf 3342685)) (node (lf 99516339658901) (lf 1630403) (lf 1630362445917274154) (lf 15369109520)) (node (lf 1335331) (lf 8634058123378647646346) (lf 1990887) (lf 12215148598)) (node (lf 25841409253391) (lf 1744981) (lf 3293473) (lf 15436562490))) (node (node (node (lf 25839664226311) (lf 16108011632) (lf 25839664226311) (lf 25839664226311)) (lf 101717107974297) (lf 6510338127) (lf 3506539)) (node (lf 100615582834823) (lf 1630279) (lf 15906726061) (lf 117657945423896)) (node (lf 1876149) (lf 12322848423588720623630) (lf 16712114361) (lf 1884323)) (node (lf 62125695688721) (lf 16443482325) (lf 3522863) (lf 133053792796736))) (node (node (lf 927820697673220230) (lf 12550815914) (lf 8929260084949279064226) (lf 3309941)) (node (lf 6107389983) (lf 1646665) (lf 132506990739664) (lf 13825704014)) (node (lf 12416524455) (lf 53331750412305) (lf 8657969249) (lf 119858445107246)) (node (lf 132503030800529) (lf 66526426882133) (lf 3473729) (lf 16241279043)))) (node (node (node (node (lf 2617319431) (lf 133055269191766) (lf 2617319431) (lf 2617319431)) (lf 8929061900174174208146) (lf 1117012018962530456) (lf 3342675)) (node (lf 679955) (lf 96718788228421268019740704) (lf 132506789404873) (lf 9663963152)) (node (lf 53330676293663) (lf 58829979639883) (lf 1675405039932047444) (lf 14630469662)) (node (lf 6862972516324592599178) (lf 63228026216531) (lf 3178773) (lf 128655075131446))) (node (node (node (lf 84122371432583) (lf 16643981408) (lf 84122371432583) (lf 84122371432583)) (lf 11437260579116744491030) (lf 53332555817037) (lf 3490145)) (node (lf 47830836387863) (lf 630857) (lf 129758144512202) (lf 133050571571216)) (node (lf 811043) (lf 7315628109) (lf 1892535) (lf 12886237248)) (node (lf 11142112669538808283150) (lf 5704933397) (lf 3260709) (lf 136351925076026))) (node (node (node (lf 25840603750407) (lf 136355146301546) (lf 25840603750407) (lf 25840603750407)) (lf 101717107875993) (lf 6376087583) (lf 3285391)) (node (lf 963870385950048390) (lf 12027664485213765386246) (lf 15906480301) (lf 15436283928)) (node (lf 1324083581831888902) (lf 114912858300559) (lf 16376496348) (lf 16107462768)) (node (lf 132503030849709) (lf 1761367) (lf 3408183) (lf 14362894422))) (node (node (lf 114909770817679) (lf 12550815914) (lf 893029) (lf 3424633)) (node (lf 120957017759892) (lf 5973352521) (lf 1085497268139327664) (lf 1876124)) (node (lf 11879653513) (lf 53331750363153) (lf 3187075) (lf 15436464174)) (node (lf 8855234388183685070992) (lf 66526426882073) (lf 3178821) (lf 117661569302606))))) (node (node (node (node (node (lf 1204359) (lf 128656685744206) (lf 1204359) (lf 1204359)) (lf 63225610002451) (lf 66526963769369) (lf 3162439)) (node (lf 936845489248256136) (lf 4362592303) (lf 2007269) (lf 3416479)) (node (lf 2214846487) (lf 14564270279) (lf 1666395641519816754) (lf 16644276344)) (node (lf 1400875) (lf 132505178595529) (lf 3285391) (lf 102266795671606))) (node (node (node (lf 2617434119) (lf 15436824666) (lf 2617434119) (lf 2617434119)) (lf 12416622741) (lf 6241869899) (lf 3539287)) (node (lf 14161207443) (lf 106115221553312) (lf 9150666052579048063144) (lf 105562780467216)) (node (lf 88521223381137) (lf 113813212455051) (lf 16712114357) (lf 15704342558)) (node (lf 11879686315) (lf 120410953392339) (lf 3490073) (lf 13087752250))) (node (node (node (lf 900803498022609030) (lf 16107044965) (lf 900803498022609030) (lf 900803498022609030)) (lf 1515577) (lf 121510733389981) (lf 3342691)) (node (lf 30238650327047) (lf 1679555) (lf 62129722712141) (lf 95667712540696)) (node (lf 19596607522) (lf 15906513101) (lf 66528305946681) (lf 14362632278)) (node (lf 96768768688294) (lf 7852433429) (lf 3309863) (lf 119859653066816))) (node (node (lf 113809185431691) (lf 136902151184553) (lf 106390194929471084095537232) (lf 3539313)) (node (lf 7969714099905612644488) (lf 127007083520135) (lf 13577380161132188991536) (lf 1277982)) (node (lf 100617059360903) (lf 114363102445710) (lf 16376496348) (lf 100067235512366)) (node (lf 132504104607919) (lf 12617996332616565440534) (lf 3309881) (lf 1876163)))) (node (node (node (node (lf 1335435) (lf 119861129461846) (lf 1335435) (lf 1335435)) (lf 133603213615283) (lf 136903762043081) (lf 3244363)) (node (lf 1204243) (lf 4228341791) (lf 15503777959) (lf 3441023)) (node (lf 86441664369572614550765582) (lf 15638077641) (lf 134706483585203) (lf 12214255646)) (node (lf 129204361732267) (lf 132505178546321) (lf 3449251) (lf 113261912113206))) (node (node (node (lf 10134610055) (lf 136354072559706) (lf 10134610055) (lf 10134610055)) (lf 31339772796967) (lf 120960977617098) (lf 3490139)) (node (lf 86321931657363) (lf 614467) (lf 59930565173323) (lf 119856431841296)) (node (lf 88521156264080) (lf 129207314768011) (lf 2040039) (lf 11677319203)) (node (lf 1433647) (lf 133605361344659) (lf 3473695) (lf 12483035194))) (node (node (node (lf 13624500363) (lf 16643981413) (lf 13624500363) (lf 13624500363)) (lf 66524816023577) (lf 995415378645057692) (lf 3342697)) (node (lf 84023517438318590189256710) (lf 1876173) (lf 132507057873101) (lf 10201096216)) (node (lf 1876137) (lf 44535523139655) (lf 13872528070709319761976) (lf 1335392)) (node (lf 1450033) (lf 14295916693) (lf 3440943) (lf 15436611648))) (node (node (lf 113811198697611) (lf 3959840811) (lf 1859683) (lf 3539315)) (node (lf 7969822190145161560200) (lf 8486466157489772093634) (lf 132507057856689) (lf 12483526714)) (node (lf 8486322024707362447522) (lf 62127843434573) (lf 8658034801) (lf 13087653934)) (node (lf 132503030833297) (lf 972895731106496662) (lf 3350935) (lf 15705071722)))) (node (node (node (node (lf 873787397950750854) (lf 15436791894) (lf 873787397950750854) (lf 873787397950750854)) (lf 6863008549520194945170) (lf 136903761928345) (lf 3490127)) (node (lf 3422740499) (lf 1581121) (lf 1621357445551784008) (lf 83572547584016)) (node (lf 53328528793625) (lf 1663051) (lf 2007157) (lf 1597470)) (node (lf 129205167055019) (lf 50033618231379) (lf 3383707) (lf 12214640694))) (node (node (node (lf 13356032135) (lf 15704342624) (lf 13356032135) (lf 13356032135)) (lf 11437260579666835947558) (lf 14698561738) (lf 3318163)) (node (lf 117108525703317) (lf 1663171) (lf 1630361895557480490) (lf 15436218384)) (node (lf 319523) (lf 6241755211) (lf 1990871) (lf 12482723875)) (node (lf 11142112670088899674150) (lf 5973385299) (lf 3178789) (lf 128655343566906))) (node (node (node (lf 25840603766799) (lf 16242229362) (lf 25840603766799) (lf 25840603766799)) (lf 106115288719529) (lf 6510338079) (lf 3539307)) (node (lf 118207768879239) (lf 47834058006599) (lf 16175177933) (lf 119856968712216)) (node (lf 1026919682631073954) (lf 12322848423588720590862) (lf 16712016089) (lf 15704342563)) (node (lf 62126769446929) (lf 14832803989) (lf 3277107) (lf 136352327729216))) (node (node (lf 927837190347636870) (lf 12550815914) (lf 8929278099347788546210) (lf 3342709)) (node (lf 6107389971) (lf 5436416071) (lf 132506990739632) (lf 14362574934)) (node (lf 11342766217) (lf 62127843434513) (lf 8657969217) (lf 11677728814)) (node (lf 132504104607889) (lf 53332287348809) (lf 3506497) (lf 16241942642)))) (node (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 8929061901273685835922) (lf 1117012018962432152) (lf 3359063)) (node (lf 5570453523) (lf 106115288670369) (lf 132506789404841) (lf 10939924496)) (node (lf 53328528744465) (lf 12175256455500821782594) (lf 16712114419) (lf 786462)) (node (lf 8633913991695816810658) (lf 63227757748243) (lf 3162391) (lf 131953610063926))) (node (node (node (lf 110511187370119) (lf 1884261) (lf 110511187370119) (lf 110511187370119)) (lf 101717107957927) (lf 1567303803656110156) (lf 3514795)) (node (lf 47832447000599) (lf 696393) (lf 129758144512170) (lf 136349106503696)) (node (lf 1368227) (lf 14027432139) (lf 1761463) (lf 1597475)) (node (lf 97318524510375) (lf 6241853525) (lf 3309861) (lf 12885450816))) (node (node (node (lf 43432789794823) (lf 133057014022256) (lf 43432789794823) (lf 43432789794823)) (lf 106115288703129) (lf 6376054863) (lf 3375473)) (node (lf 1253401) (lf 118211393167559) (lf 8855504637150434525356) (lf 128653061865496)) (node (lf 1324087979878400006) (lf 114912858267791) (lf 1999084) (lf 16241279011)) (node (lf 106114751783081) (lf 48934106488855) (lf 3424567) (lf 14631329882))) (node (node (lf 97317584773257) (lf 2588730) (lf 958565) (lf 3449251)) (node (lf 120957017759892) (lf 7047094345) (lf 1990771) (lf 1884316)) (node (lf 15637815465) (lf 62128917192721) (lf 3195139) (lf 128654538260526)) (node (lf 8855301943827363070096) (lf 66526963769429) (lf 3195205) (lf 119860592590926))))) (node (node (node (node (node (lf 1335431) (lf 131955220676686) (lf 1335431) (lf 1335431)) (lf 11289920815357025861650) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 936845490254913678) (lf 4362592287) (lf 15638257891) (lf 3359103)) (node (lf 2214846479) (lf 15638012103) (lf 1666395641519685682) (lf 286750)) (node (lf 58827831894059) (lf 114912858284177) (lf 3293443) (lf 105565330604086))) (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 16443187381) (lf 6107586635) (lf 3178841)) (node (lf 14161436819) (lf 106115221553312) (lf 9150634525732254580904) (lf 13087408144)) (node (lf 106113677893785) (lf 129207314800843) (lf 16443416757) (lf 16107044894)) (node (lf 15906218155) (lf 120410819158163) (lf 3522841) (lf 113262180548666))) (node (node (node (lf 900812294115631238) (lf 16108003440) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737953558553) (lf 14832853149) (lf 3178857)) (node (lf 47830836371463) (lf 1679561) (lf 1639370194860933196) (lf 100065759117336)) (node (lf 1482915) (lf 15906611405) (lf 66527500640313) (lf 14630469667)) (node (lf 96768768688270) (lf 14564368595) (lf 3162411) (lf 12885688384))) (node (node (lf 96216999387271) (lf 136902151184537) (lf 106390194929471084095537184) (lf 3391859)) (node (lf 7969822190145161576596) (lf 127008023109831) (lf 13577380161132188794928) (lf 1335452)) (node (lf 127005875364007) (lf 113813011087502) (lf 1056831) (lf 102266258800686)) (node (lf 132503030849681) (lf 14564384979) (lf 3244349) (lf 1884227)))) (node (node (node (node (lf 1597579) (lf 14362083414) (lf 1597579) (lf 1597579)) (lf 102816619585683) (lf 119311441666201) (lf 3342667)) (node (lf 172051) (lf 4228309039) (lf 1044962122311188646) (lf 3473791)) (node (lf 1318945) (lf 15638143177) (lf 16309313747) (lf 12482723870)) (node (lf 102815948431499) (lf 941365585509941392) (lf 3482023) (lf 117659958689846))) (node (node (node (lf 11208351879) (lf 827488) (lf 11208351879) (lf 11208351879)) (lf 31339772796951) (lf 14765744338) (lf 3244381)) (node (lf 117108257235091) (lf 680003) (lf 1630362445917470794) (lf 9664462864)) (node (lf 105563922071704) (lf 8043708269824413548682) (lf 2040023) (lf 11678277678)) (node (lf 26941189349415) (lf 8043744303020015894674) (lf 3490079) (lf 12483076154))) (node (node (node (lf 1171471) (lf 16644874360) (lf 1171471) (lf 1171471)) (lf 1405189058732695576) (lf 6510338139) (lf 3391851)) (node (lf 84023517546404981246148614) (lf 1876181) (lf 132507057873069) (lf 13087473688)) (node (lf 1482925) (lf 44535523106831) (lf 16712114409) (lf 1335397)) (node (lf 35737416622097) (lf 14832836821) (lf 3457327) (lf 128655746220096))) (node (node (lf 113811198697607) (lf 483379) (lf 13060772240729089523746) (lf 3178869)) (node (lf 3959676947) (lf 7896134315035445444742) (lf 132507057660081) (lf 12886179904)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 8658034785) (lf 113261375242286)) (node (lf 106114751733905) (lf 1777753) (lf 3375425) (lf 16107044931)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 8929061901273753084066) (lf 1117012018962530504) (lf 3178833)) (node (lf 5570224147) (lf 4362543137) (lf 1621361843598295112) (lf 10470162448)) (node (lf 35736342749201) (lf 50033081294923) (lf 66528306159701) (lf 13825064990)) (node (lf 129204361715851) (lf 63227757764691) (lf 3211535) (lf 15369420854))) (node (node (node (lf 7305658333200028598407) (lf 16107044960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11437260579666835947542) (lf 1810525) (lf 3375457)) (node (lf 1237015) (lf 1728707) (lf 130307900334251) (lf 128652524994576)) (node (lf 352291) (lf 7315497035) (lf 1990839) (lf 12483584058)) (node (lf 11142112670088899674126) (lf 6241820755) (lf 3195173) (lf 131953878499386))) (node (node (node (lf 43432789811215) (lf 16644882552) (lf 43432789811215) (lf 43432789811215)) (lf 106115288719513) (lf 6376087639) (lf 3244397)) (node (lf 963870386017198226) (lf 47834057990151) (lf 16175177901) (lf 10201333784)) (node (lf 1368103) (lf 12322848423038629232654) (lf 1121530463204868280) (lf 15704809578)) (node (lf 106114751783085) (lf 16443416725) (lf 3309875) (lf 13826023502))) (node (node (lf 1187857) (lf 1532082) (lf 827491) (lf 3252619)) (node (lf 121506840682645) (lf 5973286983) (lf 132506990543024) (lf 14631010394)) (node (lf 15637749927) (lf 62128917192781) (lf 8657838145) (lf 11677769774)) (node (lf 7084346957107568115856) (lf 66526963769431) (lf 3522881) (lf 16643981379)))) (node (node (node (node (lf 1543626759) (lf 14630518874) (lf 1543626759) (lf 1543626759)) (lf 12416622771) (lf 1117012018828214424) (lf 3408215)) (node (lf 12013707411) (lf 12953518256) (lf 136905372803273) (lf 95667175669776)) (node (lf 53330676293657) (lf 12175328513094859710530) (lf 16443662549) (lf 827422)) (node (lf 8633859947400709554314) (lf 63228026183699) (lf 3211543) (lf 133053121708086))) (node (node (node (lf 92919001391241) (lf 1884389) (lf 92919001391241) (lf 92919001391241)) (lf 12416639155) (lf 14832853205) (lf 3539297)) (node (lf 30238650327059) (lf 696397) (lf 129758144315562) (lf 10470227992)) (node (lf 1400995) (lf 14832738507) (lf 1117025763931635894) (lf 1597603)) (node (lf 97318524510351) (lf 7852466261) (lf 3326245) (lf 13087801408))) (node (node (node (lf 43433863667727) (lf 136355548954736) (lf 43433863667727) (lf 43433863667727)) (lf 136902151184565) (lf 6376054815) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 127007486189767) (lf 1974385) (lf 131951596797976)) (node (lf 100617059377319) (lf 113813078204559) (lf 1999068) (lf 16241680498)) (node (lf 97318524493969) (lf 12617996333166656897094) (lf 3506487) (lf 786499))) (node (node (lf 114910844690577) (lf 2588736) (lf 1876195) (lf 3506553)) (node (lf 14765260957) (lf 5436416009) (lf 64329148555347) (lf 15704752234)) (node (lf 12416524425) (lf 101553901283135817486237712) (lf 3219847) (lf 131953073193006)) (node (lf 1466419) (lf 53332287332377) (lf 3227973) (lf 13825212494))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218e0e981d50ed1 0x218c34f81d10d49 0xdc4229835090c7 0x219e18582d090cb) (w 0x21a61b3830306c5 0x16a2435c055036d 0x3cc3d945a98d12 0x2094437c72310db)) (q (w 0x21ce33e85cc90e3 0x17da43ac04900e1 0x19f433d45f78b26 0xb4243cc5f110ef) (w 0x1a242e4487b881e 0xa1414187648b93 0x21fe33e863890fb 0x152c235867b8cf6))) (q (q (w 0x46c22a846a9103 0x21b643688249107 0x16562ca86870ad5 0x1a1a442c6890c6d) (w 0x15ac31b88878d12 0x1ad2445c46b1113 0x1a62446c85306fa 0x16f2447c72706fa)) (q (w 0xb040a286010c6a 0x19e2449c4391123 0x22562b58887910e 0x9d244bc3270859) (w 0xae425d4899832a 0x1a2432e489b856a 0xe1c168489d8d0e 0x16f40a243838706)))) (q (q (q (w 0x227e05681028b7b 0x195a450c5930b61 0xb0426385ff0cee 0x160c2f3827c898f) (w 0x72a13ec1450b72 0x61413c4583832a 0x84413a45b9836e 0x228e0e8829a8bcf)) (q (w 0x9da452c37d0e01 0x1a442b548a78426 0x15ac2c986929153 0x19842d645b18b62) (w 0xb4c1b248ab8b9e 0x1c2c0ca870e915b 0x207c079871c915f 0x1e1c14887109163))) (q (q (w 0xa0414187849167 0x22de0c381b6916b 0x1aba45cc70b0e1e 0x13a245dc11b022e) (w 0x197414d846b0a8e 0x52274c5ef0c6e 0x8d2109c1410426 0x2e408645478492)) (q (w 0x85245ec291022a 0x69c2ae4215843e 0x230609387c6917f 0x12ea461c4cb09e5) (w 0x9740aa48c58996 0x1f6c3a28014918f 0x232e31e863a9193 0x198430948cd8bea))))) (q (q (q (q (w 0x233e0f882a48c27 0x174430ac63d0c29 0x16362c685dc91a3 0x18a2469c2890e1d) (w 0x235631b86298d12 0x1d263ee87490029 0x1cee3df873b0029 0x235e3a687e10029)) (q (w 0x23663d287370029 0x15aa46dc2e706c1 0x98c463468d8d1a 0x23761908430918f) (w 0x102c43d48df8886 0x173e2c785ce8817 0x21ee24184850ab9 0x156a470c6890bb1))) (q (q (w 0x1882471c483090a 0x239e2d588e58cfa 0x1a2430e48e987c6 0x16aa475c6790c3b) (w 0xa3438848ed8b1a 0x1ccc00a42818502 0x164c2e947338f16 0x174e0eb82a28b27)) (q (w 0x1f0c3c782491039 0x23c622182d091df 0x1e4c3c783f70f41 0x23d630e863691e7) (w 0x20ea2d7c5910b5d 0x23de3c987c70492 0x16462c8863b08d1 0x1d9a31dc1d702a9)))) (q (q (q (w 0x1e14463828f03ae 0x175239bc7370f62 0x16162dd82070b0a 0x1756409874502a9) (w 0x9d23a2c5fb0581 0x231a47cc13f0282 0x16fa47cc8f910f6 0x9e22c5c1450b16)) (q (w 0xa0c38645bf8316 0x117c228871c91f7 0x18ee0ee863a91fb 0x1da247fc1950389) (w 0x79414f4901851e 0x184634486109207 0x1a1431546898c6e 0x1caa30fc61f0c57))) (q (q (w 0x20ea482c71d0ade 0x1f522b6c56d0ae6 0x20ea483c7c70ade 0x241e48385770ae2) (w 0x24263c9856f0f41 0x20c43ba863b0545 0x21cc2ee463b8e9a 0x1d360f582a28bbb)) (q (w 0x432439c2b305e1 0xa343b348e991d2 0xa2c38747678e16 0x2092485c7670526) (w 0x1c2a486c8550736 0x1da2487c711050a 0x243e48782870526 0x52488c19304f1)))))) (q (q (q (q (q (w 0x1c62489c72f0eda 0x23f647e880f08aa 0x245641984550e45 0x245e419856f10ad) (w 0x13dc27a830d094d 0x246e0ee81c89233 0x432348c63d0d21 0x15bc42f45b18b62)) (q (w 0x9d22b6c56d106e 0xc3c27c491d8412 0x163c32f491f8616 0x1dc41fb87828b1f) (w 0x24860bc82a28cbf 0xbac1b2492384d2 0x5240a78268924b 0x24a60e7829a924f))) (q (q (w 0x9da334c67d0cd1 0xba41b3492b841e 0xad415b8434925b 0x24c61b48364925f) (w 0x24ce29c853510a9 0x24d640a85331035 0x87c13b49379266 0x6ec2ee82349273)) (q (w 0x17762ee81ba9277 0x15e249ec1ff04ed 0x42da893f8d02 0x145c2a54941828a) (w 0x15fc2be80009287 0x152a2bfc6070afb 0x1a143334945880a 0x251e0c381ba8ccf)))) (q (q (q (w 0x252642b85391039 0x252e296852f1029 0x9243e7494d9292 0x14bc40d494f90b6) (w 0x206a4a9c52b12a3 0x1e7a4aac78f0a6e 0x25564aa853d0a6a 0x15e62bd85790001)) (q (w 0xd922bdc30310e5 0x15ec1b149578066 0x6940d0457b86ce 0x9da4acc1cb0392) (w 0x4fc0e5495b8146 0x1b8a4acc959027a 0x5b24aec2470492 0x7c414f416d827a))) (q (q (w 0x1eec0c3878292bf 0x1d94124876892c3 0x25961c282d092c7 0x9da4a2c24b1289) (w 0x11fc2394967814e 0xc9c1b344738286 0x13dc186838e92d3 0x12c260496b89ea)) (q (w 0x92414d496d8092 0x25c626584bc92df 0x156a4b9c5150ab9 0x80c3d649758a2a) (w 0x25e628a855e92ef 0x1c424bdc4cb0ab5 0x9243fc497d8492 0xb741c8497f8f7e))))) (q (q (q (q (w 0x23c24c0c36706c6 0x10b621688f1887e 0x23f647e85391229 0x157a48ac447085d) (w 0x2fc4a049838446 0x25d62618974930b 0x10d24c3c43712f1 0x198432849898652)) (q (w 0x19860b881c68ca3 0x193a4c5c4c30ab5 0xf2c2af464f8d0a 0x26361e583b08d0b) (w 0xd924c7c255053d 0x13bc26e4991870a 0x264e261856089df 0xa7a4cac49b09e5))) (q (q (w 0xf4c2b04997848a 0x266e248848e9333 0x139a4cec5230abd 0x73c35c499f839a) (w 0x6b40e889a18efe 0x268643189a09347 0x10d24d2c24b0fa9 0xf3c16849a78752)) (q (w 0x26ae16e83609353 0x129a4d6c33f085d 0x26be27984f702fa 0x10ba4d8c30505a1) (w 0x194425949b38752 0x1b3c3618014936b 0x26de0e682a48d87 0xb04000893f0bf5)))) (q (q (q (w 0x80610089408bf7 0xa8c150817904d1 0x26e612c82a0927f 0x11c21e8c3d10ab5) (w 0xdf4235447188fe 0x26f610882769377 0xd824dfc19904f1 0x15435049c1864e)) (q (w 0x5124e2c7651387 0x26b421a45858b0a 0x15ac443854a935b 0x22264448466910f) (w 0x15ac214862b0d15 0x272618b85fa938f 0x23b611b88ed0219 0x272e111850d0a51))) (q (q (w 0x273624885150a91 0x13e24e7c1f109e9 0x23d423549d18932 0x49c15049d387c6) (w 0x275e24884f893ab 0x93414d854d039a 0x198633081ca93b3 0xc7c2c485ed0c1d)) (q (w 0xa943b4431f8002 0x188443f84668c1f 0xf84473810c8c43 0x276e1b884e290ff) (w 0xa924eec36f08d5 0x1a4431149df83de 0x15aa348c3e30ad6 0x10dc2af468b8d16))))))) (q (q (q (q (q (q (w 0x180e30182c093c3 0x17624f1c2910ec9 0x221423245d9910a 0x18f431146878d0e) (w 0x32414886908c47 0x221646382a48d23 0x1782463c4490dd1 0x8dc34985e18bf2)) (q (w 0x2f412589e58ad6 0xd8c018836093cf 0x27ae12282a493d3 0xbc24f6c5330ef5) (w 0x15aa178c36113d2 0x18d4339489d913a 0x27be16085190c02 0x1a7c36281f51109))) (q (q (w 0x46c08c81150ed2 0x1cbe3bc872f021e 0x221631c88e507c1 0x15722ffc5ff0581) (w 0x180416049f18a3a 0x27ce33d85488c03 0x15aa4fac11b0e15 0x1a2423446878d0e)) (q (w 0x7d434f49f786a6 0x27e608d81190ed2 0x8da316c63d0c59 0x278c38549fb8192) (w 0x126624c84f293c7 0x11ca4fec2470535 0x50c23844738572 0x86e0a0821a88e3)))) (q (q (q (w 0xeba0b5c13d02d5 0x121429443af856e 0x11d60a184748a53 0xbba176c2b305d9) (w 0x50410c42ef8566 0x66e09f819a8433 0x6820cec13f0339 0x4fc0cf41a1827e)) (q (w 0xcbe15a832e833f 0x5ba1d8c2b70761 0x50410e416f827a 0x85e0a08216843b) (w 0xcca0d1c13f0345 0x120c26e4333856a 0xcc615a833089bb 0x128a252c4810949))) (q (q (w 0x120425444a38902 0x129e24084a68953 0x268210ac1410429 0xadc4c649a1852a) (w 0x263624289ca856f 0x146224ac4790929 0x15dc441451988fa 0xb6e15582da9107)) (q (w 0x62218ec2ad0639 0x11e424b4189826e 0x146e23e851a892f 0x1322103c139040d) (w 0xabc1d144c988f6 0xe8615783a08747 0x56a0aec13502b9 0xaac16c415b826a))))) (q (q (q (q (w 0x11be09d846e85b3 0x251245ec4551179 0x120c27749458ade 0x151e141854689df) (w 0x26ea39bc2570e6d 0xab418f49bb8ae6 0x22e648588b8863f 0x23b24e5c1371281)) (q (w 0x11444e948ed8522 0xab615689c893a7 0x2274c57109d1 0x162400045878b0e) (w 0x62c080008b13 0x5122c0c5b50289 0x16ec0a245b58b6e 0xb062fe82c0828b))) (q (q (w 0x15aa2dbc6930ad5 0x19f42d1456b8d1e 0x169631e85a48b47 0x19022d3c5f90b4d) (w 0x1a0430245bb8d02 0x1676340859c8bf3 0x171a2e0c6810b81 0x1a0c2da45c78d02)) (q (w 0xb0634182c08b6b 0x17fa000c6770001 0x196c0a245fd8cee 0x16ce31a85b2828b) (w 0x18622ffc6350c11 0x18d42c346058c6a 0x180631a86008b0f 0x522c4c5ed0b11)))) (q (q (q (w 0x51c00a413d827a 0x50e0a18014828f 0x52099c1330029 0x50400a413f827e) (w 0x17b63a780148283 0x52304c7090029 0x1d7c00a46198ea6 0x18f63ad80148c6b)) (q (w 0x52320c6e70029 0x1d5c00a465b8ec6 0x5634e80148cef 0x552003c00702a9) (w 0x440aa400d801a 0x55639f81548023 0x11be23b82b108dd 0x11d2238c2b908e1))) (q (q (w 0xf2c4c6447588fe 0x50e15c81428cfb 0x17b2099c73d0265 0x1f940aa45ed8fc6) (w 0xd161a284ee82ab 0x1862277c7150c11 0x1fd431a46098fd2 0x18d63f8863c8c33)) (q (w 0x196a31ec6f10c81 0x1fb433b46418ff2 0x5635380148cb7 0x50233bc45f0d21) (w 0x13da340c00d000e 0x13542b04683868e 0x1a462ca85ee8d1f 0x9da349c89d09cd)))))) (q (q (q (q (q (w 0x161c2eb469d8a1a 0x152c47583e08baf 0x1b9e05d870a8d4f 0x157a384c32105e1) (w 0x13544d7451f8a3e 0x1d3e02583328e7f 0x16223a9c36506c2 0x1d5e08680c70182)) (q (w 0x1d6e16b82d50bf5 0x19121d7c0a5075d 0x1a4414d475f8b12 0xa6c43c854c8ec7) (w 0x13dc27981cd0922 0x4400389128fdb 0x9740f58879801a 0x1de415082a304c6))) (q (q (w 0x23ae28e855e913b 0x10ba489c3410ac1 0x27261f0898d8726 0xa82353c0bd0d4d) (w 0x99443c49ff848a 0x27aa500c77904be 0x21cc1b24a03839a 0xccc502c04b0006)) (q (w 0xf5c07e42f185e2 0x267a1ebc55f0dd2 0x2f41f0499f8986 0x1a9e12586a6940f) (w 0xb5c156c2d50559 0x2ec088887e9413 0xf5c1684a0b87f6 0x283e2c4864c941b)))) (q (q (q (w 0x28462da86490929 0x1dea3afc75f08dd 0xc9c2184a138a72 0x285e1e3842e942b) (w 0x22b250cc3150861 0x10ba456c3e3009e 0x182c16c4a1b874a 0x148c2ad4a1d8b12)) (q (w 0x287e12b89d48ab7 0x1582510c33f0975 0x27e43854a23886e 0x289626484ae93f3) (w 0x1e0243cc77910f1 0x24c2c44a2793da 0x10e4515c6031453 0x119416a82d70876))) (q (q (w 0x239446583df07c2 0x1dfc1b8868d1152 0x1dbc396876b0eee 0x28aa516c7710736) (w 0x10a416a82d70876 0x239431583df07c2 0xecc18d868d0d16 0x135426582d10efa)) (q (w 0x1dac3bb87790eda 0x1dbc1cd8a230e5a 0xc6c4e34a2f8eea 0x10a41a68464938f) (w 0x239431588cb07be 0x28bc346868b1152 0x1dd43b8839b145a 0x8c16d4a2d8ede))))) (q (q (q (q (w 0xdc41a98865145f 0xb0430384251463 0x1dac3bb84e30926 0x18541b884390876) (w 0x28ce2ca865d1152 0x10dc1ed87831326 0x1de426a8a0c946b 0x1dfc21b8a230eda)) (q (w 0x132c2b04a0d946a 0x1dbc5068774946b 0xdc43434a0d945a 0x28b624a85488d0f) (w 0x13fe346887709fe 0x17f43248657144a 0xc6c4e383990582 0x13da32bc68b0c9e))) (q (q (w 0x195c3be84cb13f2 0x11941b4836f06d6 0x1ddc45488891196 0x1e0c343877f0ed6) (w 0x289c3b78775141a 0x28bc1a849f98ee6 0x1df418d8a0d86a6 0x130c519877f0996)) (q (w 0x1e0c45486151446 0x10ec23182c10c0e 0xfdc200876b0eee 0x15fa512c78307fa) (w 0xd4c518839f0046 0xc6c4e3839f90ca 0x15fe1b888a90c2a 0xe7e1b8839f0851)))) (q (q (q (w 0x190c23784270a05 0x15fc1cf83170c02 0x1dac3bb84e30a86 0xff41fb84010e5a) (w 0x1a2c315868d0cd2 0x165432e88a90c2a 0x112c168431786e2 0x138e2b0839f8892)) (q (w 0x15fe3bc876d0dd2 0xf5a315c3170986 0x1db426a82d1118e 0x18ac3bf857f0ef2) (w 0x1dcc3b78a250ede 0x1dd44fc8a270f06 0x15fe2c5865887af 0x13cc24889730a91))) (q (q (w 0x232c43b846506d2 0xf42315c8a90d1a 0x181c51743d1879e 0x118c160835306a2) (w 0xdac32b46598802 0xf5a32bc46506de 0x13a21ebc4210696 0x49c092876910c6)) (q (w 0x11ac20286e90d8a 0x974294476d821e 0x46c3b489d50aba 0x10842b0844d0e16) (w 0x1b1416482c709fa 0xf5c2618783080a 0x232c23485950eda 0x1a1c18b83711152)))))))) (q (q (q (q (q (q (q (w 0x10ec44943178f06 0x1db41eb82f3062e 0xdc445485951196 0x1e0c396876b0eee) (w 0x27d444e8768862f 0x1db6509865e87af 0x1df2315c4cb0c55 0x232c3b6862b0cae)) (q (w 0x1e0c3b587771152 0x9da315c3170efe 0x1cbc38546578446 0x21960fa82a28ef3) (w 0x132c3be831b0cb1 0x10e421d876b0eee 0x22a430a8a2307ee 0xc5c3bf862b0f06))) (q (q (w 0x1cb43b58a28862f 0xf7c16b82d50c06 0x284c3b8839b07c2 0x1dac3bb88a90c46) (w 0xc5c31584390876 0xc1c18184f2862f 0x13dc18684f48c57 0x224e0fa84f88cb3)) (q (w 0xd5a18bc317144d 0x227616b83e3003e 0x1522463c43701fd 0x7d415349738a32) (w 0x27e6299878093eb 0x11ac1b7836b0bf5 0x135c38580c70e5e 0x1cbe396876b0eee)))) (q (q (q (w 0x1b9e4ea86e70d89 0x289619c833506a1 0x28a61aa801f0b11 0x1924339849512e5) (w 0x1a3443b82c10c02 0x17f4317843c945f 0x28ce3b587771463 0xf84117853b0ec9)) (q (w 0x145c1db89430a0e 0x1dec5138a33045f 0x1a3443b866911ca 0xc5c3c1836f06d6) (w 0x1cba519c65f0ee2 0xb541ef83e3012e 0x137c3b58777145e 0x22a4465868d11ca))) (q (q (w 0x161c060870a812f 0x152401384950c96 0xedc1e083e107be 0x1cb43b58097057a) (w 0x1a3443b88e509be 0xf8c1ce8a28812f 0x18cc2fe82d507be 0x8bc24ac43d0c5e)) (q (w 0x1cb43b58777012e 0x21dc33488e50ef6 0x25e45486150d1a 0x8be1ce8a0f09fd) (w 0x8bc1f081090e15 0xd4c44e84af144e 0x1df404b82bb066a 0x137c396876b0996))))) (q (q (q (q (w 0x1a2c327868d11ca 0x232c23584c30c2a 0xc5c3c18a331152 0xcc204bc65f0ee2) (w 0x25c51141098682 0xb043248a2c812f 0x73414c860e845f 0x91424a833b09ce)) (q (w 0xdc4396876b0eee 0x261c4434299821e 0x185434688e50532 0x232c235856b0b1e) (w 0x1dfc4fc83711152 0x1e0c3b8865f012e 0x1c2a14cc77b062e 0x91437387691106))) (q (q (w 0xf0437483e1110e 0x23944658299076e 0x1dfc1b8868d1152 0x1e0c3b8865f012e) (w 0x140c04e83a0812f 0x284c04b42998a0a 0x125619d84c6812f 0x22242b084d70ef1)) (q (w 0x25e04b86870efe 0xc5c3b984470dd1 0x162c3264097812e 0x131e265855c862f) (w 0xf5a27fc8f1085d 0x1db404b43d7821e 0x17f622380fe812f 0x10c2307c32d0861)))) (q (q (q (w 0x12e413c462f886e 0x192e18a83528c67 0x119a326c69d0abd 0xc3c461469d910a) (w 0x17bc14d430f8616 0x1da64a188908e5f 0x2c3b6c3310861 0x221a3bcc42f0762)) (q (w 0x25c3ba477d92f2 0x111422082d0812f 0x16462c888a8910b 0x141a4fcc98d0a11) (w 0x283e217839312f2 0x289e1ce80c107c9 0xb42266c4cd0975 0xb42204c40d0812))) (q (q (w 0x219a206c4150826 0x1582209c3cf0686 0x14b404b441589a6 0x14b43bd40978ef6) (w 0x28a6292855e90cf 0x17ea517c5c302b5 0x1c2a519c397073a 0x130c5114a378192)) (q (w 0x28ee08780fe9473 0x13ea51ec4371469 0xd0c16844fb83da 0x2906478855e947f) (w 0x1572521c8bf04f1 0x24c2c34a4589ae 0x292610f8274948f 0xb42525c1150e15)))))) (q (q (q (q (q (w 0xb62526c8f111ba 0x162418f860b0576 0xf7c21480270126 0x69c0cd42bb87c2) (w 0x293e28d8502863f 0x225a528c5250ab9 0x281a44bc3d30796 0x26741684a0787f2)) (q (w 0x23c42ad82d094a7 0xcc01580e88ab7 0x259c21a4a5590e6 0x2966442843094af) (w 0xf841ef802705b1 0xaee1cd82ba94b7 0x158a52ec04906c5 0xc8c26645638cfa))) (q (q (w 0x133633d84668647 0xf5e52583d70d89 0x222233dc5171121 0xb2422643d787ae) (w 0x298628a84c694bf 0x2242531c12b0541 0x324086489186ee 0x23c444b897a94cb)) (q (w 0x9145318962912f 0xde429d869f0ed2 0x1b143bd837d06ee 0x18dc33c8a4b08ca) (w 0x1ddc3bf85951112 0x1e041eb872d0ed6 0x219c509865f0f06 0xc541b143d78eea)))) (q (q (q (w 0x1b1609482a08d3f 0x26a23b4c26713a9 0x7a447c4a13867e 0x2592525c2a10546) (w 0xe144d549658702 0xc3c1e882d09357 0x1d3c1b243d18996 0x105a3a7c2e711b6)) (q (w 0x273a20bc2c70596 0x22542a648db893a 0xf5e4f683d6912b 0x18dc30e86290575) (w 0x10dc50a42bb88ce 0x152417e822e939f 0x8be31b867908d6 0x298e3bd85390ee1))) (q (q (w 0x296a4f9c9f308d5 0x28aa533c7450bf2 0xf841ef8379004e 0x22a431b862308d6) (w 0x1ddc51e877f0b2a 0x10e421d872d0ed6 0x298c1cd877507ae 0x299a396c7730f02)) (q (w 0x18dc311846b06f2 0x1ddc3bf85951152 0x8ba3bfc0970ed6 0xb4c1ef861d12f2) (w 0x1dac3bb868f0ea6 0x14b43c184df086e 0xf5c21d84390efe 0x1e043b9839b0e5a))))) (q (q (q (q (w 0x25c3b7877514c6 0x1b9c29d8962845f 0x299c17c854d048a 0x187443b83e107be) (w 0xda423586370c72 0x14b43c1876b0eee 0x10e421d8097045e 0xe6c3ba83d70dd2)) (q (w 0x1dec3b9878114c6 0x25c433865e812f 0x25e3ba8a6307b6 0xf5c117c4371319) (w 0x28dc1f04097812e 0x5aa17cc8a90c46 0xbe43b2416b82e2 0x25c29c87710a76))) (q (q (w 0x25c296865e812f 0x27b43bd87750a72 0x5c616584dc812f 0x11ac2a684e10535) (w 0x165446588770bde 0x9e217cc8a90d1a 0x197e26e84e1834e 0x3f2373c39b07c1)) (q (w 0xe6c1ef472d816a 0x1ba408788c68ed7 0x9da04bc09707ae 0xe6c43f43d78426) (w 0x187c1f246e98176 0xc3c3a9461f8852 0x1e0a3b7c2c7060a 0x1dce3ba856f10ce)))) (q (q (q (w 0x157a3bbc0b911d9 0x14842ae477f8a42 0x219e30a86528f07 0x13ca04bc773012d) (w 0xec23b9c2d1068e 0xadc217487f814e 0x27b64788a5292c7 0x1572515c2270541)) (q (w 0x89c2ae4a378352 0x299e0be84a894c7 0x1e82534c197097d 0xc6c3c84a6b849a) (w 0x29be077858894db 0x9ea538c0f10b0d 0x65413c4a73841a 0x44006873294eb))) (q (q (w 0x7040b54a778f2e 0x3cc3c2416b805e 0x285e1e78a168383 0x72253bc00714ed) (w 0x13c40e44a7980ce 0x5bc0e544898912 0x70438644f18cc2 0x1e1407987908383)) (q (w 0x29ee0f282a28cc3 0x722474c0bb11d1 0xcf41994a7d83ce 0x119c46a8428867b) (w 0x12f41a0832e91ab 0x1a241a94a7f8982 0x106c164841c8d13 0x111c326842e8837))))))) (q (q (q (q (q (q (w 0x19363cb8a76883b 0xa9253bc11b0e19 0xa82540c1ef04c6 0x7a41514a8384ba) (w 0x2a1e08a870c950b 0xd8c1b2833f1361 0xa1c2bb88a89363 0x2a2e03581c89513)) (q (w 0x5ba546c48d02dd 0x58c0e24a8f82ee 0x1bc1a9878c9523 0x1932549c569009e) (w 0xb4254ac25d04c6 0x1c41b14a9785be 0xba403483649533 0x2a7622386e49537))) (q (q (w 0x86250dc8f11435 0x264c2734a9f8446 0x5240ed89189327 0x2a8e2c981b69543) (w 0x502552c4470df1 0xf2451f4aa78146 0xc0c554c4350862 0xcf619e83649557)) (q (w 0x2ab609f813d0395 0x1aba557c1871069 0x7440e788370712 0x2abe55787ac9563) (w 0xc7e260831f0975 0xd8a559c44712f1 0x1a8a555c3671556 0x171c2c04ab583a6)))) (q (q (q (w 0x2ade33385068b8f 0x8d255cc5930369 0x7444fe4abb8406 0xc96192836293fb) (w 0x2af615884771281 0x1a3a55fc1eb053d 0x12413c44438886 0x2b0e1be885c9583)) (q (w 0xec2562c4470861 0x10d421883c9137a 0xec41e48430958f 0x2840804ac9886a) (w 0x157c21782b71597 0xb844c842b7888e 0x10fc34284fe9323 0x275a566c92f0592))) (q (q (w 0xc1c43949d786d2 0x15f42e1815c959f 0x21ce182887295a3 0x1a62569c49f09e5) (w 0x1aa256ac05900be 0x2b5656a871700aa 0x21f643e89010f0d 0x2406149828f0e19)) (q (w 0x11aa56bc05f0b61 0x1a262b983710d12 0x1a9256cc0c907c1 0x2b6e3e387110232) (w 0x2b6a267c4cf0979 0x2b76087808b1176 0xd4a56fc0c911d9 0x15cc4ed4ae186e2))))) (q (q (q (q (w 0x1f0402f871093b7 0x1aec0f187d295c7 0x34003861895cb 0x75c0034ae79096) (w 0x1c46c4ae983ba 0x2362575c7b1001a 0x1c32576c7330512 0x4f40e248d391a6)) (q (w 0x5540068007027e 0x1b9414886ea95df 0x2bc612b82a3024e 0x2bce148828d0f09) (w 0x1d92575c01115d5 0xa241458a9503ae 0x75c47c428b84ae 0x2bd6578828b0e6e))) (q (q (w 0x9e2480c90113c5 0x2bde43c89e3834a 0x2bdc14789e31529 0x2bc4145873715ea) (w 0xa2e131825d04ae 0x2bba39bcaf311a5 0x1c842df88d38022 0x22cc14388fa95df)) (q (w 0x1c00684ee9167 0x23ee39080110e42 0x2bc62ae83d30a51 0x16fc47d4af38ac2) (w 0x243c140870f15eb 0xa2c459825b04a6 0x2be6008873a95ef 0x1f2c0c58193000e)))) (q (q (q (w 0x22cc129825b04f2 0x2bdc14387a3121e 0x2be2140c28b0502 0xa2e3e58007001a) (w 0x8f60e2823d04e5 0x27da266c4cd0a95 0x15a42b383730636 0x8fe11f827493ef)) (q (w 0x2bde0bc81730389 0x10562698af10829 0x2a824ccc9990a51 0xdf44034aa189ae) (w 0x101435f4af186e6 0xa243c34af98e0a 0x13d2144c8b50f46 0xc6c1a848b58996))) (q (q (w 0x2bf618d835295f7 0xcc257fc22501f1 0x1a4d6c435135a 0x2802580c25f04ca) (w 0x97c12c864d051e 0x86413b4a0184ca 0x2c164f182a29607 0x24e45814a019402)) (q (w 0x1dd414787929607 0x188631086e68eeb 0x24e44918a0110f9 0x21f2491c28110fa) (w 0x137243ec9230542 0x15740ca8923868e 0xa442774a018abe 0xa443264b078e66)))))) (q (q (q (q (q (w 0x2cc07c4b0991f6 0x29fe0ca8a7e9617 0x2c3638e82910f25 0x1c9a587c2a31165) (w 0xa92588c79d0522 0x248c2af4b1384ca 0x2c5611389238aba 0x2c5e13c82a1032a)) (q (w 0x75c0f281dd1612 0x21f6459887d161e 0x23ec587c16114f1 0x1c540c58193027e) (w 0x19c031813c9633 0x1c5458c81c7038a 0xc6c25f8724827b 0x1640db8353030a))) (q (q (w 0x28fa58cc70b121e 0x6342674a3f87a6 0x1c641fb88809637 0x2c7e1b88468963b) (w 0x2c860e480490341 0x5e40b9814915ee 0x7b40f988fa9647 0x2c9e02080e4964b)) (q (w 0x158254eca9d0e35 0x2c6251fc55d147e 0x18dc2c986110c96 0x4842bb84690c7e) (w 0x7ac385871115aa 0x23f41b481cd03b6 0x1a641c287170e3a 0xe34163896b071a)))) (q (q (q (w 0x135c2b08437070a 0x28fc26b8561153a 0x192e26b87210e2a 0xa7a4b5c52d0e45) (w 0x83413b4a9d84ca 0x87c48189009633 0xe341684b298412 0x1a9e1fd86a69657)) (q (w 0x187a325c64b09ed 0xfec363461f8736 0x9ac39b4b2d8f42 0x2cc612882a0965f) (w 0x2cce1fb83fb0dad 0x2ccc37183f91075 0x203c20286d29667 0x2cde20286c0966b))) (q (q (w 0x2ce60ee82550549 0x2cd65998b351039 0x1b72464c53d1191 0xa7a59dc83507f2) (w 0x1240e24b3d83ae 0x1cac1fb8718967f 0x1b925a0c5310a7a 0x2cfc0e44b43824e)) (q (w 0x7c40f588fa967f 0x99412f88fa968b 0x2d262998728968f 0x2d2e0be81770391) (w 0x2d36163833310d1 0x2d3e16384470ea5 0x8f25a8c52d10a1 0x95412888d30316))))) (q (q (q (q (w 0x82c13b423d853e 0x11c40b188d296a7 0x48438e447188fe 0x264a45dc8bb0d32) (w 0x3fc3754993886e 0x2d5e05980ec96ab 0x1baa5acc05f0f19 0x2ec3634b5b888e)) (q (w 0x2d7e059810296bb 0xb4254cc9e91531 0x2d8e2af8b618a4e 0x2d96206826116ad) (w 0xd1223ac2b908e9 0x95c54a43458352 0x2b6e45d8ada952b 0x2a025b3c1271505))) (q (q (w 0xd45464a818256 0x284e15a8a12951b 0x2b4a340c0110d01 0x117c56c4b69870a) (w 0x1b9e22b86e695b3 0x289a550c1511541 0xc2c3b74a2788be 0x1dbe22f8a648617)) (q (w 0x2af222ac4551511 0x15cc58f4a658276 0x10560a784149513 0x2aa24d8c3cf1361) (w 0xa0c4fe4aa9925e 0x2af61678acc93fb 0x2d92566c14f162d 0x117444e4b1782a6)))) (q (q (q (w 0x1c26163870888bb 0x282a343c5730d0d 0x116c374489d88be 0x1ba622f88e888b7) (w 0x1d5a474c56f13e5 0x15c43f6475788be 0x27662b889d88fdb 0x36215dc44f0575)) (q (w 0xcba06bc0d7000a 0x36625d84bd009a 0x281a197c1550d01 0x115c3b5445188a2) (w 0x1dae148876e8d03 0x2a223b7c45315c1 0x114c34449f388a6 0x26c620989b08d13))) (q (q (w 0x1a1a4fec57513f9 0x11644e3468788a6 0x115e22b861e938f 0x246a30fc1a709b9) (w 0x64c1978b0702c2 0x22cc48082790b7e 0x281e493829e9237 0xa8a3d8c7b115d5)) (q (w 0x2c407c4a0b83c6 0x2a261938aaa8163 0x122e01a848b151d 0x234c570c251053d) (w 0x1a5c1b986f295d7 0x2cfc0d381a0963f 0x9444694b65838a 0x94443c4b6b84aa))))))))) (q (q (q (q (q (q (q (q (w 0x120c27a4b6d84aa 0x1342bd4b6f8902 0x2dce09486e496e3 0x12f425d804d0335) (w 0xc5e18b84968337 0xdd635783750ffd 0x1c8a24bc06f12ad 0x2cbc14689578a76)) (q (w 0x2ab60088aac851b 0x7740aa8ae9001a 0x443204ae983ae 0x2cbe4278007001a) (w 0x20e440f86e7101d 0x2dde18d84b496eb 0x8f25bcc5b50b85 0xa3438781e516de))) (q (q (w 0x111c4fb871a847b 0x220428a855f086e 0x1bc27c871706d2 0x60434c812d009e) (w 0x9dc134813d1236 0x2d1c39584051272 0x15a42b380050b7e 0x1b04122810f16de)) (q (w 0x79453a87250502 0x4f6146870f161a 0x4b41c2839f0201 0x13e40e4807b00e6) (w 0x6040b98013013e 0x9dc0c98269160e 0xa045b782791272 0x1c3c0f28b4700f7)))) (q (q (q (w 0x192a09ec13d051a 0x8f40f2813d09ae 0x1d345b5413d9206 0x7945b7887d054a) (w 0x4f6146870f027a 0x29b211ec2811205 0x18442af8a93088e 0x11ac44086370a2a)) (q (w 0xda43c9812d080a 0x2c040c087a109f2 0x1e6c3c68903048a 0x7240ca806f00ce) (w 0x159c0a48161038a 0x43c0f28b6f0ad2 0x8f4363873714f6 0x9a209ec13d0522))) (q (q (w 0x2dbc2df8b011272 0x4f4481823d03ca 0xe24096413d8e6e 0x192e0358084847b) (w 0x794481826500f5 0x246e09e873714f6 0x240c008825f00f5 0x64c0c58b071236)) (q (w 0x1cdc53d81e516de 0x9e439b407b827a 0x964550407b80f6 0x2dbc0b3890316d6) (w 0x12ea09ec07b03ca 0x14ec48c435b86b6 0x240c5b58255034e 0x4f40e2807b16de))))) (q (q (q (q (w 0x4f603d853103ca 0x246e09e85311201 0x21e65a2829310f1 0x4f44858b2904ed) (w 0x29b60f8898e93ef 0x4f40f581f110f1 0x23ea43cc29f13ee 0x4f44808b6d0526)) (q (w 0x135c2b04a9393ee 0x140e1cd85029603 0x2912583c3f70e39 0x26f4594c4d71332) (w 0x954549890b13ee 0x21e448d813d1202 0x340088142827b 0xcba43cc47f000e))) (q (q (w 0x77414f490b8412 0x2c224fbc2651237 0x2a4e48087370b7e 0x2dae39182910f31) (w 0x7a45b6c90b04ed 0x19c0e54b7b83de 0x12fe18a84be96fb 0x2c52139c20f04e5)) (q (w 0x14cc5b54b15829e 0xb2c1a3855f0a52 0x22cc480807b09ba 0x2664285827696ff) (w 0x52454e8b7f0aba 0xa7453a8b1515de 0x22cc480887d00f6 0xa764ab828d0e1e)))) (q (q (q (w 0x2bbe14682790e1d 0x248c57981710a51 0x22061be888082e3 0x2c745bfc5390e45) (w 0x1cac08785690ace 0x65459e89230a2a 0x1a6443e8b0d06fa 0xa34387829f03c6)) (q (w 0x240403d8b11053a 0xb4c4cd4b1d9166 0x1c641fb89d311d2 0x43c2b485670a72) (w 0x11d428a81bd0e56 0x2cf458489230a42 0x2c341be819503ba 0xa7c0f1869910fa))) (q (q (w 0x2c4414e828d0e1e 0x8c4459890100f6 0x9e45b5870d163a 0x2bba118c28d0e1e) (w 0x8c42928923032a 0xa7c59e81dd1612 0x1c3c459890100f6 0x2bca03dc29d051a)) (q (w 0x1a62118c1710352 0x255c03d429d83a6 0x15a6104817080f7 0x1b0a474c203046d) (w 0x1c36c800d0022 0x1c32d46c38db2 0x196e4218011001a 0x1b660088007027d)))))) (q (q (q (q (q (w 0x210e26b81a30355 0x244cdc52d0c11 0x25a577c013001e 0x3cc37b47678ece) (w 0x25340648b5c9613 0x6dc2e885af021a 0x116c364494d91fa 0x9e43dc87ab0f52)) (q (w 0x2d444a68185030e 0x4f44b5809715aa 0xc140968447169e 0x157c47e83cf05a2) (w 0x14bc29883ef081a 0xd1427685570a56 0x157424184cb09aa 0x1504150810f15de))) (q (q (w 0xa7c0fa81cd1206 0x34003899a929b 0x253424285250022 0x253614f81eb12be) (w 0x257e146828f0f09 0x3400880070c11 0x97c24184d71337 0x1574296894d04ca)) (q (w 0x1b4a4a6c94d0aa6 0x1642586c0c90172 0x1c31e4b118ade 0x235a58ec00d0022) (w 0x2d3e0068011000e 0x2aea5a8c56f1115 0x6840e34abb851a 0x2dae001802f16bb)))) (q (q (q (w 0x2ec3c74b8182de 0x1e32586cb0d0d8e 0x1aba57ec79b15fa 0x525c1c111022a) (w 0x20c45a74b85801a 0x266e41f899a969f 0xd4a573c01115cd 0x12ca468c1b711a2)) (q (w 0x2ae42db4b87862a 0x2e2607987289573 0x8e25c5c38909f1 0x11f42de4b8d8192) (w 0x34406a813e971f 0x2e46079881e81ab 0x2dd25c9c05f0ffd 0xa1c03d4b958c46))) (q (q (w 0x2e66149807a972f 0x1f425cdc9651185 0x2142431c9a310c6 0x5ec0fc49a3916e) (w 0x1d8a5cec0870106 0x7d427b47638492 0x5840e44b9f8996 0xcb619684c09743)) (q (w 0x27720c4c1890369 0x840ae49dd8802 0x56a5d1c1b5036e 0x3cc4064ba5804a) (w 0x16042e08ba2974f 0x9d25d4c1871747 0x13c1b24bab9216 0x1a7e027869e975b))))) (q (q (q (q (w 0xd8a5d7c06f12b1 0x203a5d8c0650652 0x13c0e44bb38236 0x2ede09382a2976b) (w 0x2d9c0ee81d70ba9 0x1bd43698bb9976e 0x2d9c37a4bbb822a 0x1aac2ea81110da6)) (q (w 0x2ef60ee81e303ae 0x22064078b351101 0x240a5dfc0c50af1 0x127445a4bc1843e) (w 0x158432c839e9787 0x1d8c40e4bc589ae 0x1484059822904c2 0xa340ed81e10baa))) (q (q (w 0x11a25e3c1cd0f52 0x163c46584e71472 0x23ba2c7c5f30bea 0xdf42c7829b0a56) (w 0x7345e388190b1f 0x15dc3c787a9051a 0xa342db45f38f86 0x55c1378546978f)) (q (w 0x132c2f0881d16ca 0x157c2b08bc70a3a 0x5ba5e3c78f0f52 0x3a25e4c14b0a66) (w 0x10c5918513075e 0x2dac5e485d508e2 0x19642ac84cb16ca 0x11241cf80f7123e)))) (q (q (q (w 0x204c5e28bc7088e 0x17cc3e185770fb6 0x23f440781250d56 0x20640ea858e8087) (w 0x203c35585770086 0x1ea4146812511fa 0x111c5d340438f86 0x3e21d7c55f01ef)) (q (w 0x3dc07f4471815a 0x10e38c87a90086 0x1bd2289c02f151d 0x2cd444340438086) (w 0xa3428a851d103a 0x203c2bb83af11fa 0x1f0c36982470f52 0x1bd402187190f1e))) (q (q (w 0x91e06289848087 0x146a1d7c77f0ba9 0x13c0e3451b8772 0x3cc217880c8b1f) (w 0x1a2c33385070726 0x80c2af8515051a 0x203a283c78f1036 0x1ea43e185070aee)) (q (w 0x10e021871911fa 0x87610e809f0201 0x1bd410e850b0abd 0x3dc37a40438086) (w 0x10a10ec71901ef 0x2ecc38c87a901ee 0x139a021c7c30e32 0x1764474450786fa))))))) (q (q (q (q (q (q (w 0x2cd440d824b1376 0x2ee41d786d3161a 0x77440e878f051a 0x1aac0f2881903ae) (w 0x203c47e8bbd03c6 0x1ea438c80f70dea 0x89c2af43af8086 0x60445a8b228bb3)) (q (w 0x20644bc88808be7 0x1aac2ec85d50be6 0xa7c0948245124e 0x15bc47e8bb90546) (w 0x10c4078bbb103a 0xebe38c83af0dea 0x1c641d780f70f51 0xebe0878a8281ef))) (q (q (w 0x7740eb8a290ba9 0x2c3410189e48bb3 0x23ac12282671036 0x1e3c1468719053e) (w 0x15cc47e87a90bb2 0x3dc4a68819101e 0x8743d440438086 0x25b455540438086)) (q (w 0x247c1a382d081ef 0x7d45c5421d89ee 0x6ec085823a8bb3 0x22d60ac8a649103) (w 0x160448fc0ef0af1 0x261605f8bbe92db 0x2592591c25f0541 0x146c2844b6b8a46)))) (q (q (q (w 0x16ec33a846f0a0a 0x80228dc5810b16 0x8e413681bb003e 0x1d0c40887d90a8e) (w 0x1f64100426d851a 0x279233ac7431022 0x5642de8675148e 0x16dc2c985e104da)) (q (w 0x20744778577051a 0x1dc447e880f0f86 0x1d0c3d4878f0086 0x10e4a587d91022) (w 0x9fa136c05b0b0d 0x1d0c40881450bd2 0x13da021c043052a 0x2c3438c45e98996))) (q (q (w 0x8761e7821c8ceb 0x6da3b8c26d0b79 0xe2c595478f9156 0x22ae276855c8717) (w 0x20522f9c1e10be5 0x252e02188ef8a76 0x291e0a785251245 0x1322595c38d1329)) (q (w 0xe3427c44c98afe 0x49407f457f8936 0x138e59584e2974f 0x10c25dcc28d0b29) (w 0x2eee2618b87970e 0x1c6234fc69f0965 0x94c5ab4bb39766 0x2efe12486ea977b))))) (q (q (q (q (w 0x2e2a103c5d7040d 0xda404245d7893a 0x2f1603781c89717 0x81e09c8099040d) (w 0x72a5bec19516f9 0xdc435c4bc780de 0xa7a578caf10d52 0x16c5384bc993c6)) (q (w 0x12840f984f894e3 0x7640e34bcb8712 0x2d643864bcd8316 0x257453586c696b3) (w 0x25744d286ca94d7 0x2c3405e86c0934b 0x6442674bcf87b6 0x2f4602f810c899f))) (q (q (w 0x2f4e0ef815f0391 0x1b660aa800d0db1 0xcba5eac60705b1 0xf825ebc1ed03e6) (w 0x22a444486230846 0x2c0cf827897b3 0x212c5734bdb8432 0x1af412486a095cf)) (q (w 0x13425c819e97bb 0x158433e84e10866 0x9e4223855f04ee 0x13425c81088cfb) (w 0x13862708af28213 0x2f7e19786d904f5 0x2f86383871f04f9 0x2f8e06180cb1281)))) (q (q (q (w 0x1bb25f2cb090dd9 0x3cc3884be781e6 0x1d5c3014be98f8a 0x2fb607986ac97d7) (w 0x9f25f7c05f0de5 0x1eb25f8c7af0e6a 0x111c51a4b919722 0x11f423c854897e7)) (q (w 0x2fde07987c497eb 0x1e425f4cbe90f45 0x9f25fcc80d0192 0xbdc16c4bfb84d6) (w 0x20443a1827c97fb 0x1c0088b8497ff 0x3006111832e970b 0x300e3a480f311b1))) (q (q (w 0x3fa07dc39f01f5 0x11043964347868e 0x301e079882c980b 0x16e24b0c96110b5) (w 0x1e545fd45b98b26 0x1d6413e4bfb8e62 0x33a604c26b108a 0x212413e40cf8b3e)) (q (w 0x302e062896c8b3f 0x1d8a606c0f317e1 0x175a607c57103a2 0x177411d45d783e6) (w 0x304601f80e28bbb 0x1532090c1210d2d 0x304e2bb824907ee 0xf561e783d501c9)))))) (q (q (q (q (q (w 0x202a5dfcbbf0e09 0x2cba60ac78d0492 0x158260bc64d0492 0x4431a4c19888e) (w 0x142260dc00d000e 0x20a60ec2030736 0xad418f4c1f8082 0x161a610c2b9001e)) (q (w 0x3cc3d14c2381ea 0x309e08286e6984b 0xcba614c1a50db1 0x30ae43d817103e2) (w 0x1c5a616c10f13fd 0x253442d4c2f81e6 0x23e414f4c3190b2 0x30d608c86969867))) (q (q (w 0x248a61bc56f0e09 0x278c47c4c39829e 0xa7614e87269877 0x216261ec12b0545) (w 0x275261fc7b7030e 0x53c0fd4c4191f2 0x4ac4fa4c438296 0x311661a86e493eb)) (q (w 0x1c3a5c4cb890f71 0x1eda623c7a700be 0x2c243724ab5956a 0x31261fb87049613) (w 0x1eb2625cc070f75 0x30ec5db48b19162 0x278c0fd4c3b93aa 0x53c290892293c7)))) (q (q (q (w 0x46c08a86ca989b 0x314607986c8989f 0x47c3604c538daa 0x2ec5ec4c558236) (w 0x1c3a44bd987f2 0x1afa62bc011001a 0x316e3728c59822a 0x306a62ec4cb11b5)) (q (w 0x10144054847908e 0x4a45424c1b8da2 0x2fb65f686a298bf 0x74c0dc813515a1) (w 0x1edc079882895a3 0x315e4118c5698c3 0x1a52631c4050f75 0x306c1b986bd080a))) (q (q (w 0x1ff260dc46708d2 0x319e3d38c6581e6 0x2e12612cc250f89 0x318c3644c698d66) (w 0x7bc0948b1298c7 0x31ae09482a49627 0x31b608c811d0d81 0x31b434c81150d29)) (q (w 0x31be12a88ce98db 0xa9a58ec6fb1639 0x23944e44c7183d2 0x22b24e4c0bb0d1a) (w 0x22b634685b111ca 0x22b2639c327063d 0x219263ac88b06d2 0x10dc4e44c778252))))) (q (q (q (q (w 0x27261fc81151112 0x2ca222dc05508b5 0x132c0cd4b29829e 0x14ec594847318f3) (w 0x31f65cc89c898f7 0x2e6463e8ad718cd 0x1ed2633c0bb022a 0x45463a4c7d81e6)) (q (w 0x319c5cc80bb07f2 0x25345948b6c98cf 0x10545b64c7f90f6 0x187a640c53110f6) (w 0x9dc2b0890b09b6 0x3204444843704f2 0x319c43d89bd18fe 0x319e1fc81151732))) (q (q (w 0x15437b86c50d59 0x2e644e48bd90b62 0x319c12a80bb022a 0x9dc55e887e9393) (w 0x222a43fc447085e 0x1545f64abd86e2 0xb2c20f4bed821a 0x20241b986ba883f)) (q (w 0x1e9c61787fc98cf 0x1a2602f8688985f 0x23ba63fca6d18fd 0x311a477c9c90a7a) (w 0x2e64086805f18ca 0x28de51b89229393 0x255a632c53d1295 0x2d9c5c248ef91de)))) (q (q (q (w 0x1ace08c8c350d66 0x1b9a0fdc1a903f5 0x3cc36a4b858c46 0x2b460128ad0986b) (w 0x74c2d881b90126 0x164c115811900aa 0x3bc5684c818b6e 0x1540e985b10372)) (q (w 0x21ac34a4ad18232 0x320e14f86c5039a 0x94412a8b290d85 0x61c2db85931906) (w 0x1b2429b8c7b0dba 0x23bc5cc81ad0d82 0x1b346404c7b929a 0x1b045cc86c50d2a))) (q (q (w 0x23bc50f8c7b0dbe 0x16dc2c98ad09903 0x9543618c5f0d2a 0x31ec36f8c8104a2) (w 0x287c36686c10d92 0x1b364778b990456 0x1b36366853b0df9 0x2b46477853b0db5)) (q (w 0x278c43d8abf16d9 0x278e366829f035a 0x141e35e850710bd 0x141c02a85b90cc9) (w 0xa7c0e68b990d7a 0x139c1fb88188a0f 0x1724465865d08d6 0x2bc456a81b70ba2)))))))) (q (q (q (q (q (q (q (w 0xfdc35545b99732 0x232c0db846b00aa 0x139c33286630b26 0x198c1b48a988cc7) (w 0x12e40cc85b90e02 0x130c2838279030a 0x14f42988af30462 0x278c0a581f10a6e)) (q (w 0x2e640d68ad113aa 0xa84087829f039a 0x21ec14f8b7b0d9a 0xdf434945078d9a) (w 0x2bcc36f84c303a6 0x9645cc89bd18fe 0x141c12b86cd04a2 0x317c35f45b991de))) (q (q (w 0x95436185b90d2a 0x23bc283825104ae 0xfe440c450792ae 0x229434b45b98dbe) (w 0x199659d88168cc7 0x2e3a349c1ad10c5 0x8ac5e746cd826a 0x229614688b690c7)) (q (w 0x2ca222cc45915f5 0xb1438448b7929a 0x15d62ba88a28e13 0x24a2229c45313b9) (w 0x2dbc48c48a3850a 0xc5e23c831691df 0x125222fc45f15bd 0xa3c607449588f6)))) (q (q (q (w 0x132623d84c89233 0x2e6a494c92f14b1 0xa344d14957890a 0x1d8e14187629347) (w 0x2b5a100c1390401 0x113c310446188c2 0x177614785dc889f 0x2e32310c2931101)) (q (w 0xa3447448818522 0x15d6142857491d3 0x27ea229c56f08a5 0x15c43b149dd8522) (w 0x8765b7821c8ec7 0x9da230c29308c1 0xdcc1a942418482 0x9d4241832e93c7))) (q (q (w 0x1db248ec91d097a 0x26b41d883c90596 0x1fcc34087d88edb 0x69c36c49fb8556) (w 0x198e331888a94b3 0x2a662af868f16c1 0x67a568c15311e2 0x230437c4ad7834a)) (q (w 0x2b7e05d88c18dae 0x16c257dc5070e39 0x2b7e087829515be 0x15435781290df1) (w 0x2b7e283880f15be 0x29640d38c2b131d 0x2bcc43d827904ee 0x2bec5cc8ade931f))))) (q (q (q (q (w 0x30fc0e986b695bf 0x2b7c1504afb830e 0x2d865c288a89677 0x2dee35f81110d2d) (w 0x8c42698a591755 0x2ea25c2c87b15e6 0x10542b588350b9e 0x20bc3d68b4f051a)) (q (w 0xa8c0e68b850e96 0x8ac2838b3b04aa 0x2d3a59dcadf1662 0x2cc4637874d0a0e) (w 0x2b7c4dc8adf1676 0x57c47f49b98a6e 0x24760ca891c95bf 0x1eb259dc28d0f65))) (q (q (w 0x1be23d4c7a907ee 0x6fc1b14b85988a 0x14f44dc877a971b 0x263e570898e8ef7) (w 0x21ec0eb81dd16d9 0x2b7a4c7c98f0ef6 0x263c20a891d03ba 0x2baa20ac77b08e6)) (q (w 0x1dee53681e51542 0xd9a20ac5370829 0xacc00782b500e2 0x14f44dc491d8012) (w 0x1b924c7c4150ece 0x2c840e249b996f6 0x105620a8b3a94db 0x1a6434a80bb1159)))) (q (q (q (w 0x26ec1b48af10d56 0x20cc45488cb1116 0x31d457848ad966a 0x1c9c36f888b0176) (w 0x2cd44568819106e 0x2a860878415115b 0x263c55081e3053d 0x198e33188329543)) (q (w 0x175459783f7169d 0x2b861fb881495bf 0x49c33186f90e0a 0x10540878aa10256) (w 0x1bf409488ac8cc7 0x10543318257021e 0x20641fb883684af 0x1ea43dd441590be))) (q (q (w 0x1ea60ee82a48cc7 0x263c2e98b391335 0x256212bc2571662 0x14f412b48ad82ae) (w 0x7945b7877a84af 0x95e29d8257131e 0xa9a3bdc1191375 0x62c36c498f83c6)) (q (w 0x2bae07e8b849543 0x1c42590c257121d 0x3192598cc4f18aa 0x2e5c3d14b3987ee) (w 0x1cea5b6c28d1677 0x2e5c12b89111256 0xa3412b8b3b1642 0x26fc0c781709643)))))) (q (q (q (q (q (w 0x83c10482110282 0x95c3df827904ee 0x2cee1948802937f 0x15a2526c2dd1499) (w 0x9e413b8199031e 0x2d843fa418f937a 0x9e413b813f0422 0x164c08581b68423)) (q (w 0x23243a485b70422 0x9e413b8185041e 0x25c0e8826b17c2 0x9dc107813e8423) (w 0x844497856984f2 0x84659089bf031e 0x23243a4c0130ad1 0x302410883f7031e))) (q (q (w 0xe4c21b869c831f 0x21c2108c4350862 0x111c37e469d831e 0xca434488029193) (w 0x2ce44648431062a 0x2c8404b869d0e46 0x46c3914689831e 0x1a244dfc7cd0d3b)) (q (w 0x10407d468984ae 0x2dee12b87cc96c3 0x3f412681250db5 0x17bc37e888d0aea) (w 0x10bc050859516a2 0x18244388b391192 0x25c5bd8689031e 0x63e5bd869d1642)))) (q (q (q (w 0x15d621784470e01 0x214a344c85d075a 0x2cec218418f831e 0x2ce455e8889086e) (w 0xcb234ec91110e2 0x2c8434e4197832e 0x1d24304432d831e 0x1c8c063891e8d3b)) (q (w 0xf8c1ef83b70e8a 0x200c035836505a6 0xda41bb8379111a 0x2d444448abd0c46) (w 0x1f9c3a8894b1152 0x13fa3a4c7b3107a 0xd9416e88710756 0xda4446880300d6))) (q (q (w 0x4c41f8b51157a 0x1a743048b390e92 0x63e196818f1642 0x1b92139c19504e5) (w 0x13ba196c6ef0236 0x46c38b44ff8236 0xe4c48a47498f82 0x13fe27f873a9643)) (q (w 0x63c39dc257137d 0x1c120c7c85710a6 0x46c3954b39888e 0xa1434888a29677) (w 0x4e409d85088d23 0x30417a85fa9147 0x21543738681018e 0x2fd45a886230ea2))))) (q (q (q (q (w 0x10ec21c868d10ee 0x205445488cb08ce 0x2b84454862313f6 0x26f412b8911121e) (w 0x27ee0928086921f 0x14f4412890f0e45 0x29760268a5c921f 0x50234ec90f0d39)) (q (w 0x65413d84c1056a 0x95c5b6427384e6 0x1a7634e886e921f 0x21be38b89c70e49) (w 0x230a39fc73f05a1 0x10dc1b4897b139a 0x1a344448b5110ee 0x2b865948c78939b))) (q (q (w 0xb1c1668341135d 0x1cfa5b6c75306c2 0x7121c0c2cb0702 0x20920afc1e102be) (w 0x2c564469d8d3a 0x9e42b4873f809a 0x24442b44b7b925e 0x14f45bd869c971f)) (q (w 0x1d12487c90f16f7 0x2c1d885790766 0x296c537860a9737 0x3045cd83310696) (w 0xaac3a887b30e46 0xe4c1f083df004e 0x1a3c1c983df05ea 0xce45fa842f0862)))) (q (q (q (w 0x222c33c8623086e 0x165445489cd1112 0x14f44a583f7121e 0x1a765bd869d031e) (w 0x243e182830901d1 0x9ca34ec5370d39 0x25941b04197832e 0x1a7639d869c84e7)) (q (w 0x1bba39dc10f01f1 0x46c3e541218242 0xc2450247cb8e42 0x1942bd83650106) (w 0x1a7442b43098712 0x27361c48bb08af7 0x28161938aa91381 0x2a825bdc165175d))) (q (q (w 0x2e6e0e481cb02f2 0xd8259fc157167d 0x24525d4c2b3056a 0x120c2794acb9596) (w 0x218c33a4bab8902 0x218e0f586d88ceb 0x25a25d7c19309e1 0x132c06c4bb185d6)) (q (w 0xac6158875e81b3 0x1c6a3afc9a50f0d 0x2e0c38e486f90de 0x1ffa4d2cc6d0dae) (w 0x46c3e747498e92 0x46c3e24b83906a 0x1f1c08986d6979f 0x2f3e5e7871a97c3))))))) (q (q (q (q (q (q (w 0x207a607cb830e49 0xd0c3414bcf979e 0x1ff41b888288d07 0x1ea613187a89857) (w 0x15fa196c32d0df1 0x132c32c4c6583ce 0x297e1638a5e98df 0x31d638b83710e4d)) (q (w 0x31ee3ff856f1015 0x32065a7856f165d 0x20d2641c1f103d6 0x1d9c0c389610ade) (w 0x207a642c8fd04d6 0x3cc643c82d0ade 0x43c50589a49913 0x32360948a0a9917))) (q (q (w 0x323e08788651349 0xcba648c87b073d 0x9dc13c820d0316 0xf5e48883d6841b) (w 0x1c3a53cc16914f1 0x324e3d187ad0236 0x9a264acb4b0951 0x64c09f4c97824e)) (q (w 0x2cee59d883a9933 0x218a53bca770f25 0x23f4266486383e2 0x43647e810c899b) (w 0x11aa1efc8fd07bd 0x23f4233446b91fa 0x10a647e842888cf 0x1192234c8fd08d1)))) (q (q (q (w 0x23f41f1446591fa 0xf9647e83e487c7 0x13a21f0c8fd07c1 0x23f41a944e991fa) (w 0xd5647e835486a7 0xd5a1a8c8fd06a1 0x23f42d8435791fa 0x23b647e88ec8b63)) (q (w 0x26ea444c8fd1111 0x23f44f249bb91fa 0x279e47e89e693cb 0x221a2cac8fd0b29) (w 0x23f42db488791fa 0x1a3647e868c8b6f 0x22a2345c8fd0d15 0x23f42b548a991fa))) (q (q (w 0x283647e8a0c8ad7 0x2892353c8fd0d4d 0x23f45dc4a2591fa 0x25e47e80969773) (w 0x222a52dc8fd14b5 0x23f42c8488b91fa 0x2bf647e8afc8b23 0x1d9a468c8fd11a1)) (q (w 0x23f43b1476791fa 0x2d4647e8b508ec7 0x2ae2588c8fd1621 0x23f460d4ab991fa) (w 0x2f6647e8bd89837 0x1dda48cc8fd1231 0x23f4283477791fa 0x278e47e89e28a0f))))) (q (q (q (q (w 0x22525f6c8fd17d9 0x23f44e4489591fa 0x95e47e82569393 0x1a4234ec8fd0d39) (w 0x23f40c7469191fa 0x2af647e8abc831f 0x2f4217cc8fd05f1 0x23f41084bd191fa)) (q (w 0x1dee47e877a8423 0x23523bec8fd0ef9 0x23f42bd48d591fa 0x15cc4a6885c8af7) (w 0x326e31183e291fb 0x19d658686750e19 0xc4a473c8e707c9 0x1e62014c0310052))) (q (q (w 0x327640a872308be 0xbe0e3802f02dd 0x5be132825f11a5 0x71e0e28513038d) (w 0x9e412f887b1541 0x432289c29f153a 0x4a43814aa180ae 0x32860938702993f)) (q (w 0xffe1ff84030c05 0x100e14d88cd08d5 0xd8c49283290c31 0x32964ea87029947) (w 0x1974234833b09cd 0xd2219dc3770c6e 0x10ec234434989b2 0x1e3c086437786d6)))) (q (q (q (w 0x18dc23544d980aa 0x1e3e5e883710b52 0x329e1db809b0bf5 0x17ea654c0f11055) (w 0x2502047c3c3011e 0x4340dc8093004a 0x2b9a1e1c8a10b26 0x6a44e845fb89ae)) (q (w 0x7b457344998932 0x32b608d87289957 0xfdc45488cb08c9 0x97457344658ade) (w 0x32c61538caf84c6 0x32bc05989df15cd 0x1aec38180f9150a 0x1f4c08787290232))) (q (q (w 0x304457349df995a 0x1b8408a87289823 0x22842db49df93be 0x277e4ef8838995b) (w 0x32ce31288a10219 0x167e135875d0b3d 0x2f62269c4d30355 0x21aa65ac5731732)) (q (w 0x2182435cb9903a6 0x160a47ec56f11fa 0x24e45cd458382ca 0x2e6e37387c49733) (w 0x22cc65bc53b0f99 0xcf619e83669973 0x1be265dc9671359 0x188c3404cbd873e)))))) (q (q (q (q (q (w 0x33064b5872a997f 0x2ab600680071559 0x330e41985770f99 0x29741998b8d033d) (w 0x1b45b84a5d834a 0x6760ce81a10006 0x241e483852d1985 0x2dc62ab84eb147d)) (q (w 0x13e2017c02f0389 0xbc25c6c4a102f2 0x274427c84d5093e 0xbc65d485e909ee) (w 0x157a4e8c2030f6d 0x155a291c523087e 0x2642250c4a1171a 0x116c36b40298052))) (q (q (w 0xc1e18387529987 0x1d7a39fc73f033d 0x80c11d475f94d6 0x331e26b8ad2998b) (w 0x13e23edc52f0fb5 0x28641a94cc9893e 0x2cc408987c69997 0x1cbe2ca872e8227)) (q (w 0x16c24d1c9a30f65 0x115c3d54ccd809e 0x153c45544578f72 0x2fda2a7c52f05e2) (w 0x7dc184810f0e5e 0xccc1af80030396 0x16c2184c1cd120e 0x2cc45f048ab920e)))) (q (q (q (w 0xc54184845697c3 0x2f84455804f06c6 0x135c295896b0cea 0x1d4c0a58a8d05a6) (w 0x14c41448261048a 0x135452e8a491296 0x14bc17888c309e6 0x153c2ab855f086e)) (q (w 0x32b45f642898a4a 0x8645e5827b012e 0xc005800d09e2 0x14ac29883630666) (w 0x115e1cd83e48613 0x19d45f08ccd0611 0x2eac48388b312d6 0xbc452e84d70a62))) (q (q (w 0x230c27984d50a5e 0x292629682890a9e 0x175462b80c908ad 0x268a22bcae70c9a) (w 0x115c0f0809704f2 0x1a342b588e50b9e 0x14ac0e68531009e 0x14bc1788a5d09ae)) (q (w 0x115e26a875305a6 0x173c06489c51345 0x252c087856b0612 0x5ec13d809701d6) (w 0x36c10c8bcb171a 0xc005800d09e2 0x25ac22b83630666 0x14c45d589071166))))) (q (q (q (q (w 0x297426b852b039a 0x292429782f109aa 0x153c46184f30512 0x2da42ad417b8a5a) (w 0x14bc38489ec84f7 0xec421742899756 0xbc456586fc85e3 0x1cba178c52f0a56)) (q (w 0x12842ab828b048a 0xbc42238559065a 0x14c445984d7120e 0x2a2178c4f9039a) (w 0x13c45540a98856 0x2622054c0a906c6 0x2f8405481470762 0x9842af867501ae))) (q (q (w 0x14942ab821f044a 0xb2424f802905e2 0x9ec459896b0512 0x14c4297817b0e12) (w 0x2ea45d5852d0a56 0xfd42d78bea8053 0x222c45484390876 0x2aa43ee40a98b22)) (q (w 0x1f6c1b3804f0152 0x1f94159838506d2 0x1f8c39e82b50552 0x1efc38a8b970fc2) (w 0x2a61c48adb120e 0x28fa0a3cb971971 0x2a41c2815109ae 0xe7c4ce417b963a)))) (q (q (q (w 0x21ec13dc38512ca 0x5ee01480a902f6 0x9ec48385910df1 0x51c1c48adb06d2) (w 0xa40bd80a9029a 0x2dc449c8be482f7 0x14944b5827b1482 0x2a41c2817b02a6)) (q (w 0x12145b5417b8052 0x5ec21b80a90abe 0x226c51f40298052 0xa440140a98996) (w 0x5f4252417b8a5a 0xa2660a87c084f7 0x1cba154c62307c9 0x2adc34542f183a2))) (q (q (w 0x4dc09d84b48613 0x12861c484f688af 0x222278c3270869 0x22a2a7c0670076) (w 0x2bfc37a455b8076 0xa8a3edc10f0542 0x2a143ed85d503de 0x26d42b545d5821e)) (q (w 0x17545d987c28fb7 0x98c61482788bab 0x2edc50f804313aa 0x1c6408b87c316ce) (w 0x1bd42ea86ab1026 0x1b4c08887188fbb 0x4462ea86ab0fba 0x2ffa2eac93d11d9)))))))))) (q (q (q (q (q (q (w 0x13e2021c04304d6 0x53c0fc46d3893a 0xc417741f98296 0x1f7612f829e85df) (w 0x2a5a3f2c6510ad5 0xe0c1b183650642 0x22ce1be84689157 0x8d411c80950b09)) (q (w 0x11aa04ac5b70bc2 0x264c459458586e2 0x27dc36c498986fa 0x62c491822302e2) (w 0x13e41ae848e9327 0x298c579435d8392 0x123c18182ee933b 0x12740b186d30392))) (q (q (w 0x26d6206855685df 0xd4c4eac6151151 0x123c0b5836493db 0x1f6e18d87da82d7) (w 0xc1a50fc25d1205 0xfa45b64307858e 0x21f43c243e98a72 0x464386487d851a)) (q (w 0x6ec57d8ab49483 0xfd43014a498372 0x19e44ec4a8d87e2 0x5e461449d98bde) (w 0x123a54bc2a30542 0x1b9a554c53308ea 0x23d61fc846b11ea 0x284a55acc9b1151)))) (q (q (q (w 0xc161b18365060a 0x1fc60b287f1171d 0x5c211fc23f0485 0x29d411848ff91fe) (w 0x8c247fc14911fe 0x62c0e281a9097a 0x11cc29888ff108e 0x8243f885370a76)) (q (w 0x8fe3f8823f0353 0x62c47fcb1502e1 0x90c298823f032a 0x9043f885370352) (w 0x241c0a3868a8353 0x9063f284b4847f 0x1a041f18bf90e35 0x1eec12487a2896b))) (q (q (w 0x241c39787108fcb 0x277c3b547f1828e 0x1f1a509c79f0e52 0x107443f4ab7989e) (w 0x21fe2988256883b 0x23ba565c553117d 0x6d257dc14909ae 0xb9424741b583a2)) (q (w 0x2bfe29c881a85cb 0x16c25b4c05d12d9 0x2dae14a89071816 0x2daa57fc0c915fd) (w 0x327c35d4b6996d2 0xe1444b896496db 0x2dc6148807a912f 0x32ea07bc32701ed))))) (q (q (q (q (w 0x7c45734b8d8016 0xf40744b9783d6 0x2c9e0928b269767 0x2ede2f4817d1185) (w 0x21a25f0c12701f9 0x318c2c24869864e 0x2fb60c288d097d7 0xa7a57fcaff10a9)) (q (w 0x87c54b4bf79272 0xc444d44bf98542 0x40a188c0e301ce 0x13444da410380fe) (w 0x9861308a510a4a 0x1daa4d4c12b0115 0x872473c0c911ce 0x76c197421d8826))) (q (q (w 0x8240af81c5136b 0x1c9c2b9871c82bf 0x1b5c089871c97ff 0x8bc1f041139662) (w 0x2cc634688e51112 0x32e25cdcb9b0f85 0x302e48388a9050a 0x1c8a2dcc5b9106d)) (q (w 0x1f2c4184c1580be 0x2bc41ba88368f97 0x13362b784cc86eb 0x141a578c0bb0219) (w 0x312a627c71d120a 0x22c43b385070ade 0x141e3b3894d189e 0x2584642856f0f59)))) (q (q (q (w 0x25864a68c7a9163 0x1b6218bc2fd062d 0x2aa2627c1731272 0x1274548848f096e) (w 0xcf246dc8db02c6 0x195c61c4a91806a 0x2c540b9826898af 0x65414f828102de)) (q (w 0x16fc09e8279037a 0x195c57441bd828e 0x16fc0ca89230392 0x2c5445381708503) (w 0x6fc399829f02de 0x64c0ca828100de 0x1e5c09e81bd04f2 0xa4c3b281470b7e))) (q (q (w 0x1e34148828d0f0a 0x51c43f807b0522 0xad41b3416f8ace 0x147451b41bd8566) (w 0x1bd402a8af08503 0x1afe37286970d7e 0x1bd6298856d10fd 0x21fe357856f0d79)) (q (w 0x14dc29e82b70a0d 0x253412b8c37056f 0x95e37a82b70df2 0x2bea15bc6f51206) (w 0x96412a88d30a76 0x7945b782b704a2 0x31fc128c6f504ae 0x94612889bd0dea)))))) (q (q (q (q (q (w 0x8ea12ac39307bd 0xfdc2334257840e 0xade1fb846a84b3 0x1bfa283c2c91435) (w 0xec09746f5888e 0x2642453c087010a 0xfdc42d4a1b80d2 0x2bc6122890295d3)) (q (w 0xcb2241c48314b1 0x111c51d4a59922a 0x4f609e81469477 0x5ea47ec8fd120d) (w 0x2534483417b929a 0x25864b08906962b 0x22ca5e8c29317a1 0xc3418348b38ae6))) (q (q (w 0x16162b98584860f 0xcea34ec56f0d39 0xa140da433b8ae6 0x8765b7821c836b) (w 0x26ba167c2cf0a0d 0x21ec51f45079756 0x28fe1598a4c935f 0x2ab226cc29309b1)) (q (w 0x11e4508415582aa 0xfa629783e89423 0x2f62130c15304c1 0x1ec4374a4d822a) (w 0x1e3e2b9878e90df 0x12d2556c2af194d 0x78417743db87b6 0x12d61578a3285df)))) (q (q (q (w 0xbe235fc9b90d7d 0xa1c1e142f98aee 0xf0e0ca8992850f 0x1a722b8c5710ef9) (w 0x3c07b45778a82 0x1a762b98abc81ef 0x1e3a1c0c2c50701 0x45465a42938526)) (q (w 0x13860a784e08efb 0x1e3e131825d000d 0x13324c9c06f1741 0x25f438644cd87ee) (w 0x26e60e68bb492fb 0x4b2519c5350085 0x69c4774abd888e 0x2e8643d8bde91df))) (q (q (w 0x1be2486c90d0611 0x260c1974bb598b6 0x92c05c89e497b3 0x2f7e38e86d71076) (w 0x3a4073812b008d 0x318e09385d2986f 0x1e4a63dc24b110d 0x6340174bdf97be)) (q (w 0x4641b9859098ff 0x326e0b9829e990b 0x1f524f6c31b13d9 0x25f43954ca79676) (w 0x1f963f28784995b 0x1e743e8824910bd 0x15844cf829e996b 0xe2c181838e933f))))) (q (q (q (q (w 0xacc27a84f909aa 0x13d634e885e871f 0x246e0a488f91235 0x1cda65dc8cb1151) (w 0x33360a3873784a2 0x1a62433c86706a5 0x1c72667c72703aa 0x43c1514b939726)) (q (w 0x31be63780a899a3 0x2e124dac1e11369 0x33564d28cd396ce 0x335e52d85f90c8d) (w 0x33663cc80c90e45 0x1dca3eec1e30fb9 0x23c23b9c3cf0826 0x48437c4cdb90f6))) (q (q (w 0x1f441b887c08243 0x337e66c83e099bb 0x33860ec81df11f5 0x338e0878a0b0225) (w 0x1c641cd806b10dd 0x104c205871b0112 0x1ca421b84470896 0x256c1eb80fd01ca)) (q (w 0x29d43908005015a 0x19c04040898e2a 0xcb4488808909de 0x338c01f8ce1120e) (w 0x33846718c33021e 0x2792209c14b0292 0x38c3868cad016e 0x9dc49c81ff0412)))) (q (q (w 0x2cc483807b148e 0x6b4457827881c7 0x79c5b080e304d6 0x2cc50587150e42) (w 0x22be53a8c5681c7 0x153c04480d501b5 0xe2c0208b27177a 0x1c84224839f043a)) (w 0x2cc50589070e2a 0x38c457827901fa 0x1b9457a89110166 0x2260878ce30826))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(20,1121528812863611072),(23,8486322025807343861928),(33,14362787926),(61,516126),(68,842269347316768798),(71,247616118186611489771324874758),(74,2596430709821804028838362921353250),(75,11677450286),(84,1085496718115086536),(88,99516541018259),(103,118477903405421912725274630),(106,7932973744041330139274),(107,117659959230615),(108,8892389113699881304268),(123,8670996659618042208395),(125,8412616124200396234900),(129,8117508742071639507089),(132,130305953980587),(134,10551816850933027094542),(136,14362001441),(137,12886147105),(144,105563586428961),(153,80273610948643),(158,1974335),(159,873792345753075846),(160,873796743799586950),(161,124804368777350),(162,26911473698),(163,1572927),(170,8412526041763293757582),(173,161631296610310),(174,161631833481222),(175,596756014607177867081553363110),(181,574474002033364376239985836209),(182,1035927981531660455),(183,639039),(184,9150675063626861543596),(189,136905372663886),(196,747805852612919974604967370790),(199,74962256289190918019350625),(203,71032730817071915745009798),(205,8707921672960638042284),(206,70730646913613845308473515),(207,1053937981860438154),(208,1053944578930204810),(209,1053944579064422538),(212,1080966727188471920),(218,11142342363015744405542),(222,13893132430),(224,102266795941942),(227,8597218666330316988586),(252,1080969475833340078),(253,8855504605810728960144),(256,3689646084756601200646),(259,513446645296685062),(262,1094500066327388328),(264,542278792683690479596989579286),(265,8965991420966902775942),(266,837771247731761298),(267,1089973376620331187),(268,1089971177462849682),(269,1089973376486105234),(270,1085489020795371696),(279,14697603155),(280,9150675063626861543601),(286,8892272009660383592600),(287,3408064),(288,4722848421910810181674),(291,3689646082556168495127),(296,1581239),(298,1540347076943732806),(299,6287829247410538579271863773609990),(300,106390195037559124419862560),(304,9187537022176158195865),(310,122406174417886809864421391),(313,72846193301955953345216706),(317,1117024664621465777),(318,6711361570),(320,1121529913986072753),(323,71946493676246668789299004826024402958),(324,9150512907648506642489),(325,864790096045736000),(326,516155),(329,279803768576604364068803043350),(332,916177787583101432530488442964),(334,1080943078694838302),(340,1932092074401251350),(342,16617195862012337906097615151594356742),(344,477435988608696326),(347,106390195037559124084260896),(349,1427404240208982078441642187700496602858012704),(352,14499591248083033849922),(359,120410953392322),(364,1468216364308684806),(365,1468220762355195910),(370,8560329705973458714759),(374,1035945575865450695),(375,72846304045474638944657577),(376,38689795484596856347287584),(380,299615645240530842604924239904),(386,8412710712440176369806),(387,1053970420540760265),(388,4722888963653842223154),(389,1085487371528036553),(391,132506923507913),(392,4624936620792319960538468557439124),(395,65977744760866),(398,1486237360290627659),(399,8670987639222433071242),(401,1085496717980852429),(402,936862535705018507),(406,12886179873),(407,1026919683100868776),(408,1053955576194228362),(409,1053962173263995018),(413,15200626076826045120544),(414,8634058125027579117706),(418,130307833077937),(419,130305886519453),(420,8892321549808993648813),(424,1504246261309063238),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(429,8707921672962181816463),(430,596757225156504630374375481510),(442,131955220938833),(443,106390194929469433955590176),(448,74962293182703809349656776),(449,8412670175645416308881),(453,8892357580805304238225),(455,72846340947968886107070640),(463,1026942224498704541),(464,12470404365078758055954),(465,12470512453668838203410),(471,106115020038177),(472,1089988771796639890),(481,599235522975885525957647655083),(488,8892389114799325806786),(490,8154420235271450837128),(491,1094481374629716102),(493,103371201177185291808202822),(495,1540279456911474758),(496,1540279456911474710),(497,1540279456911376406),(498,1540278906820018198),(500,72846414689911934054695119),(511,123314123386405014953541657),(513,2596388616234354981380278364536864),(516,9187505488733838868674),(517,8412692696941886718105),(518,9187505488733100589209),(522,1117024663345430617),(523,136354006221005),(525,136354006220952),(526,120410886070429),(527,1117012018358452376),(532,1558296054712647754),(534,8412701701392228221122),(545,16175030477),(551,2596433184796295188168745448374294),(552,12618009843415447429145),(553,12987052816778052313120),(554,235301998436383),(555,199018785882147),(556,12322906976431257542726),(557,19109498356585841313412304174930141201),(558,103375480398456633684475911),(559,26296202859679909463449614),(560,4722722293080878473238),(562,4464548965584940433470),(563,12987084341976316444704),(564,12987084341976316379168),(565,12987084341976047943712),(567,23757406307),(568,87971467567251),(569,16242229475),(570,16242262243),(577,130304208887976),(580,8892380109248801398926),(581,128106460790951),(586,4021867640762111950914),(587,936862533691826311),(588,1121528813870252205),(592,1085497266461343889),(593,1117024664621465800),(594,1117024664621465768),(595,1117020816129196200),(596,1117024664621220008),(602,284756435391235138336973930502),(607,129758144053323),(611,16376537323),(612,61579966644258),(614,36574286124867380379582496),(615,1085496717980688557),(617,129204428841130),(620,14508844018487257410486289),(622,1080994218401956012),(624,136355683721389),(625,72846488535441069952966801),(628,8356652372349728709480075435048992),(631,80273610948638),(632,129207314825423),(634,614090799462380969338409041952),(637,8892393620597372199057),(639,7084207325725359611937),(641,13651113095330339184727),(643,9150670557827942711496),(649,1121502422638133423),(652,204517015437396),(653,111830066050903126927884322),(655,16309256405),(657,16711901397),(660,1117027414004367540),(675,11437526296992653131814),(685,7674638256168789745799),(689,1117022464725639347),(692,873801144329126022),(693,28455206974),(694,16644964481),(696,8117112376369988747320),(698,131956093894768),(699,1035928528602734689),(700,1751936541212688390),(701,9150620989088540393569),(702,1769950939722170374),(703,1085494517279621265),(704,26039058466),(705,8670811988390866698375),(706,12987016787981637378080),(707,1823994135250616326),(708,1842008533760098310),(709,27448344610),(710,3449143),(711,96768768688143),(712,4722803382616404246560),(713,3547439),(714,27717009470),(718,3186967),(719,16241877106),(721,3449113),(722,3514649),(723,3547417),(724,3383583),(727,3514655),(728,4722645723640808783886),(729,3318049),(730,26374602786),(731,28992077886),(732,1080981568514555993),(733,3187043),(734,27112800290),(735,12550791341),(736,3186983),(739,20066369570),(740,3383599),(743,3481903),(745,106114617548960),(746,56519348350035743159271438),(747,1085494517682217105),(748,1085495067438227601),(750,16624574905800796888285198),(752,3547447),(755,133603213631658),(756,132506923434160),(758,80273610948709),(761,1085469777194246313),(763,3547457),(764,3187015),(765,8929309629489828135026),(766,14698152093),(767,3318087),(768,14942313105852063088706),(769,15052993570294320398402),(770,3318099),(772,126453636219014),(775,129207382007947),(776,3383631),(777,3481935),(778,3514703),(780,1089951383434608754),(782,3383639),(783,1080994218401956011),(784,767614100285683728870908674079),(785,3514711),(788,3383643),(789,132506990485703),(790,3514715),(791,14698496093),(793,130307900137659),(794,1080944184179867760),(797,869293694867210286),(798,85771705991302),(800,1116972981198831736),(805,7674777876554807648392),(806,819754099772031030),(807,3416427),(808,3481963),(811,16443203765),(812,132506990485680),(813,1053941280395296874),(815,1080994218401956027),(816,981886985562406943),(817,1117010367815032890),(818,1053959970750283865),(819,3416435),(820,3449203),(826,117659959230487),(827,4722762847470307696671),(829,299616854830487293131156373538),(830,1117013116661907613),(832,12618090910408166268998),(833,132505983885488),(834,14765695187),(835,4169401060405654708286),(836,1080984316958097520),(837,27918336062),(838,28186771518),(839,16175038669),(840,4722659247634904252433),(841,1080969473349263407),(846,4169401058206027333664),(847,109415461452963107158966287),(851,38690090862199362336251929),(857,477896845173195353846318374943),(863,86446092011554648097275951),(865,810742502202212376),(866,106115221397649),(870,27112939559),(873,1085494517749383337),(876,1026919682631098536),(883,12618090910408166268950),(884,217903743633626957657296543758),(890,128657693302890),(900,8486488679886492393677),(918,990909026748571801),(919,4722659250934043246624),(921,819735405792378934),(923,12953534527),(925,10537304097),(927,73148646149317538956542123),(930,14315123807345938333762),(932,113262583201825),(934,132504104575136),(935,70730683825120790760251596),(937,8634058125577939419334),(939,8296213655892576266989453028089870),(941,2028456387322359838346025126608914),(943,1116998272919207993),(945,544971292731113504),(947,12483674158),(948,136902150955161),(949,10551929453568162258958),(950,73148646149317541103812746),(951,12322934001327489499150),(952,30225580672271335293075471),(953,72846340947973834647601346),(954,100067235856447),(955,16926990841650492131713038),(956,599233709292125307270466224332),(957,12987016787981636984849),(958,34155733482338971839356953),(959,16309256373),(961,16309387445),(967,8412584594056007590023),(980,869290946692645017),(984,837768498281513018),(997,15369502753),(1005,38689611206323248063561770),(1006,1121502422235472017),(1010,9150449853955188408377),(1014,4888645085047202400040100240490528),(1016,864721918002200606),(1057,72846414545774203238719626),(1059,1080962878159519856),(1073,8892357570357997478059),(1074,132504104468625),(1075,1634850650502807566),(1076,1058466322848489614),(1077,11142342353119804121105),(1078,126458468450335),(1079,70730204155683842242002974),(1080,15436824762),(1081,1035947225669755014),(1082,783720353071489158),(1083,3449209),(1084,124806650757288),(1085,229),(1086,100066296062006),(1087,136349106577424),(1088,11437373169657520111647),(1089,12986944725439260139551),(1090,8412710713539151020189),(1091,4722911482202137542712),(1092,4722803382616941117472),(1093,4722803380417380991008),(1094,1080990364070584401),(1095,1080943081916342302),(1096,279804675603033005059975168034),(1097,1085495067505336465),(1098,4722911475605067776056),(1099,72846451628437176856469698),(1100,129205167079599),(1101,15839617219),(1102,299607786669183913019509448718),(1103,990879889489076371),(1104,3547423),(1105,203417369329699),(1106,11142315338119512449038),(1107,62871226962404327608664199),(1108,28723642430),(1109,571997215002192502084613578894),(1110,8633913992243559088167),(1112,9150639005139001679915),(1113,12987016787981905428497),(1114,445886602833879058),(1115,133057081778349),(1116,91280762353385084899541006),(1117,9664208929),(1118,10551974489564368805902),(1119,16375980203),(1120,88517129011224),(1121,132506923630800),(1122,132506923581642),(1123,10738704477),(1124,15436849371),(1125,3514721),(1126,2892097),(1127,1085473625417785504),(1128,198094285300995605387404460046),(1129,8412526042313250930856),(1130,316941969902793790644325793824),(1131,80273610948704),(1132,837749804301860922),(1133,72846303919362302492926121),(1134,120960977592525),(1135,14698537165),(1136,3383607),(1137,1876188),(1138,3449175),(1139,26297162157928485549760526),(1140,11437499272096421175318),(1141,16712098012),(1142,16926990841650492131688462),(1143,74962293182675219765354664),(1144,1026942225773822146),(1145,1117010367546597430),(1146,2596433184796258276661797782233110),(1147,1116998272918749241),(1148,869297544836251801),(1149,98967590600734),(1150,133049564938337),(1151,9150675063626861584556),(1152,12215238719),(1153,132504104665263),(1154,16644055070),(1155,1572993),(1156,136351656714294),(1157,8412557571359201657000),(1158,4908912642392955575482632607612978),(1159,7416487435122425118868),(1160,12550791307),(1161,14765629643),(1162,14698561693),(1163,16644882561),(1164,4464621008333423632416),(1165,869297544165138585),(1166,113812541128848),(1167,14351864159359312584710),(1168,106115288604832),(1169,134156526633132),(1170,1040445877024571527),(1171,1116994424628682904),(1172,1026941125121343645),(1173,12550856851),(1174,968387732895285383),(1175,1794243),(1176,113812742193233),(1177,1761394),(1178,14362230870),(1179,933974),(1180,12550873269),(1181,153521491862228812826698629134),(1182,1531955),(1183,9150454355355659141272),(1184,450396248902615046),(1185,113643749955256794804297784),(1186,13872496542762679066649),(1187,91277847263391892178780174),(1188,16643981398),(1189,14362820694),(1190,16712081601),(1191,9150639008432972570679),(1192,136905438937174),(1193,16711041110),(1194,7651115062),(1195,74055598840513034964295874),(1196,8633913992245169733770),(1198,1116976274834137143),(1199,102266795712559),(1200,132504976629838),(1201,9039994588188481601682),(1202,8892357580805304344770),(1203,14161502355),(1204,1058466322848465038),(1205,2039838),(1206,3689646084755191750662),(1207,792320315233275877971072516128),(1208,132506923581610),(1209,931043344366741608341088960596),(1210,14764908653),(1211,837732759052410931),(1212,1802357),(1213,134156593750236),(1214,864791192133902366),(1215,1116999922856960055),(1216,72543482209186732198461582),(1217,14765433011),(1218,14351864157160289329175),(1219,958557),(1220,911230259109041412650203086865),(1221,16376365165),(1222,14765744211),(1223,869295894897623185),(1224,1085481323139809415),(1225,932341891634372743),(1226,1085497268072218825),(1227,12953452601),(1228,1117027414004564148),(1229,126455918198952),(1230,136355684122809),(1231,111229292841234208018800720),(1232,1080959577744744497),(1233,91282533493061170858680334),(1234,10201727009),(1235,133605361377482),(1236,7674714826158548066440),(1237,1085485721589465289),(1238,1053962723422486666),(1239,129756399468738),(1240,8412710712440109154446),(1241,133605428519127),(1242,8892357563211104788655),(1243,106115221422129),(1244,96218407903247),(1245,12987016787981636993041),(1246,16308986039),(1247,126456722890785),(1248,1058466322915647686),(1249,6715263390866586460175),(1250,6715398548333900587023),(1251,38689574245281106435366974),(1252,708167596529302768272017711126),(1253,450396249506594822),(1254,1085487920612253835),(1255,129207314800733),(1256,8855274888140710928435),(1257,316941969755201819257287737366),(1258,22482518078),(1259,132502963167313),(1260,8356949506672030896337829201444889),(1261,13577312604388730871887),(1262,11437373169657520209951),(1263,16241279009),(1264,1998941),(1265,12322861933837510909966),(1266,4722645736836559159318),(1267,38690090731581227435180057),(1268,114363102478471),(1269,106114684551225),(1270,38689574240771459292577806),(1271,35365286531782856464203842),(1272,16712098028),(1273,12987016787981905813536),(1274,1085473625417654417),(1275,136902151102633),(1276,13651581526867331268658),(1277,7674638254519522304142),(1278,96718234826095207838384153),(1279,12953321529),(1280,9003092074696912765099),(1281,106113609965617),(1282,8670996655768946147526),(1283,9150454355355390812312),(1284,2028466291749552967052931537059858),(1285,106114617442449),(1286,100957333602311148436799560),(1287,1666452823103922226),(1288,61579698176034),(1289,10552627581334896435214),(1290,129207382008015),(1291,14698619093),(1292,14765744203),(1293,1085481323139833991),(1294,23576710133423742791073798),(1295,1085473625216508057),(1296,1062978719844114637),(1297,1933405),(1298,1504253408134668358),(1299,12618090908207934595091),(1300,16711909557),(1301,134703127896224),(1302,931039717589282765553613340744),(1303,215507366371334),(1304,30226576990133590396829762),(1305,16308944982),(1306,16175161564),(1307,134156526633137),(1308,893021),(1309,14698127393),(1310,16175161437),(1311,8412701704141678436551),(1312,819708462119526417),(1313,16376094893),(1314,16376537261),(1315,136905305702581),(1316,6125881982250684735367682497757198),(1317,869297543158374545),(1318,38689205305893832251138073),(1319,112443752355270242096283730),(1320,16712040629),(1321,9187505490382368080066),(1322,569517707961641409315949715604),(1323,120410080764051),(1324,120410617675809),(1325,103375185250551454533009480),(1326,70730204164734479723012267),(1327,121510666248348),(1328,16175161461),(1329,15839207605),(1330,6643924998),(1331,1117024664621220017),(1332,1062978718233125003),(1333,1116992773347090489),(1334,8633913992795529773222),(1335,15089733922307694649350),(1336,122407096840666035289055247),(1337,133603213615274),(1338,15772115119),(1339,100059920646177),(1340,1040428282691068039),(1341,132504104591520),(1342,1085463728604979342),(1343,71032730812578761746538634),(1344,106114214731921),(1345,106115020095641),(1346,106114483224721),(1347,819708462119526425),(1348,8670996655768946098318),(1349,932341891634348177),(1350,123314123386405015691821122),(1351,1049465169229701254),(1352,70730204160208885702017159),(1353,100067639099455),(1354,869296444452053046),(1355,1026926829993549984),(1356,8892357585202746769589),(1357,968388282986668167),(1358,136902151110825),(1359,1103514961828012178),(1360,86441110967250403264217105),(1361,15975159617400802197518),(1362,14832853088),(1363,873796744135131270),(1364,1053969871657287846),(1365,8412701699742960730254),(1366,30226576958603994689978374),(1367,1053944573828915243),(1368,7711671320714378879023),(1369,14698127477),(1370,4722762847470307754006),(1371,864774695634083871),(1372,4722645732437975711782),(1373,11437499272096421175334),(1374,995415924977893520),(1375,132504104665261),(1376,12550529163),(1377,8929305058264664907793),(1378,14698496157),(1379,8080637785668266156178),(1380,1089991520709853330),(1381,136901614215339),(1382,8855306452925152616608),(1383,1049465171377447046),(1384,1085487920142893237),(1385,1121528814205796553),(1386,113259361722383),(1387,1053939631262097546),(1388,12617969311018801094687),(1389,12886081569),(1390,7674710322557778927647),(1391,9150548929847785488473),(1392,74962330125735402235445422),(1393,927847080649941007),(1394,8929021365024385925136),(1395,1089970077414260850),(1396,9150638961153368858711),(1397,990879888885022753),(1398,6863008530825745580095),(1399,2040003),(1400,132504104591417),(1401,136355684122804),(1403,101716571013289),(1404,1116978479696191577),(1405,1117025214175510701),(1406,827014676003959742973000204302),(1407,1089933785677684759),(1408,16175038637),(1409,1089973926577488018),(1410,106115422855328),(1411,66526426882078),(1412,14631010363),(1413,99516541018265),(1414,963870386016215063),(1415,792729753027223687),(1416,4464548965584470523936),(1417,1121502421430018193),(1418,16712081537),(1419,616555801939071663091001532552),(1420,16308986037),(1421,1085496717980590253),(1422,98967590600860),(1423,927827294809759825),(1424,14698127443),(1425,136902151151776),(1426,1085466478122246174),(1427,65289410557456870878118033),(1428,136355684163757),(1429,1085497268072161425),(1430,9150404799260976144438),(1431,1116991675178483832),(1432,542256426412288943439185444886),(1433,136349643120727),(1434,136353804386393),(1435,684613670324084766),(1436,136354274697336),(1437,136347495440417),(1438,106115221545133),(1439,96768768434215),(1440,100611824230430),(1441,106113677860894),(1442,1085473625149415454),(1443,1121502422503882782),(1444,15503081502),(1445,128104850071694),(1446,8634058125027780444298),(1447,98967590600800),(1448,4464548963385447268384),(1449,12550840467),(1450,120958494179382),(1451,65288783476248604570755208),(1452,927841582420713487),(1453,121510733201462),(1454,70729023428980979902038154),(1455,990891434562527385),(1457,8412706201693186441397),(1458,8744810635517526139046),(1459,106115020071065),(1460,16616952421097869411162021853980262431),(1461,16616688747296235055812548632261156878),(1462,1089977223501201424),(1463,16175112368),(1464,516151),(1465,106113677795358),(1466,103372086783084842814472214),(1467,13355924648408021327914),(1468,19797934114),(1469,70729798237272470224715911),(1470,8670811983992216232071),(1471,1761310),(1472,4746653355894328173782950527434919),(1473,1053947873034772511),(1474,10470162465),(1475,13356433621687508754474),(1476,133053390143579),(1477,792713258540793937),(1478,1053962723153895571),(1479,873801144329429126),(1480,119859250462751),(1481,113256140496911),(1482,129666223359703027364331542),(1483,8929309605300572397682),(1484,8412557572458444800142),(1485,846816881224440323224990384150),(1486,594274090083935937877033230478),(1487,1085496716772778129),(1488,102816418201768),(1489,747746009161499537679734620194),(1490,161631296610327),(1491,120956816400529),(1492,13960339651),(1493,16175112400),(1494,114363102445583),(1495,69520134529876093897367686),(1496,8671010166567827783815),(1497,65289410679054060817121415),(1498,10470228001),(1499,132506923434153),(1500,27717009467),(1501,13356510183438378950698),(1502,65288746582760457151651976),(1503,1116992773615525945),(1504,1085473625216540847),(1505,1085496718316142761),(1506,932341891634348167),(1507,932341341542989959),(1508,106115422945453),(1509,1121528812259319953),(1510,842269349196734606),(1511,119859653066785),(1512,10551893420373096783894),(1513,824254950418817166),(1514,1765453939715137542),(1515,8892357563211104788625),(1516,1026941673333424296),(1517,599233708074473546525510582444),(1518,9150404794861318774800),(1519,74960116115567357656023090),(1520,990898031430934676),(1521,3689740664197066539031),(1522,119859250954271),(1523,102265051111455),(1524,119859653853248),(1525,58491062312677642540214910700921241632),(1526,423399674866911210705611251726),(1527,927827288299659279),(1528,1523770),(1529,132506923524253),(1530,1693423836756484184),(1531,106115422920880),(1532,1026926829926441120),(1533,12550848566),(1534,1468222412025290758),(1535,16107184158),(1536,1103507265045233832),(1537,8043618165941666365471),(1538,986405427121201305),(1539,1117012562408857631),(1540,16107659376),(1541,28724166703),(1542,12482994207),(1543,128655746220065),(1544,40212879281571180919325734689263722610),(1545,113643491624268673533354039),(1546,126449139179535),(1547,74960116241692341310070841),(1548,15839486109),(1549,7140022261010161706786314215194656),(1550,111829881506892948957519927),(1551,7674750846159474008206),(1552,129205704016046),(1553,14942272563558670942214),(1554,981890284365807647),(1555,103367400738063698075328543),(1556,1026919682966642856),(1557,8855419053355559501905),(1558,12952477729),(1559,119860593377358),(1560,1053948423730757738),(1562,981868285610156056),(1563,4381495708741934918596408827347078),(1564,134156526633141),(1565,106115422724249),(1566,106114684493969),(1567,8855491099955487432747),(1568,869297543963713689),(1569,1080963428250927248),(1570,85771571437601),(1571,927843781712404495),(1572,1116978476005138519),(1573,1117012566838542367),(1574,133606770819253),(1575,8412557572458243514535),(1576,837753099681783832),(1577,981886983548952600),(1578,83569393803297),(1580,702645111263338527),(1581,85772108308513),(1582,1085496718316282025),(1583,106114483200145),(1584,1080983769819512863),(1585,869290946961055897),(1586,1085494517279613073),(1587,8929151952371149709393),(1588,810742502202146832),(1589,869295894964707473),(1590,83572548182049),(1591,1085496718115086512),(1592,869295894763405457),(1593,71032730817082911062605962),(1594,1080977166776803358),(1595,132504104444049),(1596,8892389113697733558444),(1597,38690090862199910749888537),(1598,1053944574500364319),(1599,71032878224385271357874344),(1600,1116991675178483841),(1601,9150670534185087017089),(1602,38689205310393033831997457),(1603,136354072633434),(1604,1117012563012837407),(1605,106114617376801),(1606,106114617417873),(1607,132504104402977),(1608,121509458231453),(1609,105565598990369),(1610,9150666052577034363022),(1611,614076596982460083579682824349),(1612,7158178969948368552070),(1613,106114684625063),(1614,69521130653990647096410126),(1615,1089977223501455474),(1616,1089977223501521010),(1617,599232802560817564702544609394),(1618,1089977225045024882),(1619,136352327729185),(1620,1089990964241752083),(1621,73148904228073844054827122),(1622,1116998272918429726),(1623,8929093428119875035250),(1624,73147133322625620112515186),(1625,12654745675335915978766),(1626,9150666030035837517881),(1627,12886401088),(1628,12885426239),(1629,23690477630),(1630,1026942224498704480),(1631,15827824379233628250182),(1632,983070),(1633,206910788687706647588693097693659240062993),(1634,93695994050526330417889302),(1635,1121528812326690989),(1636,1121528812326690992),(1637,12323415953557894586382),(1638,1523775),(1639,1080943079768596510),(1640,12953452577),(1641,869294244153655329),(1642,106115019964449),(1643,109118173189531301818515528),(1644,126456051720215),(1645,121510733349058),(1646,8855365002463449587776),(1647,12618608874393092939858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fa071c39b0d4d 0x25bc42d4413830a 0xd4a25fc7cf0f36 0x894072454f8636) (w 0x2eac0fe40eb81d6 0x313a353c14d02a2 0x135c4ca48af90f6 0x25be0f886d292b7)) (q (w 0xa1a57ac251127d 0x1fbc34986b9022e 0x1a4e3e88759108a 0xc223f7c1d109cd) (w 0x166a5b0c39b127a 0xe405582d90bf2 0x168c06f80e10776 0x43444e85ab013a))) (q (q (w 0x168c070403987f6 0x43401c85ab003a 0x92c1fd80b90eee 0x202c27a883a803b) (w 0xb444b28cc88073 0xeee224851e813b 0x222a1fdcc5f0e05 0xbfc04744f587ee)) (q (w 0x17a45db81f68b47 0x132c51080d88b57 0x22761dd896481b3 0x16aa510c7690dd5) (w 0x230a1adc4cb06b6 0x9440894bb78152 0x313e1288cb69867 0x2b1a2c1c06f0b05)))) (q (q (q (w 0x9342014ac7864e 0x2ccc36d88571066 0x34c24b83691176 0x241c0b782090486) (w 0x1bc0e481cd04a2 0x594298834b0a76 0x78429882308807 0x2f1c0c5840302aa)) (q (w 0x26f42c1806f0392 0x1bc0b28b9902ca 0x125e29d883e8807 0x14ec24b84031029) (w 0x125e02a82868807 0x614259847b1745 0x164c04b822b04f2 0x15ac32884570b6e))) (q (q (w 0x2b2418a8251120e 0x26f40b78c4f0806 0x73c35a483f8696 0x100c04b853b107e) (w 0x20fe1a5816f189e 0x45c0e7c1cf092d 0x21043aa86b70e4a 0x241c2db883f0fd6)) (q (w 0x313c201809704a2 0x2b22201c34b02de 0x100e4de8403064e 0x23c44de89630abd) (w 0x238a24bc009070e 0x20c408d8591086e 0x241c0b784970e42 0x125e1a5836904a2))))) (q (q (q (q (w 0x9e4390cad70109 0x2eac5eb80848fd7 0x1fae0d687ea9063 0x1fac04b82310391) (w 0x14c412182091062 0x5bc01a802b0066 0x914563834b137a 0x100c0348c4f092e)) (q (w 0x2f6201ac003000a 0xd41b247eb91c6 0x100c0348c4f092e 0x7344534035800a) (w 0x5bc20e832d0e5e 0xd40348251120e 0x14627834b092e 0x1cba01ac0050806))) (q (q (w 0x1a4c3934403839a 0x61425e84c309ca 0x13c2c9865d036e 0xd943a985b70b2a) (w 0xb8418680971342 0x128c13d8993058e 0x241c0b78531094a 0xd2c4de847304a2)) (q (w 0x20f40e7427b8922 0xb8635a87e70ea2 0x208442485031021 0x1c8a24bc47d08ee) (w 0x16dc170c8bb05c2 0x128e04b8251120e 0x5bc5a684a71696 0x313c29d85310696)))) (q (q (q (w 0x128a252c0350006 0xd2c0b784a500de 0x2a2251cc4f0a76 0x9441ad85ab1322) (w 0xd413d84cf0902 0x160c4de853b08e6 0x2b6a054cc4f0946 0x52c118427b84a2)) (q (w 0x724298818b03fa 0x1bc0b28bc70b06 0x1c620fec9bd04a2 0x8c63ec8743039e) (w 0x16dc62782e1012d 0x944483816f03fa 0x2ae20fec34b0a76 0x90c0ab8275030a))) (q (q (w 0x2bca170c251120e 0x222c5ca435b8972 0x14c459a84819152 0xcc1b2836904f6) (w 0x5bc05b802d01a6 0x26f401a8251120e 0xadc41944a38696 0x1c7215bc81510ae)) (q (w 0x1abc3ef874b039e 0x16dc1b48c4f1116 0x9ec3458667092e 0x26f4128890702de) (w 0xb82252c0350696 0x1514122830903fe 0x20ec55886910736 0x5bc357881f1072)))))) (q (q (q (q (q (w 0xb8612889070696 0x1af43b081cf0e55 0x129417083f70fee 0x125c2db84a3189e) (w 0x5bc13d868b0cce 0xd2c4de8251120e 0x8c435542e1806a 0x1a2c333849705c2)) (q (w 0x944483816f0b6e 0xd41a589bd189e 0xcca118c53104f6 0x27a427983410c66) (w 0xd2c0b780970462 0x7f405480350006 0x2b7c5a88b4e8153 0x9141218209165e))) (q (q (w 0x82612889070e5e 0x8c60048345135d 0x8c4353838114b9 0x2f1c4c8853b04a2) (w 0x1bc01a81650392 0x14c40fe80a90b06 0x203c661871c8153 0x7f6357881f1072)) (q (w 0x30cc59a888b1065 0x5bc128890706d2 0x293439542318696 0x1b6c12682f885c3) (w 0x2cd442b88531066 0x313c1a5816f1866 0x2cd42ca89d88947 0x241c1a5816f1866)))) (q (q (q (w 0x129662786db04a2 0x207441682e11075 0x8c425186db094a 0xd2c0b78251120e) (w 0x132c1994231806a 0x26444f485070682 0xe2403480350006 0xd6c39042e18152)) (q (w 0xc4f481f904f2 0x1a401d82e1137a 0x21411882510152 0x8c405480690076) (w 0x302c46582b6810b 0x20ca0fcc251120e 0xda40fc8231937e 0x5bc04b8251010a))) (q (q (w 0x242a042c53b0696 0x91452e8243059a 0x30cc104872f06d2 0x944483834b02de) (w 0x7345e68bc7189e 0xcf40198bd30392 0x5945be80350006 0x7e60548069010a)) (q (w 0x30a448582530485 0x208c56f86808413 0x8240a988131096 0xec29b803705a6) (w 0x22a431181f901a6 0x2f1c5e981c9179a 0xd2c0b7808502ca 0x1a401a8251120e))))) (q (q (q (q (w 0x16da01ac5310152 0xf3c0814085839e 0x20c1c180b501ca 0x14dc10d40838102) (w 0xcb43e580828153 0x43c13d80690076 0x20e06982510012 0x90a081c3470355)) (q (w 0xc5bd40a98152 0x20e0418c328357 0x29a20fcc53b0aed 0x15bc61842098656) (w 0x1b45d7421b920e 0x194192427b8006 0xb4c02788e6856f 0x24fc49c82a0859b))) (q (q (w 0xc961518ca685c3 0x1d52195c95f0ecd 0xcce09b813b16ee 0x247a1a3c8ef038d) (w 0x146146810d00a2 0x4ee09b813b0961 0xd6e14682770f71 0x1e7c1e1828f0f01)) (q (w 0x137c425814704a2 0x9e41ad828d0f72 0x2172147c28d0f72 0x16c2147c28f027a) (w 0x20e21adc28f15fe 0x9443cf835b0ae6 0x3284370435b80aa 0xd6c3c044a38172)))) (q (q (q (w 0x129608786bb0e52 0x9443cf899711d9 0x128c5cb86bb00aa 0x43c39482510f3e) (w 0x129442e820b03fe 0x1ddc37044a38f02 0x1d341528245195e 0x1e7c1ad885d172e)) (q (w 0x128c4ef805504a2 0x1ca40ff87810d76 0x2a14657435b8416 0x31c460844a38256) (w 0x1c0a251c12b0946 0x31c457381ef18d6 0x2b9c132893e894b 0x327c2528a8504a2))) (q (q (w 0x82c04f835b0946 0x14b442a40a38146 0x1ddc02a8b6c86b7 0x128e08782510f3e) (w 0x92c252c35b10c1 0x7fc39482a10946 0x86410f879f0f02 0x1b82251c2510146)) (q (w 0x86410f84a3194a 0x28e13b82510146 0x1362251c3791121 0x28c5c441d383a6) (w 0x14c0dd40a39056 0x23f441c405382b2 0x13ce07b8c72894f 0x1a7a1d1c3b90745))))))) (q (q (q (q (q (q (w 0x140e2b585b10ca2 0xfdc39480c91661 0x14b449b88611072 0x9443cf828f13be) (w 0x28e42a80a3094e 0x129e49b83f710c1 0x241c3c0828f05e1 0x28c3e9824d023e)) (q (w 0x241c1478cba8a8b 0xbf450845838146 0x160c23588950b57 0x47c483828f0eba) (w 0x101405187d3049a 0x128208fc6e10a8a 0x12922a2cbcb0bf6 0x32ac2a2411f823e))) (q (q (w 0x12964308a291796 0x222c21c836f0c05 0x232c1bb83ff1112 0x47c41c43ff9152) (w 0x22141c18c1e823f 0x15160928ba70882 0x47c3fa884b0e06 0xa1c02f8809009e)) (q (w 0x7443f9828f0b6e 0x241c424875d13be 0x160e3c080a30fa6 0xa1c2c18ca90ee1) (w 0x7443f9828f0b6e 0x1f4c483884913be 0x160e3ae87810146 0xb4452a80b50e05)))) (q (q (q (w 0x328c30c8a1b1536 0x3c441589cd0642 0xd943fa884b011a 0x160c42e838906c6) (w 0xa3c3978245023e 0x28c3e9890713be 0x151441545fb87de 0x1fcc3a2843b0e06)) (q (w 0x47c3fa884b1092 0xa443045459072 0x15e42a284010c67 0x222c1f783bd0bf6) (w 0x22a4465883908d2 0xa1c02d858310ba 0x277c14785b70fe6 0x1f4c48388490eba))) (q (q (w 0x1e7a1dec7810146 0xb9c17482490aee 0x28c3e9881b080e 0x101e08f883901ba) (w 0xafc20382590c65 0xfbc17d846306fe 0x232c42e89df1072 0xa3c05189071152)) (q (w 0x25cc25242bf8696 0x1a3443b858310ba 0x232c41c8467086e 0x277c483828f1152) (w 0xdfc15e82fd0146 0x189c15f84670672 0x9b42bc86730c2e 0x22a446580771072))))) (q (q (q (q (w 0x21741c483650696 0xa1c02d872f0b06 0x277c14785b70fe6 0x1f4c48388490eba) (w 0xaf61de87810146 0x2a6c40d80c107c5 0x17ec41589cd0c32 0x188c15e808d01e2)) (q (w 0xa3c05189071152 0x21741c4836505a6 0x27ec38142bd8b06 0x160c42e811f0712) (w 0x11c215ec2bd039a 0x186408f8703024a 0xaf615e806500d2 0x2b9a15fc1250ab5))) (q (q (w 0x10401f82d10692 0x1864043808b0096 0x2b405a80b3057e 0x119c1b4843701fa) (w 0x20e43fa884b1116 0x734465858310ba 0x1d742db87f3050e 0xaf4404805f1092)) (q (w 0x22a43e989df0f02 0x49414780a3120e 0x40c573404b823e 0x124020803f05a2) (w 0xafc30c80870116 0x2b405a80b30716 0xfe09287f51096 0xfbc01f8b2701f5)))) (q (q (q (w 0x1fd442581250096 0x2dc2c1885d023e 0x1fcc14381cd08c2 0x17c424875d0b6e) (w 0x277c3c082bd1012 0xa3c05189070fa6 0x1d74042403f8e06 0x241c14788490fe6)) (q (w 0x1aec05187d313be 0xfe3948781007e 0x842024cc130f3d 0x4242b0404b864e) (w 0x58c0f0835c8147 0x5dc53640fb893a 0x31bc2f441038292 0x58e21b8888823f))) (q (q (w 0x2b0a0bbc3dd06a9 0xfc3e98ae503ca 0x1a741b881768423 0x187c0a4802e82ef) (w 0x14b425342bd89ba 0x277c147888b10aa 0x328465842bf91fa 0xd2609387a885f7)) (q (w 0xd94169867712a1 0x2dac5b4804f1012 0x1d74298879f0e52 0xafc1b488490fe6) (w 0x23f4147859f0f72 0x53c5ec435d93be 0x59405482430296 0x1b840fc800501a6)))))) (q (q (q (q (q (w 0x21843b1824d0f3e 0x222421b859f06ba 0x1cbc122803f1096 0x2a64ef828f11fa) (w 0x14c443083f712a9 0x254a069c0a90456 0x5ec42e833b151a 0x21842c5872916d2)) (q (w 0x1ee4069879f0ec6 0x165442487f30eba 0xfbc4ef828f11fa 0x2152054c59f0152) (w 0x1ac5458365091a 0xdc41be88090d76 0x122069c369007e 0x21dc42a89370a76))) (q (q (w 0x34c42e84f90922 0xa3c47e868d10c2 0x2a40e682bf06d2 0x59c2bb404986b6) (w 0x5d432540a982ca 0x34c1fd8ae681a7 0x1aec03587dd0392 0x21741b8837d1012)) (q (w 0x8441b4803f129a 0x34e02487d3057e 0x91437084051129 0x135c573829f143e) (w 0x218447e803f051e 0x13e424884f701a6 0xda402487d30422 0x20241b8885d057e)))) (q (q (q (w 0x22f43704167857e 0x13c4fa872902eb 0x13e40b38b4b0302 0x2024633837110ba) (w 0x23f445485af007e 0x1e7c1088369051e 0xafc02487d304a2 0xfdc33b872882cf)) (q (w 0xb4c42a82e71036 0x23f401f806b06ca 0x1f4c128879f06d2 0xafc06988610092) (w 0x122c1b240d382ce 0x14e454741f98392 0x7140d382fa849b 0x7e403784f7049a))) (q (q (w 0x5d401f825109f2 0x7e40278a131036 0xdf442e84f90e52 0x1e7c0b380d30d76) (w 0x1243e9821104a2 0x22a42d782bf06d2 0xfe47e803f051e 0x20e2024c1f909f1)) (q (w 0x9bc4f2403f807e 0x1162069c295120e 0x14cc01f416793aa 0x10e421d874482eb) (w 0x7e6295803e838b 0x1b7a108cc550dad 0x15bc2b986e3129a 0x80c4c68308849b))))) (q (q (q (q (w 0x1b5c51d8c5a851f 0x317c59186c2857f 0xafc61a42fb9626 0xbec49c8af4857f) (w 0x43c62c89a50542 0x18dc4c442fb8dae 0x14e4177435b8cba 0x1384134817101f6)) (q (w 0xd7649c826988ea 0x32721bfc50b1245 0x14d40ff837f11b6 0xa7c12282a3021e) (w 0x834109803104a2 0x64c53a804f04ee 0x72443d85bf04f2 0xa7c2df8279115e))) (q (q (w 0x1a8402b878c8063 0x1af402b880a86ff 0x2bdc539832e877b 0x1ddc38a427584ea) (w 0x72413b804f03fe 0x23e43678275115e 0x43c14f824510f6 0xc4128878b0546)) (q (w 0xc40a4820c8063 0x1484500403190f6 0x7740eb8ba114e6 0x248a018c03103ca) (w 0x1c7213ac1e514ea 0x1ee395807b16a2 0x7745d0865704e9 0xf7649c8ba084eb)))) (q (q (q (w 0x65447c835d0a7d 0xa7c128851304f2 0xc62df803104ea 0x9d642985731065) (w 0xd763ce85730f25 0x53c0d38acb15e5 0xfee13c81a5053e 0x1ab2126c24d0dad)) (q (w 0x74e38d882903a6 0x22fc0d2851d140d 0x20ea203c27904a2 0x116639586bd0232) (w 0x1abc38e805508bd 0x158421b84cd0f26 0x9e413b81a703fe 0xc448080970086))) (q (q (w 0x914582812b021e 0x1454521448b84a2 0x14cc42b448b8916 0x2f241fd82670916) (w 0x2d821fdc3fb080e 0x4b422381d304ea 0x9444808097007e 0x2534021852d021e)) (q (w 0x61428a80310cea 0xfec5d08a9d03de 0x14ac1288279152e 0x12020e9c52510f6) (w 0x26c452b827506ea 0x155c087807107de 0x1400981ef0a5a 0x5f454b84b90332)))))))) (q (q (q (q (q (q (q (w 0x9e410c8a9d02f2 0x2404295887b1742 0x157412886750062 0x25341fd81d31246) (w 0xbb401b860882fb 0x664564836314be 0x5b413c80d70972 0x1fc03c807d0a5a)) (q (w 0xa7c15081fb0252 0x5f40a5821f0416 0x157401882510a56 0x25341fd81d31246) (w 0x15cc40f403784ee 0x40409640799052 0x7bc13b8a9f013e 0x2e8413c8a97153a))) (q (q (w 0x14ac01b855f1452 0xde1fd887b04a2 0x1f601b825105c1 0x157c21b888917bd) (w 0x43c59a853f0a16 0xdc2b681ff00fa 0x944480827704a2 0x94433a40d78062)) (q (w 0xa7c0c083dc8203 0x1ad40b6c1f50bb2 0x1bca0bec0d707f6 0x1f40be86a90252) (w 0x15400e86e882fb 0x5f43918857003b 0x35c09e8097021e 0x10c01b8b3500fa)))) (q (q (q (w 0x17520bec03104a2 0x1c8c42b805f0496 0x4f4087817d012e 0xc401b807d01ae) (w 0x24f411b40d78202 0x35c36d41018bc2 0x9da06bc2510f32 0x10dc1b4896f17b2)) (q (w 0x26ec233846b0f3a 0x271408685a90c6e 0x21ec350811d0e1a 0x2cb406b83fb0062) (w 0x15bc0b786c70086 0x47601b82510f42 0x9dc0b882231245 0x1df43c885330096))) (q (q (w 0x1d940218b2d0e1a 0x1e842b780d70d8e 0x4740b6879d006e 0x94401883fb0f1a) (w 0x1e4c12886c7150e 0x12e128867504a2 0x1e4c08ec56f08d5 0x278c3c9416d869a)) (q (w 0x16a4309863702da 0x1c3455086e90b5a 0x2cb408789010cea 0x1b1c01b87a10086) (w 0xc4128876500b2 0x94435082e10096 0x25bc5d0416d806e 0x11ac14f83691272))))) (q (q (q (q (w 0x16a43ce863703ea 0x19d43868bd10526 0x1f408787931212 0x2cb43b2804b02da) (w 0xfec01882510086 0x2aa2025c0d7006e 0x188c1f1807d85a6 0x9dc0ff82370bbe)) (q (w 0x142c47f416d9786 0x18920bec2771246 0x123c16983e30202 0x14cc13c899d096e) (w 0x5cc0c0816d02fa 0x24040f7829f048a 0x58c5ec410184a2 0x2cd443d86f904ee))) (q (q (w 0x24041fd80370ada 0x43c59a86750202 0xc401b80d70096 0x4a41fd82510086) (w 0x58c0fa8bf682c7 0x2cd433a81011742 0xdc1fd80310086 0x40602580d704a2)) (q (w 0x1c6c0718987089d 0x1b044828cc10e3a 0x293400e86ac81c7 0x1af422d882c803b) (w 0x32ca00ec01d02c7 0x1b5434a86e700aa 0x76230801c82fb 0x5f400e856f02c5)))) (q (q (q (w 0x19f4071801d83fa 0x10c480812d012e 0x43c02582510062 0xfc01b8b350202) (w 0x1f44e940e39632 0x5cc0b685670eea 0x2f0c14f8369048a 0x2e840f8896f093a)) (q (w 0xfec018804301c6 0x35c087804b04a2 0x94433a8037166a 0x1c744478b5080fb) (w 0x2dd2071c9010e56 0x38a0b1c6d7017a 0x40408782510062 0x1f603e8037166a))) (q (q (w 0x10c299801d007d 0xdc59a810f01ae 0xa4404b8251161a 0x40403e80310096) (w 0xc4080812d0cfa 0x94401b82e1006e 0x21ac2e4835a803b 0x16541ad40378ae6)) (q (w 0x1a64393871d0ae6 0x25c01b86968097 0xde3808279030a 0x1e4c35780c909b1) (w 0x25c128804b006e 0xde13c8185039a 0x297c06d83cf186d 0x2b5c39f8003089a)))))) (q (q (q (q (q (w 0x8842ae84c709aa 0x2f6458c82230416 0x9dc01b81f110c6 0xa84087812b04f2) (w 0x240462088f9053e 0x21ec01883fb003a 0x2aba00ec2510086 0x22c44a68c3f0ae6)) (q (w 0x253435c40378ece 0x1abc2b785730d7a 0x12e3b3803709b2 0x1f641a85730435) (w 0x9e40d68037120d 0xac0234037830a 0xae1f680e9121e 0x245a023c24d120d))) (q (q (w 0x35e483894d0a72 0x94448480c91209 0x35c02180e3920e 0x35e483894d04a2) (w 0xa84087804b1209 0x241c4a6821f035a 0x32040fa81cd003a 0x241c0f881eb129a)) (q (w 0x253448b853901ae 0x1214600404b920e 0x2a7c0058ad681af 0x241c1288a3704f2) (w 0x291c10b40e98502 0x9442b6828101d2 0x12e02581ad120e 0x2f6a074c9af09ed)))) (q (q (q (w 0x241c128821709c2 0x17c4824101843e 0x13e444e823c825b 0x21ec483818104c6) (w 0x5b4421832e82db 0x241422f805f12c2 0x7410a80130016 0x40443d85350086)) (q (w 0x6b4128894d1212 0x914151810f03fe 0x12c483829f043e 0x5b6295856c8203) (w 0x85c0b9c52f0039 0x944080856d02da 0x12c483829f043e 0x4062b3893a8097))) (q (q (w 0x5b63d6856f0f75 0x32020beca33007d 0x253426b84d516c6 0x5aa0c0c8e3120e) (w 0xb7c3bf84f908ea 0x135c0c08c810936 0x2534128896f0ac2 0x253448b8ba9120e)) (q (w 0x245a0e9c961120e 0x26920fec907129a 0x8560878b850e5a 0xa9409384310ded) (w 0xd64175804501e6 0x55c122848f0306 0x80c10a85dd08be 0x10c00e80c902da))))) (q (q (q (q (w 0xd1427581810a72 0xdc01f84750ac2 0x7f41c282511212 0x74c0d6891d12ca) (w 0x2534482887f00aa 0x147c4b088e3120e 0x247447181d312ca 0x1d32022c1ad12c2)) (q (w 0x53c0a48abf192e 0x15820a7c94d04a2 0x89c14f41838302 0x11448381f50abe) (w 0x32042eb891683a7 0x7d425084d703a6 0x2584483894d008a 0x1f842b787f8808b))) (q (q (w 0x85613b816c83a7 0x126c16f816b09f1 0x94421f88f112ca 0x25340e9887b1912) (w 0x241c4a68917120e 0x13f423a821512c2 0x253448280450096 0x14d400e4045920e)) (q (w 0x14cc48b416b920e 0xfc483894d042f 0x19644d74045808a 0x87e0e9821b89ee) (w 0x8f648381f1129a 0x12ca126c4fd15e5 0x326c554429390ce 0xf2c21942e1920e)))) (q (q (q (w 0xd2c1c7843f0abe 0x321c48381f1029a 0x253414983150636 0x1b4c1708369120e) (w 0x130c0968917093a 0x11401b81f1047a 0x536483894d00fa 0x74c4d788f10301)) (q (w 0x8f6483894d10f6 0x5b412282030201 0x14e40ab801d053e 0x94448489171552) (w 0xc6c643823d0606 0x11401b83690526 0x534483894d00fa 0x40410b803e8203))) (q (q (w 0x406483894d068a 0x55c0718cc502d9 0x14e42478043003a 0x163401f8475122e) (w 0x6dc64085cd0a42 0x157410d81cd03d6 0x94448485670202 0x321c11e830303a6)) (q (w 0xdc1b482930636 0x241c4a6807d008a 0x321c11e830d029a 0xdc1b482930636) (w 0x25340a6807d008a 0x97435f40e3920e 0x10d456480a10452 0x14cc3bc8559088e))))))) (q (q (q (q (q (q (w 0xc5418d8539190e 0x174432785af0966 0x32040e681b70b96 0x265424d84f91126) (w 0x159c16382c912b6 0x1141a5804b006e 0x241c4a6814d00fa 0x10a2080c1fd01c6)) (q (w 0x60402184370736 0x6dc0e684f70a72 0x195432985930c5a 0x9442b3831b0966) (w 0x5b6483894d03a6 0x5b464388f10305 0x74c03e8045006e 0x4040a68907129a))) (q (q (w 0x5d407181fd1756 0x32f42b040e383fa 0x241c4a681d302a6 0x2b44643831b13c6) (w 0x21fc0e9807d132a 0x25340f58c8103ea 0x174430a8917120e 0xdc2b381cd036e)) (q (w 0x11409680e30986 0x406483894d029a 0x5b628282030429 0x2344256855d0a2a) (w 0x1e0c01f810106d2 0x6dc64085cb0cce 0xdc2b381cd03d6 0x944484807d0096)))) (q (q (q (w 0x53409680e30986 0x86c483894d008a 0x74c09680e30986 0xde0228907129a) (w 0x1eb2022c5730df1 0x1c02025c7b70ae6 0xa0401f4045808a 0x211c2b98b4e80fb)) (q (w 0xdc296827481c7 0x2ffc07980788203 0x6062238044829b 0xde01b81010ad9) (w 0x12ec25e831517d9 0x60e29c801c8203 0x7f62968b1504e9 0xcfc5db84871189))) (q (q (w 0x21ec26383d305a2 0x15b4265856103a6 0xd4a10bc03703fa 0x164c30981b70826) (w 0x7342b3866d0cd6 0x2584096899506d2 0x74c10b849b12ae 0x21ec08f856107a6)) (q (w 0x15b401b84c70996 0x5b4484422983fa 0x131c06b851504a2 0x7ac6408783007e) (w 0x241c62e887b023e 0x7f42b680370996 0x11b4080416d8452 0xda44b0812d02da))))) (q (q (q (q (w 0x85c24d899512ae 0x47c26381cd07a6 0x74c2b3887b0ac2 0x7f42b680370996) (w 0x35c13b819a8203 0x47c26381eb03e2 0x132c48381ad10f6 0x4b601b81fd0ada)) (q (w 0x11cc08f87831905 0x132c080812d08fe 0x241c01b81fd0ada 0x15b40f2821e806f) (w 0x241c2b38037012e 0x241407982148203 0x74c478812d990e 0x32045e081e516de))) (q (q (w 0xdc04b890709ae 0x5b6080856d0ace 0x25c4838bc10259 0x2af42b68567006e) (w 0x794151816d18ca 0x40426b8c81143e 0x159c01b8097120e 0x240c113855f0ada)) (q (w 0x241c08084d71902 0x15b42b38037012e 0x9445c08b64825b 0x241c2b38037012e) (w 0x32045e0812d04ee 0x241c0f28b6f023e 0x135c2b38037012e 0x245a080c56d0202)))) (q (q (q (w 0x17cc48d816b04d2 0x2dbc08f81010296 0x9442b681e51206 0x241c2b38037012e) (w 0x27dc52380e28203 0x159c01b809703ae 0x4b64838101129a 0x25c07985130095)) (q (w 0x241c4a68567006e 0xaf2096c12d0202 0x15744918a3709b6 0x25c128852d0aa6) (w 0x4044a68567006e 0x16fc04b416b920e 0x1dda0b6c567006e 0xfc0d382030b1e))) (q (q (w 0x11422388eb0ac2 0x99c023816d0096 0x75c59e810f048a 0x1e452380e30ba6) (w 0x27dc128812d06ba 0x25342b38037012e 0x2cf2022c9070202 0x159c01b809702d6)) (q (w 0x291c47d4047920e 0x404022894d13ee 0x241c2b38037012e 0x25340a64045808e) (w 0x7402589070202 0x241c080894d0a5e 0x14940c0855e808f 0x11c4838101129a)))))) (q (q (q (q (q (w 0x4044a689f701c6 0x159c01b8097120e 0x75c0c684d2808f 0xdc04b8045008e) (w 0x20b201bc9070ace 0x11601b885b13da 0x2dc40a382510f41 0x12e53a8b8c808f)) (q (w 0x18e03380630c81 0x10dc3098a1913c5 0x20ec01b856b190a 0x202c3958047009e) (w 0x12e02580630d7a 0x13c02283731075 0x12c53a880b008e 0x43c0f3832480f3))) (q (q (w 0x217c1b8883a81c7 0x11c027804501c6 0x1af453a804b1016 0xed444440e380f2) (w 0x15e40e28745138e 0xdac3098357004e 0x1142b585b106de 0x1d8442687f7009e)) (q (w 0x20b418d872b008e 0x202c53a885b0096 0x1e435e8063011a 0x9e41d803701c6) (w 0x90c12d82530db1 0x2ec3d086e3041e 0x252405b884f0192 0x9e40e1818b0e56)))) (q (q (q (w 0x9c036806f0c82 0x1cac22c85b0808b 0x13c023806b006e 0x1fc2013c027008a) (w 0x1166568711199e 0x11e08785d3156d 0x9da025c2110d95 0x4d42ee406381ae)) (q (w 0xd4a03cc1370272 0x16440140b79412 0x2fbc5b940598d6a 0x38e56a8b230252) (w 0x1b0463a840500f5 0x2e4c379805f0e56 0x40659b872a80f7 0x43c094812b00f5))) (q (q (w 0x1ee56a81f501c6 0xfa071c3a9007d 0x13f4294412d8a6e 0x5ae109803e829b) (w 0xfa0b6c4fd08e9 0xdc14d41818a1e 0x66e27e8218831b 0x119a0e9c03708d5)) (q (w 0xdc2a541fd806e 0x84601b854c841f 0xec2109c0370a91 0xeb401f421589fa) (w 0x866288803e842f 0x139a10fc50d007d 0xdc2724229806e 0x90e01b8468847b))))) (q (q (q (q (w 0x16c2129c4fd0a7d 0x269c01f425b806e 0x9d627e847284d3 0x2222140c0371285) (w 0xdc4f24293806e 0xaf601b89e68537 0x1652170c0370ced 0xdc44342ed806e)) (q (w 0xc3601b8a2c8607 0x1a32192c0370b6d 0xdc345432f806e 0xd1601b88a8867f) (w 0x271a1a6c0370ad5 0x27c401f4357806e 0xd7627e877886b7 0xaea1bac0371771))) (q (q (w 0xdc44542bb806e 0xe3e27e8998870b 0x16421d4c4fd1605 0x13f459443ad806e) (w 0xed62f3803e8763 0xfa0b8c4fd02e1 0xdc5fa43cb91d6 0xf7601b8460879f)) (q (w 0xfa1f1c0371835 0x13f445b43fb989a 0x104e01b8894880f 0x2b820c7c037031d) (w 0xdc46a443389fa 0x116601b857a889f 0xfa1ebc3d7007d 0xdc437420d841a)))) (q (q (q (w 0xdde01b837688b7 0x1cba22fc4fd0ed9 0x13f454f4461806e 0x25601b809488cf) (w 0x2faa234c03711e9 0xdc120446b806e 0x11ce01b87da8483 0x9621e1c4fd0785)) (q (w 0xdc5984259806e 0x11fe01b8ab488eb 0x2b22184c0370611 0x26cc01f448589fa) (w 0x122e3bf803e890f 0x2f7a246c03718f5 0xdc4cf449d806e 0x129e01b84be894b))) (q (q (w 0xfa201c0370805 0xdc042403f8776 0xbc601b82f0810b 0xeee27e80371219) (w 0xffa24bc4fd092d 0xdc3f743ff806e 0xdc27e8480895b 0x12de01b85028903)) (q (w 0x59a25ec03709e9 0xdc1474167806e 0xa3e27e88fe806f 0x1cb20b1c4fd02c5) (w 0xa0c65c44bf824a 0x134e53d8acc8507 0x118226cc0e31359 0x54c54c44db94d6))))))))) (q (q (q (q (q (q (q (q (w 0x207c1fb882c82a7 0x1e6c239878c89c3 0x1c74447822888e7 0xc5c11e44e58e4e) (w 0x13c49843178452 0x13ae21b829289cf 0x2a4a27ac2030535 0x51a27ec14713ee)) (q (w 0x120c13c4503803a 0x142e2b08a2913ee 0x1e7220fc2c7083d 0x140c666450d8d3a) (w 0x1b9c472832e8a07 0x4542758b548a1f 0x21f43c983ef0d8e 0xf1c44f821489d7))) (q (q (w 0xfbc1498437085e 0xf1e375887d0f26 0xa4c17a85790389 0x1e1c08d88830a23) (w 0x1e2439887950ed2 0x18dc3c986eb07de 0x14445a8451385da 0x144628780c1018e)) (q (w 0xf6c28987a1184e 0xd1406380c10c46 0x1cc43ca80430a1e 0x1c343c983ef0f12) (w 0x2a1462045138f22 0x46c08c87870d42 0xa4a28ec7930dd6 0x1bac1f7851d118e)))) (q (q (q (w 0x13ac386887d0f26 0x309c02144eb8e1a 0x111c1cf8791081e 0xa4c31181150d8e) (w 0x1e2c3cb8437068a 0x21f43c986eb07de 0x25e4181451d8e1a 0x147e1f782a1048a)) (q (w 0x148643e87a10f0e 0x296c292c5391295 0x162c3038603076e 0x1e742c287990b6a) (w 0x18dc3c487310f2a 0xce41a2862305da 0xbf41f787930526 0x18c4079843c8a53))) (q (q (w 0x1e541098517028a 0x19e43d087850e62 0xfbc44182930672 0x1c3408d82ed0c6e) (w 0x1924186443d8f26 0xfbc39887950b6a 0x14a426f82ed0cf2 0xce421e82fd0cf6)) (q (w 0x148408d88830526 0x1e543d082ed0c6e 0x1e4c1f787890e62 0x1474275870d10fa) (w 0x1b1c5438792887b 0x148652087928a3b 0x2a52294c1cd1149 0x29dc3c382a118be))))) (q (q (q (q (w 0x147437585210d42 0x14e433a451d821e 0x14ae45083248a43 0x14ce0908c490525) (w 0xa4a29ac7630f8d 0x1c14141853507ee 0x7340f681eb0242 0x10c32c8447086e)) (q (w 0x54447884d70456 0xad413445359266 0xda423242698a6a 0x2457681750a0e) (w 0x1fe4009800f0586 0x25fc19684cc8a0f 0x291428a8507003a 0x1fe43f082690086))) (q (q (w 0x8ac21b84470a6a 0x5d457d426989ae 0x135c1348560899b 0x2b4a134c4d706b6) (w 0x23c441983ad06d2 0x54421b84470de2 0x9a4203828309ae 0xe361c684fa8a0f)) (q (w 0x127c1c681210a0d 0x135c0a886f111e2 0x14b41348407088e 0x9a41d884d70ac2) (w 0x43c3a68ada8243 0x9a40f684cc84d3 0x253419642698762 0x127c1c644fb84d2)))) (q (q (q (w 0xe341cf8b00871b 0x2b6c1c6c4d702a2 0x9a44a684fb15de 0x331c3f4839e893f) (w 0xe7e58081510932 0x153c35780570e39 0x207c3f08835071a 0x3641a683ad0c26)) (q (w 0x10dc26b835b04ea 0xda4296817b0696 0xa0c24f8121073e 0x1f8206ccb01129a) (w 0x23940b1438d8526 0x1034021832f0526 0x3641f7838d0812 0xa0c58084370896))) (q (q (w 0x544115894d06b6 0x36624f812109ae 0x9640be41518762 0x10dc17686370f8e) (w 0x127c26b81510ac2 0x13320b1c22b0506 0x127c0b182490806 0x215c06c828302a2)) (q (w 0x53c0a8817501b2 0x53e162844c81b3 0xf4c0a78a5f01d1 0x7ac26b85610aba) (w 0x1f1a074c0d90242 0x53e14184610a66 0x5464408abb0e1d 0xbe0a4818b005d)))))) (q (q (q (q (q (w 0xec20b1c0d90df9 0x90a0b1c1630a5a 0x90a1c6c5f51196 0x14cc02142438c6e) (w 0xa0c11588f71266 0x13dc0f6843701d2 0x15741e9844d0686 0xd6c06c85610242)) (q (w 0x10a141c16309ae 0x7b41418933029e 0x11341a184f7039a 0x15741ad843707a6) (w 0x36407481630ac2 0x8ac26b8121093e 0x3a60f2811e81b3 0x48611b8ba50469))) (q (q (w 0x1f820a7ccd515b5 0x58e004800f09fe 0x1d2422d83571705 0x44c0878470846b) (w 0x7b60f6808a8507 0xc4412e82630021 0x11c44d243118026 0xa0e087828310ca)) (q (w 0xe2c16880411351 0x745f3434383ea 0x2bc18840d181a2 0xd0c21f86f701a2) (w 0x7d434140d18026 0x1bec0688bb48623 0x9a40878b850622 0x1b94141832d129a)))) (q (q (q (w 0x98c00640d18506 0xd6e153828384ba 0xd0c1ea802d0101 0xd6c31e80090076) (w 0x7d41888269176a 0xcb45c286fb129a 0x300a016c0d1021e 0x2060fa82a70f1e)) (q (w 0x5646b81190029 0x543c788cf000d 0x43c04080f90166 0xb4620844701a2) (w 0xa82040c94d04d2 0x9a408780810506 0x2b72040cc8f129a 0xa0e56d81130082))) (q (q (w 0xe54301845d0b11 0xdac30a862301e2 0x119418d8c0b046a 0xc2c5c181110e92) (w 0x4f41f7830f081e 0x1f2439c82f30226 0x26fa11ac11b0f7a 0xc4c01980db05c6)) (q (w 0x394019ca6309da 0x329c11a8bbd01da 0x25c14580b3162e 0x46c14181e703e6) (w 0x2f3c225813d086e 0x7b40688163088e 0xb456d81130082 0x2c2c5a740e5821e))))) (q (q (q (q (w 0x1040f68add03e6 0xe2c072810f0226 0x3440b182d115b6 0x20401684490896) (w 0x19cc28c830c8103 0xe5416086010c92 0x116c33c836b0736 0xc2c17684650e92)) (q (w 0x1c4c38f813d09be 0xfbc179871b0e3a 0x44c2078111061e 0xb446608447086e) (w 0xb422487150896 0xcc5ab40e58102 0x22c5928bbd01d6 0x44c1c5804101ca))) (q (q (w 0x1c74068810f15b6 0x112c040871505a2 0x2d12019c02d0892 0x1e3c277408b96ce) (w 0x9a4045835b054e 0x204019894d191e 0x21ec01680d1021e 0x89c2a9814c805b)) (q (w 0x43c15182a1146e 0x23ea019c02d0892 0x174c64580818f52 0x119449b408b821e) (w 0x1cac47d8c5f111e 0x2bd2068c26704c6 0xa8415180d100fa 0x10dc087803307f6)))) (q (q (q (w 0xb4128851d16e2 0x1f65a487228067 0x1c2c505814f0115 0x14c091408b821e) (w 0x13042d98c23030a 0x1c4c5b8846f0c86 0xc5423684ab0e0e 0xe6c60e84510852)) (q (w 0x10dc3878b7f0222 0xc942c9871b052a 0x19a41a2862d0c46 0x72029cb71065e) (w 0x1f4045805316fe 0x111c128851d0066 0x5e4112800c8067 0x2e42029c2a30542))) (q (q (w 0x14e4419408b888e 0xbec62840d1822a 0x44c22380d10daa 0x45462940d1976a) (w 0x44c068801d0116 0x1c72045cbb5088e 0x346089808b0066 0x22e068808b0dc9)) (q (w 0x5642c385eb04fd 0x1784101823b01de 0x121a068c105064a 0x5d43cc40e596b6) (w 0x14741b48384820b 0x1e62091c79307de 0xe6c52d41638a5a 0x1e343a7804303db))))))) (q (q (q (q (q (q (w 0x14e402141f38842 0x1e7211ac1ed044b 0x17e411a83710d1e 0x10dc3c48795038a) (w 0xa4c1c2832f11ca 0x8d628e83ef0f26 0xf041db8cd70619 0x1d142fc81f284d3)) (q (w 0x14e402182691462 0x48c43b88e50672 0xf44149832f070a 0x14743c4879507de) (w 0x5bc3c987970f16 0x1e420f9c7a109be 0x1a8420d8125078e 0x1e74375838506fa))) (q (q (w 0xfbc28e816f0f26 0x7142fc81ec84d3 0x1e243ca804304d2 0xde419788e50526) (w 0x5bc1f7851d070a 0x58c29c87930f3a 0x1a04568879084d3 0x14e42eb80430c9a)) (q (w 0xdec17a83b10d42 0x9a447281f305e6 0x1e34197838502c6 0x1e2c28e83ef02de) (w 0x29d457e41f38f26 0x24040a38c8d06fe 0x1e140b7834b0e1a 0x161431b8611051a)))) (q (q (q (w 0xfbc09e879d06e2 0x5bc3c986eb0a3a 0xbf433d42698f22 0xfa213fc4130606) (w 0xdcc3ce878d07a2 0x4a420d86a106fa 0x1e5c3c5851f024e 0x10dc09183850dd6)) (q (w 0x9a40b187a10526 0x48e28e83ef0f26 0x9fa141c51107b5 0xa0c021840b0ebe) (w 0x23943d0870d0246 0xcbc1c281630876 0xfbc3c882690526 0x14743c487310f2a))) (q (q (w 0x48e3c987970f16 0xa0420982fd1461 0x21dc3c487950ebe 0xa4c1c28339065e) (w 0x1e8428e83ef0f26 0xdcc0f9879884d3 0x9a409481f38d42 0x1e5c3c5840b087a)) (q (w 0x58c09184210dd6 0x14741f78793070a 0x9fe0b1843c84d3 0x106c13f812503e5) (w 0x14741c286eb04d2 0x58e0b1879307de 0x111c2b08a750cbd 0x1e14375813d1202))))) (q (q (q (q (w 0x48e0918163051a 0x244a0b1c7971251 0xb1c37581630896 0x112c34741638246) (w 0x48c11a879883e7 0x7cc3ce83790656 0x48c37581630f22 0xfbc19583850f26)) (q (w 0x7ce5fd87930a3a 0x112c2858127083d 0xa3443e8785028e 0x7ce0f981230dd6) (w 0xb1c20f852f0831 0x144a11ac1230596 0xe141b481230e12 0x1e4c1f781f30a3a))) (q (q (w 0x9a4208838084d3 0xdcc1be878d0f3a 0x1e5c28e83ef070a 0x7cc09182c70f26) (w 0x1bac11a81250d42 0x48c29c841684d3 0x23741b9878c84ff 0x10442898445070a)) (q (w 0x494350826904fe 0x1bac28e83ef046a 0x13ac0f981230f26 0x48e0b187910382) (w 0x3f4110809f0335 0x14343c9409f84ee 0x23a20b1c51d0f1a 0xfdc17c41c1852e)))) (q (q (q (w 0x13fc46b41f38492 0x9a656d8065046b 0xd1213fc3690451 0x12f43ea42838552) (w 0x49c07f428b8f8e 0xaa62fe8b84851b 0x13ba160c10f15d5 0x45436442c7802a)) (q (w 0x32b417842e38e1e 0x20ca187c7270e22 0x2d45f04311875a 0x214c0d7886a816b) (w 0x21ec63188d28627 0xc9402c8aa28657 0xb4643d82d080b3 0x32008c87b0021))) (q (q (w 0x21ec003400d90f6 0xd0e43d8a52800f 0x22121adc87b07a1 0x21ec555437b90f6) (w 0xe2e43d842c8703 0x234a1cac87b12c9 0x21ec485439f90f6 0xf1e43d84e2876f)) (q (w 0x24a21e8c87b0db1 0x21ec13943d390f6 0xf5643d8a0484e7 0x8321f4c87b147d) (w 0x21ec431420d90f6 0x55643d81548807 0xe0a182c87b0609 0x21ec44b438390f6)))))) (q (q (q (q (q (w 0xf0e43d83c28813 0x57a07bc87b01ed 0x21ec04e415f90f6 0x102e43d8772813b) (w 0x22aa206c87b1369 0x21ec544441190f6 0x106643d84f2882f 0x47a20dc87b17f1)) (q (w 0x21ec074411f90f6 0x14e43d805281d3 0x174c12f8265169d 0x134c4bb441f8542) (w 0x1274128879307f6 0x9443c98b7104ba 0x174c5a7425d883e 0x29ec150892104ba))) (q (q (w 0x20cc29c803084bb 0x1abc02885808063 0x1f7c3a586f90252 0x16bc3d6810f105e) (w 0x2e44604051868a 0x9443c9829500a2 0x1c74128879316e2 0x382018c25d0062)) (q (w 0x14619c80df0b46 0x11a205bc0b706a9 0x97636087190cea 0xeb439584370795) (w 0x1c6438e888f097a 0x2c1c4dd871c86ab 0x1da412e43cb8e32 0x1cac38e8355111e)))) (q (q (q (w 0x18dc38d86990796 0x5bc393825105da 0x2d9c040416f8696 0x1c3a040c12718c6) (w 0x22445d417382e6 0x8ce11984608113 0xcaa12ec0c90505 0xcae0f2834916ce)) (q (w 0x47a1a4c37b01f9 0xf2e124818d039a 0xa4415782ab04b9 0x97429c87d884bb) (w 0x38c278425d8e26 0x97612e87e68523 0x432155c43f0685 0x17dc450818d1372))) (q (q (w 0x97429d8788855f 0x5940cb425d8fce 0x75408b846082cb 0x65e66d8560822f) (w 0x200a1a1ca110421 0xe941c543fb982a 0xe2454d441f85a2 0x4040458292885b)) (q (w 0x52463f443d886e 0x10fe55683e08293 0x95e12e85e104ad 0x97421d843913dd) (w 0xb9c17080428873 0x74426442e785a6 0x201c14482f0888b 0x8cc3ca82868897))))) (q (q (q (q (w 0xf7402f81b9026a 0x9741a685cf064a 0x8ce12e89848373 0x16bc3ce876b0449) (w 0x91c11c444d868a 0x1d8c2c6844d0362 0x1e743ac8845065e 0x214c14a8cb510be)) (q (w 0x6c412b424784ba 0x96c192846100b6 0x43212bc0c9050a 0x2872142c25d14e2) (w 0xa0c1fa80f10046 0x9741cd850f04b6 0x11461288900889b 0x18a015c3930055))) (q (q (w 0x2cf414f892303ba 0x18e228813d14ea 0x248c147822709f9 0x4f412882790316) (w 0x1cdc2288a7500c6 0x18c499850280c7 0xfdc08e4063828e 0x51e0318324827b)) (q (w 0x14aa147c3f903a5 0x18c1c2432580c6 0xdbc4c281c488a3 0x18c12e83850526) (w 0x71417b816686df 0x59e12e806308c6 0xe1222dc25d0eb5 0xd3e031847f069e)))) (q (q (q (w 0x1b7c05d825b0b72 0x18c41b811b1032 0x11760538574870b 0xe4c56c852d0829) (w 0x117413b44639032 0x27041c3807088bb 0x11a6005800505be 0xe0423483d30e01)) (q (w 0x14221e9c0130856 0x173c3338947116a 0xf4c42c834d067e 0xe4c2158381009e) (w 0x1edc101808d0026 0x11a603180970d12 0x145418a898b0965 0xe4c23483090862))) (q (q (w 0x30fc1a686510aea 0x1a243db820310b2 0x13c2234c063012e 0xf4e2348a1507a6) (w 0xe02234c119106d 0x14ec429442b8856 0x74a24cc79d08e3 0x18dc41b82c1082a)) (q (w 0x118c1b2861d06d2 0x214c208852d05be 0xc8416884710f3a 0x1c9c05083a70756) (w 0x10c4009804f0856 0x1326009804f0856 0x189445082c10ed5 0xe9c429841108c6)))))))) (q (q (q (q (q (q (w 0x1c9c1d588190142 0x1264009842b0992 0x1324234825a8143 0x324050806b0d72) (w 0x206439384710f3a 0x2702050c0630756 0x20da160c417059a 0x14298853b031e)) (q (w 0x1e741e98852859b 0x15d44b380a1059a 0xc941a788bc8143 0x4543e882510f3a) (w 0x1b7c1c285b90176 0x20dc40c8727100e 0x161c2e2815a8177 0x18c1ee825b00ba))) (q (q (w 0x2c841f0415b84ba 0xb3603183450c46 0x178c16683f7049d 0x263c04b8159123e) (w 0x46c08c87d10d72 0x8ec380815b021e 0xcbc14d858d048a 0x20dc4038759011a)) (q (w 0x80c05080bb01ba 0x324344845d0f6e 0x18c12e87271032 0x14ec298818e811b) (w 0x1441b808d0f3a 0x2341d58574811b 0xd1430a80b6811b 0x18c0db40bb80c6)))) (q (q (q (w 0x6de03181ba81bb 0x4320c6c0630319 0x18c11b410d80c6 0x8de03182388377) (w 0x8ea11cc06309d1 0x18c12d423b80c6 0xb3612e89ca84b7 0xa6a149c0630525)) (q (w 0x18c15e429b80c6 0xbb603182ec857b 0x1a1a181c0630605 0x18c197432580c6) (w 0xcfe031833e865f 0xd321a2c0630689 0x18c1ab434d80c6 0xe1603187ec86af))) (q (q (w 0x1622000c25d0001 0x9743ab43ab84ba 0x97451843d380c6 0x117612e86008857) (w 0x180a231c25d0e89 0x9742bc446984ba 0x126612e857c88e3 0xaea04bc063012d)) (q (w 0x97453742bb84ba 0xeb603183ac8993 0x25020c4c0630311 0x18c58844cd84ba) (w 0x9b612e826c89a7 0x247a100c25d0401 0x97424a44e384ba 0x81e12e8206892b))))) (q (q (q (q (w 0x2e8a274c25d1845 0x18c20944eb80c6 0x13be031869c8827 0x15c217cc06305f1) (w 0x97414344f380c6 0x11960318464850f 0x23a230c06308c1 0x18c524408f84ba)) (q (w 0x256031809489ef 0x2da227dc25d12d9 0x2a3227ec25d00c6 0x18c12044ff84ba) (w 0x11d603184748483 0xc2223fc06308fd 0x18c01c430980c6 0x140e12e8be28073))) (q (q (w 0x1232251c25d0945 0x18c24e448d80c6 0x129e03184a6893b 0x216031825d0109) (w 0xeea178c06305e1 0x18c1ff43bb80c6 0x9740e743ff84ba 0x12060318480839f)) (q (w 0x71225bc063096d 0x18c06941c584ba 0xde031803681a7 0x12f20bbc06302ed) (w 0x18c14544bd80c6 0xc3e031830e8517 0x16226dc06309b5 0x18c0f9405980c6)))) (q (q (q (w 0xa0e031828283e7 0xc4227ac06309e9 0x18c4a3431180c6 0x11ce03184728a0f) (w 0x58a090c0630241 0x18c288416380c6 0x18c068450b84ba 0x97402840d184ba)) (q (w 0x976031835480a3 0xaba1aac0630795 0x18c08b42af80c6 0xf2e031843c822f) (w 0x112a21ec0630a1d 0x18c0dc444b80c6 0x91e03182468373 0x1132142c0630509))) (q (q (w 0xf5c04b406380c6 0x1136488809687af 0xe02286c06d0c69 0x1b6194800f00da) (w 0x13de027806509ed 0xe0600783290701 0x43c1c080650551 0x3de0c080f68553)) (q (w 0x14e41b083690621 0xaa41948431086e 0x1ad20c0c3a507d2 0x19427b829d0626) (w 0xca40c0843480cb 0x9cc56784f88303 0x268c0e68065072a 0x3c00181470b26)))))) (q (q (q (q (q (w 0xe04027806d012e 0x10d421883c90302 0x2c24281750652 0xe02032c3290302) (w 0x96a032c0651582 0x3dc032406d8192 0x6040058485086a 0x16a412140658652)) (q (w 0x3de160876b06d2 0x118a0c0c2050475 0xa04102824388e2 0x162c23442738376) (w 0xaa653a80968503 0xb0617a83391559 0x22f414782930046 0x16bc1768637022a))) (q (q (w 0xd1431180bd07c2 0x83c28081ba817b 0x10dc149420f8492 0xc460338a7c851f) (w 0xbfc00c843b011d 0x38406f81fd03a6 0x6ec2ef85a51196 0x23e05c81150eee)) (q (w 0x7f40e9801900a1 0x16bc46580e1117a 0x6605c81150b4a 0xf1405584710b35) (w 0x38406f801b0122 0x9cc103401b822a 0x74c010843b05fa 0x16a431f88bd03fa)))) (q (q (q (w 0x8dc00d85a10b4e 0x19fc2ef89450422 0x45405c808f0032 0x11c40e24019880a) (w 0x14653d80968037 0x12c36b81e318d9 0x123c2968c948097 0xcbc2c681c0811f)) (q (w 0x2ae06487148123 0x8ea06fc5e1028d 0x80c0ab80df0156 0x13b425d41bb827e) (w 0x23c24789590392 0x6ec15a82b30586 0x1ccc0ba813f0286 0xad4462408f91b2))) (q (q (w 0x2a0403941bb8286 0x23a415e897f0d9e 0x14b43fc820301be 0x1ac1c8836080e7) (w 0xb0c25480ab00e6 0x236416282b50566 0x3640d040738a5a 0x70c24780730376)) (q (w 0x4fc1598143011e 0xc7c0d140738456 0x23c0398524811f 0x1ce09f82b50286) (w 0x4fc039853b0f15 0x4cc13e407382ea 0x1ce039826b0bda 0x1822047c4270505))))) (q (q (q (w 0x27443ce407380e6 0x5e411388fa8157 0x4fe648815281bf 0xeb20a9c43709e5) (w 0x18541b58353066a 0xbdc00d4179868a 0x10941a883530046 0x126406741a181e2)) (q (w 0x68e1fe8292819f 0x8cc1b783fd08c5 0x6c0d184688377 0x51a00dc0f10756) (w 0x75c56d41a3850e 0x1acc04041c183b2 0xa8c0f181c1188a 0x1caa0e0c10f0f52))) (q (w 0x12320e1c6e3022a 0x94428e808b12f2 0x22e08a81c30202 0xa844d28c5f168d) (w 0x43c08a808b18b6 0x117 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218255339962374),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,5387097863744825597983),(12,20106601917395090568547027024315932697),(13,20106601917395091232701859726891409414),(14,14362878139),(19,1116995523670302840),(20,1121528812863611072),(21,4381532844222440022505737640083539),(22,16175046689),(23,8486344547104082747565),(24,128655813894240),(25,8154330161625876930590),(26,963884132261617799),(27,8117553744529989263415),(28,9150666037728257966112),(31,14295474290),(33,14362787926),(34,74962256118053583093760030),(35,6457139632101057110047),(36,72845455409661261185933454),(37,797233351512825880),(40,132504104468526),(41,869289296821133451),(44,8486430094597690875946),(49,2332717292293835943528368294846486),(50,14698537099),(54,391843406298734606),(57,94018043199622),(60,247723820377620494),(61,62266800968614704522321935),(62,933918),(64,869290945887281182),(65,113811735502881),(66,30225543778783187941187601),(68,842269341948059678),(69,869278297476046873),(70,131956093378672),(71,409875399880261654),(72,4243043903368260231190),(74,34458075469071241793814562),(75,1425454),(78,75264524556531128277156016),(79,8117409665628817825907),(80,1080984320984899696),(81,120960105144491),(84,824254950284402785),(85,8855274924974552252467),(88,99516541018259),(90,990909028963164313),(91,55497297290311987246705503494408912910),(93,2028466291749552971558727704526862),(94,2028481147332366490944535259242521),(103,25993897523210070901538822),(104,284745554025714821811631562783),(105,292766415130648598),(106,7932973744041330139274),(107,134702188298408),(108,16174653495),(110,1360113478899417102),(111,1103483625411018782),(113,120410953375858),(114,986406528108871734),(116,132506923311279),(117,7969808679346279465096),(123,2620635682578480379810423573958250192481542158),(125,8892371099300633370793),(129,8634125667475641458857),(130,12214747190),(132,130305953980587),(134,1288047087694561294),(136,14362001441),(137,12886147105),(139,508942495779119121),(142,12987052816778656350240),(143,16175161520),(144,11438305414780385902638),(145,119309226369078),(150,1499250),(153,80273610948643),(157,199018853261347),(158,12987052816778589241376),(159,1085477474379669661),(160,873796743799586950),(161,124804368777350),(162,26911473698),(163,432),(164,8671005642625155195053),(166,1117027411990839411),(167,12147884065),(168,93698613726890970654892070),(169,544986688108634168),(170,810744151738220686),(173,23877723936566657142669330),(174,161631833481222),(175,72844680538322124993282214),(177,1080977172481114166),(178,71032730817071915745009831),(179,960673812940915499691307376719),(181,7158178972145177116786),(182,15705333875),(183,4868318111418698498257422337179678),(184,9150666053125447975027),(185,136902150144030),(186,1892466),(187,826978101976098343806891646990),(188,436892599731879950),(189,136905372663886),(190,12214747222),(192,11437499269896189689875),(193,15503728827),(196,91284894117785883143168038),(198,1441187618644951072),(199,9150666050926625734753),(203,129757070557378),(205,819754100241612915),(206,70730646913613845308473515),(207,1053937981860438154),(208,55497297305169081365154438718316363807),(209,247607654672743911656362598414),(212,1080966727188471920),(213,8634008573885799587975),(218,11142342363015744405542),(219,1360112928808026126),(220,55009039670789640770813983),(221,1349331213576606419231832020547063060069867543),(222,13893132430),(224,869290945618386977),(226,14315123814493904920648),(227,8597218666330316988586),(231,1072086299564918101250582765585),(246,846849518568659713212377841736),(249,36574175444400187866800160),(252,2039922),(253,8855504605810728960144),(254,1585320401323098144),(256,450392402021474310),(260,1062978718568669323),(262,102816082624626),(263,7626953570371634206016490975977494),(264,1693419987324829752),(265,1693419988130267224),(266,963886882650996851),(267,120410684416114),(268,14161436786),(269,132506990428336),(270,1085489020795371696),(271,134704335839346),(274,15503638614),(276,1657386792527724592),(279,14697603155),(280,15436611617),(281,1751930493898842135),(282,864771402066083873),(283,1396146674501730326),(284,1020099166546597742856454406176),(285,1396146124410372118),(286,1657386792527921200),(287,3408064),(288,58830449360938),(289,30226244885683268952932358),(291,614090801749844775826272550943),(294,136355281010803),(296,1581239),(297,1117019165787865203),(298,1540347076943732806),(299,2312410116030310727779912348074015),(300,12987052816778924843040),(301,17594266599438),(302,8855401004873329934366),(304,9187537022176158195865),(308,7637816817918155997217),(310,14942074387581001416719),(314,15436898419),(317,8486434621845811880075),(318,6711361570),(319,1657439569421631536),(320,450406147326279714),(321,47834259308566),(322,1002817873374779577945752330262),(323,8782530966035846037480816169443342),(324,9150512907648506642489),(325,9150449799522517778464),(326,120959232352409),(327,121502545149984),(328,1058466323385409650),(329,53332488683552),(332,916177787583101432530488442964),(333,30790016974870),(334,1080943078694838302),(340,15772114990),(341,9187464954137431048386),(342,16617195862012337906097615151594356742),(343,1072108970650359255324858507286),(344,477435988608696326),(347,936862535705043083),(349,19109802615014329022975860717952188448),(350,544983387359035417),(351,684579581168181272),(352,30226576958606743401938950),(355,657604719695413281),(358,54978467217414),(359,120410953392322),(360,116561924391106),(364,1468216364308684806),(365,1468220762355195910),(368,396364600662482975),(369,837753100084658209),(370,8560329705973458714759),(371,69823103931107737904537631),(374,413),(375,72846304045474638944657577),(376,508942495779250208),(380,36574175444400737622622240),(381,7121285469147303763992),(385,66528238829624),(386,995414828620832910),(387,1053970420540760265),(388,63779392602162),(389,1085487371528036553),(390,113652309244507547402698824),(391,74962256118053576584200222),(392,1085463728604979335),(395,13577344132335169568802),(398,1486237360290627659),(401,1085496717980852429),(402,508960090381549647),(405,1085473624813707417),(406,12886179873),(407,420),(408,1053955576194228362),(409,1630431714076123171),(413,15200626076826045120544),(414,8634058125027579117706),(415,416),(417,113643491660292521743286306),(418,428),(419,5030634339232965133009376467329192),(420,8080574730873624305812),(422,424),(423,29319698144468330805903375),(426,96722957958226299228446752),(427,481935743771099215),(429,1085496717376848066),(430,579422437386274564424498511987),(442,3383355),(443,12986944727088460570656),(445,995415927595483293),(447,7600878292668978028559),(449,954878033860771985),(450,596758433233301074223644999712),(453,986403780672684226),(454,1445708812874547232),(455,1117027413601452147),(458,1085484072456282306),(463,810744701695393960),(464,12470404365078758055954),(465,12470525977662262501394),(468,842274847358861427),(469,224852409729030),(470,53332488618016),(471,106115020038177),(472,136355616497779),(474,102816619511922),(475,842273747646120104),(477,8486484122404553154610),(478,9150512881256066441231),(481,72542670462361750723715187),(483,8892393620046676730001),(485,1117014213824094238),(487,206716307021912),(488,98967590625448),(489,123623216985037856403873806),(490,1058466322848481478),(491,873801141040594990),(493,103371201177185291808202822),(494,355810211233259542),(495,1540279456911474758),(496,1540279456911474710),(497,871584748658467005220858331168),(498,1540278906820018198),(509,126457662005263),(511,123314123386406114666217497),(513,1085473625149415595),(515,132504104575091),(516,8892389109850986635458),(517,8892375600152152965314),(518,1085466478256726191),(520,69823546711526053099217038),(521,66527433523256),(522,1117024663345430617),(523,1058466322848432270),(524,8670987648569691291822),(525,106114885968032),(526,120410886070429),(527,8080642290368411926722),(532,1558296054712647754),(533,3689767698990916796488),(534,1085485721588998279),(537,74962293205220706565341299),(540,35365286531790004430790728),(542,517963990832963606),(543,56826525291048965618868181507036594182),(545,16175030477),(546,4021732517377779032098),(549,5030631855191235327246594361122848),(550,12550496302),(551,29319845736440270149992480),(552,53332220182560),(553,12987052816778052313120),(554,235301998436383),(555,199018785882147),(556,1117019163707097185),(557,247614305093061503704348508178),(558,1824012830304206920),(559,70730241085243671257890931),(560,35737886392352),(562,544988887400505424),(563,1103481976277581939),(564,1837523629186318408),(565,7140022254965532469084536254709792),(567,23757406307),(568,213857293451270),(569,70729761325728686972256298),(570,8080110801832988901398),(575,48384350666774),(576,65894352893423178737778710),(577,130304208887976),(578,986405979695497331),(579,120960977657970),(580,8892380109248801398926),(581,14765432946),(586,490950639741468744),(587,1666451723256750181),(588,216056316706822),(590,1116992773347344434),(591,16174653473),(592,1085497266461343889),(593,4169414573953047470114),(594,13577794536283472535632),(595,792356587177400500631468638240),(598,13577312604387119996975),(602,284756435391235138336973930502),(603,515045622238861879591110434838),(606,544988887064903712),(607,990909026547212433),(611,16376537323),(612,1842004685469507590),(614,54977863237638),(615,1085496717980688557),(617,544988887400448032),(620,8634062633025789837426),(621,9150404799259365212192),(622,1080994218401956012),(624,1117012560395837527),(625,1751932692922097670),(626,13577884581332884258846),(627,113812741693455),(628,1824007880823816198),(629,91277588972940015912173602),(631,508960090113040416),(632,129207314825423),(633,990858444381102136),(634,517946396499173398),(637,450392400612024326),(638,247611886540355916105133588511),(639,15052993577442018517068),(641,450407795184123927),(643,11142315338119445266446),(645,164715775270654772721044123433512034631711),(646,72543186917134474973069424),(652,204517015437396),(653,111830066050903126927884322),(654,12214255649),(656,127005808066583),(657,16711901397),(658,15503671382),(660,11142630616482445647886),(675,11437526296992653131814),(689,1117022464725639347),(692,873801144329126022),(699,1035928528602734689),(703,1085494517279621265),(704,26039058466),(709,27448344610),(710,3449143),(713,3547439),(718,3186967),(725,61579698249762),(727,3514655),(730,26374602786),(733,3187043),(734,27112800290),(736,3186983),(739,20066369570),(743,3481903),(745,106114617548960),(747,1085494517682217105),(752,3547447),(763,3547457),(764,3187015),(766,14698152093),(767,3318087),(770,3318099),(775,129207382007947),(778,3514703),(783,1080994218401956011),(784,767614100285683728870908674079),(785,3514711),(788,3383643),(789,132506990485703),(790,3514715),(791,14698496093),(794,1080944184179867760),(797,869293694867210286),(806,819754099772031030),(807,3416427),(808,3481963),(813,1053941280395296874),(816,981886985562406943),(817,1117010367815032890),(818,1053959970750283865),(819,3416435),(820,3449203),(826,117659959230487),(832,12618090910408166268998),(834,14765695187),(839,16175038669),(865,810742502202212376),(866,106115221397649),(870,27112939559),(873,1085494517749383337),(883,12618090910408166268950),(890,128657693302890),(900,8486488679886492393677),(912,579418808948415062281202778248),(921,819735405792378934),(925,10537304097),(932,113262583201825),(945,544971292731113504),(948,136902150955161),(949,10551929453568162258958),(951,12322934001327489499150),(957,12987016787981636984849),(980,869290946692645017),(984,837768498281513018),(1010,9150449853955188408377),(1013,120958292951208),(1074,132504104468625),(1076,1058466322848489614),(1077,11142342353119804121105),(1078,126458468450335),(1080,15436824762),(1081,1035947225669755014),(1082,783720353071489158),(1083,3449209),(1084,124806650757288),(1088,11437373169657520111647),(1094,1080990364070584401),(1095,1080943081916342302),(1100,129205167079599),(1101,15839617219),(1103,990879889489076371),(1104,3547423),(1105,203417369329699),(1106,11142315338119512449038),(1110,8633913992243559088167),(1113,12987016787981905428497),(1116,91280762353385084899541006),(1121,132506923630800),(1122,132506923581642),(1124,15436849371),(1125,3514721),(1126,2892097),(1131,80273610948704),(1135,14698537165),(1136,3383607),(1138,3449175),(1140,11437499272096421175318),(1145,1117010367546597430),(1147,1116998272918749241),(1148,869297544836251801),(1149,98967590600734),(1162,14698561693),(1164,4464621008333423632416),(1169,134156526633132),(1170,1040445877024571527),(1171,1116994424628682904),(1173,12550856851),(1174,968387732895285383),(1175,1794243),(1177,1761394),(1178,14362230870),(1180,12550873269),(1186,13872496542762679066649),(1189,14362820694),(1190,16712081601),(1191,9150639008432972570679),(1198,1116976274834137143),(1203,14161502355),(1204,1058466322848465038),(1205,2039838),(1207,1085494517749522601),(1208,132506923581610),(1210,14764908653),(1212,1802357),(1213,134156593750236),(1214,864791192133902366),(1216,72543482209186732198461582),(1217,14765433011),(1221,16376365165),(1222,14765744211),(1224,1085481323139809415),(1225,932341891634372743),(1229,126455918198952),(1234,10201727009),(1237,1085485721589465289),(1238,1053962723422486666),(1243,106115221422129),(1248,1058466322915647686),(1249,6715263390866586460175),(1252,708167596529302768272017711126),(1255,129207314800733),(1259,132502963167313),(1261,13577312604388730871887),(1262,11437373169657520209951),(1264,1998941),(1269,106114684551225),(1273,12987016787981905813536),(1276,13651581526867331268658),(1278,96718234826095207838384153),(1279,12953321529),(1281,106113609965617),(1285,106114617442449),(1286,100957333602311148436799560),(1287,1666452823103922226),(1290,129207382008015),(1291,14698619093),(1293,1085481323139833991),(1296,1121502422302400566),(1297,1933405),(1298,1504253408134668358),(1299,12618090908207934595091),(1300,16711909557),(1301,134703127896224),(1303,215507366371334),(1306,16175161564),(1308,893021),(1310,16175161437),(1317,869297543158374545),(1319,112443752355270242096283730),(1320,16712040629),(1322,569517707961641409315949715604),(1323,120410080764051),(1324,120410617675809),(1325,103375185250551454533009480),(1328,16175161461),(1329,15839207605),(1330,6643924998),(1331,1117024664621220017),(1340,1040428282691068039),(1341,132504104591520),(1342,1085463728604979342),(1343,71032730812578761746538634),(1344,106114214731921),(1345,106115020095641),(1346,106114483224721),(1349,932341891634348177),(1352,70730204160208885702017159),(1354,869296444452053046),(1357,968388282986668167),(1362,14832853088),(1363,873796744135131270),(1366,30226576958603994689978374),(1369,14698127477),(1371,864774695634083871),(1373,11437499272096421175334),(1378,14698496157),(1384,1085487920142893237),(1386,113259361722383),(1388,12617969311018801094687),(1389,12886081569),(1393,927847080649941007),(1396,9150638961153368858711),(1400,132504104591417),(1404,1116978479696191577),(1412,14631010363),(1413,99516541018265),(1415,792729753027223687),(1421,1085496717980590253),(1422,98967590600860),(1423,927827294809759825),(1429,1085497268072161425),(1436,136354274697336),(1437,136347495440417),(1439,96768768434215),(1440,100611824230430),(1441,106113677860894),(1442,1085473625149415454),(1443,1121502422503882782),(1444,15503081502),(1446,8634058125027780444298),(1447,98967590600800),(1449,12550840467),(1452,927841582420713487),(1453,121510733201462),(1454,70729023428980979902038154),(1455,990891434562527385),(1459,106115020071065),(1468,19797934114),(1471,1761310),(1474,10470162465),(1475,13356433621687508754474),(1477,792713258540793937),(1479,873801144329429126),(1480,119859250462751),(1485,846816881224440323224990384150),(1486,594274090083935937877033230478),(1487,1085496716772778129),(1491,120956816400529),(1492,13960339651),(1494,114363102445583),(1496,8671010166567827783815),(1497,65289410679054060817121415),(1498,10470228001),(1501,13356510183438378950698),(1503,1116992773615525945),(1504,1085473625216540847),(1506,932341891634348167),(1509,1121528812259319953),(1511,119859653066785),(1514,1765453939715137542),(1518,9150404794861318774800),(1522,119859250954271),(1524,119859653853248),(1528,1523770),(1529,132506923524253),(1534,1468222412025290758),(1538,986405427121201305),(1539,1117012562408857631),(1540,16107659376),(1541,28724166703),(1542,12482994207),(1543,128655746220065),(1545,113643491624268673533354039),(1547,74960116241692341310070841),(1548,15839486109),(1550,111829881506892948957519927),(1552,129205704016046),(1554,981890284365807647),(1557,8855419053355559501905),(1558,12952477729),(1559,119860593377358),(1564,134156526633141),(1565,106115422724249),(1566,106114684493969),(1569,1080963428250927248),(1571,927843781712404495),(1573,1117012566838542367),(1582,1085496718316282025),(1583,106114483200145),(1584,1080983769819512863),(1585,869290946961055897),(1588,810742502202146832),(1594,1080977166776803358),(1595,132504104444049),(1596,8892389113697733558444),(1598,1053944574500364319),(1605,106114617376801),(1606,106114617417873),(1608,121509458231453),(1609,105565598990369),(1612,7158178969948368552070),(1619,136352327729185),(1622,1116998272918429726),(1626,9150666030035837517881),(1631,15827824379233628250182),(1632,983070),(1637,12323415953557894586382),(1640,12953452577),(1641,869294244153655329),(1644,126456051720215),(1645,121510733349058),(1646,8855365002463449587776),(1647,12618608874393092939858)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40604582bf0d81 0x1b0408082fb05c5 0x11f42c0408b8116 0x4dc101850508e2) (w 0x70e27a89328203 0x235a029c05301f1 0x7bc5a780530162 0xea4362405383d2)) (q (w 0x14c499800504a2 0x30b40e187ac80a7 0x334438e80b900a6 0x1b5c128851d021e) (w 0x14e4d28bb50116 0x30f4029408b9502 0x14c0878a4a8163 0x346068893281f3))) (q (q (w 0x94428e81c3852a 0x4400681330f62 0x3e458588fb000e 0x7a4045810f00a6) (w 0x22e05881e3012e 0x2a0458e810f1509 0x14c1d7808b00a6 0x2c60298cd30117)) (q (w 0x3e6045873b1709 0x2d146348119169d 0xb1a099c1f103d6 0x98c003c007001a) (w 0x4cc087849f054e 0x14c07c80ad0162 0x70a006c08b170a 0x30ec38e87ad0e96)))) (q (q (q (w 0x94428e8053170a 0x2c4087863b0116 0x1a6c06886a28163 0x94428e82950232) (w 0x2c40e080971876 0x346029808b170a 0x7ec06880330ac1 0x43c15082a304c6)) (q (w 0x2e1405881c1001a 0x8c2006c0530116 0xa02006c00d0a72 0x227c11a40538a2e) (w 0x2c60f380968117 0x196a068c1d10345 0x1b7462f8b671502 0x1bfc08c81150d6e))) (q (q (w 0x205a07ccc0f0e4a 0x68e29c852d15d2 0x6ea0e0c53910a1 0x70400e41c386ee) (w 0x706413872518fa 0x70437a828d0dfd 0x13c456823a8383 0x74e0a3825b0bc2)) (q (w 0x76622889d70825 0x71c08183470339 0x2f605e82e08207 0x1c920cec0f30031) (w 0x1e6c4208755017a 0x199412888170dba 0x10aa05ec1c10a5e 0x251417f83390782))))) (q (q (q (q (w 0x19e4070811d03fa 0x101412585a10c6e 0x3e4420842105da 0x70436e80bd10b6) (w 0x10e208ec2510f36 0x2514108830109ea 0x18dc33c80e103fa 0x47441382ed0b42)) (q (w 0x1e6c12580f91082 0x2f442d840504a2 0xa6a070c1c10dba 0x3843da827703fe) (w 0x1b7405e885b0496 0x2f6128879b0382 0x1e6c05e80b90e49 0x2f60e086dd04a2))) (q (q (w 0x191421d846f0531 0x16f42c5860508ba 0x3e60d1885081c3 0x25a08ec2030475) (w 0x226404b418b8316 0x706373882c8347 0x96a0a9c1530525 0xda41c241c7869e)) (q (w 0x7ae106809683d3 0x1634472820f07c1 0x142c65f41f190ee 0xce421f41fb88aa) (w 0xa4c31182f50046 0x207c1a2847f04b6 0x10f43a388210902 0x20043a082c083fb)))) (q (q (q (w 0x8c0e3829308a2 0xd1431183e104b6 0x71c419402388fe 0x17e40e241c79006) (w 0x188c34082f503da 0x7b61a2829308a2 0x8ec103c499145d 0x9440eb8148841b)) (q (w 0x1784101820c8293 0x7c40e0420d828e 0x23945cd81c191ca 0x8460798bce841f) (w 0x215a08ec0c90239 0x214c277822787ee 0x9ce27e879884c7 0x1302146c4fd0f25))) (q (q (w 0x4e00982b500e6 0x1cac65682f90e4d 0x76c01740738e22 0x209466c8062805f) (w 0x214a0edc7230ea2 0x1b3214cc80309de 0x7ec41442a788ba 0x2092159c7d10eb2)) (q (w 0xde422842b583da 0xb0624c8bd4857f 0xb0e09b8135036d 0x198406480631721) (w 0xe6c19f86671146 0x23cc0b140638086 0x1e008800682c7 0x8a2008c2111925)))))) (q (q (q (q (q (w 0x32408242119472 0x89e11381c6820b 0x2132114cb790241 0x29f41de42c5879e) (w 0x52c0fb42c7809e 0x47c26383c7071e 0x7de3fc84cb0762 0x96c1fe805d0485)) (q (w 0x114c0e681bb03b2 0x1cd43f287bb08c2 0x3c433083770f5e 0x232c5c88c2501e6) (w 0x1e420ddc53b068a 0x20843d587c509fa 0x4429d81bb0e8e 0x324499894a8023))) (q (q (w 0xec05280da8377 0x18a01dc0ed01ce 0x4629d80110a72 0x702052ca230575) (w 0xd5406485f10cc6 0x252c3d187bb0f0a 0x46008817481b7 0xd0a073c1e10da5)) (q (w 0x1384609813d05fa 0x20b41248747103e 0x177c47088cb0cf2 0x137c29c894b13ba) (w 0x80c3e2882d0492 0x443d5853b0f22 0x46c5c8401182ea 0x46612801101db)))) (q (q (q (w 0x14920e0c2330b01 0x20a440f879103e6 0x4429d8c0d105a 0x7541be82388023) (w 0x7ce29c866283ab 0x1eb211cc3f70a49 0x90e3dd87e505f2 0x3b400842bb83e6)) (q (w 0x11ec11e4011984a 0x61c27542f588f2 0xbee037850c85f3 0x65e2658b2b032d) (w 0xd5217fcb391469 0x111c3758b1f071a 0xbfc2658561086e 0xbfc5f986f885ff))) (q (q (w 0x65a17fc0110a76 0x65e00882ff125e 0x12544ed854301c1 0x10041fe865d0cce) (w 0xbb411f84d3097a 0x1eec39a87af0486 0x12ac29d87ad06e2 0x3860cb87b70f4e)) (q (w 0x21343b084fd0f41 0x1424333833e8487 0x5c264864508de 0x111c30783930c6a) (w 0x1d642558701122a 0x23600880ab011a 0x181c01b87310b69 0x5e4512805d05b6))))) (q (q (q (q (w 0x276c23c85430856 0x10dc32e8615092a 0xd1425e840107fa 0xdc427783ad06ea) (w 0x108429d8243011a 0x3840cb80110956 0x34402d84fa806f 0x176c33389f8811b)) (q (w 0x16ec2e0846f0242 0x80c3798581088e 0x23429d878d0512 0xdc40388010e82) (w 0x3840cb80110956 0x1ffc29d828c806f 0x38401b874b105e 0x336c50a403782ea))) (q (q (w 0x13c1c980f6811b 0x1c141bd8869086a 0x285421b85391296 0xc9c3fc87a11076) (w 0x38606481f08157 0xfdc12c863916b6 0x285421b85391296 0x3dc5528a1481ef)) (q (w 0x4401b853b0156 0x324011403782ea 0x1e1c29c894b07ee 0xdc3e387d50a76) (w 0xfdc1478a148047 0x1f1c3ea85391296 0x8e01b80110046 0xde40582430f75)))) (q (q (q (w 0x13d2055c4470659 0x147407bc8f70192 0x324c088853b0243 0x8c0cbc11b001a) (w 0x90e1bd8a1483e3 0xa3616f838706c1 0x5d2121c3270486 0x2fcc37741f183e2)) (q (w 0x332a147c01103e2 0x1f041a2861515c6 0xb5c1ce820c85b7 0x147406482e115b2) (w 0xd1431182db0a76 0x1f04223828f19ba 0x1bbc3d187390022 0x3408887c707ee))) (q (q (w 0x90c01181f10faa 0x7c437787bf0022 0x8e0ba802315b6 0x10dc3d681f30525) (w 0x1be412c870483e3 0x14e44a583750c6e 0x44223843703e2 0xd720f8c0110156)) (q (w 0x110c21786850a72 0xd72121c0230022 0x7c4121428f8d0a 0x1a8c5d386ec8487) (w 0x1eb43db846b03aa 0xb6e17686370f4e 0x32d406980c509f5 0xbfe3ac88450f3a))))))) (q (q (q (q (q (q (w 0xc0623c847b13b5 0xc4e17f823909dd 0x112c18fc2030451 0x20043a082890f1a) (w 0xc4e197858d0626 0x1e4c47b8919063d 0xbfc189874b105e 0xcbc2c6803705b6)) (q (w 0xde0f882430a76 0x3464981210221 0xde0cb80368243 0x10dc0cbc2590a49) (w 0xe4c1fb8ad883e3 0x90e29c842f1296 0xd14311801103e2 0xbb431b853b0f0e))) (q (q (w 0x7c601b87c70faa 0x188c56c839314b1 0xb6e0068111068a 0xfdc16d853b0a39) (w 0x1f1c0f8800d0222 0xde00880370faa 0x1dac0f8c02109f5 0x163429c894b023a)) (q (w 0x1e841a2832f0b5e 0x21343b087bb0a76 0x11442d5841285b7 0x1cd43d681f30fca) (w 0x4fc179830c85ff 0x1bac60b85150c92 0x137c1d8855f0b6a 0x39c179c731058a)))) (q (q (q (w 0x13cc5d482ed0cf2 0x1a842eb82f281cf 0x13cc0738097039e 0x18dc12c8437028e) (w 0x2ea41768679058a 0x38439884bd06d2 0xcbc29c894b07ee 0x39c07b879281cf)) (q (w 0x14ec17f85391296 0x39e01b84df05b6 0x10ac169839707bd 0xda41bc82c506ca) (w 0x12f412c83f70676 0x188c17686790c6e 0xaec3db40f7868a 0xfd416c83e48577))) (q (q (w 0x245423a860b0726 0x4743b580210992 0x20ec3d087050192 0xd1431185af0ec2) (w 0x128a16cc32f0b1a 0xb1420882db8766 0x2ea4176867907ee 0x25a179c4bd06d2)) (q (w 0xbcc027806b01a2 0x1cc43ce81d50d42 0xcbc1fb82c501c2 0x2772070c2ed0cf2) (w 0x3843c988f70406 0x163429d82bb05b2 0x39c29c894b065e 0x38601b834b0022))))) (q (q (q (q (w 0x48405580830115 0x43c089832d0236 0x4401b806501c2 0xda41738bac8117) (w 0x252c14583f70ed6 0xdc0a388a10a72 0x22c3c387c70faa 0x124455982128157)) (q (w 0x4741968157091e 0x14ec3c380ab05ce 0xbb41fb85e10cf2 0x1f1c29c894b028e) (w 0xdc04587a30faa 0x5d4011801102da 0xde21b84868023 0x1d62045c0c50219))) (q (q (w 0x11d2055c135036a 0x3864a583f70192 0x1042073c05f01a1 0x3cc412410d80d6) (w 0x443d980110243 0xaee00886fc8517 0xa3a16cc28b17e6 0xaec223842f0a7a)) (q (w 0x1e64145844305b2 0x19a4507428f8022 0x2fc410188c9065e 0xa3e008828f0516) (w 0x198c1cd8a3d089d 0x1eac18a853d1296 0x1eb413a88c5064e 0x2cc01584288577)))) (q (q (q (w 0x55406a8a3d14c6 0x7840f381bf0d92 0x18a45f2811f0032 0x1f9406d83550bde) (w 0x1eec3d682bb0f0a 0x25c43d587af0e6a 0xc5421982091636 0xc8c265889b06b6)) (q (w 0x4413a88c5064e 0x23141938121051e 0x66147801104ea 0x215a015c9ab083d) (w 0x26341ef40b38022 0x252c66d82d307ee 0x10b40348a1b06ca 0x25c04286b70712))) (q (q (w 0x21043aa85770356 0xd14311892f0f36 0x48629e879881b7 0xb1423a80c709f5) (w 0x115c090894b07ee 0x36e06d82ed0cf2 0xac4a5862f04b1 0x24bc22180db062a)) (q (w 0x12ba06dc2ed0c6e 0x130c015831514ca 0x86c07c80bf1296 0x54c06989dd004a) (w 0x1d8c1248547039a 0x163432780db0406 0x110c008832f047e 0x2fc414580b3125e)))))) (q (q (q (q (q (w 0x44419828f0032 0x13bc3a081fa8033 0x12f41fb8c2b0566 0xcbc334894b092e) (w 0x4400c8c4b0242 0x138c18085808057 0x4d40128c2f18c2 0x301c124854701a6)) (q (w 0x197400c802b0406 0x2e44197858d05da 0x125c1fb82b48057 0xcbc334853d1296) (w 0x20842c040b38696 0x9406dc0f309c6 0x9242a380d3026a 0x312c05986610406))) (q (q (w 0x2e44008832f0b1a 0x1eca015cbf10056 0x98c4a540b38022 0x9ca090c53d1006) (w 0x484401883d0ea2 0x48600880b30032 0xb4c4a5841504a9 0x21a44b4892d0716)) (q (w 0x19405082fb0c6a 0x1ac20b40a1864e 0x106405081d50d6a 0xdd41a286230242) (w 0x215c49782750166 0x20cc00880190056 0x31406d402b8022 0x36e29e845e8143)))) (q (q (q (w 0x214441e875105f1 0x25c059885303a2 0x164c115818f0356 0x8a2059c011028e) (w 0x1e6410182491232 0x1634429883d0ea2 0x1ecc42b8155865e 0x6401581210166)) (q (w 0x6600888330022 0x64015c0110f99 0xdc40d089f28033 0x92405080d28167) (w 0x1982050c0f30e8e 0x3cc41680a1025a 0x198a050c01917e2 0x4b43f281531266))) (q (q (w 0x4863d687bb0032 0x324063873109f5 0x252c1fb8475058a 0xbb433c812d1266) (w 0x6ae48a86f88343 0x23dc3c980c901a5 0x6ac071894b025a 0x48442b80190342)) (q (w 0x1bb2050c0110142 0x27ca069c393122a 0x273c12c4037806e 0x19e033809681c7) (w 0x1e1a090c0a11849 0xfdc23a80c9025a 0x4843ea89331296 0x2843e380a10032))))) (q (q (q (q (w 0x3fa050c0ed0033 0x46c196810f154a 0x6601580190142 0xb0c143402b8a5a) (w 0x17404540a18b26 0x3b629880188117 0x47a08dc02b10d9 0x4864b88c79034a)) (q (w 0x96a0aec15d0a0d 0x5de1a2861502ee 0x19bc1c983f1149d 0x42c2718915038e) (w 0x19a43a087a70de6 0x3bc0ad41a1865e 0xcbc2c680c9023a 0x69629182d082b7))) (q (q (w 0x6820d5c52f0031 0x4d4010815b14ca 0x1e643b5811d01de 0x16340d5894b0f66) (w 0xac1a2832f0b5e 0x3b408d80190a82 0x3b601880968057 0x3bc3a380210419)) (q (w 0x96c07989c90476 0xcbc2c683450b5e 0x2a0c1cf411b8406 0x4ac3d485d303c6) (w 0x686064852482b7 0x6a08dc1750236 0x1e9c22983770116 0x1cd43dd87ad0f56)))) (q (q (q (w 0x16bc296811b0f5e 0x198417683450c6e 0x4d4106401b84a2 0x163402e80ef0476) (w 0x80c197825b07ba 0x92c0ad86c88117 0x78c0e48157046e 0x13c02b80970d46)) (q (w 0xcbc12d83dd0b1a 0x15e0d0808b0f76 0x111c2af8b5f0299 0x1b4437982cf024e) (w 0x6c06480b91296 0x8ea045c0570fae 0x1634045825b03e2 0x1e9c3a08203065e))) (q (q (w 0x11d202bc0571002 0x15c0ba408b87ee 0xf3401d40578a5a 0x4ac1ae842f152a) (w 0x1a843478407173e 0x9641b48373086e 0x252c0b18675097a 0x18dc091801b0a72)) (q (w 0x1e843c6879305da 0x1baa00dc05704a2 0x96c04b837f191a 0x15c3c6801b07ba) (w 0x6e0ba852d04a2 0x252c5c883f703f9 0xee0d08c4b0a72 0x15e12d84e708a1)))))))) (q (q (q (q (q (q (q (w 0x13c0de84170061 0xb9c02b411b84b6 0x74c10181f30257 0x96c02781bd082e) (w 0x6c128811b00ca 0x2d208dc1a10076 0x104424e86f90882 0x9443d686af0406)) (q (w 0x96c0278055037a 0x25c0d0803b0036 0x1794127403b8236 0x23a4077876104da) (w 0x252c33183f707f2 0xcbc12d858d0256 0x14e400d8251052a 0xec08d80970342))) (q (q (w 0x18c3c8403b8a5a 0xbf425a406384a2 0x2bc1ec85150426 0xb7c16883df074e) (w 0xd94399832105a6 0x1e2c027892506c6 0x94409187310f2a 0xd22057c36900ca)) (q (w 0xd9439982df015a 0x194128878b124a 0x1dec3ce40b5824e 0x25c035832b0d42) (w 0x12642e180b502ba 0x10dc19c80af0dd6 0x38c12c83690f36 0x18c3c988f3097a)))) (q (q (q (w 0xd2c06380c10a42 0xdd433c86370e62 0x164c1a286230f0a 0x6c29c894b028e) (w 0x18e01d82510f42 0x15e23f82d300ad 0x252c031879311e6 0x94401d801b0a72)) (q (w 0x18c510852080c7 0x15a057c2510076 0x1e4c3b486c707f2 0x252c03180af0dd6) (w 0x6c128803b0a72 0x198404587928037 0x5d201dc7a11296 0xe4c278401b8036))) (q (q (w 0x27fc47440578a12 0xcbc2c680c9021e 0x18e28e800d0222 0x34c56c40af84a2) (w 0xd1431180af03e6 0x6c28e800d0222 0xe6c27040af84a2 0x32416982e70506)) (q (w 0xa941838a66816b 0x23a40ab8245091e 0x3060b680c9023a 0x34e3d581f30879) (w 0x32408780b50182 0x34088832f0b1a 0x2bc128801b0a3a 0xcbc3348056815f))))) (q (q (q (q (w 0xa341ea40578406 0x1eb408c86a305ce 0x15c193851d03e6 0x94420c846d0a3a) (w 0x6a02bc0af0036 0x34c031c25100c6 0x444128851d0192 0x14b402b801b001a)) (q (w 0x75c0a7800680af 0x43c15281dd03c6 0xa6c05ac245015f 0x94428e80c90406) (w 0x6c060c00d0222 0x301408640e380ae 0xb8c37681190d46 0x43c07187a50f5a))) (q (q (w 0x322a071c0570036 0x23a2086c0af04ce 0xcbc2c680d3016a 0x444128851d0192) (w 0x38c02b801b001a 0x15e02b801b021a 0x374452846f0201 0x51c2c9832f0cd2)) (q (w 0x132432289b7016b 0x91403c811d02b2 0xa6c08380ef0b1a 0x3240878203065e) (w 0x3408882510a3a 0x2ab2071c01b01a7 0xb5416b8ad9066a 0xd1431182e1064a)))) (q (q (q (w 0x43628a83088203 0x40408dc52d0cc5 0x1eb41a286150ede 0x1cd43d387b7188e) (w 0x94428e80e30f5e 0x15c00d800d0222 0xb8c0ad86a280af 0x6c06087ad0232)) (q (w 0x1eea02bc057012e 0xdec311852d0486 0x1a8c3d281f50afe 0x94428e83450232) (w 0x15c03187ad0dda 0x10f43d540578036 0x94428e80c900ae 0x34031811b0222))) (q (q (w 0x8ea00dc1750036 0x27ac14d405784de 0x2f605e883480c7 0x306128801b0f31) (w 0x38e2238bbb1831 0x2f40c3811b8dfa 0x6c19f864f012e 0x48c00d886c8247)) (q (w 0x14141dc83a08247 0x318c49341278a12 0x1374252830903f2 0x157c1a0888d0a2a) (w 0x9c41c98c8d0862 0x38c48a84471832 0x197412888530dfa 0x6c19f864f05da)))))) (q (q (q (q (q (w 0xc405e801b10da 0x11c36140318246 0xa54133826504be 0xdc4014047815e) (w 0x7e442b80e10522 0x9443cc82ed0c6e 0xe4c08640378036 0x80c22389150abe)) (q (w 0x1bf44298037015f 0x6c43682510f32 0xde018801b1066 0x49a070c3dd1005) (w 0xb0c264861b14ca 0x100415f410d8216 0x2e1458580068247 0x43c0ee81e30096))) (q (q (w 0x94428e810f00c6 0x3408880c90292 0x94428e8203022a 0x12e0698096800f) (w 0x4043b74007800e 0x214c42b880307ee 0x444069c83d0ea2 0x341a286150a3a)) (q (w 0x52080c10704a2 0x13c4037806b042e 0x24bc0808065082e 0x6c01b800703f2) (w 0x7e406940158062 0xd1430a851d0222 0x41c00d8251001a 0x1a410b814281a7)))) (q (q (q (w 0x1064032841709e2 0x46449786b501a6 0xdc00a8031000e 0x21b400d88330036) (w 0xcac36d40078036 0x5600d80b90dfa 0x540e98b3f0475 0x80c0f2832f0b1a)) (q (w 0x8da00ac0c1000e 0x13c0e4815715e2 0x794197858d04b6 0xc600380150376) (w 0xcac0fc86750075 0x94433086eb01ca 0x5600380150062 0xc61c4806b0091))) (q (q (w 0x61c079811b1049 0x25c00d833f0c9e 0x5605e8015006f 0xee00a80e9000d) (w 0x3cc10180c50219 0x164c197866901de 0x10644124069828e 0x1a205cc09701c2)) (q (w 0x25c07980b90192 0x6c01d801504ea 0x105c0fc822680d3 0x96c027894b0036) (w 0x24cc00d886d0173 0xec03481bb1842 0x9d40904069802a 0x252c08280b88183))))) (q (q (q (q (w 0x3043c5866101ca 0x6c003803b00d2 0x38a00ac01504a2 0xcfc04b864f030e) (w 0x5400d88328077 0x43c0f28062802b 0x147400681110192 0x1474101804b04a2)) (q (w 0x12e00a800704a2 0xdc031c10f14f5 0xde00a8007017a 0x191c30d83a30619) (w 0xb5c16a84e30992 0x200a034c0ef01e6 0xf841c9806909e2 0x7e442b83f705c2))) (q (q (w 0x1e433c862310da 0x32426f82ed068a 0x94428e800d0222 0xdc00d8063012e) (w 0x5408380070096 0x1eca003c01b1066 0x4a003c0070036 0x2615c8009001e)) (q (w 0x4e03084990b2d 0x1c3914015803e 0x7e003870e8037 0x1ac284846d0831) (w 0xde27884170726 0x149406582b11839 0x166403080b48097 0x26dc1d580010c8a)))) (q (q (q (w 0x23a411d824502b2 0x3d450580970096 0x2d2410180370e36 0x51c2f084ab0036) (w 0x1dc00f832f0cd2 0xde00387070696 0x1ac0f185d316b9 0x5604980148097)) (q (w 0x7a030ca030535 0x19402586e50076 0x16f201dc0070e4a 0x54283815909d2) (w 0x1c7c0a385930696 0x25c00387250e0e 0x5641008060802b 0x51c2c988b90a0e))) (q (q (w 0x12e04b80070e3e 0x12c009815900ad 0x3d45058097002a 0xdc392803b0e36) (w 0x1dc00f81470bc2 0x4e00387070696 0x5600385fd0dc9 0x7e1a288cb032d)) (q (w 0xda40f2810309f1 0x2041e580fe806f 0x14bc0b7403b800e 0x25c07480070076) (w 0xeb201dc0070dca 0x223c393829d0422 0x7a025c2ed0cba 0x253413a872b1446))))))) (q (q (q (q (q (q (w 0x1c7402584cb0242 0x1c7401d81ad000e 0xee0098007002a 0xec02bc00700f9) (w 0x13941e5898a8077 0x7340f28b4701be 0x20438e82a30542 0x18600380970ba6)) (q (w 0x109418489750965 0xcfc32784370846 0x223c4a6872a80c7 0x1c8c03183ad003e) (w 0x1c3878203030e 0xbb432e8b0900c2 0x1c38d871d0e1e 0xdc25e4061817a))) (q (q (w 0x7e44a5825d0e56 0x1c74128893302ea 0xe5201bc097000e 0x1b9447d896f007e) (w 0x1c8c00f84370916 0x12c4a680d90e56 0xec0308037000e 0x5400980070e3a)) (q (w 0x132c31589c08027 0x10ca00ac409011a 0x1c3200fc94d14f6 0x9440098037800e) (w 0x31d425e85248027 0x6c29680070e56 0x1c38e403b8026 0x28ac263403b8076)))) (q (q (q (w 0x36462e801f10f2 0x141200dc01b0076 0x283200fc46d14c2 0x14a201fc1670bf2) (w 0x25c43282a315aa 0x1c3c0a3859314f6 0x6c00980bd000e 0x94401b80570076)) (q (w 0x4c00387148027 0x6e0038b428027 0x1b0415e8b7f1295 0x1c3c101872b0036) (w 0x1c4b5401b800e 0x1142009c0130036 0x4c02b401b95f2 0xde0ca80968027))) (q (q (w 0x25a01dc06f012d 0x58404b404b82d2 0x1860d6807080af 0x25a031c1ad10e9) (w 0x79404b406983c2 0x1be0d6819e80d7 0x25a038c1cb012d 0x6b403a40778326)) (q (w 0x2060df809680eb 0x25a046c1df012d 0x29fc04b40b58912 0x2f60d68b9c8173) (w 0x310a060cbc1012d 0x2e3c04b40d3835a 0x3860d6812081bf 0x25a071ca79012d))))) (q (q (q (q (w 0xbbc04b40e58352 0x3be545809681d3 0x25a079c3c3012d 0x264c04b40f582be) (w 0x40e20680968203 0x25a082cb0f012d 0x9ec04b40fb81f6 0x4360d68720820f)) (q (w 0x25a08ccbc5012d 0x12404b4027804e 0x2a605480968093 0x25a08dcc99012d) (w 0x22404b402f805e 0x48615780968113 0x25a093c165012d 0xc4404b412b83a6))) (q (q (w 0x5260d681f68287 0x25a018c031012d 0x11c04b414d858e 0x25e0068110808f) (w 0x43c372803301fd 0x1c3400980070e3a 0x1332003c00704a2 0x6439140138186)) (q (w 0xbb42f74033800e 0xee452d40ff86aa 0x16d433886070a32 0x7a409e4111828a) (w 0xda4232413d87ee 0x12444bd88c3086e 0xfdc18184130a2a 0x56e00387cc828b)))) (q (q (q (w 0x146a0aec1db1065 0x19a43d982030ea2 0x14bc021415f865e 0x11f423b850482c3) (w 0x150441e815e82cb 0xcc25581f902bf 0x8409a84fa82cf 0xc2010c76b023a)) (q (w 0x8c38740318162 0x1c741fb807282d3 0x64e021816f8e56 0x7b2039c0730e39) (w 0x1f543e387c507ee 0x59c0118192832b 0x59a0c9c0070456 0x8a20c9c1930a72))) (q (q (w 0x51c2f08abb026a 0x80c197866902ca 0x30c1038150832f 0x51c14d85e10196) (w 0x25f40c980970406 0x1c1c387822b0e56 0x30e00381670046 0x132c1aa88cd0279)) (q (w 0x8ac395897d044a 0x28d209ec71d0e22 0x59c011813d005a 0x25a061c0c3000e) (w 0xbc4101829b0a06 0x1c3c38887070e3e 0x1c395897d0e4e 0x1c0b380230456)))))) (q (q (q (q (q (w 0x7c070413d8186 0x7e101832f0cd2 0x4f406180070f46 0x5260a4870481c3) (w 0x546003816902cd 0x17bc0a4c3550291 0x1c0b3815106ea 0x386070813d0186)) (q (w 0x1eec3f281450f59 0x8ea0a2c097000e 0x30a065c0cb02b2 0x4f40708145003e) (w 0x8c5a4401f8456 0x7e00f8167000e 0x59a011c1d10479 0x1c3a00fc01f0a5a))) (q (q (w 0x324c00387ad0056 0x1c649402b800e 0x386064812a8187 0x382095c2c90555) (w 0x80c39180e1803e 0x14bc02180650f66 0x1c209ec22b0066 0x55c0058485009a)) (q (w 0x96c08e80e1009e 0xac10187230192 0x8ac2978043027a 0x21c401981470bc2) (w 0x216a015c0070462 0x1f3442c891902be 0x7e003801f0056 0x130c2748c191049)))) (q (q (q (w 0x6d418b85bd02b2 0x214c0aa86fd03a2 0x1f3400f81870156 0x1c3d9820302ca) (w 0x164c176865d0456 0xac1978669028e 0x1ecc66c8090803f 0x56c115801f012e)) (q (w 0x1c008870e803f 0x237c0d2402b803e 0x7c296802a809b 0x1c0088cac8057) (w 0xac29681970456 0x2bc3774071803e 0x2be00387a317d2 0x14b40038011061d))) (q (q (w 0x46038822b003e 0x129a00fc1370155 0x852070c85903a2 0x245407e83cd015a) (w 0x4c04840ad888e 0x32c197866902ca 0x25c0a385e10406 0x164c057801f0056)) (q (w 0x460088071028e 0x8e4395401383f2 0x1c00c871d00e6 0x442015c22b0066) (w 0x124c1a286230696 0x278419240718606 0xc0c28a80710e92 0x1c1c38f8c1307ee))))) (q (q (q (q (w 0x1c4438e8ca7195a 0xbb433c80970456 0x1c00c802b0022 0x4c00380190e4e) (w 0x1c00c87108023 0xae16f82d08027 0x7642ce83f70199 0x643b181cd0b02)) (q (w 0x17842a38025000e 0x44101829b028e 0x54c1fb817c804b 0x764202802480e3) (w 0x1c1c39588e90126 0x1c3c0a385e10e3e 0x8ac6568461039a 0x4c00380190022))) (q (q (w 0x4e003801900fa 0xb41fb89790605 0x32b438e8013012e 0x64008872b0456) (w 0xfdc0a94011800e 0x178445080208027 0x19a41018165028e 0x14bc021896b065e)) (q (w 0x7e40088bf10456 0x9606180218022 0x51c2f089dd12d5 0x80c01080970022) (w 0xa5c3e64025804a 0x7e40108007004a 0x46008852d0022 0x64008853b0e19)))) (q (q (q (w 0x14c4003c033000e 0x6400887988033 0x4429680068023 0x46165812a800f) (w 0x336c434828d00c1 0x240328327142a 0xd9415b802a8013 0x50a007c00f0706)) (q (w 0x12f200cc5770152 0x201435b802186e6 0xfdc149402590b6 0xb613580068057) (w 0x1a019c2a9000d 0x24cc00e406184f2 0x3cc13b4073800e 0x1f60038279000e))) (q (q (w 0x9dc223898302e1 0x158a048c6fd000e 0x9dc22389150212 0x242054c007158a) (w 0x184003818b0066 0x11e08a80468123 0x1bf2057c18500c1 0x1c048852f083a)) (q (w 0x30e10580068123 0x1a065c191000d 0xdc00340cd8332 0x3ce0b58006806f) (w 0x1a07ec277000d 0x1dc00341098316 0x44647c800680ef 0x1a08ac92b000d))))))))) (q (q (q (q (q (q (q (q (w 0x1134003411d92ce 0x4f61d480068257 0x1a05cc0b9000d 0xedc00341439272) (w 0x5461da8006828b 0x6220aaca57000d 0xb413e415b805a 0x37e06f800682bf)) (q (w 0x1a0b3c569000d 0x7ac003416987ae 0x5f60d1800682d7 0x1a04ac02d0129) (w 0x3d400340e581ca 0x61e267800681eb 0x1a083c107000d 0x740034035806a))) (q (q (w 0x9e0138006803b 0x1a08dc11b000d 0xbc003409f813e 0x5ce0168172805f) (w 0x1a044c089000d 0x49c00341838306 0x6265a98006824f 0x1a016c02d04ad)) (q (w 0x111c05140079812 0x2fc3cc40a3958a 0x187c10f85648317 0x3f422388df122a) (w 0x32404587048323 0x64449980430f32 0x64437281910df2 0x2440fc80330122)))) (q (q (q (w 0x1be404588568327 0x10c0b1816f0192 0x23604681048117 0x1364054801d0115) (w 0xcc04880770326 0x22e030809103f2 0x74196819100c1 0xcc0458091001a)) (q (w 0x74054832c820b 0x184082808b001a 0xd2045c09103f2 0x1dc0b380918a7a) (w 0x1403b80da820b 0x414419812d031e 0x14c4030808b0066 0x1a4080408b8116))) (q (q (w 0xf420780ea80d3 0x2c426d813101aa 0xb4201ec077039a 0xec1ca89910e12) (w 0xd7c1ac804881ab 0x40c129821d07da 0x30c0aa842f135a 0x22c08d8aa7014e)) (q (w 0x12601b80fd00ee 0x140cd899115a1 0x22c07e80490076 0xda40338086814f) (w 0x2ecc1d6812f07c6 0xf9c1f58437007a 0x4f405487eb15a2 0x66c11080c10296))))) (q (q (q (q (w 0x1dc002845f135a 0x1f3401b82ed0c6e 0x66c0608833014e 0x22c0178049000a) (w 0x8644d6403d81fa 0xf4079816b00d2 0x22c01b807701fa 0x144118403d80c2)) (q (w 0x22c01e8049821e 0x2044398364807b 0x285c04e80d5072a 0x14bc4a688df0052) (w 0xa6045803d00c2 0x4ac22f811d1359 0xa401e81f90a5e 0x9d409340298066))) (q (q (w 0xdc0be815101ea 0xa404880de807b 0xcc40aa845e80cf 0x37a034c44300ee) (w 0x1dc29e845f000a 0x3f201ec061007a 0xf40964077828a 0xa6014808b00ce)) (q (w 0x3f401ec0c302e1 0x19e08d80330212 0x19c01d8a910231 0x19e01480330256) (w 0x21e084803d0235 0x8841ed83ef14a9 0x14174819b0086 0x63412280fd010e)))) (q (q (q (w 0x188c2fb87cd09b6 0x7340a3807d068a 0x20419e82d3169a 0x4ac014803300ce) (w 0xcb4648809e8117 0x2045a6808b021e 0xcc03e812b00ce 0x3f2033c0610052)) (q (w 0x4ac13a80b9010e 0x248a03ec02900ce 0x1f4002808188ce 0x9d405c80fd0212) (w 0x18401480670256 0xfdc170879880cf 0x11416982e9126a 0x5ac01d808d067a))) (q (q (w 0xdc039810702d2 0x32421183e480fb 0xba435e89351166 0xb4c0b4816b011a) (w 0xd1419e86370c46 0x9c3d0882d05da 0x41c03e885f0e56 0x2340b54027806e)) (q (w 0x1f60398adb02d2 0x1abc0ab81cd01dd 0x1f1c08b809508c2 0x1c74417874b11ee) (w 0xa40138793106e 0x184033807d00e6 0x1aa40e18120804f 0x1a6c35086ad0d62)))))) (q (q (q (q (q (w 0x51c046804517ba 0x75402b82ed0c6e 0x48c0b4816b0f9a 0xa400382ed00e6) (w 0x20b2022c02700ce 0x1cac01c880b0166 0x114426876110be 0xbb41a286370c2a)) (q (w 0x1cc11880270052 0x2002013c83300ce 0xd2c0ed40398602 0x1160fc852f0086) (w 0x228c40180b310a5 0x125c14c88250736 0x1854334852f0086 0xbb41a2832f0c6e))) (q (q (w 0x9c39181f9008a 0x5cc38840458052 0x11c11840578112 0x20cc013804500ae) (w 0x20940ce86da804f 0x1c8c42b8751107a 0xa7c12281110f32 0xa403580ed129a)) (q (w 0xbe0138033005e 0x12cc41e83190501 0xff410d84c30276 0x19440e6840101f2) (w 0x9241a6876302a6 0x215c0c288250f9a 0xbc014879900c2 0x157a017c0270066)))) (q (q (q (w 0xc2c2a885550816 0x20ca022c34b02f6 0xa4022802f805e 0x14456d4045804e) (w 0x9c0188045021e 0x11e1248856808b 0x13fc1d5805d07a5 0x200c1bb8cdf1146)) (q (w 0x18dc412839b01e2 0x19a424b862305da 0x51c4508043065e 0x25ac2978833068a) (w 0x114014802f03f2 0x1162013c0270092 0xbe01388330122 0x27cc1b883f7007d))) (q (q (w 0x48c40182990636 0xe41a286150c6e 0x215c176865d01ca 0x9441188851104a) (w 0x9601288168073 0x1ff435680211019 0xfe1fb81fa8043 0x1163a087c10ff6)) (q (w 0x11a40e2839906ad 0x114c07883ab08e2 0x84022833306ee 0xbb431b8497004a) (w 0xcbc334834d0ca2 0x6400b853d0e46 0x6456d82510aee 0x944014803910ae))))) (q (q (q (q (w 0x20cc0178033004e 0x9c2988027025a 0xe6c06482828033 0x10c1ed84e111e6) (w 0x62010c3450c46 0x42404040258306 0xdc084803d006e 0x18400c817501fa)) (q (w 0x123c05a8364804f 0xa602582eb0076 0xf4401481890235 0x424013801901f6) (w 0xb92014c03702da 0x96437c402f8936 0x1bbc12481210c7e 0xac38e40338192))) (q (q (w 0xe623987908057 0x1b2015c0330055 0xe4015872b029a 0x130c025802f027e) (w 0x30c2ae84370236 0x1a41e880d70fd6 0x6429c804301d2 0x5b40848185004e)) (q (w 0x3f40148025006e 0x46c0c483d0804b 0x2c401880e301d2 0x43c006805115b6) (w 0xdc084816d004a 0x9603080270032 0x14ec01281750031 0x6600c852d0032)))) (q (q (q (w 0xb0c16882db10a5 0xd8c1b0804f05ba 0x4a424e801b06d2 0x173c00e800d1502) (w 0xcbc3348165069a 0x18c4c040258032 0x1400e8019004a 0x6c0bf8b8a804b)) (q (w 0x4a40f7849d053e 0x6e00e800d1502 0xa74429886b0d69 0x6c1a685cf00b2) (w 0x12e4268802500ea 0x93424181a700de 0x2c00281850032 0x106c0ff819b0a5e))) (q (q (w 0x1603080fd003a 0x1e1c1fb80c9041d 0x1e6200dc0430faa 0x1f3417888570492) (w 0x1f42012c019000a 0x641878025048e 0x13c05e4025800a 0x74425680dd06d2)) (q (w 0x61412684c30f9a 0x173c176865d0196 0x140878019069a 0x5c2012c853004a) (w 0x57a013c24d034e 0x940134029803e 0x21ac56d830e804b 0xd342e788530d6a))))))) (q (q (q (q (q (q (w 0x61400280250032 0x7441fd80dc804b 0x960128060804f 0x1f32015c0c902c1) (w 0x76c021402f800a 0x9c41984170a5e 0x6e401280af0032 0x7c0a38287009e)) (q (w 0x74417a834d0b9e 0x6401782ed0cba 0xce2e3815a8063 0x432018c0310e45) (w 0x19402683830082 0x14bc021815d0022 0x61401386db0d6a 0xa1c02780850372))) (q (q (w 0xd342e7801f028e 0x27f432e81d105ea 0x18400c82ed0bde 0x1e640178031004a) (w 0x1411880070e46 0xcb40568112800b 0x47c005806e800f 0x3f420384030336)) (q (w 0x132c126400b80c2 0x29942584011800a 0x93412d84c30316 0x1d8c42881b1035e) (w 0xd34328885702b2 0x9b40db401f8032 0x8142de80c5059a 0x215c1248547046e)))) (q (q (q (w 0x173c00f8751107a 0x64197858d069a 0x443e687230f32 0x4600c80050016) (w 0x2f2c401802b07b9 0x20f44cd81cf0d6a 0x1e640a380d90ea2 0x442a087cd1982)) (q (w 0x1600280190016 0x20043a081c1046d 0x17c197858d0512 0x3400e82308017) (w 0x1ea002c0050023 0xa8406e807f1536 0x7414f81cd01a6 0x3340618141030a))) (q (q (w 0x14030814301fa 0x7e00c834d0b9e 0x214c3e6891910ad 0x982012c01f0032) (w 0x27f401186db0922 0x294426188530f9a 0x19742f78005004a 0x7e00f801905da)) (q (w 0x1e62012c1d10065 0x88c61c401f803e 0x7e002801f01fa 0xa7a013c0bf0301) (w 0x70412d402b8286 0xc6119825a805f 0xce0d8802704d9 0xde514830502f5))))) (q (q (q (q (w 0x1d8c3e681f50055 0x1ad41c4803710ae 0x13c02f80551006 0xae41e8751005e) (w 0x16f42c080330061 0x1d4441e87230056 0xcbc2c6801f000a 0x1600887990032)) (q (w 0x4609b80ab0e71 0x19740e882f50999 0x1f242de401f85da 0x16c013826d003e) (w 0x51c2c980110bc2 0xc74169808e803f 0x12c418a833706ce 0x9e19f864f0482))) (q (q (w 0xbb432e827f096d 0x183453280268057 0x17c02d804f0002 0x600c81b30216) (w 0xc241df82f7054d 0x26404d8a2707c2 0xbd401584c50002 0x197400f81b10366)) (q (w 0x441a2862305da 0x42c00c81470b26 0x1f442968246803f 0x1429c8043003e) (w 0x28c379401f8032 0x16f414287fd00c2 0x44450805f1002 0x9e08581470b26)))) (q (q (q (w 0x7c3e7852d01c1 0x17bc00c8005004e 0xfdc3e3401f85da 0xd9429c82e70086) (w 0x13c35287d50712 0x9e00c852d00aa 0x8dc124884d0b79 0x14e400080428057)) (q (w 0x51c2f0826d0056 0x9c08580190a5a 0x14e4056882c8003 0x9244ae8bdd024a) (w 0x264078829b177e 0x15408580270002 0x1882000c0190a5a 0x409b8139026a))) (q (q (w 0x51c2f085930032 0x2c0d887628003 0x2e02f87c11016 0x129c4a781b1046d) (w 0x14b400580010216 0x51c2f785e1003e 0x60c002801905da 0x3241124001800a)) (q (w 0x14000801f84b6 0x1c64009871c8003 0x33042968cad0a72 0x1400081830e22) (w 0xb342228b868003 0x96401f84370f22 0x10c063879302f2 0x284398825b0a72)))))) (q (q (q (q (q (w 0x4e00c81470f2a 0xb4412c852713c1 0x135c26a87930c9a 0x14e42eb84a10086) (w 0x15fc04980130f1a 0x193c46586a1039a 0x51c12d80850142 0x1e843c3823f1816)) (q (w 0x1c34002852d0306 0x43cd87950e62 0x60c3c340138032 0x643ca873101a2) (w 0x1400980278f3a 0xf7a009c0010e1a 0xb4c12c83db045e 0x1e841b2879311e6))) (q (q (w 0x270c027852d0712 0x188c17686370e1a 0x2d6429c8043068a 0x6400080050026) (w 0x1e4c01f80f68057 0x7443ca87310f42 0x1e74296802f8032 0x60c02187870056)) (q (w 0x4c0278b590a72 0x1400c80010e1a 0x1c4407f8cc08003 0x4e00280010306) (w 0x19a4012822d0a35 0x11840a3832f0b26 0x4c39381d10ec6 0x1c1c38f81830e22)))) (q (q (q (w 0x6400280010956 0x265d880088027 0x12012c5390009 0x2c00fc013003e) (w 0x6400980050306 0x12005c0050a5a 0x2ff456c402b8a5a 0x17fc136839d144e)) (q (w 0x197400882f50b7a 0x51c17686230b26 0xc602d81d1068a 0x1b402780090329) (w 0x60c3e4834b0032 0xac00580050002 0xce00980250086 0x6400f8031048d))) (q (q (w 0xd2c00980050306 0x94021802b0016 0x17dc0a4400b8066 0xcc0058183028e) (w 0x1400080190056 0x47c0e681b88017 0x643c68b59004e 0x40c187870e1a)) (q (w 0x62009c00b000a 0x1e54398870d01a2 0x2c00281830f0e 0x1e4c47980a4803f) (w 0x1e44012c0430e62 0x7c3ce84cb002a 0xd2c01580010956 0x2c00280130a72))))) (q (q (q (q (w 0x1e742658024802b 0x13c0048791005e 0xd2c29c8043002a 0x1c343c3802b0026) (w 0x425581830016 0x182000c0050032 0x14ec00040098152 0x4e29e80008017)) (q (w 0x24c1d583ff019d 0x7e2988000802b 0x2b8c3e381770f85 0x200a012c7d10f82) (w 0x19740e882f501ce 0x164c008885305da 0x41288147004a 0x9600580130032))) (q (q (w 0x1c9c38b8b4109dd 0x9438e80250002 0x1dc0a5824c804b 0x9400081870996) (w 0x960058275003e 0xe4c0b280530611 0xc07e89ad03fe 0x232c2bb817908a6)) (q (w 0xb0c1978669068a 0x1be40a3859300be 0x2092001c8570012 0x59402983bb002a) (w 0x114c00b80fd03fe 0x232c115857702f2 0xf741978669068a 0x51c2c9805f0586)))) (q (q (q (w 0x6442b80031066 0x2c00080251006 0x2c3914003803e 0x8c42240038006) (w 0x20ca004c47908f6 0x4c01a88570aee 0x7c00180010016 0xcb40568ab68003)) (q (w 0x4006810f003a 0x3f420d80608007 0x1f1a009c10f0017 0x116a00ac00d0036) (w 0x3c405d828306da 0x83c3e283f30736 0x2b8c39c87d50fa2 0x19a424b80c90f82))) (q (q (w 0x34001801d065e 0x6400080970a3a 0x43c00340038a5a 0xa54003c001001a) (w 0x51c2c98028802f 0xc176865d0012 0x21945c240038032 0x2c0034009821e)) (q (w 0x52005c001021e 0x4005832f0a5a 0xa8c0a781328037 0x26087800918ee) (w 0xe00180010036 0xce42144017802e 0xb5c22d82ad016e 0x6c1f98b3a8037)))))))) (q (q (q (q (w 0x3c414184970a5a 0x10f430a862d0cd2 0x2f3c1a2832f0736 0x1d2402f8079002e) (w 0x3400c8003052a 0x404b851d0192 0x8c429d8003800a 0xe000800304a2)) (q (w 0x57a002c0130001 0x164c3348011092e 0x460068147065e 0x8d40078449097d) (w 0xcb456d811504d2 0x62007c0830226 0x1400580010022 0x3c40ac82c0800b))) (q (q (w 0xbdc45182491102 0x10f42f08669002a 0x340a3832f0042 0x3241cd8ca70696) (w 0x14b400c80970a3a 0x40038bcf0006 0x8c40008003001e 0x400280090002)) (q (w 0x1c7c383815e8003 0xe0fc80018002 0x24ca002c0010259 0x40ba40078002) (w 0x2e00080728013 0x8c2006c0090f99 0x11c016400f8012 0x400680070086)))) (q (w 0x1e6400180090032 0x403840078012 0x1c743958cad0e22 0x3c0028003000e) (w 0xe39e80018016 0x57a000c7e30001 0x10006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h51 h55 h59 h61 h62 h79 h95 h112 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4106,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1247,Z2240,Z3639⟩,⟨(R Z400 u70 70),(R u63 Z1557 63),(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u34 Z1815 34),Z2922,(R Z3957 u14 14)⟩,⟨(R u82 Z1011 82),Z2040,Z3321,Z4031⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4125,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1322 82),Z2276,Z3719⟩,⟨(R u65 Z441 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2691,Z3901⟩,⟨Z797,Z1880,(R u126 Z2998 126),(R Z3974 u79 79)⟩,⟨Z1074,Z2086,Z3432,Z4048⟩⟩,⟨⟨⟨Z185,Z4143,Z185,Z185⟩,(R u123 Z1383 123),Z2362,Z3765⟩,⟨Z525,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),Z3071,Z3993⟩,⟨Z1161,(R u34 Z2134 34),Z3498,Z4067⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4165,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1436,(R u63 Z2402 63),Z3830⟩,⟨Z590,Z1779,Z2878,Z3937⟩,⟨Z949,(R (R Z2005 u111 111) u119 119),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4013⟩,⟨Z1215,(R Z2193 u59 59),Z3579,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1262,Z2252,Z3649⟩,⟨Z404,(R u63 Z1566 63),(R u123 Z2629 123),Z3881⟩,⟨Z729,(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),(R Z3962 u79 79)⟩,⟨(R (R Z1048 u5 5) u22 22),Z2047,Z3327,Z4036⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1337 u94 94),(R Z2297 u61 61),Z3733⟩,⟨(R Z455 u77 77),Z1659,Z2699,Z3906⟩,⟨Z817,Z1893,Z3015,(R Z3978 u79 79)⟩,⟨(R u82 Z1115 82),Z2102,Z3460,Z4054⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1401,(R u126 Z2374 126),Z3794⟩,⟨Z531,(R u98 Z1736 98),(R (R Z2779 u22 22) u62 62),Z3924⟩,⟨(R u82 Z906 82),(R Z1955 u70 70),(R Z3092 u59 59),Z3998⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3536,Z4071⟩⟩,⟨⟨Z333,Z1444,Z2459,Z3837⟩,⟨Z615,Z1790,(R Z2884 u55 55),(R Z3943 u14 14)⟩,⟨Z962,Z2011,(R u63 Z3246 63),Z4019⟩,⟨Z1222,(R u123 Z2204 123),Z3602,(R Z4092 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1274,Z2259,Z3680⟩,⟨(R u1 Z414 1),(R u63 Z1572 63),Z2647,Z3885⟩,⟨Z782,(R u98 Z1840 98),(R u123 Z2954 123),(R Z3966 u79 79)⟩,⟨Z1058,(R Z2063 u112 112),Z3337,Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4134 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1347,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3746⟩,⟨Z491,(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R (R Z827 u79 79) u112 112),Z1901,(R u127 (R u123 Z3051 123) 127),Z3983⟩,⟨Z1135,Z2114,Z3467,Z4058⟩⟩,⟨⟨⟨Z305,(R Z4153 u51 51),Z305,Z305⟩,Z1421,(R u63 Z2388 63),Z3806⟩,⟨Z542,(R u98 (R Z1745 u66 66) 98),(R u126 Z2787 126),Z3928⟩,⟨(R u82 Z912 82),(R Z1979 u55 55),(R u123 Z3100 123),(R Z4005 u51 51)⟩,⟨Z1191,(R u98 Z2157 98),Z3542,Z4075⟩⟩,⟨⟨(R Z347 u79 79),(R u13 Z1464 13),Z2537,Z3847⟩,⟨(R u13 Z631 13),Z1796,Z2904,(R Z3948 u14 14)⟩,⟨(R u82 Z997 82),Z2019,(R u63 Z3271 63),Z4023⟩,⟨Z1226,Z2224,Z3616,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1285,(R Z2271 u112 112),Z3704⟩,⟨(R u13 (R u1 Z423 1) 13),Z1623,Z2678,(R Z3897 u79 79)⟩,⟨Z786,Z1860,(R (R Z2990 u26 26) u62 62),(R Z3970 u79 79)⟩,⟨Z1069,Z2070,Z3385,(R Z4044 u51 51)⟩⟩,⟨⟨⟨Z159,(R Z4138 u112 112),Z159,Z159⟩,(R Z1366 u59 59),Z2330,Z3760⟩,⟨Z518,(R u98 (R u65 Z1695 65) 98),Z2736,Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),(R u127 (R u123 Z3061 123) 127),Z3987⟩,⟨(R Z1154 u55 55),(R u34 Z2125 34),Z3491,Z4062⟩⟩,⟨⟨⟨Z310,Z4158,Z310,Z310⟩,Z1427,(R u63 Z2396 63),Z3817⟩,⟨(R Z563 u79 79),(R Z1769 u51 51),Z2795,Z3933⟩,⟨Z934,Z1985,(R u126 Z3220 126),Z4009⟩,⟨Z1211,Z2166,Z3572,Z4081⟩⟩,⟨⟨Z387,(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),(R (R Z3952 u14 14) u112 112)⟩,⟨(R u82 Z1007 82),Z2028,Z3317,Z4027⟩,⟨Z1230,Z2230,Z3620,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4108 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1248,Z2241,Z3641⟩,⟨(R Z401 u70 70),(R u63 Z1560 63),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨(R (R Z723 u70 70) u94 94),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),(R Z3958 u14 14)⟩,⟨Z1021,Z2041,Z3322,Z4032⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1323 82),(R u13 Z2283 13),Z3722⟩,⟨(R u65 Z446 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2694,Z3902⟩,⟨(R Z798 u14 14),Z1881,(R u126 Z3003 126),(R (R Z3975 u51 51) u79 79)⟩,⟨Z1075,Z2089,Z3434,Z4050⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,(R Z1388 u95 95),(R u126 Z2363 126),Z3773⟩,⟨Z528,(R u98 Z1730 98),Z2753,Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),Z3085,Z3995⟩,⟨Z1167,(R u34 Z2135 34),Z3500,Z4068⟩⟩,⟨⟨Z329,Z1437,Z2446,Z3831⟩,⟨Z612,Z1780,(R Z2880 u55 55),Z3938⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4014⟩,⟨Z1216,(R Z2195 u59 59),Z3581,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1267,Z2253,Z3651⟩,⟨(R Z405 u70 70),(R u63 Z1568 63),Z2630,Z3882⟩,⟨(R u13 Z735 13),(R u98 Z1836 98),(R u123 Z2942 123),(R Z3963 u79 79)⟩,⟨Z1051,Z2053,Z3328,Z4037⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1341,Z2307,Z3735⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R u34 (R u1 Z1663 1) 34),Z2700,Z3907⟩,⟨Z820,Z1894,(R u127 (R u123 Z3045 123) 127),(R Z3979 u79 79)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2103,Z3463,Z4055⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1404,(R u126 Z2375 126),Z3799⟩,⟨Z532,(R u98 Z1739 98),(R u126 Z2781 126),Z3925⟩,⟨(R u82 Z907 82),Z1958,(R Z3094 u59 59),(R Z3999 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3538,Z4072⟩⟩,⟨⟨Z336,Z1447,Z2460,Z3839⟩,⟨Z616,Z1791,Z2897,(R Z3944 u14 14)⟩,⟨Z964,Z2013,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4020⟩,⟨Z1223,(R u123 Z2212 123),Z3603,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1280,Z2265,Z3684⟩,⟨(R u13 (R u1 Z417 1) 13),(R u63 Z1573 63),Z2664,Z3886⟩,⟨Z783,Z1850,(R Z2963 u125 125),(R Z3967 u79 79)⟩,⟨Z1063,Z2064,Z3339,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4135 u51 51) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1349,(R (R Z2327 u77 77) u125 125),Z3749⟩,⟨Z497,(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨Z830,Z1903,(R u127 (R u123 Z3055 123) 127),Z3984⟩,⟨Z1141,Z2117,Z3473,(R Z4059 u51 51)⟩⟩,⟨⟨⟨Z306,(R Z4154 u51 51),Z306,Z306⟩,Z1423,(R u63 Z2390 63),Z3808⟩,⟨Z546,Z1746,(R u126 Z2788 126),Z3929⟩,⟨(R u82 Z914 82),(R Z1982 u55 55),(R u123 Z3101 123),(R Z4006 u51 51)⟩,⟨Z1192,(R u98 Z2160 98),Z3543,Z4076⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2538,Z3848⟩,⟨(R u13 Z634 13),Z1799,(R (R Z2906 u119 119) u128 128),(R Z3949 u14 14)⟩,⟨(R u82 Z998 82),Z2020,(R u63 Z3272 63),Z4024⟩,⟨Z1227,Z2226,Z3617,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4121,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1286,(R Z2272 u112 112),Z3706⟩,⟨(R u13 (R u1 Z424 1) 13),Z1631,Z2679,Z3898⟩,⟨Z787,Z1866,(R (R Z2991 u26 26) u62 62),(R Z3971 u79 79)⟩,⟨Z1070,Z2076,Z3412,Z4045⟩⟩,⟨⟨⟨Z172,(R Z4139 u112 112),Z172,Z172⟩,(R Z1367 u59 59),Z2331,Z3762⟩,⟨Z519,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R u127 (R u123 Z3062 123) 127),Z3988⟩,⟨(R Z1155 u55 55),(R u34 Z2126 34),Z3493,Z4063⟩⟩,⟨⟨⟨Z317,Z4160,Z317,Z317⟩,Z1428,(R u63 Z2398 63),Z3823⟩,⟨(R Z564 u79 79),(R Z1770 u51 51),(R u126 Z2799 126),(R Z3934 u51 51)⟩,⟨(R (R Z940 u20 20) u51 51),Z1988,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4010⟩,⟨Z1212,Z2170,Z3574,Z4082⟩⟩,⟨⟨Z388,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R (R Z719 u70 70) u77 77),(R u34 Z1810 34),(R Z2911 u128 128),(R Z3954 u14 14)⟩,⟨(R u82 Z1008 82),Z2029,Z3318,(R Z4028 u51 51)⟩,⟨Z1231,Z2233,Z3632,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1251,Z2242,Z3642⟩,⟨(R Z402 u70 70),(R u63 Z1562 63),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R u13 Z725 13),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),(R Z3959 u14 14)⟩,⟨Z1023,Z2043,Z3324,Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4127 u51 51),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1328 82),(R u13 Z2285 13),Z3724⟩,⟨(R u65 Z447 65),(R (R Z1657 u95 95) u128 128),Z2695,Z3903⟩,⟨Z814,Z1882,(R u126 Z3004 126),(R Z3976 u79 79)⟩,⟨(R u82 Z1103 82),Z2091,Z3437,Z4052⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4145,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1394,Z2364,Z3774⟩,⟨Z529,(R u98 Z1731 98),Z2756,Z3922⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u98 Z1943 98),Z3087,Z3996⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3505,Z4069⟩⟩,⟨⟨Z330,Z1438,Z2456,Z3832⟩,⟨Z613,Z1782,(R Z2881 u55 55),(R (R Z3940 u14 14) u79 79)⟩,⟨Z960,(R (R Z2009 u111 111) u119 119),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4017⟩,⟨Z1217,(R Z2196 u59 59),Z3586,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4114,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1268,Z2257,Z3665⟩,⟨Z406,(R u63 Z1569 63),(R u123 Z2640 123),Z3883⟩,⟨Z749,(R u98 Z1837 98),Z2948,(R Z3964 u79 79)⟩,⟨Z1053,Z2056,Z3333,Z4038⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1343,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),Z2706,Z3908⟩,⟨(R (R Z825 u79 79) u112 112),Z1898,(R u127 (R u123 Z3049 123) 127),Z3981⟩,⟨Z1129,Z2109,Z3464,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4149,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1413,(R Z2377 u112 112),Z3800⟩,⟨Z534,(R u98 Z1740 98),Z2782,Z3926⟩,⟨(R u82 Z909 82),Z1959,(R Z3096 u59 59),(R Z4000 u112 112)⟩,⟨Z1182,(R u98 Z2152 98),Z3539,(R Z4073 u51 51)⟩⟩,⟨⟨Z342,(R u30 Z1452 30),Z2488,Z3841⟩,⟨Z617,Z1793,Z2898,(R Z3945 u14 14)⟩,⟨Z965,Z2014,(R u63 Z3269 63),Z4021⟩,⟨Z1224,(R Z2218 u111 111),Z3613,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4118 u51 51),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1282,Z2269,Z3686⟩,⟨(R u1 Z420 1),Z1606,(R (R Z2670 u20 20) u51 51),Z3895⟩,⟨Z784,Z1852,Z2965,(R Z3968 u79 79)⟩,⟨Z1064,Z2065,Z3341,Z4042⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4136 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1363 u59 59),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3756⟩,⟨Z498,(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),(R Z3912 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u127 (R u123 Z3056 123) 127),Z3985⟩,⟨(R Z1151 u55 55),(R u34 Z2119 34),Z3488,Z4060⟩⟩,⟨⟨⟨Z308,(R Z4155 u51 51),Z308,Z308⟩,Z1425,(R u63 Z2392 63),Z3809⟩,⟨Z547,Z1751,(R u126 Z2793 126),Z3930⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1983 u55 55),(R u123 Z3105 123),Z4007⟩,⟨Z1202,(R u98 Z2161 98),Z3559,Z4077⟩⟩,⟨⟨(R Z352 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2539,Z3849⟩,⟨(R u13 Z637 13),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),(R Z3950 u14 14)⟩,⟨(R u82 Z999 82),Z2021,(R u63 Z3273 63),(R Z4025 u112 112)⟩,⟨Z1228,Z2228,Z3618,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4122,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1287,(R Z2274 u112 112),Z3716⟩,⟨(R u1 Z426 1),Z1649,Z2680,Z3899⟩,⟨Z795,(R Z1874 u5 5),(R u126 Z2992 126),(R (R Z3972 u79 79) u112 112)⟩,⟨Z1071,Z2080,Z3422,Z4046⟩⟩,⟨⟨⟨Z176,(R Z4141 u51 51),Z176,Z176⟩,Z1369,(R (R Z2354 u14 14) u62 62),Z3763⟩,⟨Z522,(R u34 Z1720 34),(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R u127 (R u123 Z3063 123) 127),Z3990⟩,⟨Z1156,(R u34 Z2128 34),Z3495,Z4065⟩⟩,⟨⟨⟨Z318,Z4162,Z318,Z318⟩,Z1432,(R u63 Z2399 63),Z3826⟩,⟨Z565,Z1777,Z2802,Z3935⟩,⟨(R (R Z941 u20 20) u51 51),Z1991,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4011⟩,⟨Z1213,Z2179,Z3575,Z4084⟩⟩,⟨⟨Z396,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R (R Z720 u77 77) u94 94),(R u34 Z1811 34),Z2912,(R (R Z3955 u14 14) u51 51)⟩,⟨(R u82 Z1009 82),Z2031,Z3319,Z4029⟩,⟨Z1234,Z2235,Z3633,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1260 u26 26),Z2247,Z3644⟩,⟨(R Z403 u70 70),(R u63 Z1563 63),(R u123 Z2622 123),Z3880⟩,⟨(R u13 Z726 13),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R Z3961 u79 79)⟩,⟨Z1038,Z2044,Z3325,Z4035⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1329 82),(R u13 Z2294 13),Z3725⟩,⟨(R u65 Z452 65),(R (R Z1658 u94 94) u128 128),Z2697,Z3905⟩,⟨Z815,Z1892,(R u126 Z3010 126),(R Z3977 u79 79)⟩,⟨(R u82 Z1109 82),Z2097,Z3439,Z4053⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4146,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1400,(R u126 Z2365 126),Z3793⟩,⟨Z530,(R u98 Z1735 98),(R (R Z2778 u22 22) u62 62),Z3923⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z3091,Z3997⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3517,(R Z4070 u112 112)⟩⟩,⟨⟨Z332,Z1439,Z2458,Z3835⟩,⟨Z614,Z1789,(R Z2883 u55 55),(R Z3942 u14 14)⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),(R u63 Z3236 63),Z4018⟩,⟨Z1218,(R u123 Z2199 123),Z3601,(R Z4091 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4115 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1273,Z2258,Z3670⟩,⟨(R u13 (R u1 Z411 1) 13),(R u63 Z1571 63),(R Z2643 u119 119),Z3884⟩,⟨Z777,(R u98 Z1839 98),(R u123 Z2952 123),(R Z3965 u79 79)⟩,⟨Z1057,(R Z2059 u112 112),Z3335,Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4133 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1344,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3745⟩,⟨Z489,(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),Z1900,(R u127 (R u123 Z3050 123) 127),Z3982⟩,⟨Z1130,Z2112,Z3465,Z4057⟩⟩,⟨⟨⟨Z300,Z4150,Z300,Z300⟩,(R (R Z1420 u20 20) u26 26),(R u63 Z2385 63),Z3803⟩,⟨Z536,(R u98 Z1742 98),Z2783,Z3927⟩,⟨(R u82 Z910 82),Z1965,(R u123 Z3099 123),Z4003⟩,⟨Z1190,(R u98 Z2154 98),Z3540,Z4074⟩⟩,⟨⟨Z345,(R u30 (R u13 Z1453 13) 30),(R Z2511 u51 51),Z3842⟩,⟨(R u13 Z630 13),Z1794,Z2901,(R Z3946 u14 14)⟩,⟨Z967,Z2016,(R u63 Z3270 63),Z4022⟩,⟨Z1225,Z2223,Z3614,Z4095⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,Z1283,(R Z2270 u112 112),Z3689⟩,⟨(R u1 Z421 1),(R u30 Z1618 30),(R (R Z2671 u20 20) u51 51),(R Z3896 u14 14)⟩,⟨Z785,Z1854,Z2968,(R Z3969 u79 79)⟩,⟨Z1065,Z2067,Z3384,Z4043⟩⟩,⟨⟨⟨Z139,(R Z4137 u112 112),Z139,Z139⟩,(R Z1364 u59 59),Z2329,Z3758⟩,⟨Z512,(R u98 (R u65 Z1694 65) 98),Z2733,Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),(R u127 (R u123 Z3057 123) 127),Z3986⟩,⟨(R Z1153 u55 55),(R u34 Z2122 34),Z3489,Z4061⟩⟩,⟨⟨⟨Z309,(R Z4156 u51 51),Z309,Z309⟩,Z1426,(R u63 Z2394 63),Z3813⟩,⟨(R Z561 u79 79),Z1764,(R u126 Z2794 126),(R Z3931 u112 112)⟩,⟨Z917,(R Z1984 u55 55),(R Z3123 u128 128),Z4008⟩,⟨Z1210,(R u98 Z2163 98),Z3560,Z4080⟩⟩,⟨⟨Z353,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨Z710,(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),(R Z3951 u14 14)⟩,⟨(R u82 Z1000 82),Z2025,(R u63 Z3274 63),Z4026⟩,⟨Z1229,Z2229,Z3619,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4124 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1316 82),(R Z2275 u112 112),Z3718⟩,⟨(R u65 Z440 65),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2690,Z3900⟩,⟨Z796,(R Z1875 u5 5),(R u126 Z2997 126),(R Z3973 u79 79)⟩,⟨Z1072,Z2083,Z3424,Z4047⟩⟩,⟨⟨⟨Z184,(R Z4142 u51 51),Z184,Z184⟩,(R u123 Z1371 123),(R u126 Z2361 126),Z3764⟩,⟨Z524,(R u34 Z1723 34),(R (R Z2750 u119 119) u125 125),(R Z3918 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R u123 Z3068 123),Z3992⟩,⟨Z1158,(R u34 Z2131 34),Z3496,Z4066⟩⟩,⟨⟨⟨Z320,Z4163,Z320,Z320⟩,Z1433,(R u63 Z2401 63),Z3829⟩,⟨Z588,Z1778,Z2859,Z3936⟩,⟨Z948,Z1997,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4012⟩,⟨Z1214,(R Z2191 u59 59),Z3578,(R Z4085 u112 112)⟩⟩,⟨⟨Z399,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R u34 Z1812 34),Z2920,(R Z3956 u14 14)⟩,⟨(R u82 Z1010 82),Z2034,Z3320,Z4030⟩,⟨Z1235,Z2236,Z3635,(R Z4105 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
