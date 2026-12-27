import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 13490512009) (lf 3293473) (lf 141838208024582)) (node (lf 954862087519273109) (lf 14430150867) (lf 3449251) (lf 954862087519273109)) (node (lf 127005875298439) (lf 6510321741) (lf 127005875298439) (lf 127005875298439)) (node (lf 12081062034) (lf 62129722695729) (lf 12081062034) (lf 12081062034))) (node (node (lf 900812294652559497) (lf 14027432139) (lf 3391803) (lf 900812294652559497)) (node (lf 10537361547) (lf 1761367) (lf 1179664) (lf 10537361547)) (node (lf 8560118009301034123400) (lf 106390194929471084095471648) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12282380454) (lf 203416228479026) (lf 12282380454) (lf 12282380454))) (node (node (lf 1171471) (lf 113813078204559) (lf 3408215) (lf 1171471)) (node (lf 18143888220177) (lf 53332287348761) (lf 18143888220177) (lf 18143888220177)) (node (lf 1433647) (lf 128108608413863) (lf 1433647) (lf 1433647)) (node (lf 1414164371210584090) (lf 136905573990584) (lf 1414164371210584090) (lf 1414164371210584090))) (node (node (lf 97317584773263) (lf 114912858316945) (lf 3342697) (lf 97317584773263)) (node (lf 1482921) (lf 136904298930389) (lf 1482921) (lf 1482921)) (node (lf 62125695639569) (lf 136904835915945) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211393167559) (lf 8658034801) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 9799024774) (lf 15638012041) (lf 3326245) (lf 9799024774)) (node (lf 31337759301641) (lf 117661972979858) (lf 3391869) (lf 31337759301641)) (node (lf 3825541159) (lf 15101305045) (lf 3825541159) (lf 3825541159)) (node (lf 12148170901) (lf 13577380161131920359472) (lf 12148170901) (lf 12148170901))) (node (node (lf 9597722763) (lf 15906513101) (lf 3547567) (lf 9597722763)) (node (lf 1269907) (lf 52232641470487) (lf 1277980) (lf 1269907)) (node (lf 352267) (lf 123709823844560) (lf 352267) (lf 352267)) (node (lf 66524279119897) (lf 958517) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 113809185431687) (lf 114363102445710) (lf 3318163) (lf 113809185431687)) (node (lf 1297054836503805968) (lf 66526963769417) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11142112670088899641358) (lf 15503769766) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 499757) (lf 7315628093) (lf 499757) (lf 499757))) (node (node (lf 7674638256168252850316) (lf 123709085573265) (lf 3539307) (lf 7674638256168252850316)) (node (lf 30239724216359) (lf 136904298930329) (lf 30239724216359) (lf 30239724216359)) (node (lf 132503030849705) (lf 1117020816129196200) (lf 132503030849705) (lf 132503030849705)) (node (lf 127008023109831) (lf 3187075) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13355786375) (lf 1486230763086635018) (lf 3457327) (lf 13355786375)) (node (lf 972865490711117960) (lf 14295916693) (lf 3383707) (lf 972865490711117960)) (node (lf 11879653543) (lf 123709890928797) (lf 11879653543) (lf 11879653543)) (node (lf 1499191) (lf 132506990543024) (lf 1499191) (lf 1499191))) (node (node (lf 11476787339) (lf 52232104534087) (lf 3244363) (lf 11476787339)) (node (lf 121506572230805) (lf 12617996333166656798742) (lf 1425454) (lf 121506572230805)) (node (lf 7315365933) (lf 843875) (lf 7315365933) (lf 7315365933)) (node (lf 136901614297269) (lf 13872528070710125199448) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13892706443) (lf 53331750412361) (lf 3514795) (lf 13892706443)) (node (lf 10805780625) (lf 136903762043093) (lf 10805780625) (lf 10805780625)) (node (lf 97318524477583) (lf 66527500755017) (lf 97318524477583) (lf 97318524477583)) (node (lf 4228309039) (lf 1711438234393477180) (lf 4228309039) (lf 4228309039))) (node (node (lf 10403094675) (lf 123709085524113) (lf 3482023) (lf 10403094675)) (node (lf 56628540137479) (lf 1810587) (lf 56628540137479) (lf 56628540137479)) (node (lf 1080961229026295952) (lf 199018852991018) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 963883583378350214) (lf 3326211) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 891803995215036551) (lf 113263389532298) (lf 3424567) (lf 891803995215036551)) (node (lf 1269787) (lf 16443482325) (lf 3506559) (lf 1269787)) (node (lf 12416589993) (lf 6376054863) (lf 12416589993) (lf 12416589993)) (node (lf 101717107957927) (lf 7852417075) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13624500363) (lf 12322848423038629232654) (lf 3457359) (lf 13624500363)) (node (lf 10738679950) (lf 14497276102) (lf 1835104) (lf 10738679950)) (node (lf 12685025453) (lf 1612345848116297798) (lf 12685025453) (lf 12685025453)) (node (lf 1116994424494424216) (lf 136905641238713) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 13892968591) (lf 62127843434513) (lf 3457383) (lf 13892968591)) (node (lf 123705863938193) (lf 123709622509721) (lf 123705863938193) (lf 123705863938193)) (node (lf 96768768655502) (lf 13282196226605859799080) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745101) (lf 210015311609918) (lf 1745101) (lf 1745101))) (node (node (lf 14161436819) (lf 1728595) (lf 3473779) (lf 14161436819)) (node (lf 127005875314855) (lf 1663131) (lf 127005875314855) (lf 127005875314855)) (node (lf 434227) (lf 892973) (lf 434227) (lf 434227)) (node (lf 7047094345) (lf 3482023) (lf 7047094345) (lf 7047094345))))) (node (node (node (node (lf 1138823) (lf 14564335817) (lf 3178789) (lf 1138823)) (node (lf 47830433718279) (lf 118211795902611) (lf 3187075) (lf 47830433718279)) (node (lf 819750800968704134) (lf 6510321693) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1482805) (lf 13577380161132188991568) (lf 1482805) (lf 1482805))) (node (node (lf 1812062219) (lf 14832738507) (lf 3473723) (lf 1812062219)) (node (lf 1286299) (lf 52232775721043) (lf 123154966773776) (lf 1286299)) (node (lf 1400875) (lf 106390194929471083827036192) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 2007157) (lf 1515577) (lf 1515577))) (node (node (lf 43433863553039) (lf 114363102478534) (lf 3424599) (lf 43433863553039)) (node (lf 53328528777241) (lf 66526426882073) (lf 53328528777241) (lf 53328528777241)) (node (lf 26941189316623) (lf 15571148998) (lf 26941189316623) (lf 26941189316623)) (node (lf 4094074909) (lf 136904768684216) (lf 4094074909) (lf 4094074909))) (node (node (lf 114909770817679) (lf 123709085573321) (lf 3391851) (lf 114909770817679)) (node (lf 1482925) (lf 123709622493337) (lf 1482925) (lf 1482925)) (node (lf 97318524526737) (lf 136905372803273) (lf 97318524526737) (lf 97318524526737)) (node (lf 127007486189767) (lf 8658034785) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 1105927) (lf 1663051) (lf 3359023) (lf 1105927)) (node (lf 101715631349909) (lf 14564368595) (lf 3416479) (lf 101715631349909)) (node (lf 7046766631) (lf 15101305037) (lf 7046766631) (lf 7046766631)) (node (lf 16443154611) (lf 132506789224625) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403029131) (lf 15906611405) (lf 3178821) (lf 10403029131)) (node (lf 1269899) (lf 12617996333166656897094) (lf 113260167282716) (lf 1269899)) (node (lf 96218878664843) (lf 123709823844512) (lf 96218878664843) (lf 96218878664843)) (node (lf 66524279021593) (lf 136905641074869) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 11745239183) (lf 113813011087502) (lf 3375457) (lf 11745239183)) (node (lf 10805813401) (lf 53332287234073) (lf 10805813401) (lf 10805813401)) (node (lf 11142112669538808283150) (lf 1908841) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 499741) (lf 1711438234930479196) (lf 499741) (lf 499741))) (node (node (lf 1204243) (lf 132506252353741) (lf 3375473) (lf 1204243)) (node (lf 56628540153895) (lf 1810643) (lf 56628540153895) (lf 56628540153895)) (node (lf 132503030849681) (lf 1117024664621220008) (lf 132503030849681) (lf 132503030849681)) (node (lf 118211393151111) (lf 3227907) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 11208351879) (lf 13893214411) (lf 3522863) (lf 11208351879)) (node (lf 972878685320454292) (lf 14832836821) (lf 3408255) (lf 972878685320454292)) (node (lf 12416524455) (lf 123709890863261) (lf 12416524455) (lf 12416524455)) (node (lf 11437260579666835947558) (lf 132506722107568) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 13624270987) (lf 12322848423588720623686) (lf 3359055) (lf 13624270987)) (node (lf 8117414155484147122316) (lf 119311441748167) (lf 1490998) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 1892455) (lf 11879686315) (lf 11879686315)) (node (lf 101717107875993) (lf 13872528070710125199416) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 11745222791) (lf 44535523123217) (lf 3359079) (lf 11745222791)) (node (lf 15100813465) (lf 119311441764505) (lf 15100813465) (lf 15100813465)) (node (lf 96218744414351) (lf 66527500754985) (lf 96218744414351) (lf 96218744414351)) (node (lf 178126521466952) (lf 1056863) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 12013707411) (lf 132506252353681) (lf 3359091) (lf 12013707411)) (node (lf 100617059377319) (lf 1728715) (lf 100617059377319) (lf 100617059377319)) (node (lf 1080961228892078224) (lf 199018181902378) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1035941177416278150) (lf 3350935) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 900803498022609030) (lf 1679437) (lf 3522871) (lf 900803498022609030)) (node (lf 1946378259) (lf 14832803989) (lf 3539327) (lf 1946378259)) (node (lf 15637815465) (lf 1843297) (lf 15637815465) (lf 15637815465)) (node (lf 101167352135846) (lf 203417436569682) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 15944059559947) (lf 114912858300615) (lf 3490127) (lf 15944059559947)) (node (lf 1310862) (lf 14430126278) (lf 1884262) (lf 1310862)) (node (lf 11879686285) (lf 1612345848116297766) (lf 11879686285) (lf 11879686285)) (node (lf 1414164371881738282) (lf 136904835801273) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 7600842263877932630150) (lf 62128917192721) (lf 3506535) (lf 7600842263877932630150)) (node (lf 1008894837687255184) (lf 136903762043081) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 96218677297294) (lf 136905372803303) (lf 96218677297294) (lf 96218677297294)) (node (lf 14228750536) (lf 1056889) (lf 14228750536) (lf 14228750536))) (node (node (lf 945853788618653843) (lf 5839167571) (lf 3375481) (lf 945853788618653843)) (node (lf 100617059360903) (lf 120960373571738) (lf 100617059360903) (lf 100617059360903)) (node (lf 450611) (lf 132507057627309) (lf 450611) (lf 450611)) (node (lf 14027399367) (lf 3547567) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204359) (lf 15638077641) (lf 3195173) (lf 1204359)) (node (lf 47832447000599) (lf 14295916691) (lf 3219847) (lf 47832447000599)) (node (lf 1035923583082487942) (lf 6241820701) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7852204085) (lf 13577380161132188991536) (lf 7852204085) (lf 7852204085))) (node (node (lf 2885902347) (lf 15906480331) (lf 3522875) (lf 2885902347)) (node (lf 10537361555) (lf 52232775720983) (lf 85772107743256) (lf 10537361555)) (node (lf 368683) (lf 123709890961569) (lf 368683) (lf 368683)) (node (lf 66524279136297) (lf 991349) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 9731956875) (lf 936862535504150670) (lf 3473751) (lf 9731956875)) (node (lf 53328528777233) (lf 66526963769429) (lf 53328528777233) (lf 53328528777233)) (node (lf 11142112670088899674150) (lf 15571148966) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 499765) (lf 7852630077) (lf 499765) (lf 499765))) (node (node (lf 97317584773261) (lf 132505178595529) (lf 3441003) (lf 97317584773261)) (node (lf 12081004712) (lf 136904298930377) (lf 12081004712) (lf 12081004712)) (node (lf 132503030849709) (lf 136905372803241) (lf 132503030849709) (lf 132503030849709)) (node (lf 127008023060679) (lf 8657969249) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 9597689991) (lf 5302231115) (lf 3408175) (lf 9597689991)) (node (lf 101715631349897) (lf 14832804051) (lf 3441021) (lf 101715631349897)) (node (lf 7046832169) (lf 15101304989) (lf 7046832169) (lf 7046832169)) (node (lf 12416622741) (lf 132506990739664) (lf 12416622741) (lf 12416622741))) (node (node (lf 11476770955) (lf 8707854109071898132620) (lf 3293509) (lf 11476770955)) (node (lf 51129505521691) (lf 12617996333166656897046) (lf 117658213859356) (lf 51129505521691)) (node (lf 11544125578) (lf 123709823778976) (lf 11544125578) (lf 11544125578)) (node (lf 11511308765289616048152) (lf 16443408564) (lf 11511308765289616048152) (lf 11511308765289616048152))) (node (node (lf 13892722831) (lf 1712209) (lf 3408225) (lf 13892722831)) (node (lf 10805813393) (lf 66526963769369) (lf 10805813393) (lf 10805813393)) (node (lf 97318524510375) (lf 66528037642343) (lf 97318524510375) (lf 97318524510375)) (node (lf 516151) (lf 1711438234930479164) (lf 516151) (lf 516151))) (node (node (lf 5570224147) (lf 123709085556881) (lf 3408241) (lf 5570224147)) (node (lf 30239724199943) (lf 14832787611) (lf 30239724199943) (lf 30239724199943)) (node (lf 797232803100295312) (lf 199018853187658) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 127007486173319) (lf 3252619) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 13355835527) (lf 13758980235) (lf 3359031) (lf 13355835527)) (node (lf 972878684850651272) (lf 16443449557) (lf 3441023) (lf 972878684850651272)) (node (lf 11342766217) (lf 6510338135) (lf 11342766217) (lf 11342766217)) (node (lf 11437260579666835947542) (lf 1085497268139327664) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 11476885643) (lf 12322785372643846045710) (lf 3408207) (lf 11476885643)) (node (lf 10805797007) (lf 14497276114) (lf 1687630) (lf 10805797007)) (node (lf 11611234445) (lf 57731273482279) (lf 11611234445) (lf 11611234445)) (node (lf 136901614297257) (lf 13872528070710125068344) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13892706439) (lf 62128917192783) (lf 3408231) (lf 13892706439)) (node (lf 15100813457) (lf 123709622509769) (lf 15100813457) (lf 15100813457)) (node (lf 96768768688294) (lf 66528037642281) (lf 96768768688294) (lf 96768768688294)) (node (lf 1679561) (lf 1056831) (lf 1679561) (lf 1679561))) (node (node (lf 12013756563) (lf 8265082710607389065360) (lf 3391859) (lf 12013756563)) (node (lf 127005338443943) (lf 14161633435) (lf 127005338443943) (lf 127005338443943)) (node (lf 1466419) (lf 1941613) (lf 1466419) (lf 1466419)) (node (lf 1035945575462789254) (lf 3416479) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 900812294115631238) (lf 5436448843) (lf 3211577) (lf 900812294115631238)) (node (lf 1946378251) (lf 16443416725) (lf 83572547584016) (lf 1946378251)) (node (lf 12416524425) (lf 106390194929471084095537232) (lf 12416524425) (lf 12416524425)) (node (lf 12349530290) (lf 203417436569650) (lf 12349530290) (lf 12349530290))) (node (node (lf 24740957921293) (lf 114912858300559) (lf 3539279) (lf 24740957921293)) (node (lf 1261710) (lf 1777753) (lf 1966192) (lf 1261710)) (node (lf 15906250925) (lf 1612345848116068390) (lf 15906250925) (lf 15906250925)) (node (lf 1414164371881738266) (lf 136905574121688) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 44533509529617) (lf 123709085573325) (lf 3539303) (lf 44533509529617)) (node (lf 160532187676712) (lf 119311441666201) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 132506789404873) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 1056881) (lf 1630279) (lf 1630279))) (node (node (lf 954862087250813074) (lf 5839151123) (lf 3408249) (lf 954862087250813074)) (node (lf 127005875364007) (lf 1810525) (lf 127005875364007) (lf 127005875364007)) (node (lf 417811) (lf 15906472108) (lf 417811) (lf 417811)) (node (lf 14564270279) (lf 3383707) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1204363) (lf 15638143177) (lf 3309861) (lf 1204363)) (node (lf 47832446984199) (lf 14430134419) (lf 3375485) (lf 47832446984199)) (node (lf 1035927981531652230) (lf 6241755165) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12416622771) (lf 13577380161132188794928) (lf 12416622771) (lf 12416622771))) (node (node (lf 5033385995) (lf 14832771277) (lf 3350935) (lf 5033385995)) (node (lf 10537361547) (lf 52232641470535) (lf 1245208) (lf 10537361547)) (node (lf 385067) (lf 123709890896033) (lf 385067) (lf 385067)) (node (lf 66524279136281) (lf 958549) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 9731956871) (lf 114363102478478) (lf 3490135) (lf 9731956871)) (node (lf 53328528744465) (lf 53332287332377) (lf 53328528744465) (lf 53328528744465)) (node (lf 11142112670088899674126) (lf 127558852591782) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 4094009373) (lf 7852499005) (lf 4094009373) (lf 4094009373))) (node (node (lf 7674638247921714299016) (lf 132506252353743) (lf 3457387) (lf 7674638247921714299016)) (node (lf 1368103) (lf 123709622395033) (lf 1368103) (lf 1368103)) (node (lf 97318524493969) (lf 1080992019110232232) (lf 97318524493969) (lf 97318524493969)) (node (lf 118210990497927) (lf 3162371) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 11208302727) (lf 5302214667) (lf 3440943) (lf 11208302727)) (node (lf 119309428072601) (lf 16443416787) (lf 3359103) (lf 119309428072601)) (node (lf 7046897705) (lf 14832738461) (lf 7046897705) (lf 7046897705)) (node (lf 16443187381) (lf 132506990739632) (lf 16443187381) (lf 16443187381))) (node (node (lf 10403045515) (lf 1695823) (lf 3342661) (lf 10403045515)) (node (lf 88521223397517) (lf 12617969311018801217558) (lf 126454307012636) (lf 88521223397517)) (node (lf 7315234859) (lf 123709555343520) (lf 7315234859) (lf 7315234859)) (node (lf 101717107974297) (lf 2039929) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 11745222795) (lf 53331750412365) (lf 3490145) (lf 11745222795)) (node (lf 15100813469) (lf 123709622509781) (lf 15100813469) (lf 15100813469)) (node (lf 97318524510351) (lf 62129454243913) (lf 97318524510351) (lf 97318524510351)) (node (lf 516143) (lf 1711438234930348092) (lf 516143) (lf 516143))) (node (node (lf 5570256915) (lf 132506252353737) (lf 3457393) (lf 5570256915)) (node (lf 56628540203047) (lf 1810635) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080961229026328720) (lf 199018853187626) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1035945575865450695) (lf 3293443) (lf 1035945575865450695) (lf 1035945575865450695)))) (node (node (node (lf 13356032135) (lf 13893197963) (lf 3408183) (lf 13356032135)) (node (lf 972878685320454280) (lf 14564368533) (lf 3473791) (lf 972878685320454280)) (node (lf 15637749927) (lf 6510338127) (lf 15637749927) (lf 15637749927)) (node (lf 11437260579116744491030) (lf 7852548147) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 13624369291) (lf 12322848423588720590862) (lf 3440975) (lf 13624369291)) (node (lf 1310874) (lf 118761685926086) (lf 1753174) (lf 1310874)) (node (lf 15906218155) (lf 57731273252903) (lf 15906218155) (lf 15906218155)) (node (lf 136901614297241) (lf 13872528070709319761976) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 113811198697607) (lf 53331750412305) (lf 3424615) (lf 113811198697607)) (node (lf 123705863938201) (lf 136904298930391) (lf 123705863938201) (lf 123705863938201)) (node (lf 96768768688270) (lf 13282160193960348811304) (lf 96768768688270) (lf 96768768688270)) (node (lf 1745097) (lf 778303) (lf 1745097) (lf 1745097))) (node (node (lf 14161240211) (lf 8855378520966094717072) (lf 3424627) (lf 14161240211)) (node (lf 100616656707719) (lf 1728667) (lf 100616656707719) (lf 100616656707719)) (node (lf 3691421747) (lf 925805) (lf 3691421747) (lf 3691421747)) (node (lf 7047028807) (lf 3449251) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 900812294652502150) (lf 7315529805) (lf 3359035) (lf 900812294652502150)) (node (lf 10537361555) (lf 9003002018649834406036) (lf 85771570872336) (lf 10537361555)) (node (lf 15637881001) (lf 106390194929471084095537184) (lf 15637881001) (lf 15637881001)) (node (lf 12349530278) (lf 203417436438578) (lf 12349530278) (lf 12349530278))) (node (node (lf 774704907479523466) (lf 114912858267791) (lf 3162451) (lf 774704907479523466)) (node (lf 1318945) (lf 66526963769431) (lf 2031736) (lf 1318945)) (node (lf 15906349229) (lf 1612345298024710182) (lf 15906349229) (lf 15906349229)) (node (lf 1414164371881672730) (lf 136905574121656) (lf 1414164371881672730) (lf 1414164371881672730))) (node (node (lf 82209907356971112272592904) (lf 132505178595533) (lf 3211625) (lf 82209907356971112272592904)) (node (lf 1417385) (lf 136903762043033) (lf 1417385) (lf 1417385)) (node (lf 62125695688721) (lf 136904835915977) (lf 62125695688721) (lf 62125695688721)) (node (lf 56630687948871) (lf 1056865) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 954862087519248530) (lf 1522263958689046546) (lf 3424633) (lf 954862087519248530)) (node (lf 127005338427527) (lf 6510321749) (lf 127005338427527) (lf 127005338427527)) (node (lf 100617462112403) (lf 1974385) (lf 100617462112403) (lf 100617462112403)) (node (lf 15638012103) (lf 3522833) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def p2394387 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1306250815f0961 0x91a261c20303b5 0xe22262c24b03f6 0x124422944c78982) (w 0x132e240840e8993 0x120423f44cd88ae 0xb7616e81da899f 0xec2268c4910815)) (q (w 0x12641ec44d3869a 0xff424783d88933 0x11ea26bc47b09ab 0x11fc1da44d98922) (w 0x1244247447f87ee 0xc8c26dc3d90896 0x1326264847a89bb 0x3742168449080d))) (q (q (w 0x135c1da442d83a6 0x11661fc845889bf 0x44c0ce44e1867e 0x134e26b84d289c7) (w 0x67226bc4d90829 0x88426144e58346 0x11aa274c24909cf 0x123e24784eb8922)) (q (w 0x11aa276c0ef0289 0xfec24d44d189a2 0x73c25844ef87b2 0x13a6274824a89e3) (w 0x51a263c34d098d 0x35405d44f3824e 0xe4c114838e89eb 0x3e007801e89ef)))) (q (q (q (w 0x80e0fd82030571 0x13e600b81e50209 0x7ec0f9825f03b5 0x13f60b2838e89f7) (w 0xd1227fc28b09cd 0x12ec1ad850181fa 0x12fc25e84b10966 0x1224245844c8a07)) (q (w 0x14160278008889b 0x113a283c3fd090d 0x11c421c444f88a2 0x1426137832e8873) (w 0x108221dc4510875 0x12541ec450b8916 0x13be277841a892b 0x1042169c2d305b9))) (q (q (w 0xc5425b42dd87f2 0x9740ed43158972 0x22286c4b50823 0x110a287c0a90156) (w 0xfec20945118902 0xac428884368827 0x3f40d04511846e 0x145624584888a27)) (q (w 0x101228bc2df0781 0x107606e841d090a 0x76a28cc1b70339 0xfcc204451b8612) (w 0x13c05c43f381ba 0x147614382b48813 0xa1c28fc0510011 0x13c05e4521896a))))) (q (q (q (q (w 0x147e28f84b48a47 0x105a292c0590179 0x142e0cb81bd0a16 0x10ca293c0a9016d) (w 0x8dc22585298922 0x14b61ed84be8a57 0x10da20cc4cb0831 0x3f40ad44cb8902)) (q (w 0x14c61a6833c8a5f 0x1c414d80b100fd 0x12dc28884b48163 0x1fe0c4807e8537) (w 0xda20c4c2830569 0x14461c8838f040a 0x11ba299c18b0301 0xe941da446f87f2))) (q (q (w 0x134626883848a6b 0x11ca23bc48108ed 0x32c05b44918922 0xf3c28384728a6f) (w 0xf4c0bd81cb073a 0x52c20c81928a0f 0x10661eb817b024e 0xa9e1d082a7067d)) (q (w 0x100c241c48307cd 0x11d229cc0dd0002 0xa940ca453b8916 0xfd423d8417076a) (w 0xf4c239847507fa 0x135c1da42a587ae 0xe7c15482a3032a 0xa8e1eb83d3054a)))) (q (q (q (w 0xcfa152c1270295 0x5d40cd42a981ce 0xfa41f380008337 0x105e23f848c87cf) (w 0xa8a236c51508d9 0xe7a151c3a5034e 0x4cc096447f874a 0x76a246c15b02b2)) (q (w 0x3bc0a5453d84ca 0xfee1fd84248a7f 0xcfa212c3a5079d 0x15405d454181de) (w 0x13ae27584328a87 0x14fa268c4d1028d 0x11c4233453f87ae 0x151601a815a88e3))) (q (q (w 0x6ea2a3c48b08c5 0x115c153454987f6 0x103c1fa83f708ea 0xa9e1eb814b081a) (w 0x12c223ac2670651 0xddc1e8454b80b2 0x12fc1a583bc8a9b 0xbea2a7c4c70712)) (q (w 0x9740ed8309050a 0x154287851f04c6 0x12d418a824b0486 0x2f22a8c4b70632) (w 0xc6425a8551047e 0xa2c1944553896e 0x143c17d83150aa6 0x12f22a9c551002e)))))) (q (q (q (q (q (w 0xdc41ba8377071a 0xfac1f684310422 0xabc04e80830002 0x10842318443037e) (w 0xfd41fb821b0682 0x103420781db03ea 0x52c15e81fd0396 0x49c19484a70952)) (q (w 0x152c11f80d3019e 0x1ac05e80b70082 0xbec13c85530512 0x12d418a80e707ae) (w 0x5c28781dd0632 0x672108c4b70aa2 0x49c153811302ea 0x152c1988107020a))) (q (q (w 0x91c25d804100b2 0xc2c0ed826303c6 0xc5407382110612 0x5c25b8319096a) (w 0x69c25f42118aa2 0x129c15184be854f 0xca40ed82e305c2 0x12d4109823b03c6)) (q (w 0x15405e42a38632 0xa8c08b834287d7 0xbbc18a81070206 0x12d410882f907d6) (w 0x12dc259817b0632 0x12d410882f90a4a 0x202151c4b70632 0x67403d818d052e)))) (q (q (q (w 0xfd421081bb02ea 0x12a40a581cb081a 0x34c06781270652 0x2dc020854b047a) (w 0xfac00482a3017a 0x85c17982f905de 0xc5418c84b50422 0x20607383d7096e)) (q (w 0xb3c16a821303b5 0x76a108c23d0652 0xaec15a81e1059e 0xa8e17c80bc852f) (w 0x7ca108c0810422 0x10c615a83ed83fa 0xa1c07e84438576 0xcc06a800900b6))) (q (q (w 0x20428780bd016e 0x2f412082ba8aa3 0x8442a84553850e 0x143c2a980088423) (w 0x154e18b84b5042e 0x155616a81e10571 0xa34194823b0571 0x155414b81db0516)) (q (w 0x155411182108aab 0x2042a984b90aa2 0x154600982488423 0x5c15d82f50179) (w 0x84604082110026 0x115c1b98231067d 0x103c1fa83f708c6 0xcc4093814b081a))))) (q (q (q (q (w 0xbdc05e423187ae 0x4c17ac0170576 0xddc1c343f78102 0x9ac25e84c1081f) (w 0x13e419481db049a 0xad415c828105d6 0x12fa27cc08107a6 0x13e415e82d70a6a)) (q (w 0x6ec0ba819d0346 0x8c425d80f90396 0xfd4235847b0842 0x52c205840d07fa) (w 0xf5c1e984b1024e 0x35405e804101ce 0x12e405b80cf0952 0x2041fb850f062e))) (q (q (w 0xbec19282b48463 0x2402782308817 0x2f405b840b050e 0x20418b84b90a1e) (w 0x115a108c3f70422 0x133419f42318902 0x12ec09383310296 0x12c415d81dd03d2)) (q (w 0x2f402080590a42 0xfdc07383d70a1e 0x8460408211096a 0x672205c4e30209) (w 0x7a412544818302 0x12d4131850c899b 0x76c185832889c7 0x90c14081e10566)))) (q (q (q (w 0x1436017824689f3 0x76a27cc4e309f1 0x72c25445218616 0x154e00b82ba8a6b) (w 0x80c15a829303b5 0x154c28782fb044e 0x7a408345558102 0x154c123824300b2)) (q (w 0x41e2aa82110102 0xad22aac059048d 0xc2c28d808105aa 0x12e42a9850f05f6) (w 0x20408384b5062e 0xca41018080820f 0x41c04082d505d6 0x106402784b08aa7))) (q (q (w 0x10400981a70012 0xb5c05e84a7097e 0x12cc04080e705b2 0xf0c25f45578422) (w 0x40c20c8113034e 0x241a0804f0962 0xae4020801503e6 0x12cc04080e7017a)) (q (w 0xcac06984a70422 0xa1c2a9822f0aae 0x20408382eb05ee 0x106427c84b48833) (w 0x147a20cc1070102 0x106227cc4b500aa 0x106608380810502 0x13e425a80170495))))))) (q (q (q (q (q (q (w 0x106425c8317050e 0x2f228fc081020e 0x13e428f85538a1e 0x106425c8317050e) (w 0x154a083c081020e 0xef425f4419802e 0x10c228fc3a3074a 0xcc00482870482)) (q (w 0x13642194431802e 0x9641d28235076a 0xe3406a84bd0942 0x69c1118225065a) (w 0x129c25f84e703b6 0xaf416c82d7059e 0x10c40f28341056a 0x2418b84b9050e))) (q (q (w 0x1041208033096a 0xf4c0ee80170832 0x82c10884b30102 0xa1c15d4211820e) (w 0x20600482110102 0x2f2108c1070066 0x84405e43418152 0x2060838081006e)) (q (w 0x202083c4ff0571 0x46c1b4408187ee 0x76a108c38d0722 0x12ca1fbc2cf05aa) (w 0x10660d181a7033e 0xcb2218c1eb0575 0xb940ed44d9819e 0x13fe0ba81a089cf)))) (q (q (q (w 0x108c29f81bb0966 0x119c1fa83f9081a 0x12ec198837308c6 0x2041eb83490396) (w 0xa8c12080410416 0xcb406784a90a96 0x49c151823d05de 0x13e211ec2a30a96)) (q (w 0xc5415d82ef850e 0xa8c1178241047a 0x12dc17982ba847b 0xbce11e84b50632) (w 0x5ec231c1a10965 0x9fc1cf853f82ea 0x74c21583e9087e 0x8d41e78253060a))) (q (q (w 0xfd421984730912 0xed423d847d07fa 0x106425083a50396 0xcb406780d50952) (w 0x88c11084a7097e 0xfdc16c82d70436 0x1ac14382b5057a 0xbcc0ee80150012)) (q (w 0x104105808107a6 0xc5c25c82a30066 0x8f425a8319096e 0x86e1fb82b88067) (w 0xcc41fe84730735 0xd241da84bb08f6 0x2041e98419074a 0x12fc25382bd04f2))))) (q (q (q (q (w 0xaec15c82d905ae 0x143c02a824a8443 0xa1427c422385f6 0x12d4121824b09c6) (w 0x12dc18c84b50446 0x92a110c0330442 0xc5c14384b509f2 0x88418a84b90576)) (q (w 0x138c12142218066 0x80c14681da8447 0x90c11082270576 0x86a101c033096a) (w 0x80c18b84b90616 0xc2411142038442 0x12dc18a8319096a 0x80e01982210406))) (q (q (w 0xef41e1818f0759 0x51419a836e831f 0x11ac2068467070a 0x108c1fe83f507f2) (w 0xddc0df841f0842 0x49c1eb83d30396 0x91c00a850e8437 0x6f2110c2030066)) (q (w 0x11ec1fe841f0a7e 0x10641d281cb076a 0xb6416b84a7097e 0xf5c1e982b5057a) (w 0xacc19442238102 0x28c25480990446 0x12d418c84b70406 0xc2429042358442)))) (q (q (q (w 0x143c0f38235047b 0x88425a8319096e 0xbac15a41e78406 0xc2c0ed820303fa) (w 0xb0c20b42218612 0x147c25f83cf0832 0x2dc06984a7031e 0x7f417e808107a6)) (q (w 0x88425b820303fe 0xc2418581db0396 0x8860f3830d0952 0xabc210848b0881) (w 0x49c0bd80850376 0x6842a581cb0966 0x1e425a84a9094e 0xc6406780bd01a6))) (q (q (w 0xa2c15984b70512 0x9e41968329057a 0xf5c0f3822105f6 0x80c0ee80330102) (w 0x86e260821a83cf 0x8861d282c30769 0x5ba10dc21b0961 0x153a0b7c17101be)) (q (w 0x4820b8c4c107a6 0x64c19e81a30696 0x684259817b01de 0x2041eb80e10302) (w 0xce2090c20303ba 0xef425f834d0662 0x1054229812106ce 0x6c0b8846b07fa)))))) (q (q (q (q (q (w 0x9340ee80bb01a6 0x12c425d84bd03f6 0x2401a815b02de 0x9a40408203047e) (w 0xa3c05e81e704ce 0x7ac16782970506 0x80c11f84e303d2 0x6e0f384b504ba)) (q (w 0x7d4001848d0435 0x143a090c0810976 0x28c254812103da 0x12f400d80bd0132) (w 0x12d411f826904ce 0x6e10181e703f6 0x28c25482f70445 0x6c18c84b70132))) (q (q (w 0xddc09384d08243 0x12f425884c10696 0x18c135804f068a 0xcac0ed800903e6) (w 0xa041438041002a 0x48417d80bd0566 0x6c1178319096e 0xcc04083d707a6)) (q (w 0x6e10181e703f6 0x7ec00d82270a35 0x141a00dc20303ce 0x67c25f84b3074a) (w 0x12a406d808f05be 0xbf414981db061e 0xad402681e10102 0x2f41778331016e)))) (q (q (q (w 0x7a425d81eb0a1e 0x80c25c8317096a 0xbbc17d801b062a 0x12d40f5850f017a) (w 0x6c18a84b9062e 0x12ea00dc0330406 0x46c1e140338662 0x56c09581730232)) (q (w 0x98c208406382b2 0x48602c824a8103 0x1d40b7c40b0341 0x4241842a82e3) (w 0x9bc0ed417383a6 0x79e02280b883c3 0x80e19782270655 0x137a10dc17f0339))) (q (q (w 0x136c18f4223874a 0x92e16b82b4846b 0xdb2129c22b06f9 0x80400f426386ee) (w 0xe4a008c11d0022 0xb8c0ed401f86b6 0xb84273411d85ce 0x78613581e084ff)) (q (w 0xe4c1c6813d04a5 0xa0e0f482ba84a7 0xf6201bc0370a19 0x34405d428d8926) (w 0xabe27781948547 0xc8a159c49707b1 0xc0c11a42e784a2 0xbbe245828c85d7))))) (q (q (q (q (w 0x6cc0cf42f38912 0x10bc0e9430581ee 0x14602880bc83a7 0x126a184c451088d) (w 0x7061ec81c107f6 0xaba186c4290835 0x90a18ac085034e 0x7d419ac247002a)) (q (w 0xb5c19443858486 0xfa624783d887a7 0xd121fac34d0671 0xd861b083f981f2) (w 0xd0c1a2801703e1 0xbbe177842087fb 0xd6c1de440b837e 0x45e08b8366881b))) (q (q (w 0xce419f810b06b1 0x105629583228823 0x115a177c2ef0379 0x136c19044178996) (w 0x106e1ad838c8833 0x1fa007c115001d 0x734285407f80e6 0xa6e00d829a822b)) (q (w 0x2031c04f00c5 0xfc400043ef87de 0xfc620180dc8003 0x372201c40501b9) (w 0x126c1ec40dd880e 0xffe21483fe87b3 0x1002201c4850805 0x11241f744018892)))) (q (q (q (w 0x6213800087df 0xe4a202c3e1098d 0xdf409e80df06d2 0xd441a9842c880f) (w 0x107e002816e86a7 0xdf2210c3e9070d 0x108e1c68393027a 0xcb21c1c3e90705)) (q (w 0x109e189826d01b2 0xe1e1c3846d0799 0x7741a580e7068d 0x10a60ba84e4868f) (w 0x1152210c3770841 0x117c1ab442b8a2a 0x11c05d442f8806 0x10fe06980ba8867))) (q (q (w 0x107a220c35b07f9 0xd2c1c6441f80f2 0xd5e0878356888f 0xed21e5c3770795) (w 0xae21abc3b106ae 0x113418f43b583ba 0xe941e54449879e 0xd240ff83448797)) (q (w 0x114603a819c889b 0xcaa229c1e10659 0x108a22bc453059e 0x40a1aec1d506ba) (w 0x119e1a28343002e 0x6840cf81870301 0xae2239c10108db 0xf020f2c1e505b6)))))))) (q (q (q (q (q (q (q (w 0xd8c0ed447d857a 0xb6c16881da8907 0x12161af834285a3 0x12261a181fd07f9) (w 0x1034245c299031d 0x89c261448f86b6 0xd8c0c744938526 0x68c0cd449783ae)) (q (w 0x125423b839a8337 0x130e12683908937 0x90e12181fd0709 0xe32263c28f03b5) (w 0x97c29e44cb844a 0x101e112840684bf 0x842265c4cb0845 0x90417d4407880e))) (q (q (w 0x4a41b942418576 0x13460f482b88253 0x40a242c1e30909 0x8a40ed41038222) (w 0xb4e16982b889b7 0xe32271c29903b5 0x452115c1db0456 0xd6c1a1411582f6)) (q (w 0x97612e827e89cb 0x1122273c2950759 0xe1a224c303018a 0x6ac1db438787aa) (w 0x220d5c3d506aa 0x33c05b4355813e 0x141e294823689df 0x13a2285c1cb07a1)))) (q (q (q (w 0x10c40f582b90516 0xc4c18881da83d7 0x4c0a881028517 0x10c60b281568207) (w 0x922274c0f50689 0x132419e450d80b2 0x146e1a684c9876e 0xef207ac0f502a9)) (q (w 0xe2c0ab448b8916 0x48617c81208a3f 0xd424642f9802e 0x41c124452182b6) (w 0x14ae1bc83cc820f 0xbea29ec2870885 0x3f40cf42198432 0x23e04780da8a7f))) (q (q (w 0x91a2a7c137071d 0x84627d8211044a 0x120227dc0ab0171 0x11b408280e10226) (w 0x516209814481c3 0xa0a240c17b0325 0x41e0f484cd020e 0xaec15a801507d9)) (q (w 0x384009846c87db 0xed615e83b4899b 0x155e00980150691 0x99421181ff0491) (w 0x15661ad83448847 0x7340bb81c50375 0xcbc188808082ef 0xcc41b740818656))))) (q (q (q (q (w 0x39c27f455b824e 0x157e0ff81f48abb 0x14e22b0c0a10171 0xe3201dc03b007a) (w 0x77c11b403d86c6 0x159612c83888ac7 0xf622b3c2550969 0x14c05d45498a92)) (q (w 0x15ae02980088ad3 0xe3c1c9822906f9 0x15be027856a8adb 0x14422b8c1cd0965) (w 0x12f40b28155026e 0x124423d83b3069a 0x5d41d28331073a 0x39425d81a307aa))) (q (q (w 0x6dc25f81b3035e 0x73c25881a10ae2 0x4ac2b541af8ae2 0x6ce0b2815502b2) (w 0x144600980590209 0x73c2b5c0fb0961 0xd0405e80ab0012 0x15d615f84b68ae7)) (q (w 0x1ec0e582870892 0x34c04584a90972 0x2a429384a10196 0x4c082856f0096) (w 0xe942b881990ae6 0x6bc08983d707aa 0x12fc0db85708027 0x3f427840138026)))) (q (q (q (w 0x22e009807b8ae2 0x6be25a805909e1 0x62224c48d09e1 0x2a4055800903da) (w 0x6be25a81af017a 0x112605e80ab0891 0x10411b81dd0691 0xc8422585290892)) (q (w 0x12e418181af04ae 0x34c04684a90942 0xf5405f80cb01a2 0x4e045801307ae) (w 0x2da046c44d03e1 0x12c42b781a100ea 0x4c0e681cf0966 0x4e00980bb0116))) (q (q (w 0x22e25d81df096d 0x6be08c811302a9 0xd220e6c0d10865 0x73e25d808d811a) (w 0x5ba224c05302b1 0x6840a9857380f6 0x6820a9c00900ea 0x15de00480750ae6)) (q (w 0x15e606d82d70371 0x38c0d080bb0226 0x6e413082d08af7 0x38c09a857b00ce) (w 0x7cc0a680110226 0x4b40fe81a101fa 0xaec15a809f0aee 0x2403a815300ee)))))) (q (q (q (q (q (w 0xb3c10840118026 0x7cc0b5808f052e 0x23e15d82b503fa 0x12fc047851b0979) (w 0xf5425d80e50362 0x44c073809f0346 0xaec0ee82b5057a 0x1d40d080fd00ee)) (q (w 0x58c2bc408f8176 0x4c0ab808f01c6 0x1d40d08113013e 0x440048077056a) (w 0x1d40d085730176 0xa0c28840118012 0x23c03d83ec811f 0x1dc0d081130022))) (q (q (w 0x46055800900ea 0xf5c1ea82570829 0x13c28e800880f7 0x12c250408f817a) (w 0x12d209ac011017a 0x1e415d81dd00f6 0xaf405f80fd0342 0x54e14383ec829b)) (q (w 0x16405b8041029a 0x23c09a84b9017a 0x4405e804f0012 0x6e408f8344811f) (w 0x4d607e81a1030e 0x16400982d702a6 0x24047851d017a 0x13c400880bd009e)))) (q (q (q (w 0x23e0c381a08023 0x4c27881b901f6 0x44c22484f0829b 0x12320a6c14d0232) (w 0xc27880fb00a6 0x151405e40118022 0x27c05b4153809e 0x7f600885708373)) (q (w 0x12f202dc05b0179 0x9c40ed421184b2 0x594072426184da 0x81c08b426d82d2) (w 0xf0a141c3bf0782 0xeb414a81d7022e 0x76413a42978506 0xfb612a8320859f))) (q (q (w 0x6bc0ac80310259 0x44e08c811301be 0x6be0eb81e106b9 0xca21aec35b071d) (w 0x105c19c441583c2 0xf741bb8382882f 0x1126093836e8707 0xaca288c3df0971)) (q (w 0x24a270c33109c2 0x3ec00c40938026 0x2a42b7401980a6 0x138a28dc0bb016e) (w 0xcbc101832b040a 0x602101c3c10786 0xe72271c18b00f2 0xcf422a853b0662))))) (q (q (q (q (w 0x2f402c84b503be 0x3f425d853300ea 0x6740cf817501ce 0x81408b45338746) (w 0xd9a08bc329082a 0x12da28fc2050a3e 0xf0c1a583c10a66 0x1516079819e8a67)) (q (w 0x82400c81530011 0x1d40d9836703fe 0x6c407281a1017a 0xd8c11e4153836a) (w 0x96419484bd0367 0x116c21d8237049a 0x77c1a583310672 0x54c0208059096a))) (q (q (w 0x128425b83d70976 0xd220a9c53301aa 0x1234029805903e2 0x54c1ad835f00c6) (w 0x13f425e406381aa 0x72c1e6837506ee 0xf541cd8491090e 0xddc1c341538746)) (q (w 0x7c60ae8165097a 0x13c02c80b50431 0x76412681f102b2 0x122c0c781cb0652) (w 0xe8c198815304f2 0x12a41de83450976 0x76413b40b5819e 0x122c0c7832903ae)))) (q (q (q (w 0x18c05a84b882a7 0x14cc0da81b101ca 0x48405e40638972 0x54c0eb805903ea) (w 0x10428340b5831e 0xf340ab81df090e 0x99c1ba8137096a 0x5941c9838f049a)) (q (w 0xf5c1ea81cb016a 0xee41d184bb096e 0x8141338366816b 0xa7a090c0590492) (w 0x4ac004807700e2 0x45c020851f017a 0xf5c1268327046e 0x8dc1c88210822f))) (q (q (w 0xbc405e804102a2 0xca417e83d106ea 0x115421d8515022e 0x12d40ef833d08b6) (w 0xd2c2af81cb0242 0xf5c1ea80b5077a 0x33c25484bf096e 0x12ec07380d50942)) (q (w 0x18c07e80fb016b 0x14cc0da81b101ca 0xb0c16084bf0972 0x146c2b882bd096e) (w 0x2ac05e4063894e 0x3ec2b78009022f 0xad40ce819f00f2 0x15c415e80630022))))))) (q (q (q (q (q (q (w 0x18e215833a8023 0x13c2090c03102a9 0x1cc28240118022 0x12da039c0930176) (w 0xf0c25f82bf05a6 0x740ea82090402 0xaf40cf80f301f6 0xf042ba84be803b)) (q (w 0x1fc148829d056a 0x344065801d012a 0x3ec039819d057a 0x15c425c819f033a) (w 0x442788013057a 0x2dc038856e803b 0x13c4069843f0126 0x4600882bd003a))) (q (q (w 0x142200ec12102b1 0x108a038c1d5023a 0xd942b6407383aa 0x24e1ee840e80ff) (w 0x109201ec2650079 0xf742a6409587b6 0x4861f283ec823b 0x1fa0a9c00508e5)) (q (w 0xf84269407f81be 0x63e1ed822281bf 0xf2a090c3170241 0x3ec23641d987c2) (w 0x7d602080bc83e3 0xcc419d407b80f6 0x127c12b84aa83ff 0x81609b812c8403)))) (q (q (q (w 0x1642aa81570072 0x55400e82048073 0xd601a80bc803b 0x3a102c04f02ae) (w 0x19c03481d501a2 0x4dc096802d06fa 0x3e00e804b02ae 0x5fc1b481b10339)) (q (w 0xb61be80e503aa 0xae419780b50a65 0xda40f983af04fe 0x13c407d80f301fa) (w 0x18c04a40678ae2 0xbf425481cb0662 0xcbc20a84bf019e 0x19c0eb820706c6))) (q (q (w 0x814004802d06f6 0x3c25082570972 0x3f407980fb0976 0xe400e84b501ce) (w 0x15c41c983910696 0xe3a007c4f1049a 0xce4073834b003a 0x10dc1188331067e)) (q (w 0x77c0078041046e 0x13c41a08059096a 0x232007c4bb07ae 0xd0402c800f01fa) (w 0x15c400284f10542 0x2f402c8442801f 0x67c03c807501fa 0x3c25b81fd033a))))) (q (q (q (q (w 0x3e2788571000a 0x56407d80350011 0x3c2b7857102ae 0xd2c2b6400f89e2) (w 0x2403c8442805b 0x41201cc1fd033a 0xa0a031c181000a 0x13ba033c19f01fa)) (q (w 0xcc419f4069813e 0x77c11b84370462 0x3f40fe84bb096e 0xf5c0d0819d01ce) (w 0x128412c85710082 0x13c402c84b50096 0x151c1bb836e816b 0x77c1988237086a))) (q (q (w 0x128412c804107ae 0x13c402c84b50096 0x55409181cf01a3 0x19c0fe8199096e) (w 0x2d42b8805300b2 0x19e278800f097a 0x5fc07e8199052d 0x15bc25e80b50ae2)) (q (w 0x34425d40b589e2 0x7f41dc84b7068a 0x15c40aa819f0246 0x19c278800f097a) (w 0x154a033c00f016a 0x13c42b880b581f6 0x19e278806702b2 0x2407d814d033d)))) (q (q (q (w 0x13c42b880ab0152 0x30c25440d180ce 0x3ce06880bc8187 0x15c40cf80130269) (w 0x17a091c4f100ce 0x20c0c280890076 0x129c1d883b70356 0x34c1ff84cf0952)) (q (w 0x12e421e8437019e 0x77c03d82370536 0x12ec01c834d096e 0x15c400883d707aa) (w 0x13c429284b504b2 0x48a01cc0b7017e 0x1ac250803901fa 0x15bc0258053009e))) (q (q (w 0x12fc06880f30082 0x3c2b884bd09e2 0x11341b5400f80ce 0x86c0724039868a) (w 0x17e22880b68077 0x22033c3d50991 0x85c035c19f01f6 0x39425a85710436)) (q (w 0x3c278816702c6 0xde01b852480f7 0x39c25d834d00cd 0x15c400881a1026a) (w 0x12fc00981a309e2 0x3942b881b1030e 0x774007816702c6 0x155403d84f10a1a)))))) (q (q (q (q (q (w 0x95427884a1096a 0x1aa008c24d04b6 0x3ec24640678076 0x1494054807b8012) (w 0x128412c84b500b2 0x12e2044c4f10ae2 0x13c4044804b09ea 0x13c05d40898022)) (q (w 0x96401b84b481a3 0x12e406880d50942 0x2242788011049a 0xde02584f48023) (w 0x2261df818b0339 0x13c42b7807b0ae1 0x1ee278856f022e 0x8dc294846b0125))) (q (q (w 0x3c0ae83d703be 0x16425a80410022 0x16425b81cf09e2 0x123400281fd09e2) (w 0x46278807b000e 0x1ec00881510681 0x45a008c4f1001e 0x1ee278804f809e)) (q (w 0x3460cf81510aa5 0x1ec068800500d5 0x442788571001e 0x15c4047819e8023) (w 0x12f40b4816501ca 0x1ee00784f10022 0x15bc0a8817f0341 0x59407285710aa6)))) (q (q (q (w 0x13c400884bd02d2 0x3ec03d400f801e 0x3e2788571001e 0xeb2008c31307ed) (w 0x5ac0ab407b851e 0x3460178008811f 0x252079c2590125 0xf0a04ac3db05e6)) (q (w 0x5ec0ca411789ce 0x4d61ad84668247 0x12020a6c3e309b9 0x5141ec4151801e) (w 0x59e00782ee828b 0x34c0bfc2e90405 0x6161d1847c8303 0x11220c5c4c10979))) (q (q (w 0x12c047419586ee 0xf7412c8420811f 0xc0417f81d28333 0x73e16482e68357) (w 0xdba0eac04b0171 0x2840f341f388e2 0x7f600784d483cf 0xcaa101c35b077d)) (q (w 0x59a102c45305c2 0x71c1f8416782f6 0xcfc0fb8358838f 0x3a40c941f78676) (w 0x49c2a44193834a 0x9fc28441a5801e 0xcbc189827e840f 0x9cc1964209865a))))) (q (q (q (q (w 0xdec241421181aa 0x6ea10bc3910726 0x47c1fc4219824e 0xa342a383728447) (w 0x9fc19542658662 0xc440f0820884ef 0x50c0ac84b08507 0x50e0ae804101ce)) (q (w 0xd72147c1df0a81 0x129a09cc13f0272 0x95426e413f854e 0x12d402184a084ab) (w 0x89e11382748523 0xf0a13ac0f9033d 0x10740d6429786b6 0x5ce13d8172835b))) (q (q (w 0x7fa099c13301c9 0x8ec17d40ef81de 0x57c1f485648477 0x5e00b810482bf) (w 0x18e0ce8063033d 0x12b20cec3030401 0x13ea100c4a50582 0x4040cf429d808a)) (q (w 0xe9406f429f8012 0x62e0a0818a81bf 0x6fa0dec00f0379 0x3c0dd41bf801e) (w 0xa8600784f28377 0x79a153c3190ac5 0x6c404441e7819a 0x73e18b81ce8113)))) (q (q (q (w 0x102a0e0c00f0381 0x3c09142c9801e 0x73e1f181ce8247 0x8620c9c1d10325) (w 0x75c1674219801e 0xa7e02f829e83af 0x114a167c1e70011 0xa9a169c32b05c6)) (q (w 0x157419f42e384b2 0xae413c81dd0742 0x1282173c331056a 0x37c25e40c7818e) (w 0x2da06fc00f0976 0xb3425342ef819a 0xecc073819a85e3 0xd3429883a5073e))) (q (q (w 0x12c151419b8976 0x68403c846c8547 0x14ec118819a80f3 0x1354146849508f6) (w 0xad415c81dd04f2 0x3c15f84b7057a 0x36a06fc4bd01be 0x11405e419b8096)) (q (w 0x31e06384a6808b 0x12da179c0bf016d 0xbfe15e82bf056a 0xbe01780bf0175) (w 0x12ea06fc0df097d 0x138425d42e785ce 0x1164154819e8623 0xe6c24d84790026))))))))) (q (q (q (q (q (q (q (q (w 0xbea009c4bb0662 0xec413c834b0996 0x11ec17e824d0936 0x135411a84dd0662) (w 0xaa61d2800f0976 0xae413c81dd0025 0xb3425b84a705fe 0xe9415482bd057e)) (q (w 0x107c070401381be 0xae604584b48553 0x8d4166c3030951 0x29e053800f05ff) (w 0x3c00480a505fd 0x11dc17340a5814e 0x12dc15e84950462 0x4c052800f057e))) (q (q (w 0x2962ad84ba8027 0x22053c2f30025 0x29c009802f02e2 0x12a406284a082e3) (w 0x27c05d804b05cf 0x29c05f802f0012 0x12fc009c1710026 0x29e13e8172805f)) (q (w 0x12320b8c21304fd 0x14202bc0fb00ae 0x1f405940518156 0x2ce0ab84b080fb) (w 0xa2400480ab05f5 0x5ce111827482af 0xfa111c4d70245 0xd6c244402b8056)))) (q (q (q (w 0xd14088807e84eb 0x135203fc13506b6 0x4fc25941358036 0xbfe1ee84bc827f) (w 0x12e20fec01b03f9 0x6c24a40c7818e 0x9c406a832e8627 0x2dc0cd80bc862f)) (q (w 0xaae00d82aa8337 0xc7a18cc01b0645 0x6c190431f8036 0xc7600d831c8643) (w 0xab2158c01b0561 0x6c11b42ad8036 0x8ce00d8232846f 0x8d211cc01b0471))) (q (q (w 0x6c0c742358036 0xabe00d82ae831f 0x137a18ac01b0629 0x6c1ec43238036) (w 0xa3600d828c864f 0xaca197c01b0931 0x6c0e042b38036 0xd6600d84dc8383)) (q (w 0x13821afc01b0705 0x6c20c43678036 0x25600d809486d3 0x5320ccc01b0331) (w 0x6c0d2414d8036 0x99600d8264834b 0xb220a2c01b0289 0x6c0b342c98036))))) (q (q (q (q (w 0x57e00d815e82cf 0x4a175c01b05d5 0x6c18840138036 0x37e00d80de8623) (w 0xba12ac01b04a9 0xd6c08b401b8036 0x10c059402f8406 0xc2415840b38082)) (q (w 0xce4042845b022f 0xae425384b30976 0x99c0b8824286d7 0x2bc015417185ae) (w 0xe4411680650276 0x1842aa816c8057 0x105c11c4061848e 0x72c10c40af83be))) (q (q (w 0x8f419442198952 0xb1c16581d28487 0xf041b184c6858f 0x4f400f42cb8786) (w 0x107c221413d8836 0x4d4225437d800a 0x4d61f182bf063a 0x2c619580b10121)) (q (w 0x70218ec5150519 0x3f41a441c1824e 0xe1e133813c8707 0xfc003828905f5) (w 0xe44116813b00ca 0xcb416b82e10056 0xbfc296827f04d6 0xd04144402b8a22)))) (q (q (q (w 0x12cc0428114807f 0x123400480e701f6 0xbec04c80ab0152 0x19c1b540658396) (w 0xd2c1dd836502ca 0x89410a84cb0722 0xa44258803f00ca 0x12dc17082bd0082)) (q (w 0x84417484a705ae 0x8f419680cf0952 0xcc413f826b05ca 0x144429682ff0976) (w 0x89422380ae807f 0x57401640658416 0x104c11882a10672 0xcc4052846908ca))) (q (q (w 0x12ca016c2ff0976 0x100a033c0850112 0x7e4208845f0216 0xdbc0928339067e) (w 0xa6c222845908e2 0x3940c180670562 0xebc1bf84f702d2 0xdd41bd802d0962)) (q (w 0x12ec19880650056 0x9ac19680cf096a 0x9fc25b82e9094e 0xb9411e82ff057a) (w 0x14b416b82b9007e 0xec0ab40678a22 0xd941b580210032 0x12c4033834b0776)))))) (q (q (q (q (q (w 0xac1ba837b005a 0x7bc198803f00ca 0xb8415e84bb0572 0x84417482d7096e) (w 0xb9411e832d019e 0xbfc296827f04d6 0xb5c13a84b50a22 0x66288852d05fe)) (q (w 0x7c1a2811100c1 0x84c0b8835b070e 0x9ac11e832d0032 0x14b417f827f05ca) (w 0x122c23a40198a22 0x144429682ff0032 0x144423a852d0366 0x94a010c01905fe))) (q (q (w 0x6428883290366 0x12c2015c52d05fe 0x139425d402d8292 0x14b417f81dd03be) (w 0xee01084b5096e 0xef41d184ff0739 0xcfc1a584b301ce 0x641988339051e)) (q (w 0x8c421a853b096e 0x14b401d8237086e 0xbfc1398291096a 0xac12680210a22) (w 0x5ec0738462807f 0x8c41ce833f02ea 0xec21a84370a76 0x641de83a30662)))) (q (q (q (w 0xac13784410976 0xbfc29680210a22 0x5942a7843080c3 0x18411b804101ca) (w 0xec12684b50226 0x110425d803f0962 0xef41d5802104de 0xac0f0852d0032)) (q (w 0x12ca030c51105fe 0x5640738151016a 0xc3421d82370082 0xe2c19c845d08b6) (w 0xfc25880610696 0xec12684b50346 0x9bc22084bb0662 0x14b417f80210056))) (q (q (w 0x1ac259403f8a22 0xbec0bd812b0152 0x2cc10584b101ca 0x8dc119839d0522) (w 0x116c22a843b0a76 0xe8c14c83ab0672 0xf041a583650716 0xcc401f83c30596)) (q (w 0x6401d84410976 0x9ac1268021096a 0x9cc25081e104de 0x144429682ff0056) (w 0x784140824a8043 0x14b4010851105fe 0x6428884970486 0x91a00cc2ff0a5a))))) (q (q (q (q (w 0x2142594021809a 0x4bc0df402b894e 0x984196403b8262 0x640fe403f81aa) (w 0x19600c836880c3 0xc4a033c00508d9 0xd0a052c39d08ee 0xa32057c3fd03f6)) (q (w 0x6419740b38032 0x3ee00c82ae816b 0x2ca088c31d0799 0x10e41594113801e) (w 0x1c414582d2822b 0x4be00c82348257 0x442098c4710565 0x10ba088c37707ba))) (q (q (w 0x35c095410d821a 0x4ae126835881af 0xcaa09dc019064d 0xfd425d4157847a) (w 0xf7c181836882d3 0x6ce00c83588307 0x45e0ef8117065d 0xf4a0dfc0190625)) (q (w 0x4c41b941ef847a 0x640d241318032 0x29619880a4834b 0x127208bc019022d) (w 0x36413b41fb8582 0xcba06cc28b084e 0x8da0fec019001e 0x4ac124421384b2)))) (q (q (q (w 0x41400b85508257 0x41605f8542802f 0x12ea10ac20b04c9 0xc7a052c019014a) (w 0x27c1774225857e 0x8ce002853c845b 0x4a0e8c1d109d9 0xf6c110401387c6)) (q (w 0x98600783108443 0xbaa00dc0190035 0x3c052426b87be 0x861348020814b) (w 0x982009c3af0025 0x38c01742618032 0x38e1f28254805f 0x91a12ac0a30a6d))) (q (q (w 0x14aa134c4c509b6 0x60c10041c98392 0x454171418386b2 0xd640ce8234822b) (w 0x8060d38322833b 0x3d6274811b01e9 0xaaa07fc0ff0919 0x334219411b83be)) (q (w 0x13e42b0800883bf 0x1232117c22f0372 0x8d61f5805905f2 0x2ac11a850f0a49) (w 0x41411742358a4a 0x128406284a9017e 0x124c11540c58972 0xb9c25c41058526))))))) (q (q (q (q (q (q (w 0x8be2b384bc8457 0xc7c18c82510355 0x82413880d88357 0x90e0b8824281b3) (w 0x4161ad8105091d 0x8e2128c0190565 0x242137c2b30872 0xa5a048c097031a)) (q (w 0x49c164409785d2 0x12840c580f2831b 0x87c1b640f3897a 0x42419d421d843a) (w 0x8a400f4109821e 0x30c25c410f86ba 0xafc1ac40c3894e 0x74609381d0843f))) (q (q (w 0x136209dc00f0275 0x22c13742298516 0x2da045c00f0032 0x3c032426f86aa) (w 0x87e00c821e80cb 0x2da138c24d00c9 0x85419a42738146 0x12c41ac824d024e)) (q (w 0x12ec00c800f046a 0x73425382c103da 0x12e4160812b096e 0x73405f80d5094e) (w 0x12400c800f0a86 0x702024c4b70012 0xfac0d0809902ea 0x12f40c580928257)))) (q (q (q (w 0xf041d580628127 0x129c25f8305036e 0xd6415e82c1057e 0x99c12f84b9018a) (w 0x18e1268019001e 0x62a095c0190255 0x3dc0a2801700c6 0x49c09580e70202)) (q (w 0x5e00c800f0282 0x2400b80570961 0x1400bc4b70092 0xc2415640498006) (w 0x18e00281f080af 0x126024805503d5 0x3de1a2811f0071 0x1592080c0d503a9))) (q (q (w 0x8f4169411f89d6 0x81c11e407180e2 0x1022095c2050616 0x8fc1a141458142) (w 0x12d20bac01f06b6 0x8fc1c841a180b2 0x14fc07e80f70706 0x10e42618236839b)) (q (w 0x3dc0e684b50566 0x77407e800f0032 0x12c429f80410706 0x3f428e808c81ef) (w 0x3dc1dd80590962 0x12c429f85570a02 0xc42ab801d0012 0x7625880fd029e))))) (q (q (q (q (w 0x74246800708d9 0x84a00ec4b101fa 0x12f425081a1023e 0x61c072826d02c6) (w 0x1040ae853f0a26 0x74297815501ea 0x14041c1834b03ba 0x7625880fd0032)) (q (w 0x252046c18b0541 0xe9408840958396 0x3de27182b481eb 0x2f208fc267048d) (w 0x3d425e414f8096 0x5560b484bc81eb 0xec20b1c0190631 0x641e641698032))) (q (q (w 0x68600c8320830f 0xe220e6c019079d 0x6418a41ed8032 0x81e00c835683e3) (w 0x159210ac01906cd 0x64132423f8032 0x59e00c8166848f 0x142a0afc01902bd)) (q (w 0x6406f42658032 0x89600c822481bf 0x6720c1c0190305 0x6408a419d8032) (w 0x72600c81c8822b 0x8020e0c0190381 0x640d542018032 0x6600c818c8357)))) (q (q (q (w 0x3da016c4c10059 0x6dc28b851905be 0x16602c810681ef 0x3fe004856f01fd) (w 0x95c17d83250971 0x77411c82370416 0x10415d82b50942 0x149c1a08287029e)) (q (w 0x2d421d80ff0152 0x15c40278059096a 0x94419881f2809f 0x4b4018803480b3) (w 0x5ec0524031826e 0x3bc25940358966 0x5ec0e040a98976 0x3be1818094816b))) (q (q (w 0x12c207fc24d0729 0x3c07d41078ad2 0x4b60fd84a281f7 0x125a07ac0f5097d) (w 0x2ca09bc44104ea 0x3fa059c11d0a2a 0x87c25f40ff82ba 0x32c0a2411d8972)) (q (w 0xf9c0e181c6829f 0x5ec04e809b034a 0x26e07480ed016a 0x752074c00f04a1) (w 0xcc098418d819a 0x77c1674131801e 0x8b402d41c1845a 0x1e04f8007000a)))))) (q (q (q (q (q (w 0x4b202dc07905f5 0x3c0c1819d04ae 0x27e160816280f3 0x3c0d9412d84ae) (w 0x4be007812e82c7 0x51a0a4c00f0291 0x3c0a54147801e 0x65e00781968297)) (q (w 0x7c20c7c00f031d 0x3c0df41b3801e 0x70e007835e837f 0x6620e3c00f0429) (w 0x3c0a64199801e 0x7560078246829b 0x9aa0afc00f02bd 0x3c07141df801e))) (q (q (w 0x4d6007813481c7 0x45a0f8c00f0549 0x3c0884117801e 0x60e00781828223) (w 0x4520cec00f0339 0x3c1004115801e 0xb6007802c83e7 0x3ba08ec00f0239)) (q (w 0x3c04a40ef801e 0x2ce00780b2812b 0x3d202cc00f00b1 0xa0c102400f801e) (w 0x13e0c8804e81eb 0x12ca0fdc0df0971 0x39c0ff420182ce 0x67e1e1819f0696)))) (q (q (q (w 0x15a0ffc3b5046d 0x7cc07d81fd0732 0x1c202bc1a7010a 0x5740a4407181a6) (w 0x34e1078128810b 0x960dd80250379 0x16207dc56904dd 0xb44206412986ea)) (q (w 0xbc2b641a7821e 0xb64058402f86b6 0x6ee12a822a8163 0x2c40dd41bd808e) (w 0x2fc05b800d008e 0x24416c81bc8163 0x2ec00680bf0162 0xbb405b400d817e))) (q (q (w 0xa82048c2b70656 0x62c02984b10082 0x104c16a823d08ae 0x24402984b10276) (w 0x11c06380bf002a 0x304254400d801a 0x3405d40158942 0x464099400d817e)) (q (w 0xbca023c15902b6 0x3600680918a1e 0x62a058c53502cd 0x129a060c15d0722) (w 0x23c2584015802a 0x12a404a84be811f 0x4ce0b584b08233 0x12d411781ff01c5))))) (q (q (q (q (w 0x7f421d800d0972 0x56e0b284b082b3 0x7c20aec1b70a7d 0x92407381658082) (w 0x134425b41678692 0x6820b5c2bd057e 0x6aa0ddc24f0602 0x6ec0e781d3058a)) (q (w 0x6ee142823a8357 0x496092837906dd 0x47a000c17d0001 0x1ce1338073080e) (w 0xad208fc1b10435 0x43c0d382d100f6 0x43e17e82fa80f7 0x15120bec2db092d))) (q (q (w 0xd1c10941a7836a 0x43a0a4c149047e 0x7140d2410f84f2 0xbf4032417982f2) (w 0xddc1818264836b 0x77c0c281cc837b 0x18424383030396 0x44284828a830b)) (q (w 0x14c258401188ae 0x5b60a0816c80a7 0x12c207ec0fd0961 0x504202404b8096) (w 0x72e0a0841e838b 0x5ba070c14101c1 0x504266416f8282 0x73e2b784b0839b)))) (q (q (q (w 0x12c20e9c5250961 0xdc258406b80d6 0x77e0a082a8806f 0x1fa0f8c5230961) (w 0x66c258407f8282 0x7ce0a0837c8337 0x12c20ffc2a30961 0x5142584205846a)) (q (w 0x40608084b0828b 0x12c2016c1410059 0x13c258414f829e 0x83e29084b0809f) (w 0x12c2003c141000d 0x5742584141831a 0x3ee07d84b082bb 0x12c2023c0470961))) (q (q (w 0x18c258418d834e 0x69e00684b680c7 0x12da10ac1b90455 0x33c00880d70056) (w 0x20412e82088023 0xd3c2164081819e 0x53c06580fa8413 0x9ba0a7c4a701f7)) (q (w 0x882083c107028a 0x4fc253802b0446 0x64402784b700e2 0x21c07681968437) (w 0x3b616b84b6810f 0x2c604c80a30161 0x4841d0820b021d 0x12f425a803304c6)))))))) (q (q (q (q (q (q (q (w 0x11dc030844b0972 0x74c0898547037e 0x2da090c17b0162 0x48410fc0bf0162) (w 0x70c0b082088243 0xe9c12c8199041a 0x128409282630752 0x12f425a8033006a)) (q (w 0x40408985470976 0x4840c882050162 0x42c07885388243 0xea40e3833904fa) (w 0xae409280d30742 0x12ec25a8033006a 0x44c2a382310322 0xd60df847702f6))) (q (q (w 0x2a40e883810891 0x64425d84bd0066 0x6fc118813b0826 0x2a609081130a8e) (w 0x42e28781f10011 0x12c05f8215039d 0x3ec04f84a68097 0x6f410284a9045e)) (q (w 0x12f402784b9096e 0x184243844b0152 0x6cc0a78534813f 0xca2007c4bf001e) (w 0xd2c05784890916 0x12d425082590386 0x3c05882050202 0x2a425e804f096e)))) (q (q (q (w 0x2e2007c09f02f6 0x27e05f804b0162 0x24a007c21f001d 0x24e25e84a104b6) (w 0x18423584b90382 0x5ec09d83fb0432 0x43c23f40a9801e 0x266105809903b2)) (q (w 0x20406c80f30969 0x2a40678099097e 0x49c05a837706e2 0x121c23584bd0432) (w 0x11dc09d83fb00c2 0x3c0898547037e 0x12c05d400f82f6 0x2b4059404b817e))) (q (q (w 0x6629a84a90032 0x2662a5820f03a5 0x544008809b0951 0x4ec18681910246) (w 0x54407380988023 0x12fc1d280a48133 0x14e2054c17b0137 0x3c4075806d01a6)) (q (w 0x2640a88123096a 0x1bc1f7406d824a 0x5ec0c88201004a 0x68410e82c6804b) (w 0x3c401283c7025e 0x100c1f9845f03ee 0x1b408481ad01ba 0xcc1d481250742))))) (q (q (q (q (w 0xdfc25c80a50976 0xfec18680610896 0x44c2a382310276 0x6fc23b817b075e) (w 0x1122012c00f0152 0x29401981a5078a 0x1b60bd81130a8e 0x96036809f004a)) (q (w 0x8141258035096d 0x5ec1d0809b04f2 0x6fc23b80250066 0xd606780f4804b) (w 0x85a012c06d0049 0x504250406d82b6 0xb3425a80a304ae 0x12e408e8225040a))) (q (q (w 0x26625f80610896 0x12dc04c821b097d 0x13e0078025009e 0x5340b481f9040d) (w 0x11840d584b502d6 0xe940c981c907e6 0xccc007837f02f6 0x121c23d844b004a)) (q (w 0x49c0bb830d00c2 0x86204cc13b07f6 0x440bd813f01ae 0x12e4008c00f0322) (w 0x4ec1fd84bf0132 0x1c4253404f809e 0x12fc025817b0366 0x12e02781a7001e)))) (q (q (q (w 0x3241e4805d0269 0x8c20083710542 0x72429c80dd004e 0x1bc0d28193010e) (w 0xe9423f80ef00ae 0x18424380b502f6 0x6fc23b830d0826 0x49c0bb81130a8e)) (q (w 0xafc09d83fb0096 0x13c0d384bf0972 0x12c09d83fb0022 0x132c13484b48023) (w 0x128412682570836 0xa54099810302c6 0xa5c101802f057a 0x156407381510346))) (q (q (w 0x4ec186835b0322 0x12e400780250022 0xac0764023813e 0x65c0d18097052e) (w 0x5ec2ac80e702a2 0x9400880230322 0x1fc007813b061a 0x44012800f0322)) (q (w 0x460dd825e801f 0x7ec011c00f0965 0x9e00e8022804b 0x5f4168818903b5) (w 0x5bc03a80e08057 0x9340e2402f817a 0x82c0ee8021048a 0xcc09381d502aa)))))) (q (q (q (q (q (w 0x11ac25e84bb097e 0x8140df823100c2 0x8601180df0972 0x12e020804d0119) (w 0x81409d84130042 0xa8409480c08043 0x49c0398041009a 0x12e409d82670826)) (q (w 0x8410284bb0036 0x7ac00b401b8046 0x14001802300aa 0x7a40b340038036) (w 0x2f42098164800b 0xe409d80e70a1e 0xc0b98153040a 0x7e408682a0802f))) (q (q (w 0x7240b480410826 0x4ec0b1847b090e 0x1841d28179017a 0x54c19982050a1e) (w 0x8c00b837f02d6 0x6e25c84bf0006 0x8a010c429031d 0xb0c0104017802e)) (q (w 0x81403884a70432 0x140f184b70452 0x4ec20983fb02ce 0x5c0018267040a) (w 0x1625f80230036 0x2fc062804d0175 0x6bc11e832c8037 0x2fc00d801704ce)))) (q (q (q (w 0x90a001c003000a 0x161338171092e 0xdd4105803d0709 0xba00bc05903aa) (w 0x4ec20980490096 0x24c0e084a88043 0x121c10284bd037a 0xe603084b908d6)) (q (w 0xac120830f01b5 0x240ef804d016e 0x81407b802f0a1e 0xae02880030092) (w 0x82c12681b505f5 0x2409880170396 0x12409384bb0a1e 0xc015820500a2))) (q (q (w 0x5b200bc0390046 0x440268175027a 0x143c0048105017a 0x5c1b084e5090a) (w 0x8c024820500a2 0x4625c80030072 0x81400780210965 0x5c0028002802f)) (q (w 0xe5c0ca40058022 0x151c29a82190222 0x20409d811307f6 0xc0088205097a) (w 0x5b41298210802f 0x81400784b306c2 0x99c00f838706b6 0x5c00180050022))))) (q (q (q (q (w 0x460db817e800b 0x6c25e80810031 0x4ac1028003000a 0xc00280bf0036) (w 0x3f4119810a8007 0x16001806308da 0xaf405e82f70569 0x12d40ac80e30082)) (q (w 0x95416640178006 0x38c03282c1094e 0x12dc00184b5045e 0x5e25c84bd002e) (w 0x15ac02981b1008d 0x11200cc00900d6 0x8cc002401b8156 0x50c19e401f8006))) (q (q (w 0x454235845903da 0x184074834d04b2 0x12ec25f84a10572 0xdc25b8003096a) (w 0x3c00f84b28043 0x12840fa81148057 0x39c033850f0202 0xc25a82b904c2)) (q (w 0x33c139402f896e 0x5c0178022806f 0x22015c4bb0056 0xbe0678069028a) (w 0x84a015c02b0979 0x22016c02d066e 0x354293829d0866 0xe40af84a08073)))) (q (q (q (w 0x12d425d84bf069a 0x57a01ec003097a 0xb62508291005a 0x12f425a84bb0072) (w 0x3a416e84390006 0x12ea015c02b002e 0xc25e84b5005a 0x8c00e802a805b)) (q (w 0x3f4033802e808b 0x12841488148805f 0x5c01c818b008f 0x7f421d84b50056) (w 0x11407482dd08de 0x55a00bc4bd0006 0xfa015c0d5062e 0xac17082e5047a))) (q (q (w 0x5c00680208057 0x36012803d004a 0x5a010c5270011 0x8b416740258122) (w 0x2fc2198024807b 0x11c25a4025802e 0x11bc16e84390006 0x7401fc18b01d2)) (q (w 0x9400784b3001a 0x17c068400d897a 0x760db80b70176 0x10cc00e81c10185) (w 0xa7c0e64045817e 0x2840db80bb00d6 0x8ac06381b90a6e 0x3c25980bf008a))))))) (q (q (q (q (q (w 0x2fc0a28018808b 0x11400784b300d2 0xb74012802c8033 0x5c00c80e90872) (w 0xfc0174019801a 0x340228025097a 0x6400b800f0966 0x1140128011002a)) (q (w 0x5c25980bf001a 0xd8c245400d801e 0xa040f0841503de 0x2008c2d7001a) (w 0xcc04d81ab01a6 0x3a42388003096a 0x12e425f80130016 0x601181fd089e))) (q (q (w 0x2e25c82cd0231 0x2a009c01b0041 0x40118153007a 0x14dc178814c802f) (w 0x1284287800b04ae 0x54c00184b5097e 0x12e400080170046 0xea00bc0390003)) (q (w 0xd441a980a7013a 0x5a40c383070352 0x14d41d28095031e 0x45c08d808304f6) (w 0x7c25d84b70586 0x129c00184b5004e 0xfec23d800d00e2 0x12a40fe83090276)))) (q (q (q (w 0x12fc0308487006e 0x73417a846c8033 0x15740a5401b81c2 0x6402181270432) (w 0x4ec20983fb006e 0x5c00184b50942 0x9ca000c0010046 0x2c00bc001017e)) (q (w 0x2c038800c8017 0x5405f80128033 0x4e00b80010032 0x3421980710029) (w 0x5c0058013017e 0x32c00e40018002 0x129c09684a08017 0x112c00184b50972))) (q (q (w 0x7c009c4b700c2 0x8c031800b004e 0x40068035008a 0x1f200ac107019a) (w 0x4f409c81d7044e 0x2f4044802901ca 0x2841ad81e501f2 0x70400480e108da)) (q (w 0x5e0018007001a 0x1c00481e70025 0x11400580170006 0x8c000800d006a) (w 0x28c05e4009802a 0x1c0048153039a 0x1e00180150046 0x12ba004c0030969))))) (q (q (q (q (w 0x6740c282bd033e 0x60402281ff0006 0x5740748459036e 0x12e400080070046) (w 0x401181b70302 0x110c03b819a8017 0x4e0318003000a 0x5601180630a1d)) (q (w 0x23c09980310721 0xc0c18079049a 0x2425b831b001a 0x8c18d80450026) (w 0x12e40058001000e 0x3940f0806c8017 0x1416b811f0312 0x4011818d001a))) (q (q (w 0xd2c129805a800b 0x98419c824d01ce 0xae401982a70416 0xc00785030116) (w 0x10e425b800d06fe 0x2f402080e908b2 0x2c00283af002a 0x9c00080230012)) (q (w 0xc0f9801a800b 0xe3416682708013 0x2415c83390696 0x49c019836f06ea) (w 0x116400684b90976 0x1c00180e908e2 0x92a003c023000a 0x3fa004c0010022)))) (q (q (w 0xa9c0a383750696 0xa4415c80590672 0x12d425d81270066 0x10e409d8413001a) (w 0x12dc00180e908b2 0x4003802b0012 0x4ac0224007800a 0x340008007017e)) (q (w 0x1ec0208084800f 0x143c0448413017a 0x156409b813b01ce 0x54c1ad80050006) (w 0x8c00680070002 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2394387 : (runProg 5 (evenMask 217) (s2394387,get4 s2394387 0) p2394387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h109 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1829 98),Z3473,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z511 u66 66),(R u109 Z2091 109),Z3861,(R Z511 u66 66)⟩,⟨Z963,(R u62 Z2343 62),Z963,Z963⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2872,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 Z1932 98),Z3591,(R Z193 u66 66)⟩,⟨(R u79 Z646 79),Z2170,(R (R Z3903 u32 32) u96 96),(R u79 Z646 79)⟩,⟨Z1021,Z2459,Z1021,Z1021⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z300,Z1997,Z3718,Z300⟩,⟨Z788,Z2230,Z788,Z788⟩,⟨Z1129,Z2630,Z1129,Z1129⟩,⟨(R (R u29 Z1473 29) u61 61),(R (R Z3120 u123 123) u128 128),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩⟩,⟨⟨Z387,Z2041,Z3800,Z387⟩,⟨(R u82 Z907 82),Z2261,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1201,Z2682,Z1201,Z1201⟩,⟨Z1777,(R u63 Z3269 63),Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1841 98),Z3496,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z573,(R (R Z2114 u97 97) u121 121),Z3874,Z573⟩,⟨(R u18 Z972 18),(R u109 Z2356 109),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1322 82),(R Z2884 u55 55),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1943 98),Z3620,(R u65 Z221 65)⟩,⟨(R u109 (R u79 Z657 79) 109),Z2183,(R (R Z3946 u32 32) u96 96),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z2482 u111 111) u128 128),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1410,(R u62 (R u57 Z2972 57) 62),Z1410,Z1410⟩⟩,⟨⟨Z333,(R (R Z2009 u111 111) u119 119),Z3756,Z333⟩,⟨(R (R Z798 u15 15) u32 32),Z2240,(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,⟨(R Z1154 u55 55),(R (R (R Z2646 u113 113) u119 119) u123 123),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R u62 Z3197 62),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨Z403,Z2046,Z3809,Z403⟩,⟨Z922,Z2268,Z922,Z922⟩,⟨Z1215,(R Z2697 u114 114),Z1215,Z1215⟩,⟨Z1789,Z3318,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1874 u33 33) u45 45),Z3540,(R u65 Z118 65)⟩,⟨(R Z613 u75 75),(R u98 Z2152 98),Z3881,(R Z613 u75 75)⟩,⟨(R u82 Z997 82),Z2368,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1341,(R (R Z2909 u119 119) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z232 65),Z1969,Z3665,(R u65 Z232 65)⟩,⟨Z704,(R Z2195 u59 59),(R (R Z4019 u32 32) u96 96),Z704⟩,⟨(R u18 Z1094 18),(R u57 (R u53 Z2499 53) 57),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1424,(R Z3092 u59 59),Z1424,Z1424⟩⟩,⟨⟨(R u79 Z341 79),Z2016,Z3763,(R u79 Z341 79)⟩,⟨(R u79 Z808 79),Z2252,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1161,Z2655,Z1161,Z1161⟩,⟨(R u63 Z1571 63),(R u62 (R Z3201 u61 61) 62),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z437 65),Z2055,Z3830,(R u65 Z437 65)⟩,⟨Z937,(R u125 (R u109 Z2312 109) 125),Z937,Z937⟩,⟨(R Z1233 u96 96),(R (R (R u53 Z2724 53) u55 55) u61 61),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z1794 u97 97),Z3327,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z1901 u97 97) u117 117),Z3575,(R Z139 u75 75)⟩,⟨Z618,(R u98 Z2160 98),Z3885,Z618⟩,⟨(R u82 Z1007 82),(R u63 Z2399 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1369,(R u57 Z2922 57),Z1369,Z1369⟩⟩,⟨⟨(R u65 Z239 65),(R Z1984 u55 55),Z3684,(R u65 Z239 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R Z2221 u75 75) u111 111) u123 123),(R (R Z4070 u32 32) u96 96),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R (R Z2615 u55 55) u59 59),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1446 u96 96),Z3112,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u79 Z346 79),Z2021,Z3789,(R u79 Z346 79)⟩,⟨Z818,Z2256,Z818,Z818⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2673 u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2064,Z3839,(R u65 Z452 65)⟩,⟨Z952,(R u125 (R u109 Z2322 109) 125),Z952,Z952⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u62 (R u53 Z2762 53) 62),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u34 Z1811 34),Z3335,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1836 98),Z3488,(R u65 Z24 65)⟩,⟨Z521,Z2094,Z3866,Z521⟩,⟨(R Z964 u81 81),(R u62 Z2345 62),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1288,(R Z2880 u55 55),Z1288,Z1288⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1936 98),Z3594,(R u1 Z205 1)⟩,⟨(R u109 (R u79 Z648 79) 109),Z2171,Z3909,(R u109 (R u79 Z648 79) 109)⟩,⟨Z1023,Z2460,Z1023,Z1023⟩,⟨Z1394,Z2965,Z1394,Z1394⟩⟩,⟨⟨Z310,(R (R Z2005 u111 111) u119 119),Z3719,Z310⟩,⟨Z790,Z2233,Z790,Z790⟩,⟨Z1135,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1135,Z1135⟩,⟨(R u29 Z1506 29),(R (R Z3122 u123 123) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩,⟨⟨Z388,Z2042,Z3803,Z388⟩,⟨(R u82 Z910 82),Z2262,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1211,Z2690,Z1211,Z1211⟩,⟨Z1778,(R u63 Z3270 63),Z1778,Z1778⟩⟩⟩,⟨⟨⟨Z88,Z1852,Z3536,Z88⟩,⟨Z603,(R u98 Z2145 98),Z3875,Z603⟩,⟨(R u18 Z974 18),(R u109 Z2357 109),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u82 Z1323 82),Z2904,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1948 98),Z3632,(R u65 Z225 65)⟩,⟨(R u109 (R u79 Z659 79) 109),(R Z2191 u59 59),Z3949,(R u109 (R u79 Z659 79) 109)⟩,⟨Z1052,(R (R Z2484 u111 111) u128 128),Z1052,Z1052⟩,⟨Z1414,Z3007,Z1414,Z1414⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2010 u111 111) u119 119),Z3758,(R u79 Z334 79)⟩,⟨(R u79 Z804 79),Z2241,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R Z1155 u55 55),Z2647,(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R u62 (R Z3198 u61 61) 62),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨Z406,Z2051,Z3826,Z406⟩,⟨Z926,(R u125 (R u109 Z2308 109) 125),Z926,Z926⟩,⟨Z1218,(R Z2699 u114 114),Z1218,Z1218⟩,⟨Z1790,Z3321,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z1880 109),Z3543,(R u65 Z126 65)⟩,⟨(R Z614 u75 75),(R u98 Z2154 98),Z3882,(R Z614 u75 75)⟩,⟨(R u82 Z998 82),Z2370,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1363 u59 59),(R (R Z2910 u119 119) u128 128),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1979 u55 55),Z3680,(R u65 Z233 65)⟩,⟨Z722,Z2198,(R (R Z4035 u32 32) u96 96),Z722⟩,⟨(R u82 Z1103 82),Z2594,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1428,(R Z3093 u59 59),Z1428,Z1428⟩⟩,⟨⟨(R u79 Z343 79),Z2018,Z3784,(R u79 Z343 79)⟩,⟨(R u79 Z810 79),Z2253,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1167,Z2656,Z1167,Z1167⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3235 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z440 65),Z2057,Z3833,(R u65 Z440 65)⟩,⟨Z948,(R u125 (R u109 Z2319 109) 125),Z948,Z948⟩,⟨(R Z1234 u96 96),(R (R (R u53 Z2726 53) u55 55) u61 61),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z1795 u97 97),Z3328,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z1905,Z3579,(R Z189 u66 66)⟩,⟨(R u29 Z624 29),(R u98 Z2161 98),Z3886,(R u29 Z624 29)⟩,⟨(R u82 Z1009 82),Z2435,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z249,Z1985,Z3686,Z249⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R (R Z2222 u75 75) u111 111) u123 123),(R (R Z4073 u32 32) u96 96),(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R u29 Z1469 29) u61 61),Z3117,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩⟩,⟨⟨Z349,Z2031,Z3791,Z349⟩,⟨(R Z829 u96 96),Z2257,(R Z829 u96 96),(R Z829 u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2678,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u62 Z3265 62) 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R Z455 u75 75),(R u57 Z2067 57),Z3858,(R Z455 u75 75)⟩,⟨Z960,(R (R u109 Z2324 109) u111 111),Z960,Z960⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2795,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u98 Z1826 98),Z3339,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1837 98),Z3489,(R u65 Z25 65)⟩,⟨Z522,(R u109 Z2097 109),Z3868,Z522⟩,⟨(R Z966 u81 81),(R u62 Z2348 62),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u18 Z1303 18),(R Z2881 u55 55),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1937 98),Z3596,(R u1 Z211 1)⟩,⟨(R u109 Z651 109),Z2177,Z3918,(R u109 Z651 109)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2474,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1403,(R u62 (R u57 Z2966 57) 62),Z1403,Z1403⟩⟩,⟨⟨(R u79 Z328 79),(R Z2006 u111 111),Z3721,(R u79 Z328 79)⟩,⟨Z792,Z2235,Z792,Z792⟩,⟨(R Z1151 u55 55),(R (R (R Z2642 u113 113) u119 119) u123 123),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R u62 Z3195 62),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨Z393,Z2043,Z3805,Z393⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2266,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1212,Z2691,Z1212,Z1212⟩,⟨Z1780,(R u63 Z3272 63),Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u53 Z1855 53),Z3538,(R u65 Z115 65)⟩,⟨Z608,(R u98 Z2148 98),Z3876,Z608⟩,⟨(R u18 Z983 18),(R u109 Z2359 109),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1328 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1955,Z3639,(R u65 Z226 65)⟩,⟨Z675,(R Z2193 u59 59),Z3950,Z675⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2485 u111 111) u128 128),(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R Z1420 u32 32),(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩⟩,⟨⟨(R u79 Z335 79),Z2011,Z3759,(R u79 Z335 79)⟩,⟨(R u79 Z805 79),Z2242,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1156,Z2652,Z1156,Z1156⟩,⟨(R u63 (R u29 Z1566 29) 63),(R u62 (R Z3199 u61 61) 62),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩⟩,⟨⟨(R u1 Z421 1),Z2052,Z3827,(R u1 Z421 1)⟩,⟨Z934,(R u109 Z2309 109),Z934,Z934⟩,⟨(R Z1229 u96 96),(R (R (R u53 Z2721 53) u55 55) u61 61),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1791,Z3322,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u109 Z1887 109),Z3572,(R u65 Z127 65)⟩,⟨(R Z615 u75 75),(R u98 Z2157 98),Z3883,(R Z615 u75 75)⟩,⟨(R u82 Z999 82),(R u63 Z2388 63),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1364 u59 59),(R Z2911 u128 128),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1981 u55 55),Z3682,(R u65 Z237 65)⟩,⟨(R u79 Z752 79),(R (R (R Z2219 u75 75) u111 111) u123 123),(R (R Z4067 u32 32) u96 96),(R u79 Z752 79)⟩,⟨(R u82 Z1108 82),Z2598,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1429,(R Z3094 u59 59),Z1429,Z1429⟩⟩,⟨⟨(R u79 Z344 79),Z2019,Z3786,(R u79 Z344 79)⟩,⟨(R u79 Z812 79),Z2254,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2665,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),(R u63 Z3236 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2059,Z3835,(R u65 Z449 65)⟩,⟨Z950,(R u109 Z2320 109),Z950,Z950⟩,⟨Z1235,Z2753,Z1235,Z1235⟩,⟨(R Z1796 u97 97),Z3331,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u34 Z1906 34),Z3582,(R Z190 u66 66)⟩,⟨(R u29 Z626 29),(R u98 Z2163 98),Z3895,(R u29 Z626 29)⟩,⟨(R u82 Z1010 82),Z2456,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z261,Z1988,Z3688,Z261⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z2223,(R (R Z4075 u32 32) u96 96),(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z3118 u123 123) u128 128),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩⟩,⟨⟨Z373,Z2039,Z3792,Z373⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2258,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2679,Z1182,Z1182⟩,⟨Z1746,(R u63 (R u62 Z3266 62) 63),Z1746,Z1746⟩⟩,⟨⟨(R Z509 u66 66),(R u57 Z2080 57),Z3859,(R Z509 u66 66)⟩,⟨Z961,Z2329,Z961,Z961⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u98 Z1827 98),Z3341,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1839 98),Z3495,(R u65 Z28 65)⟩,⟨Z532,(R u109 Z2103 109),Z3873,Z532⟩,⟨(R Z969 u81 81),(R u62 Z2349 62),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u82 Z1316 82),(R Z2883 u55 55),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1942 98),Z3613,(R u1 Z212 1)⟩,⟨(R u109 Z653 109),Z2181,(R (R Z3925 u32 32) u96 96),(R u109 Z653 109)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2476,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z1404,(R u62 (R u57 Z2971 57) 62),Z1404,Z1404⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2008 u111 111) u119 119),Z3722,(R u79 Z331 79)⟩,⟨Z795,Z2236,Z795,Z795⟩,⟨(R Z1153 u55 55),(R (R Z2645 u119 119) u123 123),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u29 Z1508 29),(R u62 Z3196 62),(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩,⟨⟨Z402,Z2045,Z3806,Z402⟩,⟨Z917,Z2267,Z917,Z917⟩,⟨Z1214,(R Z2696 u114 114),Z1214,Z1214⟩,⟨Z1781,Z3317,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u53 Z1868 53),Z3539,(R u65 Z117 65)⟩,⟨Z610,(R u98 Z2151 98),Z3880,Z610⟩,⟨(R u18 Z985 18),(R u109 Z2364 109),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1958,Z3641,(R u65 Z231 65)⟩,⟨Z699,(R Z2194 u59 59),Z3955,Z699⟩,⟨(R u18 Z1083 18),(R (R Z2486 u111 111) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1423,Z3071,Z1423,Z1423⟩⟩,⟨⟨(R u79 Z340 79),Z2013,Z3762,(R u79 Z340 79)⟩,⟨(R u79 Z807 79),Z2250,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1158,Z2653,Z1158,Z1158⟩,⟨(R u63 (R u29 Z1568 29) 63),(R u62 (R Z3200 u61 61) 62),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩⟩,⟨⟨(R u1 Z424 1),Z2054,Z3829,(R u1 Z424 1)⟩,⟨Z935,(R u125 (R u109 Z2310 109) 125),Z935,Z935⟩,⟨(R Z1232 u96 96),(R (R (R u53 Z2722 53) u55 55) u61 61),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z1793 u97 97),Z3325,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z1893 109),Z3574,(R u65 Z130 65)⟩,⟨(R Z616 u75 75),(R u98 Z2158 98),Z3884,(R Z616 u75 75)⟩,⟨(R u82 Z1000 82),(R u63 Z2390 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1367 u59 59),(R u57 Z2921 57),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1983 u55 55),Z3683,(R u65 Z238 65)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R (R Z2220 u75 75) u123 123),(R (R Z4068 u32 32) u96 96),(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2604,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1430,(R Z3096 u59 59),Z1430,Z1430⟩⟩,⟨⟨Z345,Z2020,Z3787,Z345⟩,⟨Z816,Z2255,Z816,Z816⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2670 u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),(R u63 Z3246 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2060,Z3837,(R u65 Z450 65)⟩,⟨Z951,(R u125 (R u109 Z2321 109) 125),Z951,Z951⟩,⟨(R u29 Z1236 29),(R u62 (R u53 Z2755 53) 62),(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨(R u34 Z1802 34),Z3333,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u34 Z1917 34),Z3589,(R Z191 u66 66)⟩,⟨(R u79 Z645 79),Z2166,Z3896,(R u79 Z645 79)⟩,⟨(R u82 Z1011 82),Z2458,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z294 u66 66),Z1991,Z3697,(R Z294 u66 66)⟩,⟨Z777,Z2229,(R (R Z4077 u32 32) u96 96),Z777⟩,⟨(R u82 Z1120 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R u29 Z1471 29) u61 61),(R (R Z3119 u123 123) u128 128),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩⟩,⟨⟨Z375,Z2040,Z3794,Z375⟩,⟨(R u82 Z906 82),Z2259,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1192,Z2681,Z1192,Z1192⟩,⟨Z1763,(R u63 (R u62 Z3267 62) 63),Z1763,Z1763⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2086 u33 33) u45 45),Z3860,(R Z510 u66 66)⟩,⟨Z962,(R u62 Z2341 62),Z962,Z962⟩,⟨Z1264,Z2859,Z1264,Z1264⟩,⟨(R u98 Z1828 98),Z3399,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2394387 ok2394387)
