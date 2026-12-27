import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 548871) (lf 132504104607919) (lf 1117024664621220008) (lf 10940022812)) (node (lf 9731956873) (lf 136901614297241) (lf 139104933028021) (lf 12214362166)) (node (lf 120407194820755) (lf 1630279) (lf 3244315) (lf 138554572243056)) (node (lf 1384489) (lf 14430126230) (lf 3482023) (lf 1384489))) (node (node (lf 11208351879) (lf 12282388627) (lf 139104127639725) (lf 10940039198)) (node (lf 99516339626131) (lf 12617924778) (lf 113643749955258445145505848) (lf 128655746220096)) (node (lf 86441664369572064459407374) (lf 1663051) (lf 3506479) (lf 86441664369572064459407374)) (node (lf 10994466657705893576714) (lf 1794205) (lf 3391869) (lf 10994466657705893576714))) (node (node (lf 10403045515) (lf 12685058197) (lf 1657395039200706664) (lf 11678277678)) (node (lf 118209782145171) (lf 12684992669) (lf 14020102025499227619388) (lf 13825253454)) (node (lf 352291) (lf 1695887) (lf 3293509) (lf 352291)) (node (lf 15906250925) (lf 133606435250403) (lf 10939924496) (lf 15906250925))) (node (node (lf 87420906365067) (lf 1515577) (lf 134156727894226) (lf 16644333688)) (node (lf 1269787) (lf 35738356228145) (lf 8658067569) (lf 131956025983066)) (node (lf 56628540153895) (lf 133605092909203) (lf 3309923) (lf 56628540153895)) (node (lf 11745419407) (lf 15504007367) (lf 10939990040) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 106114751733905) (lf 13355992207901063921738) (lf 10469531676)) (node (lf 3422740499) (lf 136902151184553) (lf 1135041812513849524) (lf 12214640694)) (node (lf 14698111123) (lf 127008023060679) (lf 3195173) (lf 14698111123)) (node (lf 7046897705) (lf 1794139) (lf 3424627) (lf 7046897705))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 1974507) (lf 10603749406)) (node (lf 1237015) (lf 1548349) (lf 136905574121656) (lf 138551351017536)) (node (lf 87421510402190) (lf 120410416439435) (lf 3408183) (lf 87421510402190)) (node (lf 15772000427) (lf 1745053) (lf 3539325) (lf 15772000427))) (node (node (lf 13624369291) (lf 93696104730989123407855654) (lf 1974505) (lf 12886237248)) (node (lf 118209782145159) (lf 139101174472885) (lf 1056891) (lf 133054732320846)) (node (lf 1400995) (lf 1974479) (lf 3440975) (lf 1400995)) (node (lf 1433647) (lf 827491) (lf 9664225296) (lf 1433647))) (node (node (lf 96217938927759) (lf 66524279136281) (lf 1099011914909499570) (lf 11677491246)) (node (lf 50029859659795) (lf 106115490054320) (lf 8657969217) (lf 15704342629)) (node (lf 88859811120682653817520134) (lf 1089990970819895442) (lf 3424615) (lf 88859811120682653817520134)) (node (lf 62126769446959) (lf 1908841) (lf 10201096216) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 15772442795) (lf 10469810204)) (node (lf 10403094675) (lf 9150449853405433594024) (lf 8121147447) (lf 133053121708086)) (node (lf 4093878299) (lf 127008023044231) (lf 3211559) (lf 4093878299)) (node (lf 15637749927) (lf 104576584825607806998102042) (lf 3375481) (lf 15637749927))) (node (node (lf 110512261243017) (lf 4094107701) (lf 1925351) (lf 10604027934)) (node (lf 87421443301511) (lf 68723570810909) (lf 8389615707) (lf 15435874371)) (node (lf 2080579601) (lf 128656686538890) (lf 3326269) (lf 2080579601)) (node (lf 8633859947400709554314) (lf 6376087631) (lf 3441023) (lf 8633859947400709554314))) (node (node (lf 95118293049483) (lf 101717107957927) (lf 111830139851395719213367378) (lf 1753251)) (node (lf 1253401) (lf 9298023808193998979228) (lf 1007735) (lf 15436791910)) (node (lf 1384611) (lf 1974417) (lf 3359067) (lf 1384611)) (node (lf 11142112670088899674126) (lf 57731273252903) (lf 126453501706256) (lf 11142112670088899674126))) (node (node (lf 96217938911367) (lf 106115288719541) (lf 66528306159669) (lf 11677769774)) (node (lf 87421711769739) (lf 12953518256) (lf 3293443) (lf 136354877866086)) (node (lf 100617059360903) (lf 1745107) (lf 3359083) (lf 100617059360903)) (node (lf 62126769446929) (lf 136905372803303) (lf 126454038577176) (lf 62126769446929)))) (node (node (node (lf 4765048839) (lf 12282405043) (lf 62129722712109) (lf 133051376877596)) (node (lf 14161207443) (lf 12685041819) (lf 2039929) (lf 113262583201856)) (node (lf 12684861589) (lf 1646791) (lf 3359023) (lf 12684861589)) (node (lf 12416524425) (lf 120410684874907) (lf 3539321) (lf 12416524425))) (node (node (lf 5033517067) (lf 16443154611) (lf 1892527) (lf 133051511095326)) (node (lf 118207768879239) (lf 12953559197) (lf 2072701) (lf 16643981379)) (node (lf 4362313753) (lf 1504253957890424846) (lf 3473729) (lf 4362313753)) (node (lf 12684992683) (lf 63229100089443) (lf 83572547584016) (lf 12684992683))) (node (node (lf 25840603766799) (lf 101167352135846) (lf 134706483716307) (lf 15704809578)) (node (lf 84122707067016) (lf 4228309039) (lf 974911) (lf 16644751480)) (node (lf 1482921) (lf 133605092925651) (lf 3490139) (lf 1482921)) (node (lf 11879702699) (lf 13208400238713586106406) (lf 136349106503696) (lf 11879702699))) (node (node (lf 7600842271574514024582) (lf 106115288719513) (lf 136905641320661) (lf 133052584837166)) (node (lf 10537361547) (lf 811075) (lf 3482023) (lf 136355146301546)) (node (lf 6715398561535624495238) (lf 16443416725) (lf 3375473) (lf 6715398561535624495238)) (node (lf 106114751783081) (lf 136905372803241) (lf 136349643374616) (lf 106114751783081))))) (node (node (node (node (lf 548883) (lf 106114751766673) (lf 1925227) (lf 95667980976156)) (node (lf 11879456911) (lf 106115288703129) (lf 136905641074869) (lf 113261912113206)) (node (lf 10671579275) (lf 56630151028807) (lf 3490079) (lf 136355683172466)) (node (lf 3825541159) (lf 14430027926) (lf 3539313) (lf 3825541159))) (node (node (lf 13355835527) (lf 16308953267) (lf 139104396091565) (lf 95668115193886)) (node (lf 117108525703317) (lf 12617924762) (lf 16712106216) (lf 131954281152576)) (node (lf 10671571094) (lf 58829979623499) (lf 3522863) (lf 10671571094)) (node (lf 10994736873683535806474) (lf 16980336853) (lf 3416479) (lf 10994736873683535806474))) (node (node (lf 11476787339) (lf 16443220149) (lf 13577380161132188991536) (lf 12214255651)) (node (lf 100615985488007) (lf 16980091053) (lf 14020102025499227553852) (lf 126457662455886)) (node (lf 417827) (lf 13893198023) (lf 3342661) (lf 417827)) (node (lf 12684992653) (lf 128658297348258) (lf 95667175669776) (lf 12684992653))) (node (node (lf 96216999387275) (lf 35737953558553) (lf 134156727894194) (lf 16912769148)) (node (lf 50029859676187) (lf 35738222010417) (lf 8658067521) (lf 133055537627226)) (node (lf 56628540203047) (lf 133605361344659) (lf 3342691) (lf 56628540203047)) (node (lf 792729753094504590) (lf 15504007335) (lf 95667712540696) (lf 792729753094504590)))) (node (node (node (lf 1335431) (lf 132504104607913) (lf 13355992207901063921706) (lf 113260167282716)) (node (lf 3422773267) (lf 136902151184537) (lf 1135043461982617780) (lf 126456051843126)) (node (lf 14698111115) (lf 118210990497927) (lf 3260709) (lf 14698111115)) (node (lf 11879653543) (lf 12765696389844703002698) (lf 3473779) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 1974503) (lf 113260301500446)) (node (lf 30238650343447) (lf 68723839311925) (lf 16712007864) (lf 13825065027)) (node (lf 2080612377) (lf 129207314768011) (lf 3424567) (lf 2080612377)) (node (lf 11745452171) (lf 2072733) (lf 3359103) (lf 11745452171))) (node (node (lf 13624500363) (lf 93696104730989123407855638) (lf 1974449) (lf 13825064995)) (node (lf 6715326495144419672198) (lf 106115557073053) (lf 1056887) (lf 136353267253326)) (node (lf 1466531) (lf 1695889) (lf 3457359) (lf 1466531)) (node (lf 34637770743847) (lf 860261) (lf 113259361976336) (lf 34637770743847))) (node (node (lf 96217938911371) (lf 66524816023605) (lf 133605831098546) (lf 113261375242286)) (node (lf 50029859659787) (lf 106115490054320) (lf 3162371) (lf 128658296356966)) (node (lf 100617059377319) (lf 1744981) (lf 3457383) (lf 100617059377319)) (node (lf 62125695688721) (lf 66528037642343) (lf 113259898847256) (lf 62125695688721)))) (node (node (node (lf 89070240874630) (lf 1466419) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 7986896999) (lf 136351656640566)) (node (lf 10537361557) (lf 963883583378350214) (lf 3260711) (lf 10537361557)) (node (lf 12416589993) (lf 14698569931) (lf 3408249) (lf 12416589993))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 1925327) (lf 126454441230366)) (node (lf 100615985504407) (lf 11658630518499183001628) (lf 8255332459) (lf 15704342595)) (node (lf 4362330137) (lf 1695823) (lf 3350935) (lf 4362330137)) (node (lf 1417261) (lf 6376087583) (lf 3473791) (lf 1417261))) (node (node (lf 94567664820362) (lf 101717107957911) (lf 111830139851395719213367346) (lf 14631067738)) (node (lf 5972893719) (lf 4362592311) (lf 1007711) (lf 15705227370)) (node (lf 1417379) (lf 131955221397648) (lf 3391835) (lf 1417379)) (node (lf 11142112670088899641358) (lf 65427854647335) (lf 128652524994576) (lf 11142112670088899641358))) (node (node (lf 113810124955783) (lf 101717107974297) (lf 68727597867093) (lf 126455514972206)) (node (lf 10671595675) (lf 581699) (lf 3326211) (lf 138553901154406)) (node (lf 127005875364007) (lf 16443416787) (lf 3391851) (lf 127005875364007)) (node (lf 106114751783085) (lf 136904835915977) (lf 128653061865496) (lf 106114751783085)))) (node (node (node (lf 9597689991) (lf 133602945179827) (lf 68727060930637) (lf 136349911810076)) (node (lf 12013756563) (lf 12684976283) (lf 113643749955258445950943320) (lf 14362869824)) (node (lf 12684861581) (lf 15638012103) (lf 3408175) (lf 12684861581)) (node (lf 15637881001) (lf 120410617757850) (lf 3187075) (lf 15637881001))) (node (node (lf 9597722763) (lf 12685090997) (lf 1695919) (lf 136350046027806)) (node (lf 118209782161559) (lf 16980123837) (lf 68727329366077) (lf 16912449603)) (node (lf 4362313745) (lf 12322848423038629232654) (lf 3522881) (lf 4362313745)) (node (lf 15906218155) (lf 106993846205060452603936802) (lf 85771570872336) (lf 15906218155))) (node (node (lf 43432789811215) (lf 101167352135830) (lf 134706483716275) (lf 16107462768)) (node (lf 101165338640532) (lf 4228309023) (lf 778303) (lf 16913186940)) (node (lf 1482925) (lf 118211795902611) (lf 3318163) (lf 1482925)) (node (lf 11879702695) (lf 13208400238163494748198) (lf 138548129792016) (lf 11879702695))) (node (node (lf 1187857) (lf 136902151184567) (lf 136905641320629) (lf 136351119769646)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 3514795) (lf 138554169589866)) (node (lf 8486285992611741450374) (lf 118211661586583) (lf 3408241) (lf 8486285992611741450374)) (node (lf 97318524493969) (lf 136904835670185) (lf 138548666662936) (lf 97318524493969))))) (node (node (node (node (lf 9518817198302440800262) (lf 132504104607917) (lf 59930565173291) (lf 100066027552796)) (node (lf 11879456905) (lf 136902151184565) (lf 1135043461982863572) (lf 14362787894)) (node (lf 120407194820747) (lf 56630151012359) (lf 3522847) (lf 138554706460786)) (node (lf 7046766631) (lf 118211594469526) (lf 3359091) (lf 7046766631))) (node (node (lf 11208417415) (lf 133602945163411) (lf 131957302050988) (lf 100066161770526)) (node (lf 954862087250813074) (lf 12617859226) (lf 136905574121656) (lf 133053792796736)) (node (lf 10671571086) (lf 58829979639883) (lf 3277107) (lf 10671571086)) (node (lf 11745468587) (lf 14698586269) (lf 3441021) (lf 11745468587))) (node (node (lf 13624270987) (lf 16443154581) (lf 1657395039200706608) (lf 12215148598)) (node (lf 118208171532423) (lf 16980091037) (lf 16980549821) (lf 128656685744206)) (node (lf 811043) (lf 13893197967) (lf 3359055) (lf 811043)) (node (lf 15906349229) (lf 133056343859362) (lf 100065222246416) (lf 15906349229))) (node (node (lf 87420906365063) (lf 66524816023607) (lf 134156727763122) (lf 100067235512366)) (node (lf 50029725442067) (lf 96718788228421268288241712) (lf 8658034801) (lf 136354072559706)) (node (lf 56628540137479) (lf 981902380739747986) (lf 3359079) (lf 56628540137479)) (node (lf 1450033) (lf 15503777959) (lf 100065759117336) (lf 1450033)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 15906726115) (lf 14362574876)) (node (lf 5570256915) (lf 136901614182553) (lf 8121147507) (lf 128655075131446)) (node (lf 8043492070650799079562) (lf 127008023109831) (lf 3309861) (lf 8043492070650799079562)) (node (lf 12416524455) (lf 12765696389844703002650) (lf 3506547) (lf 12416524455))) (node (node (lf 84122371432583) (lf 4094074931) (lf 1974479) (lf 14362591262)) (node (lf 87421443301523) (lf 68723839311917) (lf 8389615731) (lf 1753155)) (node (lf 2080612369) (lf 128657491869899) (lf 3473719) (lf 2080612369)) (node (lf 15772016811) (lf 16980287645) (lf 3383707) (lf 15772016811))) (node (node (lf 7453250302387237781643) (lf 93696104730989123407757334) (lf 1990771) (lf 13825761358)) (node (lf 7895918115861830975622) (lf 139101174472877) (lf 1056863) (lf 138552290541646)) (node (lf 1859747) (lf 1974473) (lf 3490127) (lf 1859747)) (node (lf 34637770711055) (lf 893029) (lf 14362476560) (lf 34637770711055))) (node (node (lf 113810124955787) (lf 66524816023593) (lf 2007157) (lf 14362722350)) (node (lf 10404098780955983101962) (lf 12953551032) (lf 3227907) (lf 131956831289446)) (node (lf 100616656707719) (lf 5973385299) (lf 3506535) (lf 100616656707719)) (node (lf 62126769446953) (lf 66528037642313) (lf 14362542104) (lf 62126769446953)))) (node (node (node (lf 1105927) (lf 11289650596080848748562) (lf 1941613) (lf 128653330300956)) (node (lf 10403111059) (lf 9150449853405299277976) (lf 7986896951) (lf 138550679928886)) (node (lf 103914386186381) (lf 1035941177416278150) (lf 3162411) (lf 103914386186381)) (node (lf 11879653513) (lf 14698569883) (lf 3424633) (lf 11879653513))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 1925295) (lf 128653464518686)) (node (lf 118208171548823) (lf 12953559221) (lf 8255332443) (lf 16107044931)) (node (lf 4362330129) (lf 1504253957890457670) (lf 3375425) (lf 4362330129)) (node (lf 4094009387) (lf 6375989279) (lf 3506559) (lf 4094009387))) (node (node (lf 94568470151309) (lf 101717107859607) (lf 111830139851395719213236274) (lf 15436374118)) (node (lf 101715094462613) (lf 4362592303) (lf 1007679) (lf 16107880560)) (node (lf 1482915) (lf 1728595) (lf 3440987) (lf 1482915)) (node (lf 97318524510375) (lf 13208400238713586335814) (lf 131951059927056) (lf 97318524510375))) (node (node (lf 113811198828687) (lf 136901614297269) (lf 68727597867061) (lf 128654538260526)) (node (lf 120407194837147) (lf 614467) (lf 3350935) (lf 131957099724906)) (node (lf 127005338427527) (lf 2007253) (lf 3457387) (lf 127005338427527)) (node (lf 97318524526737) (lf 136904835915945) (lf 131951596797976) (lf 97318524526737)))) (node (node (node (lf 11208302727) (lf 12148170899) (lf 68727060930605) (lf 138548935098396)) (node (lf 14161240211) (lf 12013887643) (lf 113643749955258445950943288) (lf 119859653066816)) (node (lf 846763051944411276) (lf 1908937) (lf 3440943) (lf 846763051944411276)) (node (lf 15637749897) (lf 1794261) (lf 3219847) (lf 15637749897))) (node (node (lf 10403029131) (lf 12416622741) (lf 1080992568866095278) (lf 138549069316126)) (node (lf 100615985488019) (lf 12685058205) (lf 14020102025499227619436) (lf 14362984526)) (node (lf 4362280977) (lf 1695943) (lf 3547567) (lf 4362280977)) (node (lf 12685025453) (lf 106994141352965631956762658) (lf 86871082516496) (lf 12685025453))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 134706483585203) (lf 16241279011)) (node (lf 101165338640520) (lf 4228243487) (lf 14093889000144529768510) (lf 126458467762266)) (node (lf 98967590600866) (lf 133605361377491) (lf 3514795) (lf 98967590600866)) (node (lf 11745452199) (lf 128108608643271) (lf 85772107743256) (lf 11745452199))) (node (node (lf 97316511015053) (lf 101717107875993) (lf 139104664576181) (lf 138550143057966)) (node (lf 14698127515) (lf 1745097) (lf 3547567) (lf 133057014022256)) (node (lf 8486322021408760414342) (lf 14430126278) (lf 3441009) (lf 8486322021408760414342)) (node (lf 132503030849705) (lf 1117024664621465800) (lf 86871887822876) (lf 132503030849705))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 59930564976683) (lf 105563585773596)) (node (lf 792713258540826760) (lf 106115288604825) (lf 1117027414004367540) (lf 119858981978166)) (node (lf 14698143899) (lf 118211393167559) (lf 3178789) (lf 138555109113976)) (node (lf 3825606697) (lf 66526426767385) (lf 3391859) (lf 3825606697))) (node (node (lf 13355901063) (lf 16308920467) (lf 138554573168812) (lf 105563719991326)) (node (lf 954862087519248530) (lf 11946770586) (lf 16712106168) (lf 136352327729216)) (node (lf 10671538318) (lf 50033081278475) (lf 3359031) (lf 10671538318)) (node (lf 11611234443) (lf 2072789) (lf 3473789) (lf 11611234443))) (node (node (lf 11476885643) (lf 1499191) (lf 1657395039200673840) (lf 12885426211)) (node (lf 118209782210711) (lf 106115557138589) (lf 139104597409980) (lf 131955220676686)) (node (lf 1368227) (lf 1695945) (lf 3408207) (lf 1368227)) (node (lf 8707709976289488486540) (lf 133056612294818) (lf 105562780467216) (lf 8707709976289488486540))) (node (node (lf 96216999387271) (lf 66524279136297) (lf 1099011914909499570) (lf 105564793733166)) (node (lf 50029725442059) (lf 106115557171377) (lf 8658034753) (lf 138553095848026)) (node (lf 88858040197222780681601030) (lf 1089988771796639890) (lf 3408231) (lf 88858040197222780681601030)) (node (lf 35737416622097) (lf 1044962122311188646) (lf 105563317338136) (lf 35737416622097)))) (node (node (node (lf 1335435) (lf 8855301943827497320616) (lf 15906726059) (lf 119857237147676)) (node (lf 10134659219) (lf 7084382990303170461848) (lf 8121147495) (lf 131953610063926)) (node (lf 1286173) (lf 118211393151111) (lf 3326245) (lf 1286173)) (node (lf 11342766217) (lf 12765696389844702937114) (lf 3252619) (lf 11342766217))) (node (node (lf 92919001325703) (lf 7852171315) (lf 1974447) (lf 119857371365406)) (node (lf 118207768879251) (lf 68723839311901) (lf 8389615723) (lf 14630469699)) (node (lf 4362330141) (lf 119860593516682) (lf 3522871) (lf 4362330141)) (node (lf 15771984011) (lf 138553096568988) (lf 3408255) (lf 15771984011))) (node (node (lf 95117487743115) (lf 93696104730988573316399126) (lf 64329148555347) (lf 1753123)) (node (lf 7896026202252887867526) (lf 139101174472861) (lf 1056831) (lf 14631485530)) (node (lf 10773348927599370633250) (lf 1646737) (lf 3539279) (lf 10773348927599370633250)) (node (lf 11142112670088899674150) (lf 65427989127239) (lf 119856431841296) (lf 11142112670088899674150))) (node (node (lf 113811198697611) (lf 66524816023577) (lf 68727597867123) (lf 119858445107246)) (node (lf 87421711769747) (lf 12953551024) (lf 3285391) (lf 133056342933606)) (node (lf 127005875314855) (lf 7852466261) (lf 3539303) (lf 127005875314855)) (node (lf 62125695639569) (lf 66528037642281) (lf 119856968712216) (lf 62125695639569)))) (node (node (node (lf 4764852231) (lf 11289920812058490978322) (lf 68727060930667) (lf 131951865233436)) (node (lf 12013723795) (lf 12685041835) (lf 7986798647) (lf 12885450816)) (node (lf 12684861595) (lf 1646665) (lf 3195179) (lf 12684861595)) (node (lf 15637815465) (lf 14698504347) (lf 3449251) (lf 15637815465))) (node (node (lf 1812062219) (lf 12148170901) (lf 1892559) (lf 131951999451166)) (node (lf 100615582834823) (lf 12953559213) (lf 8255266907) (lf 16241279043)) (node (lf 1946361873) (lf 1504253957890457614) (lf 3408193) (lf 1946361873)) (node (lf 11879686315) (lf 1859683) (lf 3539327) (lf 11879686315))) (node (node (lf 1171471) (lf 100617327796375) (lf 111830139851395168316571698) (lf 15704342563)) (node (lf 828746454143238280) (lf 4362592287) (lf 974943) (lf 16242098290)) (node (lf 1417385) (lf 120410953392339) (lf 3473755) (lf 1417385)) (node (lf 97318524510351) (lf 13208400238713586335782) (lf 133050571571216) (lf 97318524510351))) (node (node (lf 7600842263877932630150) (lf 106115288719529) (lf 139104933028083) (lf 131953073193006)) (node (lf 10537361555) (lf 680003) (lf 3449251) (lf 133056611369066)) (node (lf 127005875298439) (lf 1745045) (lf 3285391) (lf 127005875298439)) (node (lf 132503030849709) (lf 136905372803273) (lf 133051108442136) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 16308936883) (lf 139104396091627) (lf 10603487262)) (node (lf 14161436819) (lf 103366039781530) (lf 113643749955258445950812216) (lf 126456722931776)) (node (lf 1302559) (lf 1646729) (lf 3457327) (lf 1302559)) (node (lf 1400875) (lf 2072795) (lf 3375485) (lf 1400875))) (node (node (lf 11476770955) (lf 16443187381) (lf 1974385) (lf 11677319203)) (node (lf 118208171532435) (lf 16980091061) (lf 114852675792889672658419772) (lf 119860592590926)) (node (lf 319523) (lf 13893165199) (lf 3178821) (lf 319523)) (node (lf 11879686285) (lf 106994141370980030466244642) (lf 9663963152) (lf 11879686285))) (node (node (lf 43433863667727) (lf 100617260679318) (lf 133605898215603) (lf 16241680498)) (node (lf 101165338624136) (lf 1581121) (lf 8658067577) (lf 128657491050586)) (node (lf 1368103) (lf 120410953375891) (lf 3162467) (lf 1368103)) (node (lf 11745452175) (lf 15638257863) (lf 86871619387416) (lf 11745452175))) (node (node (lf 97316511015049) (lf 136901614297257) (lf 139104933028053) (lf 105565330604086)) (node (lf 10671579283) (lf 1736904) (lf 3383707) (lf 136355548954736)) (node (lf 8486322024707295297670) (lf 118211594469526) (lf 3457393) (lf 8486322024707295297670)) (node (lf 106114751783057) (lf 1080992019110232232) (lf 10469269532) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199a384c35d06f9 0x171a385c1eb03e2 0x1c2e38585c303d2 0x1c3617982f907a9) (w 0x111a387c48f07a9 0x16b42b247118e16 0x1c4e2cb851c8acb 0xa8a29dc4fd0a75)) (q (w 0x165c2ca471581c2 0x14662d685188b2b 0x1c5e16a82d30cc9 0x1c661f5848f0935) (w 0x1c6e27f85ab09b9 0x49a38ec5ad0b55 0x13e42b5471f816a 0x1642391c3db0e43))) (q (q (w 0x1c6426e871d8e3a 0x16b42bc4719891e 0x14122d5c5ab0e4b 0x14642bc450589fa) (w 0x16d62da84dc8e4f 0x189a394c15f04bd 0xe0a395c67f05b6 0x1244342472d8172)) (q (w 0x1244345472f8db2 0x125c3784731891e 0x1c42398c7310d26 0x89c009471187d6) (w 0x31c09447338296 0x1cde13282488e6b 0xe0a39cc23f0915 0xaa438a473b8632)))) (q (q (q (w 0x6e40dd84c68e7b 0x1a741cf86a88e7f 0x1d0e141815c8e83 0x1a123a2c0b50245) (w 0x1d1e09180b3016a 0x4923a4c28701bd 0x1944009474b80ea 0x1d3e05a80d88e9b)) (q (w 0x4a3a4c74902b9 0x1994322875180d6 0x198c3a8867c8ea7 0x1d5e27f859e8eab) (w 0x152a3a4c6510e91 0x82c178454b8b02 0x15362ae854c8eb3 0x13dc29545218a42))) (q (q (w 0x15462d685508eb7 0x3e4329c6530025 0x167a3aec0fd01ee 0x198c009475f8aa2) (w 0x1d8e32480128ec3 0x143c17d84f50a85 0x1d9e1a382fe8ecb 0x16c426e4769874e)) (q (w 0x1dae1d382fe8b63 0x1afa3a1c2870e85 0xec4367476d8ed2 0x1dc627c851e8edf) (w 0x199a29cc53903a6 0x18b23b9c6990876 0x4a3bac6bd076a 0x1de60808777820a))))) (q (q (q (q (w 0x160a3bdc0b50e99 0x1a0a3bec44709fa 0x4a3bfc6cb0922 0x16042d947818c8a) (w 0x147e0e984dd0a3e 0xbba27ec4fd0a45 0x1e16166878383e6 0x140a3c3c5a30b41)) (q (w 0x7e40ae44fb89f6 0x6f43228665056a 0x40c03681248a07 0xaec33187428f13) (w 0x7cc0ae478b856e 0x1d0a3c6c6630cfa 0x1302322c645056e 0x13bc292478f895a))) (q (q (w 0x19f210bc50b042e 0x572277c78d03f2 0x52c150450b8ca2 0x5723a1c7430292) (w 0xb6427746638cc6 0x124431d478d8d2a 0x13d428747918c4a 0xb4c31244f5829e)) (q (w 0x1e4e03581248a1f 0x1d8c16c81030cce 0x2b409147958cfe 0x1e543ccc0ff0f2f) (w 0x1e6e23b84a68f2b 0xa823cec7990ec5 0x1e7e15b82eb036e 0xa9a3d0c2bb0545)))) (q (q (q (w 0xaec17647a38086 0x1e9e1af83808f4b 0x97a3d4c06d0ec5 0x194a3d5c1470296) (w 0x1eb6083810301fe 0x1a623d7c06b0251 0xb6433347a98f52 0x1d8c16987808f63)) (q (w 0x4a3d9c10301fe 0x1a9a3dac10301fe 0x118a3dbc67f0922 0x1d5c2a247b988ee) (w 0x49405f87508f77 0x16b42a247518246 0x154e2d185528f7b 0x1a9a3dfc4df0c79))) (q (q (w 0x37a3e0c4e309be 0x13a435347c38516 0x1c4c29547c589ca 0x572389c24d03a6) (w 0x129c2558243032e 0x81417747c7837a 0x9623e5c2cd0f93 0xbc43e381470296)) (q (w 0x1f3613c87c785da 0x9041bb8119014d 0x37c06e808f0f9f 0x1f4e13c87d185da) (w 0x1f5633583b50c45 0x1f5e31683b30d9d 0x18f425682230c71 0x180c157867c8fb3)))))) (q (q (q (q (q (w 0x189c16a86228fb7 0xb5c16e86668fbb 0xecc37247dd8fba 0xfac1ec47df8c76) (w 0x18ec1da86ca87b3 0x190632080128fc3 0x29a3d5c7ab0025 0x1f8e04883770226)) (q (w 0x18d2326c64d0025 0x29a3f2c6390772 0x51c0bd47e7846e 0x1fae24986d68fd3) (w 0x1fb615a82190541 0x15c22bfc4f90afd 0x56c14945718b5a 0x165c2c447ef82ae))) (q (q (w 0xfc02180868b13 0x16b62d68584807f 0xa423f8c1070245 0x4923f9c15702b6) (w 0x2fc09147f58086 0x1fe62d685788fef 0x14a62c385a30a51 0x16123fdc2130541)) (q (w 0x3fc09145858eae 0x12862c884a08eaf 0x1ff606280bf0025 0x49404a80c50eed) (w 0x8ec1514777824e 0x1e1c2c947ff8466 0x13ae2cd84ea8b27 0x41c3d680650b9d)))) (q (q (q (w 0x200e04b81229003 0x161a402c46f0c75 0x16b42c848078b46 0x14a4125480988a6) (w 0x14a626d84d308a6 0x404405c0bd0245 0x161c2d18566901b 0x2016402863c8b0f)) (q (w 0x15ea07ac0f50249 0x9942fc480f8f0e 0x58c126481184c6 0x205606281269027) (w 0xf6a40bc0990245 0x5341e2481982c6 0x206e0398126878b 0x1512393c72703a5))) (q (q (w 0xe8c17f45458e4a 0x4241af839a8e4b 0x15d62c08574903b 0xbaa2b9c5a30ae5) (w 0xe743b3458184ee 0x1cc03a8640903f 0x19dc0f385d49043 0x130a411c1c903d2)) (q (w 0x67c1534825882e 0x1a9c1f484a2904f 0x118a414c711088e 0x9a4353482b8916) (w 0x10ec21b817e905b 0x31c3bc8122905f 0xed41d886270d3a 0x20ce18383829063))))) (q (q (q (q (w 0x1a6c41ac0290705 0xd741cd4837804a 0x20ee20b84449073 0x20dc34d86491061) (w 0x15a62cb85689063 0x1a6c2cbc0c70245 0x1fa40c6825a907b 0x1ea403a809b107f)) (q (w 0x20f409380c70d32 0x1a6441b8385061a 0x20f634d80c71062 0x20f404e87a9024d) (w 0x1a6c0638831106e 0x63421b817a9083 0x1ea403a809f04b6 0x31c41e88410252))) (q (q (w 0x1a6441b869b0c92 0x1d9c34c417b9062 0xecc34e839d106f 0x5ee418817b0c4e) (w 0x1a6c418c33d06f9 0x940148384907b 0x21043bc839a9083 0x1dda420c69d0c4e)) (q (w 0xec442047778042 0x192441e8699076a 0x1cc3d4483d8d36 0x9441a47a98d32) (w 0x1a741d88699105e 0x5ec34d864906ae 0x210e41b8841907a 0x1c4a3a8c7790ea1)))) (q (q (q (w 0x171c134870b00ba 0xd3c2f386a70d46 0x1d3c05484a9069a 0x63c1c18489014e) (w 0xc240ac818d0322 0x1d44333817f02f2 0x135c1d0839f05fe 0x19fc0af864909b6)) (q (w 0xed4313884102f6 0xec434e835d06be 0x1ddc34d883d1086 0xed41d886270d3a) (w 0x5fe34d86491086 0x11b423784a30d4d 0xd0c18c83148953 0xd0e014817f07ca))) (q (q (w 0x4a21f2c82f0d31 0xe4c1be47138202 0x5fc1a183b10d3a 0x5ec32483e50d36) (w 0x5fe1c1869a82f7 0x5ee0bd80250686 0x73c1eb84050885 0xe4e1c2869a8687)) (q (w 0xbfa1f2c3810d35 0x55c14a44058632 0x104c21883c48ea3 0x1de61b882fe8eef) (w 0x128c255823f0911 0x20f61ce82fe905f 0x189c19fc33f024d 0x1a741d883b30d32))))))) (q (q (q (q (q (q (w 0x1c2c26688289083 0x210e01181269053 0xc6417f839d1081 0x414092417f82fe) (w 0x14a410982a69083 0x14a60bf80a909ae 0x1a7c0b187271051 0x9a429483b707ce)) (q (w 0x1a8c35384850e16 0xc741a6882f0952 0x199c352817b09b6 0x15c030806b0086) (w 0x121625386a682f7 0x5ec1da81250c4d 0xe243a0837b06ba 0x19fc1ce82ff073e))) (q (q (w 0x19243fe8105018e 0xed431380b50bce 0x5ee0bf881f0d32 0xe6c1bdc0450249) (w 0xdec41c44a9820a 0x1ff40bd84a886f7 0x207c34c83b50c4e 0xd0a0bdc17f0c92)) (q (w 0x13e42bc851d0ad6 0x14ac29684ff09ee 0x9a41f5824d0a4e 0x58c26d84d7099a) (w 0xa3e119828e8687 0x128c253819b07fd 0x1a841a186a70953 0x10dc21981eb0d3e)))) (q (q (q (w 0x2a41be83730ee6 0x2d42f380c70cfe 0xd1c0bf83b30c4e 0x1a8c1a585c7106e) (w 0x1a741d886990692 0x65c255417f82f6 0xd0e0f5834289ef 0x128a27cc46d0939)) (q (w 0xcf40bf44ff86ea 0x5ec34e83b10d32 0x1df4291417b8d36 0x148e41f825e82ff) (w 0x149e05e81230136 0xdf2294c5e10025 0x14ae19e876706e2 0x2fc32983b10c9a))) (q (q (w 0x183c09b85ce8a5b 0x8ec177456b8bde 0x56c10885e185e2 0x13ac29f464982b2) (w 0x492275c2fb000a 0xd4c030853f8f6a 0xdf418c83150856 0x1c9e296852b001e)) (q (w 0x1d0621c84350785 0x1df626282430915 0x1fbc11f819302b9 0x1ed63be82ef05da) (w 0x3c402882cb0239 0xa241d780a502ba 0x128c255847708f6 0x1d042314051801e))))) (q (q (q (q (w 0x1fbc14982110466 0x1ff617782ed0326 0x20a615d82b9075d 0xd3402887b50ffa) (w 0xda417f834f063a 0x14b4007872706e2 0x14606380b5017e 0xbfc296c3710701)) (q (w 0x5460a880128e4f 0x1932393c73b0e4d 0x1c9a3dac6530762 0x52c153405180a2) (w 0xa4a393c0130292 0x1ff617782ed0326 0x192441bc34d05fd 0x211411482a6908b))) (q (q (w 0x3c03580610086 0xbfa423c1250e4e 0x211a424c82f063a 0xd7c1ca8123018e) (w 0x211e028835d06ae 0xdf2425c0610249 0x144423839d080a 0x17ac1d885ee80a3)) (q (w 0x211e1db8462880b 0xe0a426c22304bd 0x314093884f8046 0x1af2028c05110a3) (w 0x1cc3a6476f8ede 0x14fc429c76f00da 0xffa29fc0510ca2 0x128c253819b068e)))) (q (q (q (w 0x1d9c1a183750db2 0x1a142f6834b0b9a 0x1b5429f80c30162 0x10dc369866d0da2) (w 0x1dbc219842d0876 0x14442981270152 0x49404a81268687 0x1dbc1a183410a7f)) (q (w 0xd3c17f434180a2 0xcc421a80770687 0x2641cd8345073a 0x340808123024a) (w 0x1d321a2c3410012 0x1141cb8123003e 0x194602883450682 0xa92429c223054d))) (q (q (w 0x29c3a48855856e 0xbf41a28845063e 0x1d2602883410742 0xbb23b2c765029d) (w 0x1b42422c2f1037a 0x214c06748578862 0x1ac03080430e92 0xe6c00f83670e9a)) (q (w 0x1441a283410246 0xd04083865105fa 0x21140cb821080a3 0x20f21a2c2f1094a) (w 0x492028c34100a2 0x1461a08051020e 0xd06262824305a1 0xe02328c06d024d)))))) (q (q (q (q (q (w 0xdd4230474986ba 0x128c0cd84a690b3 0x85e10b814e8337 0x127a42dc22308d5) (w 0x123423784dd0e3a 0x21762a985ae8e3b 0xa8a42fc4dd0716 0x105c2044861820e)) (q (w 0x38c1c74863895e 0xa82432c4b7064a 0xcba433c2390486 0x1772434c2ff06ae) (w 0x21b62dc886b825a 0x1632437c30d0709 0x21c62ac84510aba 0x492439c22308c5))) (q (q (w 0xd74337487581e6 0x21de25684b10cf2 0x137243cc1af10a5 0x9f412e487b8b5e) (w 0xae4176487d82da 0x16842d185ae90ff 0x12f42d1c4dd0b43 0x150e2a182fa8b5f)) (q (w 0x49a440c2db0cc9 0x2ec2f14883818e 0x13742d084c2910b 0xc541be866c910f) (w 0x14f429748898866 0x137412585b70a5f 0xdf401383808a7b 0x2226444866d1117)))) (q (q (q (w 0x168626e85a1097d 0xdf2444c4311111 0x12aa446c88b062a 0x943f4488f84fe) (w 0x224e12c825b1123 0x96412d81591121 0x22561ac866c9123 0x16ac26e489785fe)) (q (w 0x222644b88888b57 0x1c3a44bc2bb0fb9 0x9dc12c470f87d6 0x226e04c825a9133) (w 0x2276220880f0979 0x188a44fc3f10945 0x150417d48a180b6 0x15061db846085f7))) (q (q (w 0x118423582390915 0x229609b86029147 0x1562421c8430629 0x42c1cd45598aba) (w 0x229e446866c8abb 0x22a63ee80c70e2d 0xbaa440c8810c45 0x3841c648ab8552)) (q (w 0x137442e838c915b 0x22be186837c90bb 0x22c60918041024d 0x129a459c0e1054d) (w 0x24c3f348b584f6 0xf0e0a683c28127 0xf1a0bcc14702f1 0x52c11443c7829a))))) (q (q (q (q (w 0x6c60a481b08453 0x20820bec14702f9 0x5343a047e780da 0x1df61ba877c8e83) (w 0x68a410c2df1151 0x50c10a41a38282 0x59e09f81668287 0x5a20d0c1410341)) (q (w 0x5141de413f827e 0x8560a283ba82d3 0x19120a2c145077d 0x2dc43e43bb84f2) (w 0xefe1698736877b 0x1caa322c78b0e85 0x13c400247378f2a 0x13ce279800489e3))) (q (q (w 0x53a002c4ed0009 0x14240a744ed8a0e 0x53e286814e8a0f 0x1372284c5b709b9) (w 0x166c2af44dd8b66 0x14562cd85148a1b 0x141a28bc59d0a2d 0x163c00245078b3a)) (q (w 0x144e2bb8512800b 0xbea278c55b09e1 0x14cc29842fb8ab6 0x13ce29984f28a63) (w 0x4a0a3c1470025 0x534009415582aa 0x5260a48012829b 0x4a0a5c14b0025)))) (q (q (q (w 0x1884009415382a6 0x156e32a80128a67 0x4a2afc65f0025 0x180400945778cb6) (w 0x166e33080128b1f 0x4a2cec6590025 0x2c0ae40138b82 0x3e007815c8017)) (q (w 0x5a2008c01102b9 0xbe410a415d85f2 0x51617c814482d3 0x5a20aec3c902b9) (w 0xf240a241698792 0x85624883be828b 0x1c421dfc2bb0e85 0x8409343c989ca))) (q (q (w 0x151a2dbc7e90b67 0xf0c23045c18aa6 0x225417f83751112 0x743f4460185fe) (w 0x3c005814a803b 0x195602381b08c43 0x196600480990a45 0xa8c32dc1b90361)) (q (w 0x1112330c2a70cbf 0x7b40a747118b56 0x1e56297824a8e87 0x11aa42cc37110b1) (w 0x49243ec46306e6 0xe3c02b862301c2 0x152c2ac833710ca 0xc9425b84dd0b6a)))))))) (q (q (q (q (q (q (q (w 0x19b41f0837c9113 0x22a6457866a912b 0xbfc1b8889510b1 0x3cc15146018c02) (w 0x22de3af838e912b 0x150245cc479113d 0x13cc2b1454186aa 0x10c0d8415d82ba)) (q (w 0x22ee40784be89e7 0x4cc31148bd888a 0x440058640917f 0xd5423248c1801e) (w 0x211e10988469187 0x178a443c417110d 0x4c431148c5826e 0x1c4620b8710918f))) (q (q (w 0x214a464c18b04b1 0xe1232fc2230cbe 0x20c444648cb86c2 0x233617f83710cda) (w 0x233e0f282a905dd 0xcd22b3c7870acd 0x105c19284bd0f76 0x234621886748f77)) (q (w 0xdf433583010f76 0x19f425a866d115e 0x16342ac838c91a7 0x11bc46986768b1b) (w 0xe9c1b8867b0cfa 0xbfc1ce866f119a 0x22a2469c6010cf2 0x22a6337866d0762)))) (q (q (q (w 0xbb246ac13b0ccd 0x10ac46948d784c2 0xe741b888cd1152 0xdd425448a985fe) (w 0xdf2466c8a905fe 0x128c33683df87be 0xbfc1ba8371119a 0xd2445348cd9152)) (q (w 0xbfc1ba889f06e2 0x1902453c8a9119a 0x49a454c0c3017a 0x106c3b248cd80ca) (w 0x6f41084765883a 0xbba469c2f105da 0x236e10288d9856e 0xe3246ec5ab0881))) (q (q (w 0x27c32c48df81c6 0x15562c485548cb3 0x21c625a88710715 0xdf2470c27905d9) (w 0x217a471c30106aa 0x2d41c0485f864a 0xeb61d682fe91cb 0x239e24684b50b69)) (q (w 0xfbc22381870939 0x23a620b84bc830f 0xe0c1be809906d1 0xe0a476c30911d7) (w 0x105c46848ef8612 0x23c605a838291a3 0xdc00b808d02b9 0xcdc1c7838b0812))))) (q (q (q (q (w 0xde23e8462802f 0x10a41e1408d8436 0xc241be415d8856 0x23ce42c88a28437) (w 0xa92474c46f11d1 0x1ce444848f58576 0xc441c1448b8916 0x23de11a82289123)) (q (w 0x23ee15388f9854a 0xbfa47ec30b0705 0x84c12548ff8616 0x240e39982a69203) (w 0x6bc482c0f90549 0x242604d825a920f 0x1c2c33988d10889 0x2346300834f0792))) (q (q (w 0x1d9413681ed05c9 0x130c260847508e6 0xadc0d482a483db 0x1f6c2d1878e9217) (w 0x12b424686670742 0x19ec33e867908de 0xbf418c88ea8fb7 0x23b617e88ec921b)) (q (w 0x1f6c487c90d114d 0x221433247db8cda 0x170c38d8491027a 0x23441a7873b0af2) (w 0xdf2442c6010cce 0x180418c888510ee 0x180433d834d0cee 0x1f6e33e866d0fb6)))) (q (q (q (w 0x1142442c34d114d 0xfac1b6856302d2 0x111c38e876509ea 0xbb40f28261030e) (w 0x16542c4846f05de 0x123426e857f0b62 0x180c158841d095a 0x18fc33486710742)) (q (w 0x12f445383170fb6 0x1e1c3c782a911d2 0x1234442867710f6 0x19e433d846f095a) (w 0x19b4453890d0cfa 0x79441482ee8563 0xfac26e857f088e 0x228419b48d1891e))) (q (q (w 0x155c332854b018e 0xc9442f838b0922 0x234433984310cea 0xd541ae88770cde) (w 0xc6439d85c306fa 0x19ec1a68677069e 0x180417e87db0cfa 0x19b2158c66d0562)) (q (w 0x1dac1cf87db921a 0x23441e448778562 0x222433a84310ce6 0x180c17e867b069e) (w 0x18041cf866f0756 0x13742bf82b110ee 0x9621e4c8850cee 0x23542e148898446)))))) (q (q (q (q (q (w 0x165427c84c69143 0x111c108857d0842 0xbb40f282610326 0xfac450882905de) (w 0xbf41a784310ce6 0x18041d58603073e 0xf2425b86750cee 0x21dc1cf866f0cf6)) (q (w 0x178a158c8850562 0x2ec06385c3118e 0x19941848383069e 0x123c248866d0ce6) (w 0x21dc300867b0562 0x37c04780a68563 0xe9417f408f81ba 0xf2610682f0874b))) (q (q (w 0xbaa27cc0c51121 0xa2c178482984f6 0x22161ba882e90ef 0x20ba44fc3f1113e) (w 0x37a1fbc2fd07ee 0xa2c17648a18232 0x63412a8178918f 0x23461c183e7004a)) (q (w 0x26c11448d58956 0x20ba488c2a1054a 0x229c489c2fd063a 0x14540d049158562) (w 0xe7c48a41a189da 0x162422845158cde 0x88412f49158b62 0x24661218488922f)))) (q (q (q (w 0x1222453c2fd114d 0x243a48dc3ff02b2 0x145633685150712 0x2232487c2230545) (w 0x108c263491d86aa 0x145418e8600923f 0x248e15b82ea9243 0x22fa492c2231125)) (q (w 0xa042f18383018e 0x125c332827b0cce 0x180418c84310ce6 0x12ac33682b10a2a) (w 0x15c400b46678562 0xf3c2cf87bd0aa2 0xc943dd889d097a 0x19a43338675082e))) (q (q (w 0x11b433e844d0c7e 0xac428a89210946 0x1c541c640178cde 0x19bc1be835508ba) (w 0x130415485b50ab2 0x1454236871b0b3e 0x248425180170632 0x19f415885150c02)) (q (w 0xc6438440178cda 0x14543368601079f 0x19ba00bc0170c7f 0x19f400b84b10c7e) (w 0x5c1a68676802f 0x128a00bc5150c02 0x180423b863f863a 0x5c15885150c03))))) (q (q (q (q (w 0xac624184a6802f 0x120e17e847f0951 0xa8a28ac421098d 0xc1c47546678486) (w 0x11bc3c7430785fa 0xd8406083808e2b 0x1eee12983828f1f 0x21ba113c227054d)) (q (w 0xa8a437c09d012a 0x84c12c489d8e66 0x19ac4538766917f 0x112427f4017802e) (w 0x137c33b867b106e 0x1daa224c01709c2 0x112433e86010fb6 0x18061d3883689ff))) (q (q (w 0x13fc33d84e50cee 0x112600b84490cfa 0x19dc27fc39d106d 0x112400b867d09c2) (w 0x131a00bc449073e 0xdd448c44498382 0x22f23edc4a705da 0x49a45ec4d5099e)) (q (w 0x11cc3b249218166 0x2640a3492788ea 0x6ac1524929804a 0x9be13786929257) (w 0x522496c01f0245 0xfbc3b2492f808e 0x6bc153493187da 0x209625788249267)))) (q (q (q (w 0x3a607480eb09e1 0xa9a075c3a905fd 0x1e02278c2a5046a 0x24d60058011001e) (w 0x4d43124937850e 0x24ee16382ee9273 0x24e62e289390cfd 0x24f608180ff0f01)) (q (w 0xbb249fc28705e1 0x250e16389418506 0x24d24a2c2c705d9 0x118a4a3c2cb058e) (w 0x218a23dc21f08f6 0xad449a45418a82 0x26c1504949856e 0xa0c49b494b854a))) (q (q (w 0x221644284a2926f 0x20be417891b0951 0x246e1be89290705 0x253604b801f0295) (w 0x1c4a0bfc17f03a5 0x8d41684713817e 0x52a4a8c1bd129f 0xc2c3924953812e)) (q (w 0xee422b8355070a 0x25560b9825c8e4b 0xa9415382b50451 0x8440c982ec92af) (w 0x17b405f852892b3 0x257618482fe92b7 0x111a228c3b908a1 0x201c22a495f901e))))))) (q (q (q (q (q (q (w 0x73e27e81ce92c3 0x24624b1c31b0705 0x10c32d4965898a 0x714213465b8546) (w 0x259e4038456838b 0x25a606180bd0e99 0x15741b3c37106cd 0x1c00680ce92d7)) (q (w 0x25be4b4812892db 0x97412c80c312a5 0x164e2c984be92e3 0x194a4b9c3a90ecd) (w 0x1f5a4bac0ad0162 0x135c228497792d2 0x105c25f445189a6 0x25e623b887289a7))) (q (q (w 0x25ee02e805f0b79 0x25ec31580590b95 0x1c5c3d8867e92f7 0xb7416c86248f63) (w 0x25fe274870092fb 0x157a0e2c1c50549 0x2a4c0c00f0016 0x26024c1c1f903e6)) (q (w 0x18824c2c1f903e6 0xe3a4c3c1f903e6 0x188400581491166 0xa0c26d84d5001e) (w 0x105c2bb48b3850e 0x10d421784c30b3a 0x1354267800f0016 0xaa445985510b3e)))) (q (q (q (w 0x4432282d91182 0xa0c1438279126a 0x41c153464585de 0x14cc0a486531167) (w 0x191400786210016 0x9e449a82db0022 0x49a322c2870506 0x1e5a4c4c0b100e2)) (q (w 0x10e40be498b8202 0x170419b498d83c6 0x170626d84d5071e 0x16721c2c3850d09) (w 0x263e31a8989001e 0x193415383250f59 0x3c29981490296 0x10d421d898f0016))) (q (q (w 0xb6416d88c10022 0x9e446c89350c8a 0x2302322c2870506 0x263e4a482b705b2) (w 0x75c035814b053d 0x26463cc8989024a 0x40c0a4814b0541 0x26463cc89911312)) (q (w 0x260c00780110a65 0x7cc49a82db1322 0xb9c143828304f2 0x25f444049918c8a) (w 0x29c00d80d89103 0x190405888a7024e 0x133c152810301e6 0x23040db87991102))))) (q (q (q (q (w 0x117c1c2497d9102 0xc84192868d0826 0x1742e081270046 0x8a440d868305b2) (w 0x24f434380b10542 0x1e6415280e1020e 0x6dc0e082030b8a 0x22044be82d9126e)) (q (w 0x9e432282e71322 0xa921c2c2870506 0xb5c28746458206 0xdc41b4450f8e56) (w 0x14ca4bec3950e57 0xcda4c8c00b001e 0xc9441d89938a8a 0x26460088990932b))) (q (q (w 0x131c4cbc375090d 0x266e1c0862c9333 0x133c19288b71049 0x127245bc4db09aa) (w 0x1f9440288099012 0x133c10982230c72 0x267631d84d909aa 0x135426785930939)) (q (w 0x118c31c459389b2 0xaa42c9846d100a 0x18f420b899d0542 0x267e31d83eb0c6a) (w 0x88c129897d1335 0xb0c150894b054a 0x1d043198637133e 0x69421a8439085e)))) (q (q (q (w 0x9cc3ee82611322 0xe14287827d0502 0x97c05d869a9343 0xf5c229815f0426) (w 0x268e26c84d50772 0x6ac04e800b0ec5 0x88c15082a3034a 0x1a844d186a510b6)) (q (w 0x1d8a4d1c4350e82 0x6ac00589a58022 0x16b44d149a7834a 0xfac24e85910aca) (w 0x1a7a4d1c4d9099e 0x268e4d189a98872 0x9f414086a704c2 0xb5c28787dd04e6))) (q (q (w 0x1a6a4d5c3851342 0x1043b180230e5a 0x26ac236844903c6 0x252c15282510c42) (w 0x9cc13e89a70542 0x268416b87dd0a1e 0x3c4d249ab870a 0x10bc35149a58016)) (q (w 0x1f7416189ab135b 0x9f44d082d7134a 0x26ae1c2850f04e6 0x11bc21789a30d45) (w 0x98415082230d4a 0x1f744d382810d4e 0x1aa4287827304fa 0x268416b83851356)))))) (q (q (q (q (q (w 0x136c26789949347 0x105c1f58592932b 0x118c43e87388b27 0x1a824d7c6a50e73) (w 0x21cc35249b1886a 0x1a8c2c9846d08de 0x10bc3a086a10d3e 0x268c15484350872)) (q (w 0xb5c35389ab0d52 0x1f7428782811342 0x1d8a4d0c38504c2 0xa6409149a380e2) (w 0x16da4d5c0b304be 0x11bc2c986a3085e 0x26ac12887390d4a 0x2684130827d0166))) (q (q (w 0x100c1e1869f0972 0x16de1c286a70552 0x16dc3d889890e6d 0x1e722dbc3851342) (w 0x6f44c4898d00d6 0xa343d889a50372 0xe1411d85b70502 0x26243b1428d9342)) (q (w 0x1ec44a582a50206 0x2b407f81288b6f 0x1e744c481488f3b 0x26842db81ab03be) (w 0xa361c287b1051a 0x48a2dbc8e50d35 0xa344d089ab8166 0x26cc04d825e9367)))) (q (q (q (w 0x26ce14689a10166 0x97a4d1c06b1345 0x163422a49b58166 0x213408386a50d3a) (w 0x38426d84d909aa 0x114c2aa838e8b1b 0x1a7423783b9064a 0x1ea442681070d4a)) (q (w 0x38426d84d909aa 0x26de49089a08f53 0xa0435389ab0f52 0x84c1c289a10166) (w 0x268414689b3136a 0x268a3d4c3850d3e 0x26ce0918127013a 0x126425c82510e71))) (q (q (w 0x26d61c2846f0d4a 0x2c411989b308d1 0x26d43d8817d0522 0x2684236846f0d4a) (w 0x63420183c3070a 0x5f2148c4990f52 0x21c20bec7b11312 0x2392234c4db09b2)) (q (w 0xee434d846906aa 0x12644d783250d3e 0x1ea414682511342 0xe1420183c30522) (w 0x1d43f442918972 0xa4434c81271036 0xa340c689a10166 0x4a2148c3850f52))))) (q (q (q (q (w 0x268a234c0b3020e 0x11a401087e91316 0x268414682910d3a 0xa363d4818d070a) (w 0xa34353828102f9 0xe144d087a9031a 0x3fc081876282fb 0x1ec40ba8736851b)) (q (w 0x11a60bb828c8523 0x11a43d881750519 0xe14148817c82eb 0x26841c281751356) (w 0x258c34d417582fa 0xa461f3842b0802 0xa44011828d0245 0xa0413e884d078e))) (q (q (w 0x26840be81750806 0x1c439b4175870a 0xe144d081750f62 0x2b44d187b082eb) (w 0x26841c281750166 0x2cc21c87b082eb 0x10064db87b08523 0x5f40ba8291024d)) (q (w 0x10020bac9a1070a 0xa34153417d870a 0xe4a148c2510042 0xa342c6802306aa) (w 0x11bc091825f0426 0xa04353884d0d4a 0x6a44d0817d0522 0x9cc4d281750d42)))) (q (q (q (w 0x5f61c287b104fa 0x2682148c1231341 0x2741f24393824e 0x5f414883931346) (w 0x1ec20bec3851342 0x1a840be80b3086a 0x5d64d0838502ea 0x26620bec23b0541)) (q (w 0x88c1c9c2c30842 0x26940d482c30542 0x1ec4139828104fa 0xe140ba86a9086a) (w 0x11a61b883648803 0x16361cd80750661 0x8843ce81df0f61 0x26944cb873e8e6f))) (q (q (w 0x1cdc114828104fa 0x1aa44d082a50546 0x16da39bc38502ea 0x16de1c289a112fa) (w 0x131c0d8842f0849 0x3fc2db473f8e7e 0x1cfa2dbc9a10e6e 0x8fc15182a10206)) (q (w 0x1aa44d085b70466 0x16de200838502ea 0xa3414d807103c5 0xa9c3cc82288e6f) (w 0x63413e87b10e6e 0x1aa416189a50326 0x26842db823b02ea 0x2c43b147a9870a))))))))) (q (q (q (q (q (q (q (q (w 0x77c0d5879d0252 0x1ec439b87a910e3 0x26940c9827d031a 0x26842db823b0586) (w 0x5d61c281750d52 0x2cc32f80430251 0x4922dbc8710f62 0x89c42987b11346)) (q (w 0x10044d083850b6e 0x16cc426422782ea 0xa3405889890f62 0xe144d08175044e) (w 0x2b43a9812482eb 0x268414880b30162 0x89e0ba82d305aa 0x78a0bec23302f9))) (q (q (w 0x24f2148c193031a 0xb4c4d087171312 0x24841c2c22702ea 0x3fc11344019342) (w 0x1c403581531342 0x170a200c9a10802 0x40c32080650276 0x2684079860301fe)) (q (w 0x10040ba82d5044e 0x26841c280b3024e 0x248403887aa8803 0x9f400881030166) (w 0xb5420088c104e6 0x9f4139822702ea 0x97a0bac9a1070a 0x100614e81490b66)))) (q (q (q (w 0x16de059804701fe 0x181238bc74108c5 0xa444c64737826e 0x1ea414d82ee8f53) (w 0xb4c14681ff0f53 0x314081893d0026 0x21c60938125017e 0x4a3fbc0ff0fed)) (q (w 0x2486038806900d6 0x248409380c710e1 0xcc41cd48718fee 0x31403881288663) (w 0xd7c2c68712931b 0x6ac083898d0292 0x31c3d5435f835a 0x1c4e0b8825e8b1b))) (q (q (w 0x1c44d182d30ea5 0x3143d947538392 0x1fdc3a98127024a 0x263609b858e8f67) (w 0x3144ad89a381e6 0x1fdc0ef8127024a 0x26be43881750356 0x40c079898d0a51)) (q (w 0x5d40938125018a 0x21c24d9c7f710e2 0x1c40ba85291346 0x21c63fb89b300d6) (w 0x21c40918953054d 0x26bc4d9807100d6 0xd6e1ad82fe90e3 0x40c07f85b30f55))))) (q (q (q (q (w 0x1ec40638251054e 0x1943d545b390e2 0x1eaa4d1c0c700c2 0x26be081884f909e) (w 0x31c2d989170246 0x31c09388710f62 0x1ec22d9c8710f62 0x10024d9c8710b2e)) (q (w 0x16cc3fb89b30206 0x100643887b1018e 0x16ce33782d90d0d 0x190632082d90f01) (w 0x26ce2ed846f0bad 0xa924dac58d0c81 0x26de08181250086 0xb642e287370bc9))) (q (q (w 0x178c45285c28e6f 0x26dc15c80610e6e 0x40c09180c7024a 0x10040ba87f7136a) (w 0xa7a200c87110a2 0xb6433b47378466 0xb6433648718d1e 0x253415148a58d0a)) (q (w 0x11dc263494d824a 0x220420088a4936b 0x190402189569373 0x26dc4a649bb8f62) (w 0x26ec0228838929b 0x49400f87f70c82 0x26ee45288810246 0x263e3d882b5131d)))) (q (q (q (w 0x17924dec0c51149 0x22043028747026e 0x263c10482b90b8a 0x26fe3d889b905e2) (w 0x26fc16c88a7075d 0xaec15c89bb099e 0x26e43d882ed0f62 0xd541c088a49377)) (q (w 0xd161a28692914b 0x1114260846d124e 0x155c2a8857f0b3e 0x135426788a5071a) (w 0x1a24321868109b6 0x21c43d882f103ca 0xc0c218868a8d13 0x11b41f683448607))) (q (q (w 0x1e1c2bc84c1088e 0xc0c19c85470f7a 0x1a0c4ca868d0d12 0x79426d84d5099e) (w 0x15c43887b105e2 0x2312181c881024e 0x170c45380a701ae 0x206c18182d90c06)) (q (w 0x1e342d98881099e 0x8244de87b105e2 0x26e417881950416 0x3fc32080f301c2) (w 0xaa444081070206 0x26ec3d882b50576 0x372181c98f0302 0xbb2017c0b1005e)))))) (q (q (q (q (q (w 0xc0e3d889b90606 0x262409380c50bd9 0xbbc14d81e2868b 0xd1603883448b67) (w 0xc0a320c2b505d9 0x7640be4345868a 0x131c0d684248d13 0xbc23c6c23f02fa)) (q (w 0x2684281c2ed0a06 0xc0c0e488718bca 0x260a452c3450a1e 0x177c4d082f10c82) (w 0xd1428788a505b6 0xbc428743458606 0x19044c848a59342 0x268445281f903e6))) (q (q (w 0x229628783030bbe 0x143c45282db10e1 0x1712438c3030392 0x140c33f80690276) (w 0xc0c0e4893d044e 0x89c49e8124844f 0x21c41a286050bca 0x140e0818124844f)) (q (w 0x10ec2ce88b70c99 0xaec15a84ef086a 0x8042bb81c90552 0x4943d680e105da) (w 0xc0c281876305e2 0x23161c2879d114b 0x75c4c7c14b054d 0x1dec09149a180d6)))) (q (q (q (w 0x1e943aa477b80d6 0x15dc21a859d132a 0x1eb417881e50402 0x7243a9864d0ef6) (w 0x1d40358057070a 0x1d5646287990606 0xa7a3bdc7f70bd9 0x7e400882b5043a)) (q (w 0x14a20ebc1d703e6 0x1d54181806b0ef6 0xd14438822705a6 0x1d542818528843b) (w 0xd14438822705a6 0x21c410e853f043a 0x14a40eb82ee843b 0xae4092807100d6))) (q (q (w 0xb4c2ef85e701e6 0x87418185e505b6 0x1a6c169868483af 0xd163cc81d6844f) (w 0x1d4c4d082b905d1 0xc0c0798071068a 0xd160eb8385043a 0x1d564c882db1269)) (q (w 0x8741a2887f0a1d 0x4720ebc1d7070a 0x21d4438405380a6 0x21d20ebc21d03ae) (w 0xba210ec3030ea6 0x48a1a2c0711342 0x1c41a28401019e 0x3cc10e82b9024a))))) (q (q (q (q (w 0x3460eb80d10606 0x1c4035898d1241 0x49406881d70606 0x26941698934843b) (w 0xc0c3d98684868b 0xe14169869a870b 0xbb21c2c3030f66 0x78c4c182b502fa)) (q (w 0x7642d9475380e2 0x16ce23688c283b3 0x49c01281d90ea5 0xe1410e830300e2) (w 0x7fc09b801283b3 0x163c1c281d70606 0x87408181d901a2 0x1dee09b89208ea7))) (q (q (w 0x1d4c3bd87a91149 0xe1416f81d90b1e 0xc0c068821d0206 0xb4c34e40d183ae) (w 0x14fc06841d98d0e 0x3440b8330843b 0x14fe17e83ae870b 0x87618181df0439)) (q (w 0x3fc10e8803054d 0xb6c31b40d181a2 0xbbc287421d8d1e 0x4ac0eb475381a2) (w 0x1d4c15c82db0c0a 0xbc23bdc0d10a1e 0x1ccc39c47a98512 0x18d23d9c00d0012)))) (q (q (q (w 0x10d410e86330b26 0x18e4402842f0872 0x189431d82690c7a 0x8743a087b2843b) (w 0xaec15481d70606 0xadc15a87550f52 0x1dec068850f0ea6 0x1d4e068850f05e2)) (q (w 0x1d5415a868905d9 0x1d4c3d9c1f303f2 0x1d4e06883030a1e 0x171240bc425098d) (w 0x75c18181ff0262 0xbbc068850f05b6 0x21c6068850f056a 0x1dec0f981f90ea9))) (q (q (w 0x344287830310e2 0xad43c682ec8eab 0xc0c3d9850e8ef7 0x222c065478d81a2) (w 0x18c29947b38702 0x1ce414b829100ce 0x87409b85bd0e82 0xad44c885fd0f52)) (q (w 0xaa415b82b90576 0x1d543c682ef05e2 0x75c068850f0ea6 0x7dc4c840d18606) (w 0x138425e41d783fa 0x12c441e862e83ef 0x110a0fec76b0c7a 0xc0e0f4821d87d6))))))) (q (q (q (q (q (q (w 0x18ba3a9c45b0789 0x18b23aac639096a 0x4ec2de478d86fa 0xe3a452c5fd10e3) (w 0x2418a48c3864a 0x2372462c36911d6 0xbfa46ec4e1082e 0x1c8c26e492187e6)) (q (w 0x12aa391c4b30772 0x9dc178498d84f6 0x8e611c8258932b 0x12fa4d0c0c10a65) (w 0xc6c44645858b0a 0x159c1eb49b986fa 0x18d445b86368acf 0x10ec21a842f0c56))) (q (q (w 0x26f618f80329377 0x26fe16582c71321 0x270610582051321 0x270e14482851321) (w 0x1eaa4e2c4310c65 0x31c39a810301fe 0xdf418d84aa938f 0xa940d589529393)) (q (w 0xa2c43f49cb8546 0x80c1048934939b 0x20dc1a18210939f 0x2b4058878093a3) (w 0x25961ba896493a7 0x25a24bec09d12f9 0x9e449b4969818e 0x274e05989d2926f)))) (q (q (q (w 0x188241dc4e11075 0x137c38a46218022 0x209627088248e2b 0x1c4a4eac0b11199) (w 0xec443247138192 0x237e1d988de90cb 0xe4a4b7c73512dd 0x1394181439382b6)) (q (w 0x23a625988e88607 0xe023bdc15b0ef5 0x4041c249d7803e 0x1c662728718870b) (w 0x217a38ec4df0e39 0x13940c3485f896e 0x1d961e68764830f 0x249a1e5c3cb1261))) (q (q (w 0x12c446f4927879a 0x23a627288e891bf 0x217a38ec4ad0e39 0x12bc46e485f8762) (w 0x1c8e249872291bb 0x20aa498c7ef1245 0xfac1ea482b90fa 0x284077805287ab)) (q (w 0xbaa029c00d058e 0x9c446040a184e2 0xc541c149d984ee 0x277600f825c93b7) (w 0x18b24efc0ef1015 0xfac38349e18182 0x242440549e38de6 0x13641ec4909817a))))) (q (q (q (q (w 0x279e288816693cb 0x51a4f4c3e308c5 0x18ea4b8c97102e2 0xb2417649eb87d6) (w 0x1bbc1f5870293db 0x7cc0fc850a93df 0x3c008855a93e3 0x27ce0fc81f31306)) (q (w 0x2c00780110b35 0x7cc138827b13eb 0x20ec35449f78326 0x27ee035884093f3) (w 0x27f626089270985 0x27fe36b846f0db5 0xbb2500c40104b5 0xdcc1c04a0384e2))) (q (q (w 0x237c3af84c0940b 0x270416e88c091bf 0x282604a82a2940f 0x56c3f686550545) (w 0xad45014a0b856a 0x283e2178881141b 0x96a2c0c20b0b01 0x82c5034a118176)) (q (w 0x281e507842f040a 0x9dc4ec82dd1321 0x10bc44082f111b6 0x1ce2503ca07141e) (w 0x5bc1e14a0f8446 0x88c4448a139056 0x209e0708826942b 0x111a48fc997123d)))) (q (q (q (w 0x6540474a1787d6 0x6f415a82b91182 0x229c0ba82f105da 0x80c4ec48a7899e) (w 0x180c15c82ed05de 0x178c098812b0b86 0x170e3118881114e 0x12fa440c27b1089)) (q (w 0x133c20b83b90ace 0x104a2b3c4d909aa 0x2222453c32b084e 0x283a492c9250316) (w 0x26024ecc27b0e82 0x442cd876108de 0xa8250cc00b001e 0x10450dc1e304a2))) (q (q (w 0x287e0f988d8943b 0x9dc13d82711432 0x170a4ecc5c313b2 0xaa42c94a21943e) (w 0x15dc0a4859d0542 0x443b0859b0ab6 0x10d40058621001e 0x3c008814c8b27)) (q (w 0x10e42c94a238016 0x9ec13b89d91442 0x170c503826104e2 0x170e10c86208b27) (w 0x27660078011028d 0xbaa491c1f31245 0x75615a87ed03aa 0xfac22987f90885)))))) (q (q (q (q (q (w 0x136426a84cf0772 0x6860da81a08ff3 0x252c15280490219 0x6d61f5849c8093) (w 0x20ea510c32b0ab9 0x2896412880f901e 0xa9c15282c10b85 0xaf410c829e944f)) (q (w 0x28ae11182a09453 0x28b615c80f7053d 0x96a517c1b705dd 0x28c61118889004a) (w 0x940b685c304b5 0x170c13a82589467 0x4f42ef4a359322 0x1e7c4c84a3782ea))) (q (q (w 0x75c3ee4a399416 0x9ec17641d7940e 0x220644087dc9477 0xa8425387bb0c59) (w 0x18b23ddc1a5037a 0x14ca51ec25312c6 0xa9c00f80950082 0x129c51e8a3f84be)) (q (w 0xffc18d87bb03c6 0x55c44081a50872 0x1eee51b86268637 0xfa41f584ab0c75) (w 0x220631b84cf088e 0x131c402831b0949 0x15e42d6845308da 0x84c1dc87bb1102)))) (q (q (q (w 0x10e415086350c66 0x79426c84d5086a 0x16f40ad81d70382 0x143c515863903ea) (w 0x75e0de81a503e6 0x18b218dc7dd03b6 0x1296020853313ae 0x57c25389eb07ad)) (q (w 0xd5425281e31436 0x84c229845708da 0xa84152894b0fca 0x18e426c84d5086a) (w 0x15942d6831b1456 0xc6e3ee81a50a1e 0x7c421f87bb1101 0x167c0fb44a58c4e))) (q (q (w 0x13543f2840b0ae2 0x16f23ddc635082e 0x118a440c067027a 0x9fc51a49d7847e) (w 0x1354267880893d7 0x28ac1c9480989b2 0x266a51ac2b70352 0x2154150825312fa)) (q (w 0xadc51782b71456 0x1eea51bc2711322 0x27ac39c8639100a 0x67c0d281dd0b86) (w 0x18dc3a084350972 0x1f7421c8633085e 0x4e42fe47bb946e 0x28f651f81e293d7))))) (q (q (q (q (w 0x14cc085838d0c5d 0x167c2a88a3d02e2 0x3841aa809d097e 0x214c42d82a9037a) (w 0x135426782231456 0x18d420b874109b6 0x28f62178637086a 0x78c50e88810a65)) (q (w 0xa944a5825103ae 0x189c0ba85df0542 0x4e42ef48818fba 0xb042fe862702ea) (w 0x1eec0be89911102 0x1c4c31647bb946e 0x97c440c0950a66 0xa840ee825e947f))) (q (q (w 0x2642520ca370fba 0x291611d8a438586 0x16f4252831b0af1 0x286c50e853300ce) (w 0x18cc21781d70c6e 0x170c0d28439054a 0x28dc3ee822104a2 0x19e3dd863d148a)) (q (w 0xa8c52081ab1101 0x18f452280670542 0x19e51b87dd0f76 0x1f740c68a3f0545) (w 0x20220ebc06704ee 0x18e43f2873f08da 0x75c1098223133a 0xfac21a82610356)))) (q (q (q (w 0x9fc31d84390c66 0x9dc3ee842f0c6e 0x10944cc41d780ce 0x75c4cf8a2b0637) (w 0x10d40ab815904c2 0x9fc21c86330e82 0x9dc3ee842f0c6e 0xb144f541d780ce)) (q (w 0x5d42ef8261133e 0x18cc3a084350c4e 0x10bc31b827f0872 0x75c03382770fba) (w 0x18b438989a0884b 0x10940d5829704be 0x63413b87dd03ae 0xe541b2406780ce))) (q (q (w 0x19e03380d083af 0x1dac212c31d0955 0x32431644a580ce 0x2772440c25d0f77) (w 0x18c438499d8042 0x78c0fd8870933f 0x88c10c848890e3 0x277607c8a289343)) (q (w 0xbf44c88a3d0911 0x129c1ff846d10ce 0x34403384390956 0x286e21784a50c7a) (w 0x12241b989b90c59 0x10e421d84ab094e 0x286c0ac816b1112 0x122625280d100ce)))))))) (q (q (q (q (q (q (q (w 0x65c44489651051 0x263445a80670322 0x64606884890fba 0x26823ddc7bb0a65) (w 0x26443cf8a1b86ea 0x1f7445a81910fda 0x129406880670912 0x12264f0825a8323)) (q (w 0x1296068822100ce 0x1e7e31e82bf1485 0xad44c8818b05e1 0x34412c87dd056e) (w 0xaa44dd47ed80ce 0x14cc085862f01c2 0xa9c252825b004a 0x19c06882590fda))) (q (q (w 0x9643f6816b0f3e 0x16f23cfc0d100ce 0x7940f881e300c6 0x15c4c984468fdb) (w 0x18ac43884db099e 0x3440b587ed0876 0x1340fd805490e3 0x21c4190899f03c6)) (q (w 0x5ac47a86270bfa 0x18ec31983eb01a2 0x97425287bb0322 0x10e4068816b00ce) (w 0xb0c2e1842f0c6e 0x1e7c14c80d1058a 0x1eee4c382f080ab 0x864252806705a2)))) (q (q (q (w 0x1ddc31a487181a2 0x11445e8415082e 0x267429944158fda 0x105631384150fdb) (w 0x19c0ab88710572 0x154402863d0552 0x18dc0c882230c72 0x1294068879f085e)) (q (w 0x170c15b841490e3 0xaa4252806710e2 0x18e402a88050c7a 0x10bc31b81910446) (w 0x1fe220ac0d10f3e 0x18cc0f28635082e 0x105421c81e3086a 0x84c31d842f0c6e))) (q (q (w 0x18e402a88050c7a 0x644068879f0446 0xfac2178636882b 0x114c2c5872107ae) (w 0x5cc31984350fca 0x154402841502be 0x64431d84d909aa 0x1e7c11186390426)) (q (w 0xc043c6405581a2 0x27940e68338882b 0x16b422a8355082a 0x13542cf87bd0aca) (w 0x281c31b84db09b2 0x18e40c8863b0e2a 0x10cc31587dd0c46 0x18e4402863d0c66))))) (q (q (q (q (w 0x28920e6c4310322 0x18dc03382f103ca 0x73431a87dd140e 0x88c02a88970c7a) (w 0xaa4068879f0426 0x11bc1f5856680ab 0x281c21787dc839b 0xfac2b3c637082b)) (q (w 0xa823c6c1910c76 0x7044cc479f80aa 0x19c176431b8636 0x189c44bc05510e3) (w 0x264e0f585bc917b 0x279a4cfc4350fb9 0xf5420c80190a0e 0x9b439087f907ae))) (q (q (w 0x20242c582e104d6 0x267c31a87e508a6 0x84c45e82df05aa 0x1e3420a86370f3e) (w 0x136426a86310c3e 0x18e40c8863b048e 0x6606880551456 0x34403380410fd9)) (q (w 0x19c0bb888085bf 0xb8606880190c66 0x1f7402a806705d5 0xc9421b862a87ab) (w 0x23a42cf8551071e 0x18bc1ea831b0c7a 0x10e417085330216 0xa84152821901c2)))) (q (q (q (w 0x64431d84db09aa 0x643198639094a 0x34402a8a2b0c6a 0x105431b8431087e) (w 0x266a00cc0190c66 0xc6c4be81e304ae 0x10fc10c84a505be 0x225c3ee82a1133e)) (q (w 0x18e400c8805054a 0x1540c880d11456 0xa5c17640198ace 0x14cc0b8888080ab) (w 0x6ac0688067094a 0x96a0c8c0190fba 0x122429942df8182 0x19c178819085c3))) (q (q (w 0x1056438819087ab 0xad44c8816d05c1 0x34403384150372 0x19c12c81910032) (w 0x64033805501a2 0x5bc2e140558322 0xf52170c25b04ba 0xa5c12c8a390316)) (q (w 0x1540d781ab05da 0x19c06880190322 0x12b42d187148033 0x16cc260405589be) (w 0x123402a4067871a 0x646218863480ab 0xf5614483f50955 0xfd617881950fa1)))))) (q (q (q (q (q (w 0x1056256858508a5 0x106613a827f1445 0x21ca244c2bf0545 0x12c41c44a58cce) (w 0x20c42f64507808e 0x179a2b3c76706e2 0xed42ef80510276 0xd0c2dc83a10bba)) (q (w 0x159c2f58405073a 0x1616062895a8acf 0x14a229cc53905c9 0x16ce005800f0022) (w 0x44007800b0b39 0x4400581488c3f 0x9dc511882a8c63 0x2c326466784f6))) (q (q (w 0x1a0a38ac011001e 0x1ea23c6c6c302c6 0xaec150420b8416 0x1f960a581490f3f) (w 0x1f923f6c2bb098d 0x1e9414482850016 0x1e941428289001e 0x1e9414482850022)) (q (w 0x1de63bc888a8fcb 0x1b223f2c7cb0fc9 0x125c37747f980ba 0xec41d9862a90e3) (w 0x225e2a988649103 0x156a45ec00f0025 0x156e00780110016 0xcda4adc0111301)))) (q (q (q (w 0x1422290c1d10a42 0x58c37841cf839e 0x11b442349818d26 0x15a424e821507ae) (w 0xda10ac5950eb6 0x6a45154847843e 0x2bc05c81489337 0xb5e16b8018815f)) (q (w 0x1b5a16ec2dd0031 0x204019499f892a 0x1c2c3514081863e 0x64c107470b9046) (w 0x13a427386fe841f 0x26ee0ff82ee9047 0x278615b81a71455 0xabc25884e311bd))) (q (q (w 0x1196111846491bf 0x6c24f2c0970701 0xbba4f3c7410822 0x56c3a84a1d8406) (w 0x28a603a81268ea3 0x26264c480f10e99 0x3cc4a6c94d0245 0x28e607b874c946f)) (q (w 0x12ee24e84bb0885 0x1b42077c0ef0f2d 0xf0624b899f0782 0x1c423cbc0690249) (w 0xae451b4711895e 0x28fe1d48342947b 0x7c42234a418c1a 0x17b4077860c9487))))) (q (q (q (q (w 0x17343a6813d0276 0x3be034807100d6 0xd96235887d06c9 0x4ec2f689890c19) (w 0x49c0928095027a 0x154c03340ef81de 0xb2c28540678f0e 0xb2c143850a9313)) (q (w 0x29164a182ef05e2 0x27c6522894313e1 0x1daa4c4c2c71311 0xa141764a47869e) (w 0x292e166850a9493 0x1734526c13b0c19 0xbfa527c34b12e6 0x8142854425884a))) (q (q (w 0x2a4130824a94a3 0x292e1648a4a94a7 0x53c0b4847108a5 0x15e4223414f8ac2) (w 0x295610286d488e3 0x1daa52bc12b0c19 0x296623b84a3063a 0x296e11f823b098d)) (q (w 0x96252ec48d0dad 0x17b211ac2350476 0xea441b4a5f827a 0x12bc25886de94c3) (w 0x299625686e294c7 0x2412533c1a50b85 0x6e416849058356 0x19a534c2a3054e)))) (q (q (q (w 0x12c453240678962 0x12bc25686f694cb 0x1b9c25a870494d7 0x9bc2f24a6d94ca) (w 0x20b42f3426f9022 0xb542f148119022 0x3c318482d8bce 0x44007810c8c63)) (q (w 0x12d425b86f694df 0x16ae2d5844694e3 0x147e24b81630a3d 0x29ce35f84b70d89) (w 0x29a53ac14704b1 0x24a048c09106f2 0x18c4153409386f2 0x7a451243798c42))) (q (q (w 0x1abc42f86b294ef 0x124430d46af85ee 0xfc42554a798c0a 0x29ee0a6836487e3) (w 0x29c436f84b30dc5 0x28e607c8a3894e3 0x43600380090219 0x122600785c30911)) (q (w 0x29f608581090c99 0x22f600580111179 0x29d2049c09301bd 0xb0c4cd4a758296) (w 0x2a061e5844694ff 0x3b24d0c9a1094d 0x14f2002c0050a02 0x1b62076c2130152))))))) (q (q (q (q (q (q (w 0x5dc0a6450194ba 0x125c4e24a5d8786 0x1b9c25b86fa938b 0x12c43704a6394c6) (w 0x105c3634a838e02 0x9943654a858d8a 0x442c74a878d06 0x1b42544c00f0016)) (q (w 0x123c31947eb8fd6 0x442bb4a8b8c76 0x72546c00f0016 0xb0c4d2401d831e) (w 0x2a46109824e951f 0x12f2549c10b054d 0x6dc318475f8ebe 0x4424a855e952b))) (q (q (w 0x24d649a800b001e 0x2a5e31c84950c49 0x2a6624a84930d15 0x21c654c88710d21) (w 0x1a1a54cc4b30df5 0x1b9254dc6e50922 0x18da54ec6f9096e 0x124438349939326)) (q (w 0xad44a04a9f8d2a 0x18d4257863c9543 0x5640ad82109547 0x27164e28624954b) (w 0x142a553c4b10b9d 0x2a9c2ed4aa9856a 0xad415b850a954f 0x2ab615b8a1c9557)))) (q (q (q (w 0x1bfa557c2030a15 0x17c2558c68f0922 0x17da559c5e5092e 0x194a55ac5ef096a) (w 0x46008800f0016 0x1e7a461c4b71185 0x2ae62e18ab78c62 0x2a3250ec2cd1439)) (q (w 0x1d6255dc203041a 0x1742e7475984ee 0x7ac0e94abd8d7e 0x2afe37085cf157a) (w 0xcda560c0f30549 0xe3e1c786bf157a 0x2af63668a850985 0x1b6c36c89ff0981))) (q (q (w 0x4741bb80a493ff 0x2b0e10182e8814b 0x2132562c2b71335 0x2a643824ac7803e) (w 0x18843334a6b94d6 0x284c44c4a9984e2 0x9c43334a1382b2 0x283c1f183c28ccf)) (q (w 0x88c12d884d04f6 0x304064814c9593 0x123424786ee9597 0x2b3e2498702959b) (w 0x2b46380871d0df9 0x1bc2569c42914d5 0x282a378cacd159e 0x2b4437f4a0b8432))))) (q (q (q (q (w 0xc361868382959b 0x205a250c71b0941 0xb3428a44498892 0x2b3e1f584a08a2b) (w 0x121a28ac9970a29 0x28c40a44487940a 0x216c318865904ee 0x10f45628411011a)) (q (w 0x28ac11182a3008e 0x28bc515408d8576 0x70410846598576 0x28165408444932f) (w 0x168620b848d0b41 0x1c6c0e983d30671 0x160c2bc84fd0f7a 0x16aa1e9c1eb088e))) (q (q (w 0x134a2d5c48f07d6 0x1bcc37786eb08de 0xb2c3e444d38dda 0x28be20b85ae8f93) (w 0x222450583e31055 0x2882540c4310446 0x2b465368a6b06ce 0x2b564ad84ad0cc5)) (q (w 0x1b82561c2b71585 0x1844204ad7904a 0x220e4d1888295b3 0x10403b886f0f55) (w 0x9dc0a98a9890df 0x1fe63fc85d69347 0x242040c01b0101 0x31c5004091848a)))) (q (q (q (w 0x1c2e0e4870a848b 0x2aea2c2c0b50b09 0x13a45214a018412 0x14560ad85149487) (w 0x14a504c0971411 0xa1c1fa405382b6 0x129610c84a487eb 0x2b4210ec4e50439)) (q (w 0xb742c94a99801a 0x247e0ad891e8b27 0x147a0a0c1410341 0xb5429c41a185b2) (w 0x14e60ac8a148a3f 0x2812269ca6b09a5 0x12340a74a0589be 0x7b627481ec829f))) (q (q (w 0x230a259c4b30e49 0x9c40ea47258762 0x1c46270871083ab 0x25aa461c2710a15) (w 0x2f40a4496b808a 0x6dc2794a158186 0xae409282e9054a 0x28544c74abb81e6)) (q (w 0x48c405801f12d6 0x8424c7c107024a 0x277c05282ef037e 0x9c413b80f30572) (w 0x6ec31849df84f2 0x2ade3108ab695a3 0x2861648aa50141 0x2652164c1b70361)))))) (q (q (q (q (q (w 0x9c44f649958412 0x1f2c3ac850a93db 0x24244ce87aa8f97 0x31c09181270082) (w 0x196632c81b09213 0xee420581cb07ad 0x2a964c984468397 0x15942b881cb0e35)) (q (w 0x12b420b821d0af2 0xaa44af89fe8397 0x257e36a8a6d05da 0x277c29f843306a5) (w 0xfac0e586d312be 0x173436886d503d6 0x140436d86d90dae 0xc4a0e5c1c9131e))) (q (q (w 0x14fc17083e70186 0x2aec15b816f032e 0xbb417888d3086e 0xb8621883c7131e) (w 0x277c29f843706a5 0x7244c781cb05c2 0xb8640788e88397 0x2b0c189caa905d9)) (q (w 0x203e55689951186 0x1fc17841cb8396 0x2cc13c87d3024e 0x257e2bf8a0480ff) (w 0xca189c8c30625 0x1f4c093801b00fe 0xce3ac80b3069a 0x1fe3ac88db0625)))) (q (q (q (w 0xbb4177827114a1 0x10403b43138eb2 0x1fe03f81ca931f 0xa844a580f90295) (w 0x88451641cb90aa 0x128438e89e29297 0x17e4098863a8e3b 0x4c42e949df8bb2)) (q (w 0x1b6c38886350be6 0x140429f83530866 0x145c0d149ff85ba 0x4fc01c84070a22) (w 0x25ec0e881d3071e 0x28e400a83a90ece 0x27fc4a580a501c2 0x111c22283ef07d6))) (q (q (w 0x6cc0df81b713be 0x9dc12381c90422 0x15e417781e504e2 0x152c3b8887b0aa6) (w 0x140438d86d509ba 0x1fc17682dd14da 0x9c413b82ef155e 0x4c42f7413f85da)) (q (w 0x16ea0d1c62f0b9e 0x15436b41b38262 0xe3e16e86db13be 0xe3c288c9950a15) (w 0x4fc15482b7056a 0x4b430e413f80fe 0x15431e85db071f 0x4b430c451785ba))))) (q (q (q (q (w 0x1b624a5c6390bae 0xaa415c894b0a2e 0x144403f813f11c2 0x4fc47082b5056e) (w 0x144613b850a827f 0x187228bc86d0bbd 0x18b2436c63d0256 0x215407e851714ae)) (q (w 0xbbc13b8211036e 0x1fc09f81c905da 0x18dc0958616827f 0x145c02a886c90ab) (w 0x277c09f82a90572 0x27d209fc07f05ba 0xbb417782710406 0xad44fa494b932a))) (q (q (w 0x203c09f49df856e 0xadc15a895a827f 0x4fe09f86d693ff 0x27d4516c0550cc5) (w 0xad415b82a907ea 0x256a528c27905da 0xad45288a5787ea 0x4fc13c82ed056e)) (q (w 0xd0a09fc07f05ba 0x4dc2fe4a51873a 0x1fc2ef85bd137e 0x6ca4dfc13f0eb2) (w 0x1fc0d9c5170256 0x1d644df89891553 0x4fc189813f041a 0xd4455489be955f)))) (q (q (q (w 0x178417885110f92 0xc4e09f8313155e 0x18b42e6812d0c19 0x4fc18982790792) (w 0x9e4176898900fe 0x1fe09f87590626 0x1fc09fc27b0f8d 0x49c4c7812280ff)) (q (w 0x14463d2807e8627 0x108456885c30f3d 0xc6a3e3c9990636 0x9dc177850b0a2a) (w 0x292c288807f13da 0x1f2c03f851104ee 0x28ea288c07f13da 0x1fe03f85110576))) (q (q (w 0x88c51581b70ccd 0x1f2620b821c8a23 0xbba3e5ca170be1 0x144603f82ed0a22) (w 0x8d2492ca811249 0xb9c492498f93d2 0x26fe288807f0392 0x88c554c2b70ccd)) (w 0x1fc28889bf05e2 0xa23 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163418362162067680691423887366),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(11,95663820357678),(12,10603716638),(14,126455515504777),(23,828755250840281223),(25,1085473625350594713),(27,1139544311555596466),(31,792727552393306248),(36,8043694750227223527580),(40,12953313375),(41,7121258451406152687760),(42,4612231017210527072316),(51,8458366497383761163935109255495706),(63,73147908162443954744967215),(64,11275460745),(70,626471110977417104378851418286),(71,7822248248550802792584),(72,134700644655253),(73,9039733356865877385352),(80,76473413397076021429518480),(82,56826155056903920744022156),(87,968367938397724810),(104,1491007),(116,122407096840658888262115334),(117,1638557),(118,3630925215635640955428133474336823),(119,963866538195558417),(122,120407194837134),(134,981871590655615111),(159,16711688375),(160,30225396227355194209665034),(161,1378131176279400466),(162,194621209395299),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,4505254168279410255556399132841752717999538210),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,1974499),(179,10846928735012546469894),(180,194620672491619),(186,12416393279),(188,819750800968704134),(189,12885680192),(190,12416622762),(191,316946806048663480548278452238),(195,113652604392413826535792681),(200,127004197077022),(205,16712106153),(208,316949526095008244352936173582),(209,981871590387089498),(216,1053937981860438154),(217,711654513233231903),(218,930969599633477189230731780152),(226,1135039063398891674),(229,7121289984300998172806),(230,2535600816706752625042968336105510),(231,2596450522303779392819309930954790),(234,869295345544585383),(235,963886882651070610),(236,981890284097585215),(246,34714232176002165848896478907217168253624582111266),(251,14020088513050675388524),(254,109961766985758),(261,136905372475561),(263,8855301948225745174700),(266,573075883791680385716032233651719182409766),(267,282280554021248159845097685010),(269,127008023134409),(270,13577348635934797389872),(275,117660630564927),(276,1089971177462849682),(282,103916131229862),(284,1103483076057931942),(290,968374537145278527),(311,1116992773347090489),(326,864778550032515136),(327,7084382990303103352984),(328,833262149740863630),(344,136903493353653),(356,1053939631262097546),(363,10603733055),(366,10603716655),(367,968375087236792467),(368,4612231017211802509360),(381,14942313105852063088706),(385,111225640025577860217970735),(387,1089990971021189321),(390,127008023109782),(393,7600842272124739649670),(397,626472622208523650349258932401),(408,8634062630277010899082),(415,113812809441430),(416,1103487474507022492),(417,1736849),(418,7084369478404239851583),(429,118211661594771),(431,986406527639576735),(434,8966135553199758000274),(435,133055269986450),(444,98967590600858),(445,8966104026349407781003),(450,1053962723153666195),(455,1134992876326084625),(457,1139547061408850093),(466,14698479773),(470,16980181149),(477,869298644347723830),(478,100616656593031),(479,1139516821013364889),(480,1058470721364090935),(481,15705358563),(482,16242229475),(483,16242262243),(484,132504104665233),(485,2535600816102142132265419658395682),(487,133605361377481),(489,174244844882626021134427897846970234052622),(490,136904701386921),(492,108203325499062034197168166),(495,128108608544978),(498,115461607047232),(504,136905372786872),(506,12953395353),(507,1135044011537342665),(512,118209916428351),(514,981897978665754648),(522,2596457949944827000563971568140338),(524,1121521114201645228),(530,16711844024),(548,9335151511563211866289),(552,111829918476951087208980562),(562,134156727763127),(564,119861130453138),(568,1855553422804975664),(573,136905506963637),(577,1139547611030405333),(578,1098983874543681600),(579,9150688575523980214422),(580,9334876754598117458059),(581,623996742240588306150480822446),(592,2596450523211359390422295739088952),(594,1094498966547374234),(596,1121530463741853896),(601,503659944320735686646582926196433734131762),(605,511845826933355506030664127943989812199472),(617,63143441566239147381290725659529494588),(622,15643415502336132104254),(629,2028448957264014187361744988487686),(630,14315123789751604543522),(631,9298028306845622304814),(632,12148097178),(633,1053937981860438159),(634,15089887040847405711394),(635,136901547139241),(636,127008022716551),(637,3514655),(638,3547439),(639,1974491),(640,136355683942519),(641,10671472779),(642,3547423),(643,1094495120404078731),(644,15938563407515484930110),(645,117659825176744),(646,3187043),(647,105565331374143),(648,623996741096723524447665635375),(649,3285287),(650,9335169527061300125869),(651,711654513233231896),(652,3383599),(655,316932297315487604913977212942),(656,232756606400986253084579938318),(657,8486326530506415587462),(659,8486326528306385674374),(660,684627416971264024),(661,1761487),(662,14430150806),(663,3547447),(664,3350845),(665,711649014735487006),(668,76171477315285562605101225),(669,3547457),(670,2596450522303779392823708514402326),(671,138553096478876),(672,896342341883292443312474710090),(673,15052993570294320398402),(674,3023183),(677,3481935),(678,3514703),(680,3383643),(681,3416411),(682,3039579),(684,3514715),(685,1035926881885814886),(686,120410617757835),(687,1089951383434608754),(690,3383655),(691,10201325592),(692,3449191),(693,981870490875461722),(696,3383659),(697,3416427),(698,3481963),(699,1080944184179867760),(703,3481969),(704,1085473625686335657),(706,968361341193633816),(707,3039591),(708,3449203),(710,7932924197847889428614),(711,702641815480746012),(713,9298028309594804305983),(714,3449209),(715,118209782210714),(717,1116972981198831736),(718,1053922586415644778),(720,174245343525708220801864803665259786649660),(721,14056995511997110665278),(725,316949526759176625790766268464),(726,3383667),(727,316950433490457350055968620606),(728,15495841549746455691326),(729,810742502202212376),(730,15790989454925808517182),(731,824252750724554905),(736,3357663246471858962446),(737,100617327837352),(752,12953493680),(768,2072817),(783,1053941280395296874),(784,98968060395688),(792,98967590625448),(799,16712106185),(800,12953518261),(802,103365502820491),(804,1080970025589129360),(806,927821796849270862),(808,113810125013131),(809,981864992377716826),(810,1053937981860438171),(812,626471110755889529662465204362),(813,8633877962898730598543),(815,8966171562752638926986),(816,1053940181017772170),(817,1135006073687965820),(819,76171292622637906039029932),(836,101716973723823),(855,70730203804397572876427326),(888,136355684073591),(900,133605361377478),(901,1080969473349263407),(902,1612353544764842051),(903,13208413754460270772294),(904,37783285803524145237442608),(905,968374537145409671),(906,927840490828922958),(907,134156727500975),(908,302093943871829718097587798078),(909,15237587132714521968702),(910,23021416393447386448927120387184158181643860295736),(911,118208171548814),(912,3481959),(913,316947410622438425180156444710),(914,1558304301049831450),(915,84672194363526),(916,100617260548135),(917,133055538421906),(918,118210788794503),(919,136353804632183),(920,136354878374007),(921,133602676392070),(922,968374535870169230),(923,846778446919319706),(924,9298276039463032791218),(925,14430052502),(926,11945877531),(927,9335151508261589835914),(928,1859759),(929,1000289707586632952700958244898),(930,118208171557017),(931,87421510426678),(932,133605361377430),(933,113811198828698),(934,117657543196806),(935,968361341327933576),(936,1116998273120706712),(937,134705611301043),(938,1089990967195295774),(939,10671538323),(940,132504104657065),(941,3449143),(942,86322065752154),(943,12802616916634397212780),(944,1134987379708313724),(945,864771402066083904),(946,2535581007851665260734022372622370),(947,1736911),(948,2072783),(949,2072776),(950,139102851383374),(951,119861130412127),(952,3481903),(953,105558351282222),(954,117661569892447),(955,1090000867967975594),(956,14430044295),(957,1139542660073562287),(958,16645005501),(959,1117005969500332110),(960,819735405792378934),(961,106115489980589),(962,139101174358189),(963,3416445),(964,13892837515),(965,869298644347723900),(966,8486430115490425069607),(967,133605092679827),(968,1116992773750186014),(969,96217939001483),(970,130870573684138970530070550),(971,96217939001489),(972,10671562899),(973,139104933011640),(974,87421443268750),(975,139101174382762),(976,139101174382746),(977,97866870808715),(978,16980123832),(979,120410952876179),(980,136902151110825),(981,824241204979908742),(982,87421577379930),(983,788217356300238987),(984,105565331505215),(985,7933045807683017572498),(986,8043708237934213775455),(987,1116998272918937664),(988,1139547611231699122),(989,7121271973751383515282),(990,3383631),(991,1134993976173994014),(992,136352327803005),(993,1121502420356202632),(994,136352327802993),(995,42041866003515191779438957800570888360),(996,111225787635561995961163824),(997,911193387757054449191345324056),(998,136902151168153),(999,12684796050),(1000,106115221364872),(1001,106115154256008),(1002,927837191353917486),(1003,119861130018911),(1004,9297983270298317709342),(1005,1135044011536949432),(1006,105564794503231),(1007,1117012564959494239),(1008,1117005967889727583),(1009,12080865429),(1010,139104932995265),(1011,932332543839166510),(1012,1035923583082487942),(1013,133056343752823),(1014,139104597409985),(1015,1116994424628682904),(1016,14698143894),(1017,1116998273120780461),(1018,94018915745931),(1019,14429708435),(1020,8929151952371149299727),(1021,12617859123),(1022,9150454358654328406168),(1023,12416622746),(1024,716157562500366352),(1025,98416962257043),(1026,9298275992726473170974),(1027,3416435),(1028,299616552599050415966396022834),(1029,100615985512595),(1030,120408805466259),(1031,117660697682065),(1032,1116998270905163831),(1033,767558491468922935149192405014),(1034,118208171458695),(1035,9335151511563211866284),(1036,108203214751035348977377327),(1037,113810125013127),(1038,120410953302163),(1039,1794255),(1040,968369587530244159),(1041,136355549028417),(1042,1711436585461702716),(1043,11945730075),(1044,1121502422705299632),(1045,9298276039463032750258),(1046,864786796167815192),(1047,76171514204273412018962632),(1048,14430126287),(1049,118211393167510),(1050,118208708395143),(1051,1974484),(1052,1094495120404332698),(1053,1657393389933256752),(1054,1794248),(1055,69519986937908557633470598),(1056,120407194714251),(1057,8486430125394150809750),(1058,12953518253),(1059,139104530219189),(1060,138555177189588),(1061,87421510361227),(1062,133602945056918),(1063,7932924192900087144586),(1064,14429708423),(1065,133602945089690),(1066,1080950782457413657),(1067,15772336230),(1068,16309305557),(1069,133605831098551),(1070,316949526648410586357713846298),(1071,38689980141204722456059966),(1072,120409141166239),(1073,13356005721448725102666),(1074,12765628834200219279389),(1075,16443154602),(1076,7933050324479804768394),(1077,702645106834079761),(1078,1134993977985957913),(1079,4685768987975204993897372616614022),(1080,133056343490679),(1081,134156727894199),(1082,10671595662),(1083,136902151110809),(1084,1094503914349478027),(1085,15348267597156779278398),(1086,133605831123122),(1087,12953518237),(1088,113260301639771),(1089,968374535870103697),(1090,138555177189608),(1091,2596457951153826598147146302079036),(1092,133603012305062),(1093,14430126215),(1094,1035946125889749192),(1095,136904768413865),(1096,127008022642823),(1097,8486331036855090659496),(1098,103366039691421),(1099,15385066492666975608861),(1100,869295345343209638),(1101,950360688727310483),(1102,1094478073879937158),(1103,1135044011537342695),(1104,851281495180124296),(1105,9298276039463033012434),(1106,711654512695713822),(1107,623994324019996184866983329931),(1108,6752292044734167334958),(1109,106115221553213),(1110,12765845024025770418258),(1111,127008023134415),(1112,10671538315),(1113,120408470012063),(1114,136905573802167),(1115,309519165923762284773838913562),(1116,1121529914053157077),(1117,111528129788949442427977788),(1118,810742502202146832),(1119,101167352037427),(1120,810743601982406702),(1121,7896075759992878497960),(1122,599232500292500700848365093064),(1123,136902151209113),(1124,828762948696940713),(1125,1094492920239800467),(1126,87421241925767),(1127,12952510513),(1128,70126220951342272520593582),(1129,8855306451275415355536),(1130,75264192600716640523960494),(1131,12953550905),(1132,12953452717),(1133,16174817453),(1134,37783285803524145908793406),(1135,37783211917454912755327005),(1136,106115490046105),(1137,14429085767),(1138,118211594150041),(1139,129359785610246974478180414),(1140,14020088512500852465771),(1141,1089990971021230278),(1142,1089998118048161993),(1143,127008023060630),(1144,118210788843673),(1145,1135043461848514770),(1146,139101174317210),(1147,1089975025887764626),(1148,8929043885225304866962),(1149,1089971176791556242),(1150,118210990096519),(1151,118211728695431),(1152,93698355485970993707933718),(1153,1094468178275287174),(1154,103365838348427),(1155,129205234016395),(1156,118209849516191),(1157,129205569691802),(1158,133055538454729),(1159,133603280740506),(1160,1089974476131958954),(1161,138555177189577),(1162,2596450522304591288276824347000894),(1163,100616455241875),(1164,1135041812513849533),(1165,118210788909194),(1166,1035946125621264467),(1167,9335169527061702738093),(1168,136904835915988),(1169,106115221545133),(1170,623996742166634681276267110574),(1171,2535600817311215543840439949131810),(1172,116009685147786),(1173,103365838323851),(1174,87421510344839),(1175,94018647244934),(1176,9150454355355390812312),(1177,129204562903179),(1178,8929043885775195013239),(1179,869296444452053046),(1180,864791194617643062),(1181,106115020226717),(1182,819742553758810166),(1183,106114684625049),(1184,106115490029721),(1185,106115020071065),(1186,106115221594269),(1187,7121294492848293650486),(1188,869298644146520118),(1189,9150454358654395228280),(1190,12617769114),(1191,9298023808193931870364),(1192,9298023808193931911324),(1193,98416425255046),(1194,1040432681274695830),(1195,8929093426470473384082),(1196,72542670466864250772357264),(1197,1089970077414260850),(1198,127008023150791),(1199,8620333603135956661088153544032290),(1200,126035018231867612016033842),(1201,128107534688406),(1202,16443654333),(1203,126035018231867061119369266),(1204,100615985488010),(1205,8929210537651360358539),(1206,963870386017198219),(1207,824246153319137418),(1208,6789226074074862731402),(1209,1695901),(1210,8043496572600890507354),(1211,8043744287073070301279),(1212,1139547611231699127),(1213,927828394320977935),(1214,16242073755),(1215,1135039056150757441),(1216,9150620988537844391975),(1217,869293696008708231),(1218,73147133340642768407642226),(1219,7121253958802984001682),(1220,963876435814318237),(1221,120407194804371),(1222,136904768495799),(1223,73753441154547632552976562),(1224,810742502202261534),(1225,8855148803289835233310),(1226,106115154387089),(1227,8855504605810728960144),(1228,9335169527061367193780),(1229,1094503914685259949),(1230,101167351849095),(1231,133055269232695),(1232,9298280526017411342515),(1233,623995229164649726269585440902),(1234,864790096045736000),(1235,7084360468456138932288),(1236,105564861153344),(1237,100615985512601),(1238,105564861235264),(1239,64986515028774858806935695),(1240,105564861186112),(1241,9298248963432396005392),(1242,1139547611231781052),(1243,12617769099),(1244,1049465171444646094),(1245,106115489980561),(1246,92368641532038),(1248,8892199937224012447774),(1249,9187347845151808798750),(1250,1058445978594369566),(1251,968374535870070918),(1252,1121514518809747640),(1253,846772947549085830),(1254,136902150955161),(1255,7121262966551994310710),(1256,954860439459954856),(1257,716156463526002742),(1258,87421443252359),(1259,1094498966681591986),(1260,810742502202335366),(1261,8486470661089399062662),(1262,824258249020907659),(1263,1116998823144915064),(1264,1094480824605450379),(1265,9298276032309361516649),(1266,118211594313875),(1267,124806113878154),(1268,1099011915244781735),(1269,711654507393826841),(1270,139101174423733),(1271,9150675058121249792105),(1272,963876434874704025),(1273,8486371567602402451558),(1274,1116991675178483832),(1275,7121276479000144109688),(1276,111230473428312291730260016),(1277,120408268595339),(1278,517250467903362317518515631788385938767906),(1279,1089977225380692082),(1280,869293696008462448),(1281,106115490046133),(1282,7464236255727811446923160220729378),(1283,132504104452159),(1284,12617703571),(1285,1053948427959181486),(1286,12953510069),(1287,9298276039463032791223),(1288,968375087236792473),(1289,623996742166819333808791634089),(1290,824252750724522122),(1291,13577380165530571038768),(1292,76171477310752275358351477),(1293,138554908270771),(1294,139101174341777),(1295,12953444525),(1296,129207314825355),(1297,124806650757288),(1298,563012083009421360),(1299,824252201572737178),(1300,113811198828694),(1301,133603280740522),(1302,5111612930524372578170275069673532),(1303,2596457951153826611661244591751230),(1304,133603012305031),(1305,828762948294205575),(1306,9335169523210190774445),(1307,12617769117),(1308,117658281533574),(1309,136902151209143),(1310,12953313437),(1311,1286289),(1312,14362484764),(1313,1657386792259166225),(1314,963876434941812889),(1315,2072721),(1316,136902151209141),(1317,1139528366422466728),(1318,117658213687313),(1319,14362992705),(1320,1794193),(1321,93698576995549452654010418),(1322,963876435009052784),(1323,8929093425371095965810),(1324,16980582643),(1325,139104060121269),(1326,8634098644228005576842),(1327,117657945251857),(1328,1974429),(1329,138554170359931),(1330,133055537717371),(1331,824257149844938920),(1332,9298023803246062305434),(1333,138554707361915),(1334,138554707230843),(1335,65893098771575330949005467),(1336,133056612221051),(1337,1053962173397557326),(1338,828762946549137542),(1339,4612194984013515423791),(1340,1116992773615968284),(1341,73450287285873046319087750),(1342,986401578494771278),(1343,1139544312159592621),(1344,623996742166805823009976672430),(1345,1135039062123438192),(1346,8855491110951476633678),(1347,9150512902143969075257),(1348,810742502202245148),(1349,1117019162029252638),(1350,1080962878159519856),(1351,9334917296341418049600),(1352,93698355485970993640685590),(1353,120408470012043),(1354,98967926169768),(1355,1089971175985963038),(1356,1135040161366761595),(1357,1117012566570098778),(1358,1117021365079072888),(1359,1135043457754038391),(1360,12953493657),(1361,1135035759562022942),(1362,7464520993120554812138502494740510),(1363,1135026962529476624),(1364,76171292622640105196544178),(1365,117660697731240),(1366,12953428113),(1368,1117024661198004336),(1369,1035927980054863896),(1370,1089990966792642584),(1371,1139516820677820584),(1372,9334921796642510569640),(1374,7707939643711617773674651370242108),(1375,6125881977415719326687508350492710),(1376,103365502820509),(1377,106115221528721),(1378,1094503915020804269),(1379,1094475325906215047),(1380,9298253516514879004822),(1381,1022435325195247754),(1382,5111781311528573523746344162279480),(1383,21270122686147456458421375718314721336),(1384,130304208887976),(1385,138554707419259),(1386,9298248983227028275323),(1387,114856808282398597606752316),(1388,120407194738827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fe28882770f49 0x28ac17781b71571 0x26fc557c9ed0576 0x17d203fc07f0a22) (w 0x22fc20a45118f96 0x11bc20b83b902be 0x19d433e8673039a 0x19e433b80170cf6)) (q (w 0x1056110814a839b 0x1286250871d13dd 0x1c7615a82b71181 0xbb203fc07f0cd9) (w 0x2aac0f981f91186 0x87203fc07f03f2 0x10d430f84171176 0x2b5415481e513e6))) (q (q (w 0x6f415a81f9151a 0xbc413b8aaa843b 0x37a03fc07f05de 0x128456647cb937a) (w 0x22ee49282f08943 0x75641581d51111 0x224a165c2cb0f05 0x88c507842f1426)) (q (w 0x17d23c1c4290786 0x134c50b885590aa 0x15e417682a903ca 0x29ac16e871b0b3e) (w 0x186c095863a89a7 0x242426988bf8bf2 0xa8a269c07f0de2 0x20c41c1897d04a6)))) (q (q (q (w 0xb9c03f843d067a 0x230609b85d8867b 0x50219ec33d09a5 0x12740c180390462) (w 0xf5c204840b097e 0x15942b887870b2a 0x110c2bc857b0afa 0xfac20b83b908de)) (q (w 0x19f433986790cea 0x1bc433b86710cf6 0x243417f403994d6 0xcf40a0c3a90742) (w 0xe603f81e50072 0x1c6c0c1c40105b9 0x286420b84bf0b3e 0x9dc54686630c3e))) (q (q (w 0xbbc17882a9056e 0x29ac378807f0bc2 0x22ac0e6433d8072 0x10042c941cd8de2) (w 0xcf400b81cd0813 0x18e201cc07f0072 0x21b402a86190256 0xbb415481e50a22)) (q (w 0x242416e871b0af2 0xae445f86f100fe 0x73603f890905da 0x145c45381310025) (w 0xa5c11087d90192 0x26540c5825904ba 0xae40e68a6d15aa 0x24241768845056a))))) (q (q (q (q (w 0xbc403f8039078a 0x26dc4278126839b 0x2a9219ec0c70fee 0x18dc31d863307d6) (w 0x144406984a08817 0x110e378871b0af2 0x17e425fc1310bb1 0x38420581210886)) (q (w 0x7944bd82111216 0x16d427d871b0af2 0x21a2205c2dd0de2 0x67c209888d001e) (w 0x17c0e88427069e 0x102c10187151322 0x1bc41e284dd0ee2 0xb740f2827704e2))) (q (q (w 0xe421982e7067a 0xcf60e6826100fe 0x70448583970825 0xcf45368ad5036e) (w 0x9dc1388039078a 0x41c3954039839a 0x31c09187f70702 0x256a1cbc07f067b)) (q (w 0xaa415b89df145a 0xe41cb82dd05de 0xe60e6827104ee 0xbb415c812b0c05) (w 0x164a0e6c9090c46 0x5c2f181cd072e 0x20aa01cc07f0072 0x73611183c31416)))) (q (q (q (w 0x73456286671175 0x271a01cc0390446 0x9744b8817100d6 0x31c12284010442) (w 0x105c1f58440839b 0x1b741aa855c878b 0x184c237886508aa 0x15fc1e286ef0d86)) (q (w 0x167c2d385510b5a 0x286410e43c5904a 0xad40fc84ef13be 0x72449182ed05e2) (w 0x8761cb85930072 0x27cc30f87c91519 0x15e432081f903ca 0x1bc417889230e36))) (q (q (w 0x8643dd440b94d6 0xf5c0af82590442 0x1bec37989e30772 0x16c42b487050e02) (w 0x12fa213c6f114d6 0xaa441241ff83fe 0x1be431d81ff05d6 0x109c20586ff0bf2)) (q (w 0x1c6c2cf83970072 0x7fe3788a6b043a 0x286424e83eb0ab5 0xe450f86f1151a) (w 0x29ac10e871b0b22 0x9dc13882610de2 0x277c177421d83fe 0x7fc13b821d13ee)))))) (q (q (q (q (q (w 0x88c0ea41ff8072 0x10d41e181ff141e 0x2b0c46940398072 0x974178818b0b86) (w 0xe413c8a110176 0x5ac2e141d580fe 0x2ec12e81d51246 0x1fc01c82791422)) (q (w 0x7561ac888c8073 0x7da0ffc3cf0a7d 0x264c38841f78eca 0x102400b421d8c6a) (w 0x288c4f089a285d7 0x2a0406480c11056 0x10e45648a131416 0xd4a1cbc4310446))) (q (q (w 0x5bc0cb83e70612 0x1682204c2f111a6 0x26544ad861f1432 0xaa448482dd0812) (w 0xbb415a82f1037a 0x10c41e3843714d6 0x1022205c07f0072 0xbb438e84278412)) (q (w 0x2804204444385e2 0x115617682b505e2 0x115420584270cc5 0xad41e384370886) (w 0x6f403f80390862 0x1862205c2ed05e2 0x110e2fb84278256 0x49c441889110dd)))) (q (q (q (w 0x115606387f70246 0x18f431c848d0439 0x60c13c81b30c6e 0x10c422a840b05d6) (w 0x198a10ec07f0072 0x286430f848d145e 0x874556895b151a 0x10c41758a6b0306)) (q (w 0x9dc138803900fe 0x14b41a141838816 0x1fc1cb8182843b 0x60e01c84390072) (w 0xe403f83970281 0x23bc17f41418306 0x86e10d82fe8307 0x102413c81310bf1))) (q (q (w 0x26544ef42798bb2 0x115431d82791296 0x1fc21883c7086e 0x1fc1cb81410072) (w 0xe601c84390072 0x1fdc09189af024d 0xad43104141818e 0x247213cc2ed1126)) (q (w 0xee448a8349069a 0x187c4ad8a190ab6 0x504503827904e2 0x2b4c214875911b6) (w 0x1fe378803900fe 0x1fa0a0c2711289 0xe43c180390856 0x177c09b85bc80ff))))) (q (q (q (q (w 0x1fa0d9c1b30bfa 0xe421780390856 0xbb413b87c68073 0xe415d82ef141a) (w 0x11c219865880ff 0x88c515808d0546 0x1fe01c82bb00fe 0x247c13cc9ed1571)) (q (w 0x160455782bb0b02 0x1fe01c82bb00fe 0xaec1778a0d0635 0xbae01c807f086a) (w 0x7740d288991571 0x88c51583c3006e 0x1fc21782eb086a 0x224a03fc0390576))) (q (q (w 0x10b438a42eb9192 0xc6c13b8aae872f 0x27b415d82ef05da 0xe403f84310813) (w 0xb7a03fc07f0856 0x100448442df8442 0x102e06087a68803 0x219a22ac2c1053d)) (q (w 0x283c415888903ba 0x12fe11187410e2e 0x21e41e184a51055 0x20fc42644d38446) (w 0xca421e45118446 0x7143bb43298656 0x7160858329035e 0x29d2194c8b10f55)))) (q (q (q (w 0x122228bc14d141e 0x2222296c2a50586 0x104537816b0522 0xa9c15f82c30216) (w 0x156e11181ab1456 0x122629681a70911 0x522296c2c5146d 0x15c615282a30442)) (q (w 0x17f22bdc22306c9 0x163a2c0c10301f2 0x16322c9c0ff01e6 0x10d453841018202) (w 0x168606089168b1b 0x169e112836308d5 0x180e07f81030b35 0xe041b482fd13b5))) (q (q (w 0x15c649585708c47 0x145a320c09f1135 0x41408044d389a6 0x26c04e846a8203) (w 0x196643e87668a2f 0x41c333c81f0ee9 0x3241ca83808ce3 0x25dc40d46718ce2)) (q (w 0x19ce3b787d7000e 0x21344be46718ce2 0x3241c083830052 0x30c09146718ce2) (w 0x23fa33ac6670ce2 0x3241c0838306ae 0x19ce33986758cea 0x220431783b50d7d))))))) (q (q (q (q (q (q (w 0xc3c011896f0cef 0x19d433980c90706 0x28c2187c0070ce2 0xed43614671941e) (w 0x4cc2f546738c66 0x18dc1da86c68ceb 0x1b741d986328cf7 0x1b9c1d9863c8cfb)) (q (w 0x1b841d886c68e3b 0x1d961d885ce8e57 0x1dd421e89fb12d1 0x207c21e4783903e) (w 0x1d3408287ae8f4f 0x207c3ba87830f4e 0x169e18783c30b4e 0x41443c47838866))) (q (q (w 0x48a3d3c77512d2 0x1e9c406874d020a 0xc3c2d387830eea 0x228c4e482fe8b4f) (w 0x11ac129839f073a 0x1e0e1ae838106ba 0x1e9e29983b50c99 0x1ebe31e83b50d99)) (q (w 0xbfc41c80fb03fd 0x534195839f073a 0x1e0c1e1830f0f1e 0x2f42bd40fb8b4e) (w 0x1dbc3eb84330786 0xc3c21d851083ff 0x194a0ffc76f03fe 0x18da2bdc5330766)))) (q (q (q (w 0x19da2d3c6e10766 0x1d9a3c1c3c30866 0x7fc063867710b2 0x7fc063878301f6) (w 0x11e4254478381f6 0x1d9c1ac838088f3 0x3ec0ff87830f77 0x8941b0846a8f8f)) (q (w 0xe041b08328844b 0x19dc187878303fe 0x1f5a07dc0fb0f8e 0xd9c1cd41ff8cce) (w 0xd9e09985288653 0xd6e419835b0701 0x16b438788e308a1 0xe6e1dc859f0aca))) (q (q (w 0x102c187881f0f4d 0xecc31a440b83fe 0x3041ad44518dbe 0x102c33b830f0af6) (w 0xe6c474435b83fe 0x102e1da86c88737 0x159631a83b50d89 0x2232205c40b0c71)) (q (w 0x11bc1cd457b86ae 0x16b61ce88488737 0x3ec205839b0fc2 0x19ec1cf87af0aca) (w 0x1e0e40f81ff0ce6 0xe7c1ad84350389 0x1daa0e2c78301f6 0x7fc0e28677060e))))) (q (q (q (q (w 0xecc31c435b81f6 0xe6c38e46e38dc6 0x19f40ff87df06b6 0x114407d86e30b4e) (w 0x120c3b3435b838a 0x120c1ba882e8907 0x19dc183835b0952 0x10cc07d81c503fe)) (q (w 0x20340e2c1c50cee 0x406080812283ff 0x21040e2435b818e 0x120e18781ff0e9a) (w 0x120c3c1c0450651 0xc3c0ff874d020a 0xc3c1ad81c501f6 0x244c1a941ff838a))) (q (q (w 0x120e3c481c486b7 0xc3c09380750a4d 0x120c4b4830f0e9a 0x202c0e24483838a) (w 0x26c51485228a4f 0x31c18787ab0a4e 0x31c32881c50906 0x202a241c1c50906)) (q (w 0x31c1c08623013a 0x7140ff84830ede 0x40207dc30f01f6 0x3ea080c0c7061e) (w 0x214c19441c5885a 0x41409280450086 0x1dbc187880d0e9a 0x1b320ffc1c50eea)))) (q (q (q (w 0x20da194c6e70762 0x7fc0e286770af6 0xe0a241c0fb069a 0xd3418a8483018e) (w 0xc3c07d81c503fe 0x7160f481d281f7 0x263a0ffc43701f5 0xa8c0d382d10682)) (q (w 0x10e4111865f10a6 0x232a241c1070862 0x148e1e3814d1596 0x149e33583b10cdd) (w 0x1e8a2bdc7650b95 0x19464e382230206 0x49c04e80410f69 0xec430747658246))) (q (q (w 0xed42de47a38c16 0x13fc33b47a78b96 0x10c42b244ff8692 0x1f843ea81eb05c2) (w 0xf3c48984390816 0x1ebc1a182ff0f4e 0x19dc33d839f073a 0x7fc27f80fb0eea)) (q (w 0x1d92080c10103ff 0x31c1c081ff061e 0xc3408081ff05c3 0x4060ff80fb018e) (w 0x1d3408287830249 0x7fc187876f101a 0x40607d84370202 0x1441cf83a10905)))))) (q (q (q (q (q (w 0x4060ff80fb0202 0x7fc08082e10edd 0x1a0a07dc0fb086e 0x40607d8625076a) (w 0x7fe1f4815f07cd 0x1a1a125c0a90495 0xb8607d86250766 0x165412681ff0939)) (q (w 0x2a42d485a50a5e 0xc2433d838311d2 0x135c26d84cd0856 0x1ebc23785650202) (w 0x159c3e8817a83ff 0xc7c130826904ca 0x7fa186c39d05fe 0x7fe218840b078e))) (q (q (w 0x10d429788130fa9 0xfac2b2849d0b32 0xc340ff86730736 0x244c05487e108de) (w 0x135c26d84cd0e76 0xe7c3d781010816 0xe7417f88370cf6 0xf3c17f4101903e)) (q (w 0x406333839d0202 0x169c21b839b0cf9 0x1b8c3ef845109fe 0x19dc183876b0e3a) (w 0x1f2a0ffc1010fae 0x9942b3817b07ea 0x404170826104d2 0x19dc21981fe860f)))) (q (q (q (w 0xc1c3ca41ff8202 0x119c22082130b06 0x105c33e83c307d6 0xdd4054871d115e) (w 0x1da42d3835906ee 0xd1c3b387bb0ef2 0x133422883490696 0xb8433b84d709b6)) (q (w 0x4043eb81ff0fbe 0x7fe08086770866 0xdc41ba88af0951 0xd24170c3470ece) (w 0x1f5c33b81ff060f 0x41c4a641018202 0x4e409d85b883ff 0x16ec09e85dc861b))) (q (q (w 0x314466430d861a 0xd661d886de861f 0x4021cdc0c50245 0xd6436243b180a2) (w 0xd7e1af82a686b3 0x16ea1d9c1390b09 0x5ea1dac139027a 0x1440bd43b18762)) (q (w 0x102e1da8566878f 0x1012228c0eb0769 0x7c45124405827a 0x120e185837e88cf) (w 0x1c22266c1ff0201 0xa3c23144d792ba 0x1a3a0cdc4a70336 0x149a147c5c51486))))) (q (q (q (q (w 0x10ac21c872b14ee 0x1e8c1b882af111a 0x1dac07582ff0652 0x404028817b0ede) (w 0x15ec47884048653 0x5ec194834f0632 0xd643b7810100a2 0x36c0cc808082f7)) (q (w 0x40405a871f0e9e 0x75645c81d48653 0xf1c1a3834b08a1 0xe0a1acc17b0202) (w 0xd642b380b5067e 0x5ea19fc17b0202 0x40419f83c7149e 0x3fc081857682f7))) (q (q (w 0xd661e7883c867f 0x102a1e7c31906f9 0x20f41a1831911e2 0x5ec080839d0742) (w 0x119a202c101078e 0xd0c2e683c7055e 0x1b6c1ce88370daa 0x101430686d3073e)) (q (w 0x5ee080817b0742 0x4f43d18a3f0af5 0xed21d8c3b10272 0xe841ce85670686) (w 0x4041e385670762 0xf1e081884a8763 0x522202c3711119 0x3ec47b82a7035e)))) (q (q (q (w 0x10cc0bd440b82f6 0x210a1d8c3b108a3 0x5ec1c1873b0862 0xec4080876f016a) (w 0x1f8c011815488cf 0x1041ca832906fe 0x2d44c581270246 0x1fca194c3b10202)) (q (w 0x37c22e894f0946 0xa9c028831d063e 0x6bc1d0883d0f9e 0x2c4205874d1442) (w 0x41c26687990246 0x5ec07d84670652 0x14622881010762 0x1144028839f08cd))) (q (q (w 0x3ee248868c80a3 0x40627284df0e01 0xe0a0bdcad70dbd 0x1bfa011c023003e) (w 0x16ea194c4df09c2 0x18d21bfc135025e 0xec6317862b10be 0x1cd41c180230629)) (q (w 0x17c0d04315818e 0x14431a868d0dd6 0xb1e1638a488817 0x1852228c8cf1049) (w 0x13362f984678272 0x18bc26dc12f0c1d 0x179c095862689ff 0x4bc30a45278c0e)))))))) (q (q (q (q (q (q (q (w 0x17722b3c6350acb 0x17429045778266 0x3ee07d86f88af7 0x254a228c4511075) (w 0x7541d74583818a 0x169620283ae8b33 0x169e31784db0d39 0x16a630e812f0c79)) (q (w 0x223a333c02300ed 0xea44ae43f987f2 0x4cc2f7467386fa 0x19ee097863a8cef) (w 0x58613381610499 0x99e1a784050685 0x19f61d489210945 0x18fa371c63f0951))) (q (q (w 0x116446a463f88da 0x3ac10d83f30612 0x1a0a33ec3a90cfa 0x1a32380c6c3092e) (w 0xc94384c6eb092e 0x1d7c392471d8716 0x138c351472b882e 0xf74230473589c2)) (q (w 0x125c34743dd8946 0x13dc3d4475f8dda 0x10e433e44f78512 0xdd41ee837c8cfb) (w 0x10c437d43dd86e2 0x1c1a3b2ca9f10be 0x4bc2bb41018202 0x1dbe0fc87a88aef)))) (q (q (q (w 0x218a3bac05d0341 0xd5442f4779864a 0x1bcc1e1848f1146 0x173a3c1c6fb0e0e) (w 0x1e8e30787958276 0x1b2a3d3c31911e1 0x1a8a3d7c69909ce 0x1cb23dac7c51046)) (q (w 0x32447e47bb8616 0x183c1a187948f8b 0x1e5634e83a70756 0x1f1e36584e50d8d) (w 0x1f0438384e70d51 0x21cc111848a89cf 0x1f0644b887a8917 0x1edc35086070c4e))) (q (q (w 0x1de23e4c0510d32 0x221c35047cf876e 0x1f5635487b70d46 0x4ec29483c70b71) (w 0x212c1da45298272 0x14a42ee858f0b02 0x139c3ea43b5823e 0x27ac2ef458180a2)) (q (w 0x49c032830c8bbb 0x1f563fb83b5018a 0x149e29385770bb9 0x1443bf85a31579) (w 0x15cc23685408aef 0xc9443d8a2f10be 0x213441a85108a83 0x177609786a88b47))))) (q (q (q (q (w 0x1f3c23047d78c3a 0x1442a047cf86aa 0xdf41f088f28a83 0xca408043e186e2) (w 0x16941f083ae8203 0x7ac23843298a7e 0x1b8455f85cf0a32 0xca429f859887c3)) (q (w 0x171c192857a88e3 0x15ee028870b0d42 0x166606386510f55 0x21ec3af84170e11) (w 0x12f60288735097a 0x11c41d783dd08f1 0x1712194c3290a7e 0x19fa1eec5d102c6))) (q (q (w 0x1442e3869f0eea 0x87c0d2862088e3 0x11e64f287b2843f 0x3ea2d2c9051139) (w 0x87c1514651864a 0x1ccc330421f854a 0x5dc064884c8e13 0x11c07b81488ebf)) (q (w 0xca23baca2b121e 0x3cc3a247ab94c2 0xa8c2a988ac8f67 0x15dc3bf82a910f6) (w 0x15d43bc47d980a2 0xe2c55887df8aae 0x1f86028832510be 0x14d41c6873d03d9)))) (q (q (q (w 0x21ec38d85530f0e 0x1be435080fb0dea 0x1f8435986570dd2 0x3ac18b87d90eca) (w 0xd5427383b708be 0x7a438840fb80a2 0x1a6436286c70efe 0x3ea1dbc0510d9a)) (q (w 0xb942bd40fb8f62 0x14643c38535157a 0x1c2c4bd81d10a36 0x9841078199007e) (w 0xa9c007819f0a72 0xaa415e82c1002e 0x148c3ba87dd01f2 0xe0c07d875f018e))) (q (q (w 0x3ac339830908be 0xfe028843909ce 0x67c2908651039d 0x1444a682a512f6) (w 0x1604137851e81f7 0xa5c02680df00ae 0x3ec154811b0232 0x3e40bc81591056)) (q (w 0x23440af891b004a 0xc7418f870b07ce 0x5c1db84e70686 0xfc1d484390f62) (w 0x14407583090706 0x21cc3be8774804b 0x9601f80250ebe 0x150201fc0f70299)))))) (q (q (q (q (q (w 0x1aa435086a30f6e 0x9419440fb89ce 0x963d5832d14c6 0x46e235888b0e65) (w 0x1ccc07b81490541 0x83e48285a5039f 0xa8415280f90e65 0xfe07c803e865b)) (q (w 0x88c20c816f04b1 0x3e407b864c876f 0x73e07c81ce88bf 0x96194867d0049) (w 0x13e439686770c5d 0x2a6c38845198612 0x146e02881e90eea 0x146c28fc2a91449))) (q (q (w 0x19bc41081e90a32 0x3ac18483830872 0x1b8436f869d0dce 0x1eac19480250cfa) (w 0x1ffc0d3800e804b 0x64c0e78709054a 0x73e15c82ef05da 0xea439687ef13a1)) (q (w 0xbb40e783110326 0x1fc21c82b905de 0x943d580510202 0x79438840258652) (w 0x1fc06882ef1536 0x920e7c0510572 0xe0a012c3290cfa 0xb4c18587d901da)))) (q (q (q (w 0x1a64543868301d6 0x1d0a076c0510202 0x12ec07482ad0556 0x99418b838d03da) (w 0x14d42bc859107d6 0x1bd407585530f0e 0x1ba437c86eb0d1a 0x1c6c3c186af0cae)) (q (w 0xec442f80fb10f6 0x1cc40768a370a1e 0x40410780150ce2 0xf0c42c88a306aa) (w 0xca453187ab004a 0x249c37a401580a2 0x130c26086570df2 0x1e1c42f83170302))) (q (q (w 0x1e0c35780eb0c42 0x1cc4068887b0aee 0xb043be882b10e6 0x40453182a9057a) (w 0xf0c42c88a306aa 0xc0c36140ed80a2 0x1a643658a850d8e 0x7a437a42ab8d9a)) (q (w 0xaac42f80fb0816 0x5c398871b0af2 0x40400a87dd0916 0x228c1aa80ed146e) (w 0x1eac01283c310b2 0x56028832914c6 0x10f439c8689130d 0x3b400a82ef05da))))) (q (q (q (q (w 0xf0c42c88a306c2 0x5619487ab004a 0x1b9c51b82d711b9 0x123c37083eb0dbe) (w 0x1c6a076c0510dca 0x5ec439859f03b2 0x3b402882a90efa 0xf0c53181cf0d3a)) (q (w 0x1b8436f86e70202 0x5437286dd091e 0x5601287ab0652 0x84c130824b12c5) (w 0x1d6c23184a70946 0xb4c2d785b108da 0x3b602887010d06 0x117c21e81ab10a5))) (q (q (w 0x3b43e282250c9a 0x1b3434c8a850e6a 0x77c48140ed8786 0x3cc43a879300e2) (w 0x154c2cf84bc81f7 0xa8c070838d0aa2 0xd540cd846d08ba 0x83c185888b0e5a)) (q (w 0x1c6a0bdc0510786 0x13042cf85510e3a 0x128c1be846d06aa 0x5ec154831d0632) (w 0x14407d850f01d6 0x27241098a5282f7 0xd543ad846b0702 0x1a5424b885f0b62)))) (q (q (q (w 0x143c0bd86fb0de6 0x14407583c301f6 0x5407580ed087a 0xca453187ab004a) (w 0x1cd44bf86a881db 0x5ee0d5814881f7 0x1dd421e811710a6 0x66e1e187c5044a)) (q (w 0x3ac0cd80fb01d9 0x3b619487ab004a 0xbbc21e8983041d 0x1eac23d80ed0572) (w 0x941e180150652 0x83c4c182ee81db 0x18fc51741cf8572 0x66c0ec8687092e))) (q (q (w 0x1b7436f8a6301d6 0x1b9c3d586e109c2 0x941e1847b039e 0x144194801501da) (w 0x563d58025087a 0xfac25d4025886a 0x1b0c54381ed03d2 0x1aac32586cd0d8e)) (q (w 0x14d443d87870d82 0x40438d85910af2 0x1c2a076c0510e62 0x18dc02f81a1147e) (w 0x66e02886ed0d1e 0x16ac2e881350c65 0x3b40cd81e90686 0x712076c0510202))))))) (q (q (q (q (q (q (w 0x18ec37f898100be 0x13743b880ed0d96 0x3b602887310202 0xb920cdc2650429) (w 0xd3c13782a90e16 0xea407687b3146e 0x1c6c29a80eb062e 0x3b602887310202)) (q (w 0xc9c074808b0009 0x2a41c5838d049e 0xdf41c1856106aa 0xf5c1808305028a) (w 0x19fc1f5816307b2 0x1a5c351869f0d4e 0x15a407686470d32 0x21ec2d885530eb6))) (q (q (w 0x404201810f089a 0x111a002c0510e62 0x58c045c19b0afa 0x1a5438389e303d2) (w 0x12c454186a90de6 0x4043d88017000a 0x943d584310e62 0x160288329002a)) (q (w 0x27443dd80af0395 0x19240c982930e76 0xd3c177890705da 0x5407580050572) (w 0x1eac19483a9004a 0x1f1401f84d2800b 0x10c424580eb0f1e 0x5419483a9000a)))) (q (q (q (w 0xdd42324005804a 0x1174153403f86e2 0xc6403b837d035e 0x1b8c1a78123003e) (w 0x3ac33e80f310ea 0x744413838c815f 0x142443d84fd0aa6 0x6842e240e980a2)) (q (w 0x1c0423881350ba2 0xd5422e80e9138a 0x1c2c4bd84a306fa 0xea41a1831d0632) (w 0x5c028867d01d6 0xd3405780fb0f62 0x54002802501d6 0x2a9a074c0510652))) (q (q (w 0x1aa431e8343026a 0xd3405780e90962 0xca407583a9002a 0xa82074c005004a) (w 0x7040db84130ea6 0xbbc37189d1065e 0xae441b84f7120e 0xea400a802501d2)) (q (w 0x1600283290cfa 0x45c42988790291 0x143c787c50eea 0x1600a832901d6) (w 0x1b841f5834f07c1 0x19bc36e816314c2 0xca407580250862 0x1437384df002a))))) (q (q (q (q (w 0x14372868701a2 0xd0c09a85ce81d3 0x941a680af0c5e 0x5419483a901d6) (w 0x96002869d01d2 0x2734075834f0345 0xca40128a3d01d2 0x21e43294025800a)) (q (w 0x3ac3c787c50eba 0xca400a8005004a 0xe3408882e4800b 0x86c00b835503d2) (w 0x5602882d30872 0x39c072832309d5 0x11841aa838d0716 0x12740b2846d06de))) (q (q (w 0x1b0c56783eb0336 0x16542a980150786 0x14242d8887b0a76 0xb4c18b834d0d8e) (w 0x2a1c3bf86830ed6 0x1b2c30586c50f5e 0x1aac32586bf0d32 0x141d38a730d82)) (q (w 0x12dc3e4401580a2 0x1ec434e80258d42 0x3963008004815f 0x39e30a85290d41) (w 0x217c30785290d39 0x39e3d384f901ce 0xec42b2885f09b5 0x1ed424880e7015e)))) (q (q (q (w 0xed2057c4390f62 0x19ec073c7a709f2 0xd84057861b0d4e 0xe9c3b5821b06aa) (w 0x2be00280e5002a 0xd84073812f0c49 0x181433f876b0436 0x2be00283a7015e)) (q (w 0x11ac29780a91201 0x12dc1aa85090702 0x272a073c05110be 0x222c08d877d0206) (w 0x17ca074c38108c2 0x217c3d140ed8272 0x39c350410f899a 0xd541a7810f0d3a))) (q (q (w 0x1e9c408843d01d2 0x143b583c30f6a 0x994073856681d3 0x1f0431d40e78786) (w 0x14430d86f9153a 0x43c0738024821f 0x11aa012c7310f6a 0x942d340e788f2)) (q (w 0x1cc400a80e501d2 0xd3c1474015815e 0x12dc1f584dd0afe 0x1a34345867f0d1e) (w 0x1dac00a86870d26 0x1cc407287b5000a 0x560688051015e 0xfac0f4878d0115)))))) (q (q (q (q (q (w 0x1b2c34186c70d86 0x963da87310d32 0x171c385805d02fd 0x1e9c3ea408b8d46) (w 0x1dac1a1837f114a 0x22a057c005074e 0xfac1a1867f02c6 0x2bc34f86a70d46)) (q (w 0x1ed41d38017004a 0x5421a84310852 0x10d43d88051000a 0x5600283ab002a) (w 0xa8c0d5810d0291 0xaec1b0845d0f3e 0x205c2248930804b 0x11f43fe408b8576))) (q (q (w 0x2be21582bb0116 0x1ff2072c76b0009 0x43e3d380e98c92 0x32c22e810d0545) (w 0xf9a065c2bb0116 0x5e4224831d08b2 0x32c3dd83f505de 0x86c1c18361021e)) (q (w 0xbf418484390856 0x1ff2065c2bb069e 0x9407341118f4e 0x29bc10f40258116) (w 0x10f401283f50f0a 0xf0c4238111069a 0x5415d80e50196 0x116c3f64025800a)))) (q (q (q (w 0x22e208840d0f3e 0x104a065c05110b9 0x8444cb81a90092 0x43c0d983f505de) (w 0x10d415d876b069e 0x54012808b0852 0xaec3fe4025800a 0xefc0db832c8093)) (q (w 0x2bc43f87bb05de 0x122057c2bb075a 0x9405783c3108e 0x72a024c005002a) (w 0x1eec17783bf036e 0x1ff2057c2bb10fe 0x2bc024808b108e 0x5415d8025075a))) (q (q (w 0x560028a59000a 0x243c51587c5125d 0x894439877d0ed6 0x12605d8526804b) (w 0xc243c785990706 0x941e1876b0ebe 0x28aa012c015000a 0x1d42045c90f008e)) (q (w 0x28c417f81b10f76 0x1dd4515808b0e26 0x88c01f8025058a 0x122012c015000a) (w 0x1e3c3e285a30b32 0x1421884350ed6 0x141d58015004a 0x10243ac8aae804b))))) (q (q (q (q (w 0xfe00a8005004a 0x6b421484310119 0x9401f82230f3e 0x288a012c015000a) (w 0x22c15f82c3076e 0xd844bc875f029a 0x1e6a01fc47708ca 0xfc1e18a7f0832)) (q (w 0x1400a802512f2 0x561bf88a4800b 0x1014462402586a2 0x1c0a01fc005111a) (w 0x3aa046c491092a 0x3040a440af91da 0x482060c25f0e26 0x1441c840e580a2))) (q (q (w 0x43e028833681cf 0xcd2088c0510671 0x14419d411b80a2 0x516028853c8243) (w 0x14220b2c0510e35 0x1442d8417980a2 0x68e028887a8337 0x13720e2c0510b69)) (q (w 0x14447341cb80a2 0x5e0288016839f 0x1c8a0ecc05111b9 0x14448a41df80a2) (w 0x83e028871883db 0x16ba10ac0510a41 0x14402a421f80a2 0x896028871080ab)))) (q (q (q (w 0x682033c05100cd 0x14425041a180a2 0x9be0288ace8497 0xf4a147c051145d) (w 0x14403f429380a2 0xe6028803880ff 0xfa028c0510b55 0xa14158403f907a)) (q (w 0xbbc15b895a8557 0x82e22585e10416 0x1a9427186010e09 0x138c36d420b8416) (w 0x4c42e342ad8d36 0x20dc0ea82ac8563 0x756105834d0692 0x198a105ca6f06f1))) (q (q (w 0xa241428a8d09c2 0xc1609985f68607 0xc26123843710e1 0x80c188c2431269) (w 0x21c41ea887705da 0x23414584a7048e 0xfc41ea81c911a6 0x91c438808d0516)) (q (w 0xbb40f983108647 0x91c43883d510ee 0x5c046828b094e 0x60a188c4d90646) (w 0xe7c486418386e2 0x157a193c76b0647 0x49c091809d0082 0x21c427c80b511ca))))))))) (q (q (q (q (q (q (q (q (w 0x1862194c99f048e 0xcd62eb832d947e 0xca454b8135025e 0xc4612383110d4a) (w 0x109a057c3a1015d 0xc442fb82ff0752 0x2344898247152e 0x21a194c99f064e)) (q (w 0x157c027820300c2 0xd415580bf126a 0x23b417f8353043a 0x91c43884f909ee) (w 0x267c19483110612 0xc9c2d64035811a 0xc260578618809f 0x13c01a43298272))) (q (q (w 0x17dc19486a5087e 0x267c12388710622 0x10ac37e4035811a 0xd61238871006a) (w 0x13e21583270fd5 0x2361a48405106d 0x10ac3f5804f07ee 0xc4636b82e1009f)) (q (w 0x18e436b812f0611 0x9d411c84a68613 0x1f340a084428473 0xc2401a86910d4a) (w 0x6f44ad41418c72 0x9ec4ca8a3b05e2 0xc9c09885d6864f 0x1a943e685f70282)))) (q (q (q (w 0x18e401a86910612 0x22d415d89188283 0x26140ed82388613 0x9ec32083091052) (w 0xd434888b506e6 0xd451d869083b7 0xc9c14985d68473 0x19e402f82390486)) (q (w 0x22d41f489b903b6 0x134426c84cb131a 0x13c37e80350d22 0x1bbc18886c90c72) (w 0xc120edc1410fd6 0x259425342398502 0x26e41b984248527 0x1fac18884a70956))) (q (q (w 0x76c35282390282 0x50601a86910c72 0xc5404e810706d1 0x1cec25483730ece) (w 0x1a440638381009e 0x13e3f58141006a 0x31c0c1c1830701 0x13c0a080350d22)) (q (w 0xcf4348404f8dae 0x5060278501006a 0x1bc40c1c0bb0305 0xd4348804f0a02) (w 0x504099863883b7 0x1fc35281db0bee 0x13c01a86910996 0x78c13f8a66806b))))) (q (q (q (q (w 0x3240b8871304ba 0x5064b183fe809f 0x1b5a0edc0fd144d 0x2b42af4239816a) (w 0xa0c4ad43058162 0xb9c08e4309850e 0x14140bc407d80fa 0x1dbc4ad431181ca)) (q (w 0x1bba163c2cb058e 0x111c08883d10862 0x175c0f587f903a6 0x2bc36b43158d92) (w 0x1c14270844713de 0xaa44fe43278756 0xc9c0f281ef05de 0xc5400b82c70e06))) (q (q (w 0x15e42cf84510dee 0x5e40b2854d09fa 0xd432e86b7038a 0xc5c1d08a6d0bae) (w 0xeac38284e101d6 0x3444c6807e83df 0xc7437e84e103de 0x3ac5308705068e)) (q (w 0x12a20f7ca3f0756 0x167c22886f70862 0x22d406881650af2 0xdd421f834f006a) (w 0x175c1a1839d14ca 0x17dc0f78619026e 0xe1c0b08926858f 0x92c24e844101a6)))) (q (q (q (w 0x197435b86ef13de 0x1c0c13484b9087e 0x16442bc81790a5e 0x1bdc218803502ca) (w 0x5942bc859f08a2 0xb1c03f869101a2 0xd0c01a839d14ca 0x7bc30c81370bae)) (q (w 0x291c2eb40d38bee 0x17dc0f78619026e 0x1c12069c0d30e0a 0x175c06984e1148e) (w 0x17dc0f78619026e 0x34c1a886fc81a7 0x7bc30c81370bae 0x2c43e540d38bee))) (q (q (w 0x236c184416181b6 0x4b431c83f502c2 0x175c07583770c32 0x34c1a68351106e) (w 0x7be3f180d882c3 0x48c0ab815b0102 0x29c2125c12701a6 0xb1e54c839f0a2a)) (q (w 0xb3428a831b05dd 0x40c485431782b6 0xc5c38284510dee 0xb1c0b285790b3e) (w 0x139412580b5060a 0xd40ba828b0e06 0x21140b086fd01a6 0xb1e08189328497)))))) (q (q (q (q (q (w 0x1f4211cc23901a5 0x8e409383f50102 0x8e6069824b0612 0x36a125c3f501a5) (w 0x6f4125895b0482 0x90606982f105da 0x153427e85790629 0x7140bc81650dee)) (q (w 0x1d9c3828a6d044a 0x18641d483ab0742 0x80c33c85d7025a 0xadc17781e503e6) (w 0xa2c184870309ca 0x34c01a824102ea 0x8e431c81610dfa 0x29b407083108483))) (q (q (w 0x18641d583a1023a 0x19e42eb812d00b2 0xb9c0f98203037e 0x2a411c8639006a) (w 0x90406a830902ea 0x34c145870309ca 0xc2446c81610dfa 0x8244ff405981a6)) (q (w 0x18e430c812d0bae 0x16417882ed0472 0x3544a18a5681ab 0x16417882ed037a) (w 0xd3c2eb405981a6 0xeac3b586190276 0xb1a069c0590d4a 0x8940a286f70426)))) (q (q (q (w 0xc1434880d104ca 0x3cc09189ab0152 0x18e438284e3006a 0x34c1d08a6d026a) (w 0x3ac1a686fd03e2 0x164352813b0c32 0x3541ad870281ab 0x3ac1a680d3068e)) (q (w 0x164352813b0c32 0x1c7c36b40d38bae 0x157a06ac0d300c2 0x275406a83050eae) (w 0x4bc19640d581a6 0x16435280d50c72 0x4e419a40d381a6 0x1a9406985f7027a))) (q (q (w 0x1f3401c405980b2 0xe0404e82a68073 0xb7c13a89a70442 0x1f740b58171028e) (w 0x1ffc14a40d38a1e 0x51c16f817501a6 0x1f74287816b02e2 0x3dc0ba852681a7)) (q (w 0x5c40a380d305be 0xa9a069c50f0fba 0x76a04ac221012a 0x161c38740d5934e) (w 0x189c0fd82b082c3 0x18c15841bf8fba 0x179c0d581bf03c6 0x97406480bb0ec6))))) (q (q (q (q (w 0x189c0b5869b05be 0x1a8a031c50f0fba 0xaa4071842f116e 0x289c2b886a90c0e) (w 0x1c28786270912 0x2a3a0dfc7dd0356 0x3e429341f3857e 0x12120dfc1bf03f7)) (q (w 0x1a8c02283c512ca 0xaa421c842f03c6 0x15c412b86a912a2 0x42c0ed82a70912) (w 0x133c05d81bf0d3a 0x143c31384d909aa 0x6ac003833300c6 0x26920edc69b0fba))) (q (q (w 0x8e64ee80f908aa 0x26b2120c12d0b8d 0x21942ab85750ef2 0x7ce0f982a08497) (w 0x1aa41258a930d39 0x84c11c860703e6 0x18c287862703b6 0x26a20edc7dd0356)) (q (w 0x1a943ee81db0772 0x21920edc7dd1362 0xd541f242398fbe 0x115c2aa80e68497) (w 0x1a841dc83250496 0x384085869d086a 0x255434f84d909aa 0x1a940ed825b0426)))) (q (q (q (w 0x972125c50f0fba 0x170c0e1804d03c2 0x6ac12d80070ae2 0x1363ee80630a1e) (w 0x13419088631359 0xee4354858b0aea 0x18c24484350d42 0x143c3ee89550d3e)) (q (w 0x11bc242404d8d4a 0xee4026845308da 0x122435484350d42 0x1a7c26c84d50496) (w 0x76c12d821312aa 0x18c28787dd0d4a 0x70e311869a809b 0x6fc1e180bb06c9))) (q (q (w 0x42c34e800d0806 0x6ac2878223054e 0x96c0b989b10fba 0x1f7402682231112) (w 0x1a6a026c0630a1e 0x1f740b8876305be 0x1d8a031c04d0a1e 0x143c34d82df0192)) (q (w 0x18c12e404d809a 0xb743b9850f009a 0x97c069869a809b 0x8c0a540638a1e) (w 0x1a6c28780630442 0x115c180816081a7 0x9fc1aa802b0d4e 0x3f406a83310332))))))) (q (q (q (q (q (q (w 0x10ec10984d909aa 0x1a841dc842f0d46 0x10e434f80d3086a 0x86412882210296) (w 0x88c35287dd009a 0x1aa2015c50f00c6 0x202414b873f08de 0x121c14a83eb0522)) (q (w 0x1a6c10982610d4e 0x1a841dc842f0d46 0x86421c869f086a 0x1a943ee804d02ea) (w 0x58628780630446 0x171c070805b0b81 0x2c4d381f5144e 0xc940b0827f009e))) (q (q (w 0x1dcc350802b0d3a 0xb7431380d3086a 0x52c02682190fba 0x1a6c28780630442) (w 0x15e425989f88057 0x4442a387bd100e 0xe0c086805b0602 0x6f40fa82a50b8e)) (q (w 0x1a8c00589a703ca 0x1dcc350827f009e 0x136421a8161085e 0x1a9410982dd0c4e) (w 0x8840a584390d3e 0x13403182230432 0xac34d87dd0a1e 0x8840a5869b0046)))) (q (q (q (w 0xb42011c50f00c6 0x1ffc2b8839f0742 0x1c28784390386 0x1f740378041001a) (w 0x1340ba87510046 0x25ac0a088848057 0x1a7c1dc82390d3a 0x10d421c86a30d42)) (q (w 0x189c5138607085e 0x1a940378699001a 0xac13f84890d52 0x1343ee81ab10a6) (w 0xae01180410a1e 0x15c4128895103c5 0x42c06a8489054e 0xac14880070a1e))) (q (q (w 0x1f7401181ab02fa 0x214c0e1404f809a 0x143c21c800d000e 0x1f7421d80230356) (w 0x88c0e14063809e 0x143c21c800d000e 0x13c3ee843b0046 0x1aa415488b680df)) (q (w 0x38403781f30542 0x1a8c027869d00c6 0xa4416e842f0ee6 0x8c0d5804d0056) (w 0x8e3ee89b10fba 0x25415380410ec5 0x134287802304a6 0xa440df869c8057))))) (q (q (q (q (w 0x6ac153802b0216 0x5d42d080c90ec6 0x143c011825304aa 0x1a8416e8773009a) (w 0x8e34d87dd086a 0x342015c545021d 0x8e011869b0802 0xd2441b889f0809)) (q (w 0x75422682ad07ee 0x1da4026c0fb09ce 0x1a6c27486d4809f 0x1be0be891080c7) (w 0x2432069c5590e49 0xe7c03180d5800a 0x13e027804d0ed6 0x13602786010099))) (q (q (w 0x8a027c1030911 0x1ec400b406385ae 0x12040be84a681f7 0x4462bf81ca821b) (w 0x10220a0c1f10889 0x25840d141619476 0x39602f80e482eb 0x1b6c25881a110ad)) (q (w 0x19b451b8747058a 0x18342f680ef01e6 0x4d409d813d0c5a 0x1a6c02683250da6) (w 0xaa4172869a837f 0x2224515826104f6 0xfac0b186d90d0a 0x57e0af84310da2)))) (q (q (q (w 0x9ec1408a5f0d35 0x1b644cf86850956 0x1b5c25a81cf0396 0x74c22383e902be) (w 0x67c29d84fd0af2 0x153c3de854b0a9a 0x5920afc10f042a 0x9dc144859f0e5e)) (q (w 0xbc4154850b104a 0x67e27082ef0bc2 0x142c155807f0e5d 0x67c0f28209044a) (w 0x267a0cfcaad09c2 0x1b420e1c3c108c2 0x128c36c843100a2 0x15fc22383e9039f))) (q (q (w 0x75636784b10396 0x1a1421888b507f9 0x1b540ea81c3039e 0x9ba0e1c6cf0962) (w 0x13043688927070e 0x5942cf84310986 0xa242f686d90e5e 0x9840c08277050e)) (q (w 0x178417882a90a16 0x1b4c0e181e505de 0x1b3c36d84b1033e 0x20f43b5837106ea) (w 0x193c1a78343155a 0x1a6a0cfc6d50d5a 0x70e15a82bd149a 0x4dc34d89410bd9)))))) (q (q (q (q (q (w 0xf1c3a641cf8276 0x756316879913aa 0xbfc0e5836b12bd 0x193c367853f0962) (w 0x1b6c36c84e50d5a 0x3441a886d5148e 0x1cbc2f081e50456 0x7fc40782ed050a)) (q (w 0x3cc03e41db856a 0x8f42f081db10ea 0x290203ec2b505da 0x17b403e862d0256) (w 0x1f615a82ed0506 0x139440780d1033d 0x1ea41a886d50db2 0x2ab403e850b0412))) (q (q (w 0x4bc0ea85ec80fb 0x290403e869b0272 0x2c4079812280fb 0x2a43fd8144833f) (w 0xbb413087e301b2 0x173431681350d36 0x1cbc25882a500fa 0x1b3c36d81010d0a)) (q (w 0x6dc47088c7063e 0x3ac1d083ab040a 0xb741fa850b1312 0x27c44a18a450cda) (w 0x67c31681350d36 0x7ba0cfc07d0b9a 0xa1c01741d59282 0x7540e182b70a16)))) (q (q (q (w 0x2c409381230036 0x4ec096869b0c5a 0x1f42e6819f0c1a 0x3cc4968874805f) (w 0x142c2728a548163 0x18b20cfc6d900fe 0x4dc098860d0162 0x1f42e6802f0bda)) (q (w 0x1384255807e805f 0x4dc30682cf0db6 0x1f42e687d30bda 0x65c0ca87590daa) (w 0x17b20cac27705e2 0x40401c419787ea 0x18b42f680330f9a 0x292c306812d026e))) (q (q (w 0x1f42e681951312 0x9dc138819e8067 0xcc17782ed1476 0x1834560862c8067) (w 0x17b454a81370262 0x1f42e6828b050a 0xe617782ed0326 0xbc3cc86450e99)) (q (w 0x183451c82a4832b 0x2a540ca862d025a 0xbc03e85cd0ffa 0xbbc17681930066) (w 0x14c06740398072 0x4c451c862d0246 0xa0c0e785ed0c1a 0x1f42e682ed0072))))) (q (q (q (q (w 0x65a019c033005e 0xadc306850b026e 0x173401982b90386 0x147c36d403380fa) (w 0x57c1d58a370da6 0x1b541d086cf037e 0x89c35e81e714c2 0x1d3402b806d0cda)) (q (w 0x1e6443a80ef1356 0x17b4306862d1472 0x1a6c09e813b026a 0x17340178033009a) (w 0xddc053402f80fa 0xe604f82288067 0x14e087854d0389 0x5f43ff841f0ca9))) (q (q (w 0x1954150407d94b6 0x145c0eb409f8546 0x18ea053c2a308d6 0x12d434e40cf8f7e) (w 0x64c54a40ef8d4a 0x20520afc2ef05da 0x11bc10f419580e2 0x9ec03f4197895a)) (q (w 0x24a41e1885a833f 0x6ac0d6888902e6 0x185409786a0835b 0x70e550820a837f) (w 0x73e16381af11f1 0x7562dc81330b79 0x620ebc4930069 0xac22241db85b6)))) (q (q (q (w 0x256c25a80108057 0xd0c4ac82ee83c3 0xb1456041e7874e 0x4d409d862f0c1e) (w 0x27543d6879683e3 0x7d609e85ce83e7 0x7fe176823302bd 0xaec264819f00dd)) (q (w 0x1e94536406f94da 0x8cc0af806e840b 0x81653682bb040a 0x12d409583ab0c1d) (w 0x6a41df8ab500b2 0x82e5388a6d0f3e 0x1ec0c9807d0421 0x18bc40082ef02be))) (q (q (w 0x163402c84b50416 0x1e7c0d482bb0546 0xaec1768a7114da 0x1db203dc20514da) (w 0x163453680790666 0x48c03cc059096a 0x24006809b012e 0x81611982290137)) (q (w 0x54c3bb8073065d 0x78402781a90842 0x8841198a7114da 0x1940fa404f840a) (w 0x1ec0778059096a 0x1cc3d6812280e7 0x9f455a8059096a 0x13e1028253009e)))))))) (q (q (q (q (q (q (w 0x1ec07781331569 0x782027c04f0eaa 0x13c140827d0726 0x29c45368233040a) (w 0x1044ce8652809f 0xa9416284fe80e7 0x16425a8a6d00e6 0x13c110807b01de)) (q (w 0x6bc4ce814880e7 0x13c03981e18442 0x7c42e7407394e2 0x12d4536865300c2) (w 0x267403d80ef00b2 0x29c411081e100e6 0x7c44004061809e 0x2ad2039c8f7054a))) (q (q (w 0x36a06bc13301ae 0x1d540998ab5009e 0x8a403d80ef046e 0x4742d340db80c2) (w 0x7c32980410076 0x1ec02c84b501b6 0x184114823711ee 0x24006807881b7)) (q (w 0x26c039407981b6 0x1ec0778a6d00f2 0x1ce02c84b500c2 0x29c40d7892d0291) (w 0xa744018073053a 0x6c06b407980e6 0x8a40a48237003e 0x6bc03c87550136)))) (q (q (q (w 0x29c4027806100e6 0x173a00dc07b01de 0x13e5368135148e 0x1ec0778059096a) (w 0x3cc30740618eaa 0x1942e781230276 0x12d44ba87570ca6 0xb1c03d80ef00b2)) (q (w 0x6e53880610036 0x19609c852d0c1d 0x2ad2039c2c51129 0x18400d807980ca) (w 0x12d4536807b01de 0x1e4077401b80b2 0x29b402c84b50576 0x1e64ba812680c3))) (q (q (w 0x16425a801b00c2 0x26e4ba812880f7 0x1ee53882c700f5 0x1e7409480b3039d) (w 0x1ec14c80610136 0x6c02c84b514e2 0x1ee0d7864480c3 0x6c02c84b500f1)) (q (w 0x6e538806100f6 0xbb4032c06501dd 0x6c55a806114da 0x29b203cc059096a) (w 0x2ad402c84b500ca 0x1f40f3401b8036 0x1842c681a902be 0x29b400d807914e2))))) (q (q (q (q (w 0x6c037807880c3 0xaec0af401b80c2 0x103c52d406194da 0xbb45388a6d00c2) (w 0xbb40378a6d0576 0x169a030ca6d0576 0x17c09040658756 0x6c027875480bf)) (q (w 0x16425a806101de 0xffc17e89a08037 0x324017404f8956 0x12b42fb4061882a) (w 0xb14293406f8bf6 0x1f943e5852680f3 0x3e404881c7040e 0x69c24484c7007a))) (q (q (w 0x1c0ab84230586 0x1ec1fc862080f7 0x1ee12980610432 0x94c03d8a1b094d) (w 0x8e16a802280f7 0x1ec03ec0c7005d 0x129c04887ca80f7 0x122407c8527148e)) (q (w 0xbb403e8061000e 0x674047406184a6 0x149c253847f0956 0x1f410c80610756) (w 0x129a030c25305da 0x67407585270126 0x2ec017408f87f6 0x13c1f980eb0a4e)))) (q (q (q (w 0x1f403084ab011e 0xa4c12982ed00f6 0x66a027c2530446 0x5bc44440618b2a) (w 0x1ffc318407b84fe 0x91c068407d831a 0x22a43f38126811f 0x64332810301fe)) (q (w 0x1994063866c8123 0x6433580910246 0x4fc03f408f811e 0x23c0688023099e) (w 0x1af2048c43b011f 0x23c0688091039a 0x133c03f408f8032 0x23c08f806301a2))) (q (q (w 0x47c03180d1027e 0x13944fa408f811e 0x27b450e8091951a 0x185a049c101132a) (w 0x4dc30e409b826e 0x35e26f86628167 0x10ec3e340db93ea 0x582077c13f00fe)) (q (w 0xaec13b8091146a 0x1fc08080930142 0x1fc08082bb05da 0x13c12e409181de) (w 0x24609f8090809f 0x280c15a80d713bd 0x27b41cb409381b6 0x1fc3ac88db0126)))))) (q (q (q (q (w 0x20da048c13f0122 0x286111815d10fa 0x9e01480271099 0x18aa010c021158d) (w 0x35e3058029825e 0x3be04a81b91411 0x1f642981b900f9 0x4765158a090291)) (q (w 0x26407789e710b5 0x243a094c00d012a 0x88c12d825f00fa 0x1d041f1851080fb) (w 0x4a412f807d0a2e 0xa2094c2230012 0x182c03386bf020e 0x29fc16085370d9a))) (q (q (w 0x7a41548a2305ca 0x1b1c34c8a2b02fa 0x5c1e184330822 0x134047874107c6) (w 0x63413080a10122 0x384111825f04b6 0x41c293402980fa 0x19c4140838306ca)) (q (w 0x1f409482c30582 0x118c11f800b004e 0x88c12f825b031a 0x10f41118658804f) (w 0x5dc00580271336 0x118c11f825f031a 0x18aa013c22304b6 0x1b34305806791be)))) (q (w 0x10dc16186bf0d32 0x22c07c81030216 0x9c0a3851113b2 0x1f409480a10122) (w 0x216c1aa825f031a 0xa4231823f08da 0x13c22304b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,133605294268622),(5,98967590600839),(7,98967590600843),(8,981883686357368922),(9,657604719695413264),(10,86871888756801),(11,11677450286),(12,10603716638),(13,16242131067),(14,126455515504777),(16,133602944868487),(17,12885418031),(18,132501755625537),(19,1094475326443143246),(20,1094499516302934094),(21,38689795678260987381022734),(23,214),(25,98966516703378),(26,16241320050),(27,1139544311555596466),(28,1089987120515678387),(31,126458267287752),(36,7932964743439480750231),(38,1572993),(39,1121497474567397542),(40,38690127778219802952712240),(41,38690127764690310426771470),(42,563016481592819772),(44,1982578),(47,12322780866295170981919),(48,1697927436451102782),(49,12886196287),(50,1139530565378359386),(51,4178567605187870204954915516194845),(55,1135040157205880856),(57,139100167594141),(60,1139516271525871768),(61,1121529913381675177),(62,133602944958614),(63,136352395354240),(64,11275460745),(69,133603280740491),(70,132506587947208),(72,12953509966),(73,76171477090077542884638849),(74,100616723685523),(77,1080949679992283153),(79,1053945678844510380),(80,16309428407),(82,56826155056903920744022156),(83,8966135551000600608946),(87,133056410869917),(88,10671595655),(89,1134992876326035473),(96,64986515114354248252702858),(101,38690127764696908033409050),(103,1135043456143466526),(104,1491007),(105,1932103070121582618),(106,119861197521097),(107,927828395126538305),(109,9298276004824792498305),(114,86441110967258649601458198),(115,12765696388194831515674),(116,614090802156015483349516877968),(117,1638557),(118,1053925882802479133),(119,100616925012115),(122,120407194837134),(125,105565331505198),(128,138555110064257),(134,139104932503722),(135,183623744045070),(136,1661898639432138814),(141,183623744045126),(142,8965964397168236249222),(144,1504245711217672206),(148,16308953235),(159,16711688375),(160,13577380161132188672017),(161,1378131176279400466),(162,316949526648266451926372466710),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,4505254168279410255556399132841752717999538210),(168,92918531571846),(169,95117554827398),(170,99515601338502),(175,106115490021547),(178,1860057023036440638),(179,10846928735012546469894),(180,194620672491619),(186,316949526648509678743655530546),(188,1945625415956480062),(189,96218744242310),(190,12416622762),(191,316946806048663480548278452238),(193,127008022913177),(195,113652604392413826535792681),(200,127004197077022),(202,118209245339783),(203,38690238458686994794774590),(205,1891582220428034110),(207,106115288719488),(208,38690127697123120131727374),(209,1873567821918552126),(214,8965946382771337650327),(216,1053937981860438154),(217,86871888822416),(218,930969599633477189230731780152),(223,1053947876390813727),(225,65893578386921247397347481),(226,1927611017446998078),(229,1909596618937516094),(230,968374536943951935),(234,711652313672458256),(235,16241320039),(236,4612217505313006092350),(237,10603716663),(239,38689869460746876463071270),(243,9335133471323092009132),(246,316949526648509678744729436222),(247,810733155346727048),(249,788217356233089114),(251,517249969382001811664715306640063750012962),(253,864778000276848779),(254,109961766985758),(255,106115490013355),(263,36876702132791713634910270),(267,282280554021248159845097685010),(269,127008023150802),(270,14429634705),(274,4612217505313005748272),(282,103916131229862),(288,864770297587556381),(290,968374537145278527),(307,126458267287697),(316,1139516820879147176),(326,864778550032515136),(327,316950433490457350056304271422),(328,833262149740863630),(341,136903493427381),(344,864770297587556377),(356,1053939631262097546),(357,106114617548957),(368,136905305546959),(373,8486331036855090684078),(381,14942313105852063088706),(385,76171514195240371220742273),(387,16711868623),(390,85772108693569),(391,118208171483271),(393,7600842272124739649670),(401,139104463020233),(415,1080951332146298992),(416,1103487474507022492),(417,1736849),(418,7084369478404239851583),(428,16309248215),(429,9298280542513844043920),(431,8080642276072948490394),(434,8966135553199758000274),(435,5608467799828595220511),(445,8966104026349407781003),(450,1053962723153666195),(455,1134992876326084625),(461,118208171556999),(466,14698479773),(472,4746623651377128762809836527665182),(473,7932816107058248556573),(477,869298644347723830),(478,100616656593031),(481,15705358563),(483,10671497355),(484,132504104665233),(485,2535600816102142132265419658395682),(487,14430126281),(490,136904701386921),(494,8486322008206566809616),(495,128108608544978),(506,12953395353),(512,118209782210623),(559,927827845304074318),(562,134156727763127),(563,1053928081825734681),(564,119861130453138),(577,968389382095683719),(580,1139511322314227851),(594,1094498966547374234),(596,1121530463741853896),(607,1135043461848162479),(619,1094501717742641364),(630,14315123789751604543522),(631,9298028306845622304814),(632,12148097178),(633,1053937981860438159),(634,15089887040847405711394),(635,16711688361),(637,3514655),(638,3547439),(641,10671472779),(643,1094495120404078731),(646,3187043),(649,3285287),(651,133605830647955),(659,105563720745112),(661,1761487),(663,3547447),(664,3350845),(665,711649014735487006),(671,138553096478876),(673,15052993570294320398402),(677,3481935),(678,3514703),(681,3416411),(685,76473524032500067822960779),(686,120410617757835),(692,3449191),(693,981870490875461722),(697,3416427),(698,3481963),(705,968372336846889098),(706,968361341193633816),(708,3449203),(711,702641815480746012),(713,716157562165182492),(714,3449209),(715,118209782210714),(716,8966085994358712189062),(717,1116972981198831736),(718,1053922586415644778),(723,981890282487513178),(724,1134993977985957953),(729,810742502202212376),(731,824252750724554905),(750,1135012667535384605),(768,2072817),(769,1116980129165262968),(783,1053941280395296874),(784,98968060395688),(785,599232500292500697545736077446),(792,98967590625448),(806,927821796849270862),(809,981864992377716826),(812,133605831073970),(813,8633877962898730598543),(815,8966171562752638926986),(816,1053940181017772170),(817,1135006073687965820),(819,7933027788885521981578),(826,927825091357057055),(902,1612353544764842051),(903,13208413754460270772294),(906,927840490828922958),(907,134156727500975),(911,118208171548814),(912,3481959),(915,84672194363526),(916,100617260548135),(917,2596457951153752811170851262685210),(919,136353804632183),(920,136354878374007),(923,846778446919319706),(928,1859759),(930,118208171557017),(931,87421510426678),(932,133605361377430),(933,113811198828698),(935,968361341327933576),(936,1116998273120706712),(940,132504104657065),(941,3449143),(942,86322065752154),(944,1134987379708313724),(945,864771402066083904),(947,1736911),(948,2072783),(949,2072776),(953,105558351282222),(956,109412398870107956041179215),(957,1139542660073562287),(958,16645005501),(960,819735405792378934),(963,3416445),(964,13892837515),(965,869298644347723900),(968,1116992773750186014),(969,96217939001483),(970,139102852218970),(971,96217939001489),(975,139101174382762),(976,139101174382746),(980,136902151110825),(982,87421577379930),(988,1139547611231699122),(989,118210990121095),(993,1121502420356202632),(999,7342836464707931695615793362001999),(1000,106115221364872),(1002,968361341529292865),(1003,1135012669683630111),(1005,1135044011536949432),(1012,1035923583082487942),(1016,14698143894),(1018,94018915745931),(1019,14429708435),(1022,9150454358654328406168),(1023,12416622746),(1026,9298275992726473170974),(1036,108203214751035348977377327),(1038,120410953302163),(1039,1794255),(1042,1711436585461702716),(1046,864786796167815192),(1048,14430126287),(1052,1094495120404332698),(1054,1794248),(1059,139104530219189),(1061,87421510361227),(1062,133602945056918),(1064,14429708423),(1065,133602945089690),(1066,1080950782457741424),(1069,133605831098551),(1072,120409141166239),(1073,13356005721448725102666),(1077,702645106834079761),(1078,1134993977985957913),(1081,134156727894199),(1082,10671595662),(1084,1094503914349478027),(1086,133605831123122),(1092,133603012305062),(1093,14430126215),(1094,1035946125889749192),(1097,8486331036855090659496),(1104,851281495180124296),(1113,120408470012063),(1118,810742502202146832),(1120,1116971880478384153),(1127,12952510513),(1131,12953550905),(1133,16174817453),(1138,118211594150041),(1141,1089990971021230278),(1146,139101174317210),(1149,1089971176791556242),(1158,133055538454729),(1159,133603280740506),(1160,1089974476131958954),(1161,138555177189577),(1172,116009685147786),(1179,869296444452053046),(1180,864791194617643062),(1181,106115020226717),(1182,819742553758810166),(1183,106114684625049),(1184,106115490029721),(1185,106115020071065),(1186,106115221594269),(1187,7121294492848293650486),(1188,869298644146520118),(1195,8929093426470473384082),(1203,126035018231867061119369266),(1206,963870386017198219),(1209,1695901),(1213,927828394320977935),(1214,16242073755),(1221,120407194804371),(1224,810742502202261534),(1228,9335169527061367193780),(1229,1094503914685259949),(1237,100615985512601),(1241,9298248963432396005392),(1242,1139547611231781052),(1245,106115489980561),(1248,8892199937224012447774),(1249,9187347845151808798750),(1255,7121262966551994310710),(1256,954860439459954856),(1257,716156463526002742),(1258,87421443252359),(1259,1094498966681591986),(1260,810742502202335366),(1267,124806113878154),(1268,1099011915244781735),(1282,7464236255727811446923160220729378),(1286,12953510069),(1287,9298276039463032791223),(1289,623996742166819333808791634089),(1290,824252750724522122),(1301,133603280740522),(1304,133603012305031),(1305,828762948294205575),(1310,12953313437),(1311,1286289),(1313,1657386792259166225),(1315,2072721),(1316,136902151209141),(1320,1794193),(1326,8634098644228005576842),(1328,1974429),(1329,138554170359931),(1332,9298023803246062305434),(1333,138554707361915),(1336,133056612221051),(1340,1116992773615968284),(1341,73450287285873046319087750),(1342,986401578494771278),(1348,810742502202245148),(1349,1117019162029252638),(1352,93698355485970993640685590),(1355,1089971175985963038),(1358,1117021365079072888),(1361,1135035759562022942),(1363,1135026962529476624),(1364,76171292622640105196544178),(1366,12953428113),(1369,1035927980054863896),(1371,1139516820677820584),(1384,130304208887976),(1388,120407194738827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x40c35f80670d99 0x117c53e860b0586 0x1dcc515814713b2 0x7240ee81710876) (w 0xd54236823f004e 0x634014885b08c6 0x24412f825b00fa 0x1a62013c1290446)) (q (w 0xa604882c101ae 0x224c50782810a4d 0x10ec21984370786 0x88c16081570052) (w 0x29ea014c0910586 0x40c08380c3018e 0xb0c1608a690052 0x4a4111809102b6))) (q (q (w 0x1c5c4f487e88053 0x19e0ac8243046a 0x23e0a487f510a5 0x41c53d40d790a6) (w 0x30c06380d70206 0x35e01381290446 0xd9407e812f0b1d 0x2443b18533029a)) (q (w 0x172a0a3c1290446 0x1a643158135148e 0xb441b283c30866 0x2440a380f90216) (w 0x35c01380290252 0x7ea0a3c22300ce 0x51c05d80d70122 0xd9c299415d804e)))) (q (q (q (w 0x51c05d815d0ec6 0x35c01381290122 0xf0c32c843c828f 0x214c0a488790356) (w 0x88c0508129028e 0x222413e86748143 0x1a6438a862b02de 0x24403380a1086e)) (q (w 0x35c01380290446 0x19e07e85268053 0x10dc1e1865f06ca 0x88c04886bd0866) (w 0x1af2050c0070252 0x32405081478876 0x9c06b8029016e 0x47406481468053))) (q (q (w 0x28601380290116 0x55c4f3887d014d 0x29e515808b0446 0x1d4414a89e713ad) (w 0x27c219871481af 0xf0c07e8364828f 0x4a411184370a4e 0x1af406180c9016e)) (q (w 0x35c13a81471336 0x2dc06480a1014e 0x22c515811d1462 0x88c0138029121e) (w 0x26ac2f940278122 0xa609781390c6a 0x962048c10706bd 0x5b413f804f809e))))) (q (q (q (q (w 0x29c41cf8a6a8143 0x9d413980d6814f 0x28ac045815904e2 0x6b412d4129814e) (w 0x29c515809f0252 0x42c014412982b6 0x28c430a8363029a 0x1a84531887308ca)) (q (w 0xafc121823b057a 0xa60538129056a 0xb441ae80f50199 0x119a066c0a714c6) (w 0x9f42f980cd058a 0x6e430f816f1112 0x1c053829b00fa 0x298a094c6a1001a))) (q (q (w 0x29c1e18463098a 0x9fc01880de828f 0x1df408c83a5019a 0x118c0a38341098a) (w 0x29c03e81290786 0x6e427980290c3e 0xa6c330800d000e 0xf0c03d877c8063)) (q (w 0x29c018846510b6 0xc601481b90c3e 0xc415d813f1425 0xa405381b90c3e) (w 0x1a8415d8aa88063 0x167431a8a31025e 0x42c08481070c2a 0x29c018885301fa)))) (q (q (q (w 0x3b613e80ec80f7 0x16741b281030091 0x96c0b780950786 0x18540768a311112) (w 0xb0c16286a10c3e 0x214c03d8a630576 0xc601480a70062 0x1674161810b14c5)) (q (w 0x96c0b580950c3e 0xa40538a311112 0x298a024c29b0062 0x42c08180f90ab6) (w 0x1d0428b407b814e 0x6f430f40ed814e 0x840b8829103c6 0x12403d80ed0b3a))) (q (q (w 0xc401480a70536 0x1a8409985f28093 0x285413b827d0c6a 0x6940d581ad0c3e) (w 0xc4024807d10a6 0x1b4a018c029014e 0x69430f816b0182 0xc4515808b0052)) (q (w 0x291c5314049814e 0x4d430a85d301fa 0x298a03dc6a1025e 0x57c03d40c181fa) (w 0xa40188a2b121e 0x1fc14a407b814e 0x41c53189b50b6e 0xa4264807b0c6a)))))) (q (q (q (q (q (w 0x27c0dd8157121e 0x29c0188a2b0092 0x28c408e825a8053 0x29c018808b0052) (w 0xc6045811c8053 0x5cc04a80ef0361 0x24a442d83c3029a 0x141c36d4049814e)) (q (w 0xc414d848914c6 0x12bc0b78049014e 0x28c412d88890052 0x2284066407b814e) (w 0x10c0dc800d05a2 0xbc4252885b003a 0x6ac03d82eb0786 0xc414d88890092))) (q (q (w 0x1314053825b1462 0xc403d83c308c6 0x760538a3104b6 0x63c09a80870b9d) (w 0xb0c007869d0316 0x298c31782bf0576 0x1eb40858041007a 0xc4024801d10a6)) (q (w 0x29c518888904b6 0x169a007c029096e 0x1d8a00eca630576 0x14cc2c782bb025e) (w 0x1d7400e810b0ec2 0xaec293401d8f5a 0xf601484af0db6 0x30c01e82c50181)))) (q (q (q (w 0x25400e80c9016e 0x12dc0538a2b10a6 0x12fa00ec029095e 0x1c0d8866304fe) (w 0xa425786da807b 0x1d040d840418192 0x29c003815b006e 0xd9403f80668093)) (q (w 0x1c26481b10e82 0x30c05b80a70012 0x1d42033c01d0192 0x2dc007806702be) (w 0x7414d80410092 0x28456889b480cf 0xa6c020804900ce 0x1e2020c01d014e))) (q (q (w 0x6e401e80498576 0x30c020890f0ffe 0xa425780a7016e 0xc201ec01d001e) (w 0x106053803d0092 0xa6c02080bd011d 0x8ec0dc863104fa 0x29c00e803d0062)) (q (w 0x3342ae4041801e 0x2f450a80430096 0x298c05380310372 0x1240998aa28093) (w 0x10413b85fb0d52 0x8ec0dc863104fa 0x29c00e803d0062 0x760078029095e))))) (q (q (q (q (w 0x67c30e85dd1545 0x132453180fd020e 0x1f40078029095e 0xa52018c0a7003a) (w 0x216a01ec8470f72 0x42c0848a5d072a 0x29c00e884d00fa 0x5f416180108083)) (q (w 0xf0c01b40119456 0x6340d281730c62 0x3c053801d109a 0x10403240378062) (w 0x57c01484b70062 0x11c01b81b102b6 0x12dc02080110536 0x3c426818d0052))) (q (q (w 0xc4053801d00fa 0x16dc03f803c806f 0x3fc0088a5d0f72 0xc401b81070206) (w 0x74426807d031a 0x132401484b7001e 0x904313400f814e 0x174a008c0150c0e)) (q (w 0x18d409a8015948e 0x4ec00a401d80e6 0x56350801d0c2a 0xe7c00a84b70f29) (w 0x57c100877a802b 0xbbc15180470592 0x5600a82bb0f3e 0xa0c04f89bb0365)))) (q (q (q (w 0x57c0db80fd020e 0xbb417782a30542 0x7e4257861e803b 0x1e5a014c1c909de) (w 0x2a8c2e98031820e 0xa1c2f9812b026e 0xad453186150c3e 0x176a01bc2b9056e)) (q (w 0x17ec09b886d0062 0xdc257861d0f16 0xad4531802905e2 0x1982014c2b9056e) (w 0xde083803195b2 0x17ec09b886d0bb6 0xf615c861d0f16 0x4dc55180370ba5))) (q (q (w 0x187c14385f30256 0x298c01e84af0c2a 0xae415b82b5002a 0xa9c32d8124806f) (w 0x4b4551803d820e 0x185430f82090ba6 0x18f2020c01514c6 0x8242ed812d007a)) (q (w 0x104257861d0cc6 0xae4014803705e2 0x5453182b5056e 0x7600a8a63003a) (w 0x176c08381f30061 0x4e409d863d0bf6 0x542014c389025e 0x1d4021801f070a))))))) (q (q (q (q (q (q (w 0xc607a812309e6 0x4d401bca3f0bb5 0xa9c33180311546 0x187407e82bd0582) (w 0x5453186a90052 0xe845314029803a 0x2b642ce4031802a 0x17cc2e9898b13aa)) (q (w 0x4bc09c813b1546 0x12bc35080310c2a 0x7400a8a630052 0x167425787608053) (w 0xf608185928063 0x65a020c3030099 0x24c0264047891a 0x12e270828e8093))) (q (q (w 0x1caa028c4e500a1 0x641d84065896e 0x106020810080cf 0x192023c4df008d) (w 0xa4151406589c2 0x1f5c25781be80e7 0x2184551807301fa 0x5400e802914c6)) (q (w 0x1eb425b859c802b 0x250c0af401d81fe 0x3e111800e8053 0x1fc46d87590091) (w 0x12646d875904f2 0x292039c0db00fd 0x2adc039403b8076 0x1e6080807e80e7)))) (q (q (q (w 0xbbc51581c11332 0x283402482b702be 0xbb415d807880f7 0x283403d807304ee) (w 0x344024c13f0092 0x1aa203cc06300e7 0x14a03dc69d0962 0x6d431d4053864a)) (q (w 0x22e030807f8c66 0x23e31784b10c79 0x298c00d87690009 0x25651f85268127) (w 0x2a2a052c0050c59 0x1205bc2e1086e 0x18b405b80bd86b2 0x149c0c1862c816f))) (q (q (w 0x19a060c0eb0092 0x15cc21b862b0f9e 0x138402581a308da 0x10c42158637016e) (w 0x18bc0fe80190322 0x30e3b5863d107a 0x18ac033844f0ef1 0x10dc31a84e10c5e)) (q (w 0x18d402581a30ae6 0x18e441e81fd0032 0x138406080c3152e 0x10c43b5863d0c6e) (w 0x10b44bd40678856 0x79410080170342 0xbbc15480548183 0x302061c63b0032))))) (q (q (q (q (w 0x7f400c80c3041a 0x33c31e80670c66 0x30631286390ed6 0x149c060808b0c6d) (w 0x3ac00c85df04d2 0x19c31981d703fa 0x1dac40280cf0c76 0x189a045c6250c72)) (q (w 0xaa4157849d11ae 0xfac0b280550b22 0x3060eb86390032 0x30e4a089c105dd) (w 0xad44e0893f1321 0x152061c8db0186 0x30c066c627055e 0x6404580c10c6e))) (q (q (w 0x3ac2fe863d03fa 0x33c31d80670c66 0x22e31c876b100a 0x18ec04580490199) (w 0x17f43b5863d0032 0x12a2045c63901d6 0x10cc01f40c188da 0x12a061c0670c5a)) (q (w 0x18dc06186350182 0x1dac31e81fd0032 0x22c033863303ae 0x19c046862c8117) (w 0x292045c08b011b 0x12c31a80a58866 0x18dc0fe883d08da 0x2dc00c876b0c7a)))) (q (q (q (w 0x762060c08b011a 0x18d4254863b07d6 0x30400c80670c66 0x2dc3b5863d0c6e) (w 0x20f4052808b011a 0xe7c06a40198116 0x19e3b4802f0ed6 0xbc47583190ed5)) (q (w 0xe9c0de81c1136a 0xc94087408d873e 0x37411e80d8814b 0x174c0968614816f) (w 0xbbc04687fc8183 0x236024815b059a 0x184a061c9cf0b89 0x33630b861b041e))) (q (q (w 0x111a067c8390009 0x201403f40d58222 0x36e007801a80ff 0x3e219800f014d) (w 0xd9404e809900f9 0x17ea03ec22310b6 0x4204cc5ef0962 0x149c05d809d843a)) (q (w 0x9b40fb40bb8092 0x8b40a740dd84d6 0x12740da83ef0796 0x11bc256848d09ca) (w 0x8c415940ed883a 0xbec29880ed01ba 0x162420e841b0a86 0x66c02a80470b3e)))))) (q (q (q (q (q (w 0x18242ff861102ca 0x11bc246804b09ca 0x86c30640dd895a 0x158c0b481ed06aa) (w 0x10741e584f506d6 0x184402a80470462 0x12c27286090bfe 0x624256846f091a)) (q (w 0x1234272849f0936 0x18423784ad041e 0x1234272843f019a 0x186256861b08de) (w 0xb8c066c2e90c0d 0x1274223826103ca 0x3b615484e507da 0x290c13081e50199))) (q (q (w 0x5a41f581b5088e 0x16ec0c384ed0a1a 0x17fc30883af14a2 0x5d40f6822d09ca) (w 0x3b406e836b06da 0x15e42c882a9083a 0x1840b28055008e 0x123425c84e50096)) (q (w 0x11e30d846f095a 0x18606280bf0b35 0x1d24030810506f5 0xbc24a80350922) (w 0x336002802e80c3 0x1cc421b8495006a 0x124431d824700c2 0x1861e7888c806b)))) (q (q (q (w 0x34403c81cd005d 0x1e4200866c81bb 0x1cc06e802301f6 0x4f405685f880f3) (w 0x1c4035859b0246 0x3761628a2a815b 0x57a076c1111409 0xac431340ef9492)) (q (w 0xee01d812481eb 0x179a07dc1350b71 0xfa082c2d300e6 0x4462158349069a) (w 0x12403181cd1059 0x140a082c1050bca 0x1614091411d80d6 0x3cc3ea411d823a))) (q (q (w 0x4762f3811d0253 0x161409181290bcd 0xa9c3ad8a908253 0x2acc0b181d30a3a) (w 0x16209fc5e50be2 0x51e24a80cf819e 0x23ec41c84310125 0x101c21885f2829f)) (q (w 0x15e40e8810f0282 0x7140b284fd0a9a 0x4fc0a3814f02f2 0x2a406385eb0bca) (w 0x15c022806d0086 0x13408281250246 0x179c08e85e303d2 0x16e400681110bea))))) (q (q (q (q (w 0x1b609481031096 0x177c2f38a3f01f5 0x1b6036852700da 0x17cc1f584310be1) (w 0x3ee2728225088e 0xfac02d81eb02fd 0x17c42f585e302c6 0x4142188433086a)) (q (w 0x139403680490bca 0x21aa02dc1110bea 0x894087c5fb0756 0x17942fc8491020a) (w 0x7ac2f9806d0092 0x17e402d81110bea 0xfac0ec810e823b 0x47400b84390be2))) (q (q (w 0x124408281110bea 0x17cc03680490bca 0x3ea02dc5f900b6 0x1642bc8055119e) (w 0x26400285fb02ca 0xd3c1a5883d0ed6 0x4442fa84e5020a 0x1b402485e50922)) (q (w 0x178c0f580508133 0x17cc21885f1086a 0x164037846f0096 0x20c207dc5fb0bea) (w 0x28f400283af06e2 0x41408880fb06b2 0x177c02485e50922 0x17e404c85b900b6)))) (q (q (q (w 0x1dec0f3405b80da 0x16c15d808d0ffa 0x16e03680490222 0x13dc046810d156d) (w 0x1b4046c2bb01de 0x2ab42d9409980b6 0x2f43ed835b050a 0x1b408884f705c2)) (q (w 0xd4a02dc09900b6 0x3a2036c35b0646 0x7c03b40998092 0x124091812512da) (w 0x3a6215803e803f 0x3be1a4802f069a 0xd6c3ed8aad0081 0x13401782e1017a))) (q (q (w 0x10603380ef0202 0x162026c2330c41 0x11ac02c40cd819a 0x1b9454e805281df) (w 0x180a029c0410df2 0x12434940fb80e2 0x1b62080c1db00c6 0xb4c3498221048a)) (q (w 0x1ac2cd80730d4e 0x2b2039c10100e2 0x1a9c03485d901f6 0xd41c2805280d3) (w 0x166c03480490d26 0x1d4038806b0d96 0x1cc21a8057023e 0xd2c528800480a7)))))))) (q (q (q (q (q (q (q (w 0x352034c02f0022 0x4d42ef40718082 0xba039c1d5027a 0x31449e40ad8e3e) (w 0xd43c88125024e 0xd0a06ac0490e5e 0xd7402c40fb8556 0x41623180588203)) (q (w 0x162086c44d06d1 0x104261410f88ee 0x4a602084c0823b 0x51209fc22300b1) (w 0x1040b241418082 0x51e0208178828b 0x68a0a7c0410335 0x1040e241578082))) (q (q (w 0x58602081ca82bb 0x24320b2c44d1225 0x11344ab4169889a 0x5be226897c82d7) (w 0x7b20b8c04103bd 0x1c5c02c41738082 0x5de22689b282eb 0x1620bcca3100b1)) (q (w 0x1d2402c417d9456 0x60e226835a82ff 0x1620c3c44d0c45 0x166402c4005800a) (w 0x62e26b80588313 0x2442065c0410195 0x104015418d889a 0x9e01380588057)))) (q (q (q (w 0x23ea06bc0d700b1 0x113400d418f889a 0x29e22680a68037 0x162037c44d00dd) (w 0x113404540218042 0x37606e80588117 0x1fa076c04101d9 0x113401c40418082)) (q (w 0x1f603e80588073 0x16203fc44d015d 0x113403640af817a 0x166034805880db) (w 0x23d415d81ff0f41 0x294048865280d3 0x5740a0854d0426 0x1244134859d0c9a))) (q (q (w 0x2a42c287810062 0x1d402980d10fee 0x494091805700d6 0x1a421a8049032a) (w 0x1e5c0c180ae8063 0x1d2c21780690062 0x1e4069815c8063 0x1a60af818c80a7)) (q (w 0x24f4070849500a5 0x167400e87ad0092 0x40c21d864d086a 0x1ae01880ff032a) (w 0x4143b0846d00c9 0xcfc0bd814b0f3e 0x10ec326806b085e 0x40c3d6814d0b3a))))) (q (q (q (q (w 0x10d401880e101fe 0xd40ab4031832a 0xb44073810f0aa6 0x24f41a282a106aa) (w 0x47c0c480ef020a 0x7407980e10062 0x16743d6864d064a 0x5ec0a6843b086a)) (q (w 0x54c0a881550296 0x7607f8103032a 0xf414683b3030d 0xc400e81070876) (w 0x10e40ca80ff0206 0x1fdc0ca8727003b 0x58200ec01d0f26 0x24dc06f40318aea))) (q (q (w 0xbba032c203010a 0xddc03282f10776 0x2522032c34f05fe 0x1a12035c2ef0f52) (w 0x1a540688055015e 0x1a4c17782a900ce 0x3b2035c34b00d6 0x12c41b5808301aa)) (q (w 0x1a043218687075e 0x47c033869501a2 0x8ac106868f03ca 0x2944349806b139e) (w 0x1ae03589cf01f6 0x171409b80ad0bc9 0x1d1a03ac60500d6 0xa0c01780b503de)))) (q (q (q (w 0x1d41fa80810fa2 0x1ac2e281370bca 0x1942e2406b8c0a 0x181409585e5025a) (w 0xba032c06b0c4a 0x29441d7837111ca 0x4bc31281390bca 0x19fc09d85c500ce)) (q (w 0x28fc032c60500ca 0x105c192802a80d7 0xc7c3a7802e8057 0x1ac032893901d6) (w 0x1a2c218868c80eb 0x1740f580510056 0x24dc34982cb0cca 0x1a1c06f87c30962))) (q (q (w 0x1a3c1a983a1063e 0x194033869501a2 0x1a0c03585c500ea 0x1944b9806514c2) (w 0x14607887468057 0xac4e981130245 0x146032805100ca 0x46408980290549)) (q (w 0x19402889390056 0x594075402980d6 0xe844b980cc8057 0xae03380650056) (w 0x4cc09880c30cfd 0x7a028c0290bca 0x45c02a81f9000a 0x19fc3fe82a9128e)))))) (q (q (q (q (q (w 0x3ac1d0813d068e 0xac51f86930b8a 0x1a5406880510c4a 0xa42f2806500ce) (w 0x1540028684803f 0x4f433f82ef0552 0xe841a3834f0b8a 0x19c34a80d101d6)) (q (w 0x1a4c01485e500ca 0x1ea44a3402b803e 0x171409e867f05de 0xa42f28065147e) (w 0x1a1200fc01f0056 0x19407583a102d2 0x14651f85c48057 0x8fc119802b02e9))) (q (q (w 0x274400f8065128a 0x56c0ac80650752 0x4f4028402b803e 0x19401580518cfe) (w 0x192015c0290bca 0x24ec01485e500a2 0x7e00f80650056 0x4a014c3a10009)) (q (w 0x8bc10b402b8276 0x146124824d0112 0xeac08f8a470365 0x1dac0b4802e80cb) (w 0x1e1c0ab4067873e 0x152c0b0406b904a 0x206086800480eb 0x56c13a8a33009d)))) (q (q (q (w 0xbcc03a805e809f 0xf2434b407585ea 0x21638f86ac8107 0x2142f482630105) (w 0x15c02e86290b92 0x98417a812100be 0x58c1ed856d0a9a 0x125c17982f90cd2)) (q (w 0x1aaa02bc42b0d62 0x84c1248057085a 0x1c842978161002a 0xb640b183db0ade) (w 0x125c214842f0cd2 0xbe4179842b0d62 0xbe4179881880af 0xbd4179811a80bb))) (q (q (w 0x141d1818a80bf 0x1ac424b805c8107 0x15a443186b30862 0xbd42a385490ae6) (w 0x21602b86b505f2 0x125c43184af0061 0x10dc21986b10d66 0x1ad416c82f905ea)) (q (w 0x46c355403180ae 0xbd417980850062 0x5842a5811a8063 0x24a02bc2f505e6) (w 0x1743588431073e 0x15242b482d900ae 0x20c358405f80be 0xccc02f8497092a))))) (q (q (q (q (w 0x93c054817e80bf 0x58400a80930426 0x5c42b787210a5e 0x1acc24b816300ba) (w 0x1aac21b84330d62 0xc435d802f00be 0x5633482d905e6 0x10d405340318876)) (q (w 0xc402b86aa80bb 0x17e1cf86ba80af 0x182041c4350029 0x17404180930202) (w 0x740ed8057002a 0x10e43568031002a 0x10e43584031802a 0x54018849700af))) (q (q (w 0x31c1d08058802b 0x12435681010702 0x12018c0150d02 0x1a0401380310666) (w 0x55a013c6ad002a 0x9c17b82f912ce 0x31c10e85c88063 0x1fc30480bb0276)) (q (w 0x1a0401380490d2e 0x1ae2030c6ad002a 0x10b435a870f0946 0x11b42b4870d07d2) (w 0xbcc0078173029e 0x12401182f705f2 0x18435880270926 0x3e00a86810cd2)))) (q (q (q (w 0x18a41ed80c70e51 0x53c03a82130ad2 0x8c17c82f30062 0x1ac401384930092) (w 0x54340866900c2 0x17a007c00f0d56 0x9c007801b095a 0x734356400f8d5a)) (q (w 0x1c340c281668047 0x417c82f307b6 0x15c00781c9002a 0x15a40a185250a26) (w 0xc40b9814f045e 0x5417b800305f2 0x1ac2000c00f004e 0xe013849300c2))) (q (q (w 0x124000802300c5 0xc00a8681001e 0x6013800f00ba 0xe02780a10c61) (w 0x3dc3ae84b10ec1 0x5b406b400f81f2 0x5e409f80c904be 0x36c0d480030036)) (q (w 0x104403e40038092 0x36c00d81490006 0xef413986308007 0x5240d481790006) (w 0x1ea001c01b01b6 0x6640438aa7026a 0x2c01081790326 0xaf4160808f001e))))))) (q (q (q (q (q (q (w 0xc0be80dd022a 0x3e407e80f70036 0x63a001c04901e6 0x41c2d4400b8216) (w 0x124354801b0006 0xe8405d4003895a 0x18f2007c01b023e 0xc256800f0b2e)) (q (w 0x25c01c83808007 0xc15384f1031e 0xe644458760801f 0x6c195800f0212) (w 0x2a007c4ad014e 0x6c007881d0006 0x5ac09986a88017 0x21b200ac06f095a))) (q (q (w 0x31431e801501fa 0xc2c3dd838300de 0x1d84445835705fe 0x207425680030016) (w 0xe3a001c01b001e 0x12b42ed801b0742 0x18f2005c01b14a2 0x6c256800b0fe2)) (q (w 0x31405f8760801f 0x6bc005863d001e 0xe25680a70006 0x2e03980f50bcd) (w 0x18f44368131006d 0x5603c8140801f 0x51a00dc0790289 0x1e40a7402180f2)))) (q (q (q (w 0x9e03c815c8047 0x15200bc079002d 0x1e4025403180f2 0x60008a04806f) (w 0x11a01cc0790195 0x1e4038404780f2 0x13e03c80e48097 0x14202ac07900d5)) (q (w 0x47c05d405180f2 0x176040846880af 0xea02fc04902d5 0xd2c008400d801a) (w 0x13e02780168077 0x48a011c5950045 0x41c45980618b06 0x52403082a680c7))) (q (q (w 0x2232030c30f0fee 0xe42ce83550862 0x1934258849500a6 0x1d841a5853f000a) (w 0x52403186530f3e 0x18407980e10fee 0x8240264039861e 0xe414c82ef05da)) (q (w 0x12400f8aad00c2 0x5a40754039878e 0x26c2ea404d8742 0x18605985da80a7) (w 0x17fc2dd81eb0001 0x10c41ee80508003 0x16fc45e85d30302 0x11d42398001026e))))) (q (q (q (q (w 0x15409483cd083a 0x167c2bc8269023a 0x12c4010852f0036 0xc4024801f0922) (w 0xad415b82a90ad6 0xae415d806100a6 0xe40e484990132 0x524031400180b6)) (q (w 0x33a00dc1070736 0x207c021804500be 0x1fdc08381250036 0xae401880608037) (w 0x54109829f0552 0x49405480030086 0x40c1898601000a 0x6c0e480070f12))) (q (q (w 0x12400f82690922 0xe6c03b8124800b 0x860e48666800f 0x31400981370079) (w 0x7240038021024e 0x4002842d0fee 0x600d803900b6 0xd4a002c8c10c35)) (q (w 0x234183853f01d2 0x6c01c805b000a 0x1cdc00640018002 0x25cc17680770086) (w 0x21d407982b90162 0x601c81c90002 0x164b9804d0051 0x1e0b280e900d9)))) (q (q (q (w 0x6000801d002d 0xd2c1a78439007d 0x17441f5804a801b 0xa4032807f0006) (w 0x175414285d90922 0x7940fc8201117a 0x4c415c82ef05da 0x25cc1658049003e)) (q (w 0x400681b300b6 0xc0118040802f 0xd4014807f0756 0x80413089c30c6e) (w 0x25cc16582ef05da 0x340d980170572 0x360008049003e 0x5e218843304cd))) (q (q (w 0x27a00dc34f0031 0x15410982a9155a 0x20f40078093002a 0x3400f80ab0ed6) (w 0x4ac30a804914f2 0x5c02d80010036 0x2ab4544400d947e 0x3ec1a5803f07aa)) (q (w 0x9a4006400f869e 0x12400f800f0c36 0x28fc1a7801b0256 0x2152006c00100b6) (w 0x451f800d06a2 0x3400281b2801b 0x11c30b40018002 0x10cc060400d8c3a)))))) (q (q (q (q (w 0x17642ed8177006e 0xc1c006812d0baa 0x125429f801906a6 0x12400f800500ce) (w 0xaa44a08068801f 0x17642ed80158062 0x18f200bc049025a 0x3400b863b002a)) (q (w 0x19c007881f000e 0x4440248001000a 0x3e29580ae800f 0x3c0338003000d) (w 0x294455681c2800f 0x28fc000800707ea 0x5bc4724007800e 0x3c00080070e8a))) (q (q (w 0x171c09b86068003 0x28fc0054007861a 0x3ac008400b8a4e 0x3e18f88510002) (w 0x4007802d0129 0x4005400f90a2 0x174241400b90a2 0x28c3b383a101d6)) (q (w 0x2c05c80d90012 0x2dc06c8033001e 0x3c004800b0172 0x4003805a8013) (w 0x2e05a821c800f 0xfc0548439009d 0x9c07184fb013a 0xd3c34c883d0d3a)))) (q (q (q (w 0x291c00186070696 0x189c02b801f092a 0xe0008a3f00b2 0x400180050021) (w 0x44b9803a8007 0xeac5238010801f 0xf7c25140158002 0xdd4097800d0952)) (q (w 0xd3c1a1808b06e2 0xc0578011004a 0x1400a800f0002 0x4f438f85b28007) (w 0x1dc0aa815102a6 0x1fdc3b1801d0026 0x3600480010006 0x1f52005c00b0005))) (q (w 0x1fdc3b1800b147e 0x3400480010006 0x2d40028006801b 0x34081884b0246) (w 0x2c01540078006 0x1d8c00287d50b1e 0x2400080070f12 0x1780030fee)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h43 h93 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u110 := (R (R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R u110 (R u104 (R u98 Z1942 98) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1217,(R Z2699 u114 114),Z3942⟩,⟨(R u104 Z386 104),Z1430,Z3004,Z4036⟩,⟨Z657,Z1746,Z3445,Z4164⟩,⟨Z970,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3830,Z970⟩⟩,⟨⟨(R u65 Z126 65),(R u93 Z1273 93),Z2788,Z3962⟩,⟨Z491,(R (R (R u93 Z1495 93) u95 95) u125 125),Z3096,Z4074⟩,⟨Z750,Z1852,Z3542,Z750⟩,⟨(R Z1044 u29 29),(R u112 (R u110 Z2359 110) 112),Z3874,(R Z1044 u29 29)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R (R Z2880 u40 40) u55 55),Z3982⟩,⟨Z554,(R u93 Z1534 93),(R Z3200 u46 46),Z4106⟩,⟨(R u18 (R u1 Z836 1) 18),(R u119 (R u104 Z1994 104) 119),Z3639,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),Z2525,Z3899,(R u82 Z1115 82)⟩⟩,⟨⟨Z328,Z1394,(R (R Z2959 u123 123) u125 125),Z4014⟩,⟨Z618,Z1611,(R u63 Z3266 63),Z4129⟩,⟨Z926,Z2106,Z3773,Z926⟩,⟨(R u119 Z1174 119),(R u119 Z2632 119),Z3921,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1225,(R Z2721 u55 55),Z3947⟩,⟨(R u1 Z420 1),Z1438,(R Z3016 u114 114),Z4042⟩,⟨(R u93 Z663 93),Z1780,Z3489,(R u93 Z663 93)⟩,⟨(R u18 Z985 18),Z2276,Z3837,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1285,(R u127 (R u119 Z2834 119) 127),Z3967⟩,⟨Z512,Z1500,(R (R Z3121 u108 108) u123 123),Z4078⟩,⟨(R (R Z776 u95 95) u111 111),Z1893,Z3574,(R (R Z776 u95 95) u111 111)⟩,⟨(R u93 Z1058 93),(R u112 (R u110 Z2368 110) 112),Z3879,(R u93 Z1058 93)⟩⟩,⟨⟨(R u65 Z238 65),Z1363,(R u119 (R u104 Z2891 104) 119),Z3988⟩,⟨Z558,Z1539,(R u63 Z3232 63),Z4111⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 (R u104 Z2045 104) 112),Z3683,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R u34 (R u18 Z2551 18) 34),Z3904,Z1129⟩⟩,⟨⟨Z334,Z1404,(R Z2963 u125 125),Z4020⟩,⟨Z631,(R (R Z1653 u80 80) u95 95),(R u63 Z3273 63),Z4143⟩,⟨Z941,(R Z2115 u97 97),Z3787,Z941⟩,⟨Z1191,Z2647,Z3926,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,(R u119 Z2739 119),Z3953⟩,⟨(R u65 Z437 65),Z1442,(R u63 Z3025 63),Z4047⟩,⟨(R u16 Z674 16),Z1792,Z3500,(R u16 Z674 16)⟩,⟨(R u82 Z1000 82),Z2302,Z3858,(R u82 Z1000 82)⟩⟩,⟨⟨Z187,(R u18 Z1299 18),(R u127 (R u119 Z2843 119) 127),Z3973⟩,⟨Z543,Z1519,(R u63 Z3127 63),Z4091⟩,⟨(R u16 Z782 16),(R (R Z1901 u97 97) u102 102),Z3604,(R u16 Z782 16)⟩,⟨Z1072,(R u63 Z2396 63),Z3883,Z1072⟩⟩,⟨⟨Z281,Z1369,Z2933,(R Z3996 u43 43)⟩,⟨Z565,Z1552,(R u63 Z3237 63),(R Z4118 u43 43)⟩,⟨(R u82 Z901 82),(R u112 (R u104 Z2057 104) 112),Z3733,(R u82 Z901 82)⟩,⟨(R Z1153 u55 55),Z2604,Z3912,(R Z1153 u55 55)⟩⟩,⟨⟨Z343,Z1421,Z2969,Z4026⟩,⟨Z646,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3325,Z4156⟩,⟨Z960,(R u110 (R u98 Z2148 98) 110),Z3801,Z960⟩,⟨Z1202,Z2678,Z3934,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u93 Z1262 93),Z2757,Z3958⟩,⟨(R u65 Z447 65),(R u93 Z1479 93),Z3071,Z4067⟩,⟨(R u110 Z716 110),(R u104 (R u98 Z1826 98) 104),Z3536,(R u110 Z716 110)⟩,⟨(R u82 Z1010 82),Z2320,Z3864,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1323 82),(R u127 (R u119 Z2850 119) 127),Z3978⟩,⟨Z547,(R u93 Z1529 93),Z3177,Z4099⟩,⟨(R u16 Z789 16),(R (R Z1983 u40 40) u55 55),Z3617,(R u16 Z789 16)⟩,⟨(R u82 Z1107 82),Z2499,Z3895,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,(R (R Z1389 u95 95) u123 123),Z2946,Z4008⟩,⟨(R (R Z613 u80 80) u108 108),(R u63 Z1571 63),(R u63 Z3243 63),(R Z4122 u43 43)⟩,⟨(R u82 Z907 82),Z2093,Z3739,(R u82 Z907 82)⟩,⟨(R u119 Z1159 119),(R Z2619 u55 55),Z3916,(R u119 Z1159 119)⟩⟩,⟨⟨Z352,Z1426,Z2994,Z4031⟩,⟨(R u93 Z652 93),(R u34 (R u1 Z1669 1) 34),Z3335,Z4160⟩,⟨Z964,(R u98 Z2163 98),Z3826,Z964⟩,⟨Z1213,Z2691,Z3938,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1222,Z2700,Z3943⟩,⟨(R u104 Z389 104),Z1432,Z3007,Z4038⟩,⟨(R u93 Z658 93),Z1752,Z3465,Z4165⟩,⟨(R u18 Z972 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3832,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u93 Z1274 93),Z2794,Z3963⟩,⟨Z498,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4075⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1860,Z3543,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R Z1048 u29 29),(R u110 Z2361 110),Z3875,(R Z1048 u29 29)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R Z2881 u55 55),Z3983⟩,⟨Z555,(R u93 Z1535 93),(R Z3201 u46 46),Z4108⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 Z1996 119),Z3641,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1119 82),(R (R Z2537 u97 97) u114 114),Z3900,(R u82 Z1119 82)⟩⟩,⟨⟨Z329,Z1400,(R (R Z2960 u123 123) u125 125),Z4016⟩,⟨Z622,Z1617,(R u63 Z3268 63),Z4130⟩,⟨Z935,Z2109,Z3774,Z935⟩,⟨(R Z1176 u95 95),(R u119 Z2633 119),Z3922,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1226,(R Z2722 u55 55),Z3949⟩,⟨(R u1 Z423 1),Z1439,(R Z3017 u114 114),Z4044⟩,⟨(R u93 Z664 93),Z1781,Z3493,(R u93 Z664 93)⟩,⟨(R u82 Z997 82),(R Z2297 u46 46),Z3839,(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1288,(R u127 (R u119 Z2837 119) 127),Z3969⟩,⟨Z518,Z1513,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4079⟩,⟨(R u16 Z778 16),Z1898,Z3575,(R u16 Z778 16)⟩,⟨(R u93 Z1063 93),(R u112 (R u110 Z2371 110) 112),Z3880,(R u93 Z1063 93)⟩⟩,⟨⟨(R u65 Z239 65),Z1364,(R u119 (R u104 Z2895 104) 119),Z3993⟩,⟨Z559,Z1540,(R u63 Z3233 63),Z4112⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 (R u104 Z2046 104) 112),Z3684,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1140,(R u34 (R u18 Z2557 18) 34),Z3906,Z1140⟩⟩,⟨⟨Z340,Z1407,(R (R Z2964 u123 123) u125 125),Z4022⟩,⟨Z633,(R (R Z1654 u95 95) u128 128),Z3317,Z4153⟩,⟨Z948,Z2117,Z3789,Z948⟩,⟨Z1192,Z2652,Z3928,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1235,(R Z2751 u125 125),Z3955⟩,⟨(R u65 Z440 65),Z1444,(R u63 Z3029 63),Z4048⟩,⟨(R u110 Z704 110),(R Z1794 u97 97),Z3503,(R u110 Z704 110)⟩,⟨(R u82 Z1007 82),(R u110 Z2307 110),Z3859,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),(R u127 (R u119 Z2846 119) 127),Z3975⟩,⟨Z544,(R Z1521 u29 29),(R u63 Z3135 63),Z4093⟩,⟨(R u16 Z783 16),Z1958,Z3613,(R u16 Z783 16)⟩,⟨Z1076,(R u63 Z2398 63),Z3884,Z1076⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z1370,Z2934,Z3998⟩,⟨(R u16 Z572 16),(R u63 Z1560 63),(R u63 Z3239 63),(R Z4119 u43 43)⟩,⟨(R u82 Z902 82),(R u104 (R Z2060 u102 102) 104),Z3735,(R u82 Z902 82)⟩,⟨(R Z1154 u55 55),Z2614,Z3913,(R Z1154 u55 55)⟩⟩,⟨⟨Z344,Z1423,Z2977,Z4028⟩,⟨(R u93 Z647 93),(R u34 (R u1 Z1663 1) 34),Z3327,Z4157⟩,⟨Z961,(R u98 Z2151 98),Z3803,Z961⟩,⟨Z1210,Z2681,Z3935,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1265,Z2767,Z3959⟩,⟨(R u65 Z449 65),(R u93 Z1481 93),Z3092,(R Z4068 u43 43)⟩,⟨(R u110 Z717 110),(R u98 Z1828 98),Z3538,(R u110 Z717 110)⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),Z3866,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1325 82),(R u127 (R u119 Z2852 119) 127),Z3979⟩,⟨Z548,(R u93 Z1530 93),Z3195,Z4101⟩,⟨(R u16 Z791 16),(R Z1984 u55 55),Z3619,(R u16 Z791 16)⟩,⟨(R u82 Z1109 82),Z2511,Z3896,(R u82 Z1109 82)⟩⟩,⟨⟨Z309,(R (R Z1390 u95 95) u123 123),Z2947,Z4010⟩,⟨(R (R Z614 u80 80) u108 108),(R u63 Z1572 63),(R u63 Z3246 63),(R Z4123 u43 43)⟩,⟨(R u82 Z910 82),Z2094,Z3756,(R u82 Z910 82)⟩,⟨(R u119 Z1162 119),(R Z2620 u55 55),Z3917,(R u119 Z1162 119)⟩⟩,⟨⟨Z353,Z1427,Z2995,Z4032⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),Z3337,Z4161⟩,⟨Z966,Z2211,Z3827,Z966⟩,⟨Z1214,Z2693,Z3939,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1223,Z2707,Z3944⟩,⟨(R u104 Z398 104),Z1433,(R Z3012 u114 114),(R Z4039 u43 43)⟩,⟨Z659,Z1765,Z3467,Z4166⟩,⟨(R u18 Z974 18),(R (R Z2222 u111 111) u123 123),Z3833,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1277,(R (R Z2802 u102 102) u114 114),Z3964⟩,⟨(R Z509 u66 66),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z3119 u123 123) u128 128),Z4076⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1866,Z3559,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1051 93),(R u110 Z2362 110),Z3876,(R u93 Z1051 93)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),(R (R Z2883 u40 40) u55 55),Z3984⟩,⟨Z556,(R u93 Z1536 93),(R u110 Z3222 110),Z4109⟩,⟨(R u18 (R u1 Z840 1) 18),(R u119 Z2000 119),Z3680,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R (R Z2538 u97 97) u114 114),Z3901,(R u82 Z1120 82)⟩⟩,⟨⟨Z331,Z1401,(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨Z625,Z1628,(R u63 Z3269 63),Z4131⟩,⟨Z937,(R Z2112 u97 97),Z3784,Z937⟩,⟨Z1182,(R u119 Z2639 119),Z3923,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,(R u119 Z2727 119),(R Z3950 u43 43)⟩,⟨(R u1 Z424 1),Z1440,(R u63 Z3019 63),Z4045⟩,⟨Z666,Z1789,Z3495,Z666⟩,⟨(R u82 Z998 82),(R Z2299 u46 46),Z3840,(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R u18 Z1293 18),(R u127 (R u119 Z2840 119) 127),(R Z3970 u43 43)⟩,⟨Z539,Z1515,(R u63 Z3125 63),(R Z4081 u43 43)⟩,⟨(R u16 Z779 16),(R (R Z1899 u97 97) u102 102),Z3577,(R u16 Z779 16)⟩,⟨(R u93 Z1064 93),(R u110 Z2374 110),Z3881,(R u93 Z1064 93)⟩⟩,⟨⟨Z244,Z1366,Z2912,Z3994⟩,⟨Z560,Z1541,(R u63 Z3235 63),Z4113⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 (R u104 Z2054 104) 112),Z3686,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1146,(R u34 (R u18 Z2560 18) 34),(R Z3907 u43 43),Z1146⟩⟩,⟨⟨Z341,Z1412,Z2965,(R Z4023 u43 43)⟩,⟨(R Z639 u29 29),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3321,Z4154⟩,⟨Z951,(R u34 Z2119 34),Z3791,Z951⟩,⟨Z1200,Z2664,(R Z3929 u43 43),Z1200⟩⟩⟩,⟨⟨⟨Z88,(R Z1256 u29 29),Z2753,Z3956⟩,⟨(R u65 Z443 65),Z1446,(R u63 Z3031 63),Z4049⟩,⟨Z705,(R Z1795 u97 97),Z3517,Z705⟩,⟨(R u82 Z1008 82),(R u110 Z2309 110),Z3860,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),(R u127 (R u119 Z2847 119) 127),Z3976⟩,⟨Z545,(R u93 Z1527 93),(R u63 Z3136 63),Z4095⟩,⟨(R u16 Z785 16),(R (R Z1979 u40 40) u55 55),Z3614,(R u16 Z785 16)⟩,⟨(R u18 Z1081 18),(R u63 Z2402 63),Z3885,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),Z1375,Z2935,Z4006⟩,⟨Z594,(R u63 Z1562 63),(R u63 Z3240 63),(R Z4120 u43 43)⟩,⟨(R u82 Z903 82),Z2064,Z3737,(R u82 Z903 82)⟩,⟨Z1156,(R Z2615 u55 55),Z3914,Z1156⟩⟩,⟨⟨Z346,Z1424,Z2978,Z4029⟩,⟨Z648,(R u34 (R u1 Z1666 1) 34),Z3328,Z4158⟩,⟨Z962,(R u110 (R u98 Z2160 98) 110),Z3806,Z962⟩,⟨Z1211,Z2682,Z3936,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u93 Z1267 93),Z2768,Z3960⟩,⟨(R u65 Z450 65),(R u93 Z1490 93),Z3093,Z4069⟩,⟨(R Z718 u80 80),(R u104 (R u98 Z1837 98) 104),Z3539,(R Z718 u80 80)⟩,⟨(R u82 Z1012 82),(R u112 (R u110 Z2356 110) 112),Z3868,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1328 82),(R u119 Z2855 119),Z3980⟩,⟨Z550,(R u93 Z1532 93),(R Z3198 u46 46),(R Z4103 u43 43)⟩,⟨(R u16 Z794 16),(R u119 (R u104 Z1990 104) 119),Z3620,(R u16 Z794 16)⟩,⟨(R u82 Z1113 82),Z2512,Z3897,(R u82 Z1113 82)⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),Z2948,Z4011⟩,⟨(R (R Z616 u80 80) u108 108),(R u63 Z1573 63),(R u63 (R Z3247 u55 55) 63),Z4127⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2102,Z3763,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u119 Z1168 119),Z2623,Z3918,(R u119 Z1168 119)⟩⟩,⟨⟨Z382,Z1428,Z2998,Z4033⟩,⟨(R u93 Z654 93),(R u98 Z1736 98),Z3339,Z4162⟩,⟨Z967,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3828,Z967⟩,⟨Z1215,(R Z2694 u114 114),Z3940,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,Z2710,Z3946⟩,⟨(R Z400 u80 80),Z1437,(R Z3015 u114 114),Z4040⟩,⟨(R u93 Z660 93),Z1777,Z3488,Z4167⟩,⟨(R u18 Z981 18),Z2243,Z3835,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 Z1280 93),(R (R Z2805 u102 102) u114 114),Z3966⟩,⟨(R Z510 u66 66),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4077⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1867,Z3572,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u93 Z1057 93),(R u112 (R u110 Z2367 110) 112),Z3877,(R u93 Z1057 93)⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R (R Z2884 u40 40) u55 55),Z3987⟩,⟨Z557,Z1538,(R (R Z3225 u125 125) u128 128),Z4110⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 (R u104 Z2042 104) 112),Z3682,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1126,(R (R Z2539 u97 97) u114 114),Z3903,Z1126⟩⟩,⟨⟨Z332,Z1403,(R Z2962 u123 123),Z4019⟩,⟨Z627,Z1643,(R u63 Z3271 63),Z4132⟩,⟨Z938,(R Z2114 u97 97),Z3786,Z938⟩,⟨Z1190,(R Z2644 u123 123),Z3925,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1230,(R u119 Z2730 119),Z3951⟩,⟨(R u65 Z434 65),Z1441,(R u63 Z3023 63),Z4046⟩,⟨Z671,Z1790,Z3496,Z671⟩,⟨(R u82 Z999 82),(R Z2300 u46 46),Z3854,(R u82 Z999 82)⟩⟩,⟨⟨Z175,(R u18 Z1297 18),(R u127 (R u119 Z2841 119) 127),Z3971⟩,⟨Z542,Z1516,(R u63 Z3126 63),Z4083⟩,⟨(R u16 Z780 16),(R (R Z1900 u97 97) u102 102),Z3579,(R u16 Z780 16)⟩,⟨(R u93 Z1069 93),(R u110 (R Z2380 u102 102) 110),Z3882,(R u93 Z1069 93)⟩⟩,⟨⟨Z276,Z1367,Z2920,(R Z3995 u43 43)⟩,⟨Z562,Z1542,(R u63 Z3236 63),(R Z4114 u43 43)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 (R u104 Z2055 104) 112),Z3688,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1151 u55 55),Z2602,Z3908,(R Z1151 u55 55)⟩⟩,⟨⟨Z342,Z1413,Z2966,Z4024⟩,⟨Z645,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3324,Z4155⟩,⟨Z952,(R u34 Z2131 34),Z3792,Z952⟩,⟨Z1201,Z2665,Z3930,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1260 u29 29),Z2755,Z3957⟩,⟨(R u65 Z446 65),(R u93 Z1478 93),(R u63 Z3036 63),Z4065⟩,⟨(R u110 Z707 110),Z1799,Z3519,(R u110 Z707 110)⟩,⟨(R u82 Z1009 82),(R u110 Z2311 110),Z3861,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),(R u127 (R u119 Z2849 119) 127),Z3977⟩,⟨Z546,(R u93 Z1528 93),(R u63 Z3138 63),Z4097⟩,⟨(R u16 Z788 16),(R (R Z1982 u40 40) u55 55),Z3615,(R u16 Z788 16)⟩,⟨(R u82 Z1103 82),Z2488,Z3886,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,Z1381,Z2938,Z4007⟩,⟨(R Z612 u80 80),(R u63 Z1563 63),(R u63 Z3242 63),(R Z4121 u43 43)⟩,⟨(R u82 Z906 82),Z2091,Z3738,(R u82 Z906 82)⟩,⟨Z1158,(R Z2616 u55 55),Z3915,Z1158⟩⟩,⟨⟨Z349,Z1425,Z2992,Z4030⟩,⟨(R u93 Z650 93),(R u34 (R u1 Z1668 1) 34),Z3333,Z4159⟩,⟨Z963,(R u110 (R u98 Z2161 98) 110),Z3823,Z963⟩,⟨Z1212,Z2690,Z3937,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u93 Z1268 93),Z2781,Z3961⟩,⟨(R u65 Z452 65),(R (R u93 Z1494 93) u95 95),Z3094,Z4073⟩,⟨Z724,(R u104 (R u98 Z1838 98) 104),Z3540,Z724⟩,⟨Z1023,(R u112 (R u110 Z2358 110) 112),Z3873,Z1023⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2859,Z3981⟩,⟨Z551,(R u93 Z1533 93),Z3199,Z4104⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 Z1991 104),Z3632,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1114 82),Z2513,Z3898,(R u82 Z1114 82)⟩⟩,⟨⟨Z320,(R (R Z1393 u95 95) u123 123),Z2958,Z4012⟩,⟨(R (R Z617 u80 80) u108 108),Z1606,(R u63 Z3265 63),Z4128⟩,⟨Z917,Z2103,Z3765,Z917⟩,⟨(R u119 Z1171 119),(R u119 Z2626 119),Z3919,(R u119 Z1171 119)⟩⟩,⟨⟨Z385,Z1429,Z3003,Z4035⟩,⟨(R u93 Z656 93),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),Z3341,Z4163⟩,⟨Z969,(R (R Z2218 u108 108) u111 111),Z3829,Z969⟩,⟨Z1216,(R Z2696 u114 114),Z3941,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
