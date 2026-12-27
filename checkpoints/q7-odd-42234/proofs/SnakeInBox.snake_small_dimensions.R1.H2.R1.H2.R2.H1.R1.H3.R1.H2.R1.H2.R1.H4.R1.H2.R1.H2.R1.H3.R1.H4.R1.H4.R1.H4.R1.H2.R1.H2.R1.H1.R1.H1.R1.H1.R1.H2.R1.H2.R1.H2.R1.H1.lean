import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2311898 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175128783) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1884167) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 1777753)) (node (node (lf 385041) (lf 68726725247036) (lf 385041) (lf 385041)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (lf 14161633475) (lf 105181121517887267174711324)) (node (node (lf 3691175955) (lf 3211543) (lf 3691175955) (lf 3691175955)) (node (lf 12819226795) (lf 138553498501216) (lf 12819226795) (lf 12819226795)) (lf 128107668971721) (lf 15772442819)) (node (node (lf 4093911069) (lf 3342701) (lf 4093911069) (lf 4093911069)) (lf 4362543159) (lf 62127843434573) (lf 1080992019110461640))) (node (node (node (lf 1597603) (lf 1144042963649282222) (lf 1597603) (lf 1597603)) (node (lf 6778363941) (lf 12482723857) (lf 6778363941) (lf 6778363941)) (lf 34638576148527) (lf 6510288969)) (node (node (lf 1187857) (lf 141304358953183) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 109963645616186) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 8523604047)) (node (node (lf 48930482233365) (lf 3309861) (lf 48930482233365) (lf 48930482233365)) (node (lf 97318524526761) (lf 139654889193596) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 4228128799) (lf 12214902838) (lf 4228128799) (lf 4228128799)) (lf 4362543145) (lf 132506252353741) (lf 15772442827))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 15704342545) (lf 96218610196643) (lf 96218610196643)) (lf 860289795624386718) (lf 3468402267056396386330)) (node (node (lf 3422773267) (lf 141304157569248) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 15704342592) (lf 4094009387) (lf 4094009387)) (lf 5302198343) (lf 53332690018337)) (node (node (lf 119309428007061) (lf 3162431) (lf 119309428007061) (lf 119309428007061)) (lf 12282388643) (lf 7315529805) (lf 128108608643271)) (node (node (lf 12819095703) (lf 1884293) (lf 12819095703) (lf 12819095703)) (lf 279255615845777434) (lf 14295916739) (lf 62129722662957))) (node (node (node (lf 237573) (lf 1859763) (lf 237573) (lf 237573)) (node (lf 26940786663433) (lf 125354526933016) (lf 26940786663433) (lf 26940786663433)) (lf 1597507) (lf 68725987057755)) (node (node (lf 1946361877) (lf 3195149) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 15436775508) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 1153045214564843680)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 5302214727) (lf 7047258153)) (node (node (lf 123705863954589) (lf 12214255623) (lf 123705863954589) (lf 123705863954589)) (lf 35738222026797) (lf 119311307415701) (lf 139104127639725)))) (node (node (node (node (lf 286739) (lf 17114685671) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 16107044871) (lf 12013854883) (lf 12013854883)) (lf 138551150198940) (lf 5973385241)) (node (node (lf 647215) (lf 140754468897004) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 12214337590) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 100615582834835) (lf 3162395) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564847) (lf 131956697071716) (lf 1564847) (lf 1564847)) (lf 8560262138234951729288) (lf 57731139264549)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 35737953558569) (lf 53331750395977) (lf 1080992018976014504))) (node (node (node (lf 172037) (lf 62129655578672) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 123709622493337)) (node (node (lf 663569) (lf 141304358756543) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 125356808634426) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 140202833862875)) (node (node (lf 3246879176145877762056) (lf 3309863) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1080961229026295952) (lf 129207314800843) (lf 130307766132901)) (node (node (lf 6375596059) (lf 1089600) (lf 6375596059) (lf 6375596059)) (lf 12416630952) (lf 8855446076609906933904) (lf 1941613))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 16912449553) (lf 127005875314855) (lf 127005875314855)) (lf 1144019320927797406) (lf 423388398255423514)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 116561655005256) (lf 7315267629) (lf 7315267629)) (lf 127007083520195) (lf 436900847076180000)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837769598262853778) (lf 3984911095072614334532) (lf 15638257831)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 981901281160872082) (lf 68726792429613))) (node (node (node (lf 9887797121271134814212) (lf 16980549845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750325284) (lf 138548666662936) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644342851) (lf 51133398294557)) (node (node (lf 83418980732527781374738436) (lf 3326221) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 3837319128084159971336) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3178845) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091763) (lf 14027448523) (lf 62129453998121)) (node (node (lf 1008894837821505680) (lf 524295) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094124061) (lf 1098997070630109332) (lf 139104396091597)))) (node (node (node (node (lf 1204357) (lf 17114685615) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 729161)) (node (node (lf 1695889) (lf 139104597409980) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 123157516910646) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 6510338079)) (node (node (lf 819738705199775878) (lf 3178785) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 62126769446959) (lf 16108011632) (lf 62126769446959) (lf 62126769446959)) (lf 58829979623499) (lf 59930430971941)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (lf 3825655833) (lf 101553310987325458780586000) (lf 59380809351242))) (node (node (node (lf 1220741) (lf 16175177961) (lf 1220741) (lf 1220741)) (node (lf 1026915284114751620) (lf 14630469649) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 96114251522628260181950494) (lf 123159866671256)) (node (node (lf 1712273) (lf 17114587327) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 138550948364346) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 101715631349911) (lf 3260715) (lf 101715631349911) (lf 101715631349911)) (lf 417827) (lf 1053962173398221003) (lf 130307497435301)) (node (node (lf 3468267126628559306774) (lf 14228168788) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638710399027) (lf 5704933443) (lf 62129722712109))) (node (node (node (lf 79791760605864921497911300) (lf 2023669) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 92369177608216) (lf 127005875364007) (lf 127005875364007)) (lf 35738356228145) (lf 120410684874907)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 15436677192) (lf 11879686315) (lf 11879686315)) (lf 1035941177416278150) (lf 123710025179297)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (lf 4093943829) (lf 14027432133) (lf 16577781959)) (node (node (lf 35736342732825) (lf 17046741118) (lf 35736342732825) (lf 35736342732825)) (lf 105015911211163) (lf 51132995510293) (lf 132507057873125))) (node (node (node (lf 1286277) (lf 17114783927) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 11274813480) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 6644392003) (lf 68725987057749)) (node (node (lf 702645114753925252) (lf 3260687) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 110514274869385) (lf 13060772240729089523746)) (node (node (lf 837756402579759250) (lf 3162463) (lf 837756402579759250) (lf 837756402579759250)) (lf 135802505322663) (lf 13893198023) (lf 128108608659625)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 4362575917) (lf 6376071191) (lf 8855504637150434525356)))) (node (node (node (node (lf 1335431) (lf 1144046262452797614) (lf 1335431) (lf 1335431)) (node (lf 6778298403) (lf 11274616849) (lf 6778298403) (lf 6778298403)) (lf 35738356211743) (lf 6510288981)) (node (node (lf 1433759) (lf 8523595838) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 131953610063926) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926090784102505085681668) (lf 8523604059)) (node (node (lf 18143619768341) (lf 3326241) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 138554169589866) (lf 62126769446953) (lf 62126769446953)) (lf 12175328513094859710530) (lf 486445941139456036)) (node (node (lf 846764701413228692) (lf 10201636888) (lf 846764701413228692) (lf 846764701413228692)) (lf 3825541145) (lf 132505178595529) (lf 58830449360938))) (node (node (node (lf 73735) (lf 16175145169) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 15301640209) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 52233044189259)) (node (node (lf 3422724115) (lf 141304358904033) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 14630469696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 1144036915530023070)) (node (node (lf 88520954912905) (lf 3211569) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 6241755211) (lf 9003056068993060733092)) (node (node (lf 14966595743) (lf 15033475168) (lf 14966595743) (lf 14966595743)) (lf 279256166205636650) (lf 679955) (lf 68726792478797))) (node (node (node (lf 7379454313395251101828) (lf 2023651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447494) (lf 109961363914776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064666533920) (lf 120410617757850)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 139651399532616) (lf 11879686309) (lf 11879686309)) (lf 48933166964805) (lf 141302345441441)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 32988704571412) (lf 1695823) (lf 7584161893)) (node (node (lf 87045020344130017658339344) (lf 10200743943) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 846779546229620890) (lf 414377900465750036) (lf 139104127639781))) (node (node (node (lf 1679517) (lf 68726792364093) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 1677910035) (lf 3195157) (lf 1677910035) (lf 1677910035)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (lf 119311039013061) (lf 15369789603)) (node (node (lf 1946378261) (lf 3228003) (lf 1946378261) (lf 1946378261)) (lf 9076626847213796245654) (lf 1695943) (lf 132506789388489)) (node (node (lf 3422871587) (lf 15033171975) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 51682952757270) (lf 17114734827))))) (node (node (node (node (node (lf 286725) (lf 16175128751) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1884295) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 6510288981)) (node (node (lf 647185) (lf 141304224719037) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 3691241495) (lf 3227927) (lf 3691241495) (lf 3691241495)) (node (lf 1433771) (lf 139653010145376) (lf 1433771) (lf 1433771)) (lf 8560262142083443769540) (lf 15772442787)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 3825655849) (lf 53331750412361) (lf 1080992019110461608))) (node (node (node (lf 873787397950718084) (lf 1974385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 12483436602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 6510288921)) (node (node (lf 139273) (lf 141304358953151) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 8523603999)) (node (node (lf 3246879176145877778452) (lf 3162407) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132503030849705) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 4362543129) (lf 132506252353737) (lf 15772246187))) (node (node (node (lf 1237127) (lf 141303419347153) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 15704662122) (lf 100616656707747) (lf 100616656707747)) (lf 1144019321196298414) (lf 423388948615282714)) (node (node (lf 5570256915) (lf 3162371) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 16107044928) (lf 7315234859) (lf 7315234859)) (lf 5302181955) (lf 53332689952801)) (node (node (lf 119309428072601) (lf 3277119) (lf 119309428072601) (lf 119309428072601)) (lf 12282388627) (lf 6241755205) (lf 128108608643239)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 14295916691) (lf 68727060930637))) (node (node (node (lf 368669) (lf 1728691) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 15436283928) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 53332555816989)) (node (node (lf 46731190542357) (lf 3244301) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 3837319128084159971396) (lf 1153045214162190496)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 6375989323) (lf 57731139051561)) (node (node (lf 123705863954585) (lf 12214919222) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026781) (lf 134704470204565) (lf 139104396091621)))) (node (node (node (node (lf 548883) (lf 15772475599) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 16107233392) (lf 15235080355) (lf 15235080355)) (lf 138551150084252) (lf 6510288969)) (node (node (lf 9961593105864873607174) (lf 1153060609204256956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3195163) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 3394471143134332141588) (lf 1105925) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 35737953558553) (lf 62127843418185) (lf 1925227))) (node (node (node (lf 303109) (lf 62129655382064) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 13422960712) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 119311307448473)) (node (node (lf 1187977) (lf 17114783967) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 15436562490) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3162411) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 129207314768067) (lf 134705812644037)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 12416630936) (lf 1728595) (lf 62129722712165))) (node (node (node (lf 40134926082057) (lf 811059) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 16912621692) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 122610245066955)) (node (node (lf 12013707411) (lf 3227907) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 119860189937736) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 436900846807679008)) (node (node (lf 7969822186296669536392) (lf 3227973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094058533) (lf 14027432139) (lf 135805324288167)) (node (node (lf 35736342749213) (lf 16912449541) (lf 35736342749213) (lf 35736342749213)) (lf 103916399648923) (lf 1744981) (lf 110016382146554406048989228))) (node (node (node (lf 1286289) (lf 16443547861) (lf 1286289) (lf 1286289)) (node (lf 3837138962656239321096) (lf 139648178307096) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5033746499) (lf 68725718605901)) (node (node (lf 117108257235091) (lf 3162383) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (lf 3837319128084159954952) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3195229) (lf 120407194820755) (lf 120407194820755)) (lf 101717107957927) (lf 14027448519) (lf 7047028777)) (node (node (lf 1008894837687255184) (lf 1105984) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8389107771) (lf 9002984002601856041108) (lf 139104396091565)))) (node (node (node (node (lf 1335429) (lf 17114652879) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 5973286937)) (node (node (lf 1302663) (lf 2089087) (lf 1302663) (lf 1302663)) (node (lf 58827831894059) (lf 125356540198966) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 69825498701903)) (node (node (lf 819742003801809030) (lf 3211553) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35737416605737) (lf 16913318012) (lf 35737416605737) (lf 35737416605737)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 4362543145) (lf 114912858317001) (lf 59380809351210))) (node (node (node (lf 1351813) (lf 17248952557) (lf 1351813) (lf 1351813)) (node (lf 1026915284316102788) (lf 14630920282) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 105015911309487) (lf 119311240331416)) (node (node (lf 1204243) (lf 1153061708849987774) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 139650460008506) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 119307817394327) (lf 3309867) (lf 119307817394327) (lf 119307817394327)) (lf 417811) (lf 1053962173398212802) (lf 9003074085041039229124)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 5704933395) (lf 68726792478821))) (node (node (node (lf 110512261243017) (lf 2007267) (lf 110512261243017) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356162593) (lf 122060489244874)) (node (node (lf 12013756563) (lf 3326211) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 1035941177349128326) (lf 141302345490641)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (lf 32989107339300) (lf 15906513101) (lf 15503777959)) (node (node (lf 53328528777241) (lf 1187847) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221098) (lf 414379549934633028) (lf 139104396091627))) (node (node (node (lf 1417349) (lf 16577781943) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (lf 3615931174303144902723) (lf 53332555767837)) (node (node (lf 954846693886673028) (lf 3293455) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 119311039013063) (lf 15504023779)) (node (node (lf 981871590655615122) (lf 3211615) (lf 981871590655615122) (lf 981871590655615122)) (lf 7010591510958326464662) (lf 14966972619) (lf 132506789404873)) (node (node (lf 3422855203) (lf 14228185172) (lf 3422855203) (lf 3422855203)) (lf 4362575901) (lf 6376022039) (lf 9298240007368015970476)))) (node (node (node (node (lf 1597575) (lf 1080992568866095278) (lf 1597575) (lf 1597575)) (node (lf 3020234789) (lf 11275477032) (lf 3020234789) (lf 3020234789)) (lf 69823350956087) (lf 53332287332377)) (node (node (lf 1695903) (lf 8523595838) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 138550679928886) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 97926681079912863791333380) (lf 6376087583)) (node (node (lf 13745439023113) (lf 3178789) (lf 13745439023113) (lf 13745439023113)) (node (lf 91880723694654925561987088) (lf 139653681234026) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328519692063703115) (lf 468429893160960036)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 466985) (lf 132506252353743) (lf 15906726091))) (node (node (node (lf 188423) (lf 16175145137) (lf 188423) (lf 188423)) (node (lf 30239724199971) (lf 15302008932) (lf 30239724199971) (lf 30239724199971)) (lf 140200551866527) (lf 52233044189211)) (node (node (lf 5570207763) (lf 141304224686305) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 15033172032) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 1843297)) (node (node (lf 101715631349909) (lf 3244337) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 7315497035) (lf 9003074083391570215076)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 279256166205636634) (lf 6107586627) (lf 68726792478765))) (node (node (node (lf 237585) (lf 2023635) (lf 237585) (lf 237585)) (node (lf 8486322024707295297670) (lf 116558433779736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666468384) (lf 999919527894007962)) (node (node (lf 1677893651) (lf 3227913) (lf 1677893651) (lf 1677893651)) (node (lf 12685025453) (lf 119860995244116) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 1153045214564909264)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 32989107224596) (lf 5436465227) (lf 62129454227529)) (node (node (lf 87046200935750735069642768) (lf 10201653272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855786745484361882) (lf 414379549934518292) (lf 130307900350669))) (node (node (node (lf 1679533) (lf 8389492828) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 15436873824) (lf 12819243183) (lf 12819243183)) (lf 128107132035269) (lf 15772475619)) (node (node (lf 4093878299) (lf 3309923) (lf 4093878299) (lf 4093878299)) (lf 9076653869361651826838) (lf 1827023) (lf 132506789388457)) (node (node (lf 6644097059) (lf 15033491552) (lf 6644097059) (lf 6644097059)) (lf 8389107757) (lf 48384015122454) (lf 16175161551))))) (node (node (node (node (node (lf 548869) (lf 17114734799) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 15704342535) (lf 12013838499) (lf 12013838499)) (lf 103916332482716) (lf 5973385289)) (node (node (lf 385055) (lf 141304224653501) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 139649252048936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 6510338139)) (node (node (lf 84022336846697872777953286) (lf 3277079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 15436906596) (lf 12819226791) (lf 12819226791)) (lf 7969930299079227113608) (lf 8634112179769926238370)) (node (node (lf 4093878293) (lf 3252619) (lf 4093878293) (lf 4093878293)) (lf 3825655833) (lf 62127843434569) (lf 1049465172316979368))) (node (node (node (lf 1089541) (lf 62129722499121) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 524305) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 5973286937)) (node (node (lf 270353) (lf 17249067231) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 119859250413626) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 105785658228184424664121374)) (node (node (lf 3246879172297385738248) (lf 3211559) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 797232803100295312) (lf 120410416439491) (lf 134706081112293)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 3825541145) (lf 8855378520966094717072) (lf 129207851638955))) (node (node (node (lf 1368199) (lf 141303419314353) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 1144019321196298398) (lf 423388948615217178)) (node (node (lf 3025491222364862709779) (lf 3187075) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288703013) (lf 16912449600) (lf 3288703013) (lf 3288703013)) (lf 12027628456416746422278) (lf 53332555735073)) (node (node (lf 6789122479188201341064) (lf 3309887) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824099) (lf 7315497029) (lf 16577798375)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 14698569923) (lf 68727060930605))) (node (node (node (lf 630813) (lf 1108019663920054450) (lf 630813) (lf 630813)) (node (lf 57727649128485) (lf 128653061865496) (lf 57727649128485) (lf 57727649128485)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 5704458261) (lf 3260685) (lf 5704458261) (lf 5704458261)) (node (lf 8707709976289488486564) (lf 131955623329876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3246987285079943315464) (lf 1859683)) (node (node (lf 120407060603027) (lf 3211601) (lf 120407060603027) (lf 120407060603027)) (lf 252231819058266134) (lf 6375989319) (lf 7584161865)) (node (node (lf 123705863938201) (lf 12482723847) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 1098997070630109380) (lf 132507057823949)))) (node (node (node (node (lf 548899) (lf 15772475567) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 16912449543) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 794713)) (node (node (lf 1302673) (lf 140754468896956) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505150531) (lf 6510338127)) (node (node (lf 100615985488019) (lf 3244315) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 139653278580836) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (lf 4362543159) (lf 62128917192781) (lf 59930565173323))) (node (node (node (lf 565253) (lf 62129386946608) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 14227767313) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216672799) (lf 123709622395033)) (node (node (lf 1319057) (lf 17114783935) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 128655343566906) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 140202833862863)) (node (node (lf 101715094462613) (lf 3195179) (lf 101715094462613) (lf 101715094462613)) (lf 450611) (lf 981897982156300482) (lf 134705812644005)) (node (node (lf 6375596055) (lf 13422862408) (lf 6375596055) (lf 6375596055)) (lf 12416516248) (lf 696403) (lf 68727060930667))) (node (node (node (lf 79790579942186610048679940) (lf 679987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 17046683665) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 122610245066907)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 436899747296051232)) (node (node (lf 7969822190145161576584) (lf 3260741) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094058517) (lf 13758980293) (lf 15504007367)) (node (node (lf 35736342749209) (lf 16912523388) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 51132995624981) (lf 110016824881924623630434348))) (node (node (node (lf 1417361) (lf 138554908639444) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 100066832859176) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 5570617411) (lf 68725718605853)) (node (node (lf 117108525670547) (lf 3211535) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 120409073901723) (lf 3277149) (lf 120409073901723) (lf 120409073901723)) (lf 105015777091751) (lf 14966989007) (lf 132506789404901)) (node (node (lf 1335331) (lf 13422362631) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 1098995421161226388) (lf 139104127590605)))) (node (node (node (node (lf 1597573) (lf 17114652847) (lf 1597573) (lf 1597573)) (node (lf 2751766563) (lf 10200743953) (lf 2751766563) (lf 2751766563)) (lf 69823350956091) (lf 729113)) (node (node (lf 1433735) (lf 1040478) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 15436529718) (lf 58827831861283) (lf 58827831861283)) (lf 55531042054213) (lf 69825498701855)) (node (node (lf 819742003734659206) (lf 3244321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 62125695672361) (lf 17047535742) (lf 62125695672361) (lf 62125695672361)) (lf 58829979607107) (lf 59930162274341)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 4362543129) (lf 123709085573325) (lf 486447590205374506))) (node (node (node (lf 1613957) (lf 16175177937) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 123159866572952)) (node (node (lf 1543675923) (lf 141304359002353) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 13422362688) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 1008928926708908190)) (node (node (lf 101715094462601) (lf 3326251) (lf 101715094462601) (lf 101715094462601)) (lf 3959873587) (lf 1679437) (lf 9003074085041039229092)) (node (node (lf 10805829783) (lf 14630821978) (lf 10805829783) (lf 10805829783)) (lf 34638576115755) (lf 745555) (lf 59930565189709))) (node (node (node (lf 6198790635083801870468) (lf 2007251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738221944865) (lf 122060489244826)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 131954818023496) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 141302345490593)) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (lf 32989107339284) (lf 15906480325) (lf 9076843046387410583718)) (node (node (lf 53330676293661) (lf 1105937) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221082) (lf 414379549934632980) (lf 132507057873101))) (node (node (node (lf 1679493) (lf 139654554501302) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 954848892909928580) (lf 3326223) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 279249568330498086) (lf 138553095848026) (lf 279249568330498086) (lf 279249568330498086)) (lf 114912455614601) (lf 15772459235)) (node (node (lf 981886983952621714) (lf 3318163) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653869361651925158) (lf 1695947) (lf 132506789404841)) (node (node (lf 6644080675) (lf 14630469639) (lf 6644080675) (lf 6644080675)) (lf 8389140541) (lf 6375923735) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335443) (lf 1144046262452601006) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 12214255633) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956079) (lf 5973385289)) (node (node (lf 1695919) (lf 8523595838) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 139650191573046) (lf 96218878664867) (lf 96218878664867)) (lf 97926681115943859833552900) (lf 69825364451407)) (node (node (lf 18143619768329) (lf 3195173) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 138554572243056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410416455883) (lf 486444291670442020)) (node (node (lf 2214846491) (lf 11275378728) (lf 2214846491) (lf 2214846491)) (lf 466969) (lf 123709085556937) (lf 15906726059))) (node (node (node (lf 319495) (lf 17248952529) (lf 319495) (lf 319495)) (node (lf 10846892702916925472774) (lf 1884177) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551833775) (lf 51133398278171)) (node (node (lf 1812127763) (lf 141304291885296) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 15301640256) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 53332690051153)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (lf 3959840787) (lf 5436448837) (lf 9003074085041038983332)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 279256166205571098) (lf 6107586579) (lf 68727060930661))) (node (node (node (lf 368657) (lf 2023603) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 292768064398032928) (lf 53332555817045)) (node (node (lf 1946329107) (lf 3260681) (lf 1946329107) (lf 1946329107)) (node (lf 15906250925) (lf 123159530176596) (lf 15906250925) (lf 15906250925)) (lf 48933703852103) (lf 1013431976446263456)) (node (node (lf 10404369013426501156891) (lf 3244363) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1499191) (lf 5436465223) (lf 62129454227497)) (node (node (lf 87046201075363972919820304) (lf 11274616839) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1548349) (lf 119311307530437) (lf 130307900350637))) (node (node (node (lf 918828892453732484) (lf 8389492796) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 15436415016) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 2080579607) (lf 3277077) (lf 2080579607) (lf 2080579607)) (node (lf 1450159) (lf 128657893703776) (lf 1450159) (lf 1450159)) (lf 128107668906181) (lf 15504007363)) (node (node (lf 6241361947) (lf 3195245) (lf 6241361947) (lf 6241361947)) (lf 9076653868811560468630) (lf 1712209) (lf 128108474212521)) (node (node (lf 6644129827) (lf 15301640199) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 51682952658966) (lf 16175161519))))) (node (node (node (node (node (lf 286727) (lf 17114734767) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 138551150198956) (lf 729173)) (node (node (lf 647199) (lf 139104664527037) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 87421443301523) (lf 3326231) (lf 87421443301523) (lf 87421443301523)) (node (lf 1433767) (lf 128658162139236) (lf 1433767) (lf 1433767)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 466999) (lf 62128917192783) (lf 1080992019110232232))) (node (node (node (lf 73733) (lf 62129655578704) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 1187904) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 123709622493385)) (node (node (lf 401425) (lf 17249067199) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 123157785346106) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 123710025195727)) (node (node (lf 3246879176145877778440) (lf 3227943) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1080961229026328720) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 4228112411) (lf 524293) (lf 4228112411) (lf 4228112411)) (lf 101717107875993) (lf 8855446076609906966672) (lf 1062978719843958954))) (node (node (node (lf 1630343) (lf 9445818463007429755056) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 1144019321196232862) (lf 414381199000682522)) (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 17046683712) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 436900847076180048)) (node (node (lf 7969714099905612644488) (lf 3350935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 7315628109) (lf 15638257863)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 14698569875) (lf 68726792429645))) (node (node (node (lf 630829) (lf 16980549861) (lf 630829) (lf 630829)) (node (lf 2066251531580122365960) (lf 131951596797976) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570601027) (lf 68725718605909)) (node (node (lf 5704491029) (lf 3293453) (lf 5704491029) (lf 5704491029)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 3837319124235667931144) (lf 7181475939)) (node (node (lf 120409073885339) (lf 3342673) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 423382350740144198) (lf 7584161833)) (node (node (lf 725166411895472272) (lf 12483354682) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124077) (lf 972894631594852500) (lf 132507057823917)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114685647) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 16912539772) (lf 15235113123) (lf 15235113123)) (lf 35738356244535) (lf 6510288921)) (node (node (lf 1433745) (lf 140754468831420) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 8523620447)) (node (node (lf 711652314142883974) (lf 3277083) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695688745) (lf 15705358442) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 55531981545509)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (lf 3825655849) (lf 62128917192777) (lf 59930565173291))) (node (node (node (lf 1122437) (lf 508966138500743216) (lf 1122437) (lf 1122437)) (node (lf 1026913085091496068) (lf 14228267092) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 96111964126363120197550110) (lf 123159866671304)) (node (node (lf 1450129) (lf 140204310257855) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 131953878499386) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 140202833862815)) (node (node (lf 119307280507029) (lf 3244331) (lf 119307280507029) (lf 119307280507029)) (lf 483379) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 6107603027) (lf 62129722712141))) (node (node (node (lf 79791760533807327459983364) (lf 6577340466) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 17046839422) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260897) (lf 122610245001371)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 125357748158536) (lf 7315365933) (lf 7315365933)) (lf 927851487757353094) (lf 141302345490649)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3422855189) (lf 15906480331) (lf 15504007335)) (node (node (lf 53330676293663) (lf 17046683653) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276699) (lf 46734814781461) (lf 110016824868412175078228012))) (node (node (node (lf 1679505) (lf 17114783975) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 102265856147496) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 6644359235) (lf 53332555767885)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 15436824666) (lf 3154468903) (lf 3154468903)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 120409073868947) (lf 3342685) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 1712335) (lf 128108608659657)) (node (node (lf 2617548835) (lf 13422878792) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 1098997070629994644) (lf 139104127590573)))) (node (node (node (node (lf 1204359) (lf 1144046262452797646) (lf 1204359) (lf 1204359)) (node (lf 3020202019) (lf 10201735192) (lf 3020202019) (lf 3020202019)) (lf 35738356211759) (lf 53332287332425)) (node (node (lf 1695879) (lf 1040446) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 128655075131446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042086981) (lf 6376087631)) (node (node (lf 1253401) (lf 3277089) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (lf 12175256455500821782594) (lf 486445941139456068)) (node (node (lf 12684861589) (lf 10200743941) (lf 12684861589) (lf 12684861589)) (lf 532537) (lf 123709085573321) (lf 59380809154602))) (node (node (node (lf 1105927) (lf 17248952553) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 15033573472) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 1794139)) (node (node (lf 1812111379) (lf 141304359002337) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 14227767360) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670170696942895236) (lf 1144037465621381278)) (node (node (lf 119309428007063) (lf 3178801) (lf 119309428007063) (lf 119309428007063)) (lf 3691405347) (lf 5167996997) (lf 8707908163813707907236)) (node (node (lf 12819112095) (lf 15033171973) (lf 12819112095) (lf 12819112095)) (lf 2287666513556575436826) (lf 680003) (lf 59930565189677))) (node (node (node (lf 7379382255801213173892) (lf 2007219) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322021408760414342) (lf 10201071640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 292768064666533936) (lf 122060489179290)) (node (node (lf 7748434236364146507923) (lf 3178761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 141302345441489)) (node (node (lf 50031738707987) (lf 3342663) (lf 50031738707987) (lf 50031738707987)) (lf 30789681315860) (lf 1062963875027697860) (lf 1908841)) (node (node (lf 53330676293657) (lf 1187975) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 396363501956268052) (lf 132507057873069))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 1237015) (lf 3178773) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (lf 119310502125705) (lf 15369789635)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 14966972615) (lf 128108608430249)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 51682952757318) (lf 16175161575)))) (node (node (node (node (lf 1597587) (lf 1144046262184165550) (lf 1597587) (lf 1597587)) (node (lf 6778331173) (lf 12215001142) (lf 6778331173) (lf 6778331173)) (lf 69823350956063) (lf 5973385241)) (node (node (lf 927837191354318982) (lf 17249067255) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 12482773050) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 69825364451359)) (node (node (lf 18143619751945) (lf 3227941) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645491191824) (lf 139654083887216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410282221763) (lf 486445941139210276)) (node (node (lf 2214846487) (lf 12214255621) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 132505178579145) (lf 130307900137643))) (node (node (node (lf 581639) (lf 17248952497) (lf 581639) (lf 581639)) (node (lf 10846928735012479320070) (lf 1884305) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200551833759) (lf 423388948615282762)) (node (node (lf 3422740499) (lf 141304291786976) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 1884224) (lf 3020251173) (lf 3020251173)) (lf 4899528771) (lf 53332690051105)) (node (node (lf 119307280490633) (lf 3309885) (lf 119307280490633) (lf 119307280490633)) (lf 12550856883) (lf 6241787981) (lf 15638257891)) (node (node (lf 14966579355) (lf 1884165) (lf 14966579355) (lf 14966579355)) (lf 270248416591036442) (lf 14698586323) (lf 62129722662989))) (node (node (node (lf 630801) (lf 1859795) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (lf 292766964886405152) (lf 53332555817037)) (node (node (lf 5704425491) (lf 3178765) (lf 5704425491) (lf 5704425491)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 44535120453641) (lf 1153045214564909216)) (node (node (lf 87421711769747) (lf 3293515) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 6376005711) (lf 7047258185)) (node (node (lf 88521357631641) (lf 11275395112) (lf 88521357631641) (lf 88521357631641)) (lf 4362575931) (lf 119311307530389) (lf 139104127639757))) (node (node (node (lf 253969) (lf 8389361724) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 128654135607336) (lf 128105521160357) (lf 128105521160357)) (lf 14161600707) (lf 105181121531399715726917660)) (node (node (lf 3691192343) (lf 3162391) (lf 3691192343) (lf 3691192343)) (node (lf 11745452199) (lf 131956428636256) (lf 11745452199) (lf 11745452199)) (lf 128106595131529) (lf 15504007331)) (node (node (lf 2214830101) (lf 3309933) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 53331750412365) (lf 132506789159081)) (node (node (lf 3615787041520735256611) (lf 15301927012) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 95509714830349899919622172) (lf 51682550005782) (lf 17114734823))))))
set_option maxRecDepth 524288 in
private def p2311898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315459e886b145d2cf661c8c211486292c4e98991014231445158765148e22e45278a27189a1ee43dd88e1987e19ec44a889700d21a84351841d167a2382628c5ad0b9618043168c51142d315661c8c210d9e290c525885514761d6452388b9149e2e6444a850f0d32314e3298a329873180461c8a2b0c4e18b45178a170b5a31465178a4b10a6290c1ce80e510da17542eb8c4d10f212143d487ad06b6291c10987790e6d30e661086cf0d76290c525885710aa26440508091011e0234037806d00d6135461c8a3b10d628bc3198117189a1eb43dd8a471172293c513840b07ea0e5c61f86670cf628cc32a86530a5e007c01087b900d205c415988e107a6232420689131132116435181da9887225c20683d29873274c4c880a10dce1ecc38b871910f621f424984890596062403488df118a08641a588c3109e16e40074c21816202b43708683189630e4610886b145e02c405686e114961aa45198667188530e65218a4b1872313e517886b14761ecc6264b63918a2d8a626cb49144d30e605880ad0dc21a0c5218a4b1872199c51986a9189722545274c398c0202c40578c47142e18b45158c39147621ec3d487ad148e30f44234c498f6621ea623c5ad188b03942ea4c439486292c05880af0eae21ec3d487ad1883211c5234c218eae02bc51d8c210eb2291a61fc3f510fd30f63b68a3e987703941aa4c398dce1ecc61a4c378f5a21ea61ac4950e2d25664c38958881311dc2a684b8880f102403b8406986709241454c318aa6154439949ab935630c4539875d159d30c63b4875b14f5309e3ff8a3e984301b403780b10fea211a4d5c9ab1611305e4e089bd17a31bcc39c4bcb87322ede025812893572b543b18a808be317c44d349439322262c40a8813013d17c65e8899b0be226ac3088bb7128517c65e8899b176e17c44a1c3a1005a00ac0148c1717b6271c4d7835b06ae0f741fa884b139621a444587a90fc6250a2f8cbd113360e8430086070be226bc60b89c7179630144cb8991004a1d5c3b089bb137e1bcc257886b0e721ccc17087e500fa03bc2f74bd198422f444cf8c05132e0e9c6134c2f8d063042616cbd1133d30ae434888c98530bf41454c25870e2f425dbcbb718430e5c4d34bb797a2267c6128c29133630843b389bf138e20045db4c29984a2f444cf8c2781ee00ac014835706560de412489be976f03dc015802906ae2f145db4c2597a2267c6028997005600a41d389a71336305c4e3835b07ea272c45d88b5136e273c611c68f11292f2e07b802b0052009c1ab8bc504da0cac19689a3046a267c1be840d086e2f2a610c0f7005600a4013835704da0cac196823506f2267a60fc42517c130764d78c1b8c0e2f6a60cc41b112d305e01580270ece303a60ac7a91055304e3478c10976f0cac4d18bb706ed304620d8898981f0c641384c05873a30124a1c71d137510be045842f11e2260c4a14c05980a269a606cbc51345302e20a8898980b185460289cf005600a40138bdb025226bc0eb89b706b60f741fa89cb181321a4603c8b71119301630a802b0052009c094835b089e225a601c6f510c930062af889497ff075c0944971930e25c25fbc02d004e1d945fb48f58116235447a4bfd87d60eea5fdc58f0d952fe642685d697ef163c2754bf582de0f6a5f9c7e500f92fc6349889a97df12bc3994be78fd22f9a5f6c33f086e0f525f5c305013d2fa6349889497cf1fac03e4be5895617925f1c33506c124264c38908921726244854be18d1e22625efc40d11312f7634c889897b700b40148bd98b5a175a5ebc3e510fd2f563f7807c97a71a0c44a4bab805a00a45d54bd1805600a45e7c32d06ad2f363448898979722644e74bc98b7e19525e3c02b00520d6a44ec68311392f161978bc3805600a41ab4bc191761f8c4454bbf8b56213a5dec66110fd2eee4c5802517730d0c1a08022924f26144934bb79322262c21a8433013d2ed6257850c976712f42fb4bb18056009c1384955930a25525d7c7e3175b22ec4444bab8b5e175a5d4c90f1263260c4984ba7865e0fac1a94383865a0e0c1ab4ba5892a1c6a5d1c959130e25225d0c7390e6a15543f3807c973f1ce439a855509652e5e2bc8b96973b20542bc809e97371b9c3d5879297331b9c3d98790972f0c2404f4b958dfe008a5c9c54f05ae01f25c8c2a907b52e3e446885707a52e362a788889717218c1e5865497131eac3ca4b87853e0f5a5c2c6f910c92e0e3d587169703039452f4b7f86a62df6109873a96f703641ab4b7982de19525bbc0ff06c52dd606f835496e721bc37d886496e3231c0074b6f81be17525adc00f04422d6a5b6c40316a92dae4768b6980d22d9e46488e096cb231406f8b639186003a5b0c7010a561e9a5afc0e716bb003c5adc0691186261c46f4b598eb21c625abc4bd0c0217da5aac7e10fbe01f25a9c5290d62194a5a8c86911212d3e430885d16652d36212889696971ef45a4c3f510f92d1e24a8acc968b215442984c7898e2d0e292848296830f4432a4b3f801e022c463898911d92cf64648b3b91da022a59cc0d901ad2cde19a884e966b0e9c0a64b3384921d52598c601164e17942578b2f8c1a18445664b2d8c222a2a595c387072e2a22594cb050eb22c42593c6070c1a2b72592c171002201f2591c0310192063c0b8808d00f9) (q (ReplayFast.packedGroup 6 0x213a68bc7e31955345634488949a2716d42fc4d11884a2262687c76511a934362da86850bf1342e2c786cc98a322dc628474789521ccc3a384829a131ef438b4d0781ee17f2468c8d106c534163d487349a071dfc50d4cd1816202ac3ab875f19a1340651d8cff8f7a21ea67ec58f0c421b1a67dc32d06a533de06c8cf699f3113c3644cd78c46335a67bc4850bd533d666e886499e7087c38d4cf19446287c19f83d499df1ea438b4ced81ca0d5a675c21f06a533a630f8c4498a331445254ce790de28fa672ca4319c7202451f4ce187be0eea66fc32d109d337600e801f0e092e5651f89d7132a1bf45ca4cdb81b2051c66cc0e5142d335e0eb86c899ab087c1ad4cd3863209ba668c50d1455333e3038ccd8b5a17e2665ccc7142d33263738c6e998f18246234cc5811a01ac661c0d502e5330607f85f8997f0c644144cbd892a174a65dc6a90dc132d62d685d2995f12f4283471d8dce1eac38c42c194862cf426d82c1142e32d451786e70e3a28dc3168a2b19471d7c5d2471d94862cf426d82c1142e1c7452581410e0e02bc055806d132a32bc3ab87611946286c1458201046132e62838cb7890a175a657c6e7195d32d638e8a4b0dce18a43158a3714561d7c657c7190f521eac5238ca718cf308c5274c5b87ba224238ec6e70f661c74517862b14561d7c38c471d986a28dc3168c5a8583136c6578c671496290c65a8a4f0dce26440508b990f26225438e8c8b10f6119429b82c10c72158c0c488df80d2145c4ac88de996b290c3738719194b1d6446a4c67995e136c52186e718ce329445a8b59148d32c619a8c52994b32946584cb3849e1d52658cb3d1119319e59e8ca5111a293c6578ca501b2136c3838601148632c45198cb3146e1a243738a270746075c44c8c110e32048c2068415143e1d8407b8a23147e21cc19f8c67143532ce59e806f00da32ca658cca50e0e2cf4037806d196232ce45d87f1112132c6657811709b6290c37380b101560244046806f0e321c743ab875f090a28fc51585070c621adc26485df0a5e194a657cca5167a290c3d487b31122292a656c52f0cb532ae45a888a995316b42ea4ca7916a2222652c3dd01b2136c1ce835a994702bc05587570ec20a3450d4ca18e0a219264fc33506c532762c7882e993702bc05582490505136e26d8c99843e286a64bc489097e139a64ac5b716c5324e3418652992303fc6424c8f8f522242646c7a916a1322e3d9887c991319cc643c5b10b662d72642c40f06c531fe37387b5092e1c5a46aca3f11871ffc52344db947e084c52180af0156136c46182870492290c4628a470ffe293c50f8c19144d234607f8a16918b1b9c3d587590e2d230e37387570eea1c5c3d58a4689b728fc1098a430c02274c4c880af0156028446a8a4711a2287c4398249050e0a0c3bb837f074e28ac5138a170926122410c822118fe320c03488df118a230c00785b901b617ec26d812499070744070812298ff274c4c880a101ee03e400788c3118a237c03481d101c20fcc1aa8459065610341be48ed801e2494463c989118d23464688a370e261c5451f8213015e02ac4768235050e1ddc5158b718b1e209a476c38704261c543898c7f01fe285c0808103146e274c4c880a1065a0d845138219082e209c2c785871456022c31588ed145e2326464848f16e12dae5b5808a990311344144c7f98fe0dfc63c4c7f815e02ac1418749051931ee43e8a4a926b12f42fd48d18c021c4c38a8a3f04ba1b9c49a8777145630842448a2f0c52285c1c880ff18f203fc0f788d10bf6135c41348d193a6264442685b906c6003c17988cf047a23444944935890a084c30080b1015e02ac143828d046a24d246ac213147e121430080b1015e02ac3ba8287051a08d41248a1f11aa28dc49acc7b092a28ac3168507142e12f42d680ff0bf5235652187ff149e1c5437387930f22225444b8b4d057e07c4178829708ca14dc3498689126a145c46a896098fb0b2c162845e98f728bc1bf8629142e03fc63cc32d06c931de196836298eb1ecc5a44c73872e289a638c0e106a931b60728bd898cb0f7c22c4b3d8c022cf45138c6518be28fa634c397065e0f7c1a94c5f90ce28ec5218c5f0eae1d6452387ff149e219c51d86e710ae31a445d8c6b984628da634c0b1015e211c3d48793112e0a3c206841518d5317e4338a3b10d228bc42b839714861b9c05780ab18be084c10f8c69143631b414387750eee291c5158c6f8f563082636c08f00da08d412282490566287c1b0840d081e31ae1e98a2298bf1b9c05880af01562e9438c871b14561ea43d58485148e317c4238507116a22ec25e8a4f146e16b434785f698cb2cf451383971486219c51d86e710d228bc30089d3132202c405780a107ba220c4438c4118ca28fc63487190f56291c62f884698d30cb450f884d015e02ac109821f069e286c2eb8249050e12543bb8a2a98cf09241be4c658dce213c1aa83530b6616c42e780e704320884007871711861ed44628c6391be01a2620c0b1015e1d5c3ac8c4098c31a0c3704c5f8eae1dcc3ba8a2b1436087c5d24c5d8e26175a62dcc211455314e2d6884e989f1a0c3448c52967b290c5258b3d189d31661e98c57851e1e4a59ecb3d146e292c62ac67118a330fc5134c3987d621fa61ac67110f530863af8c34967b) (ReplayFast.packedGroup 6 0xde4c68036928f00944a342f780663742168c2f705a10166017805880ab00bc02a4057805e015a013c0a3004d0136051804c80a3028c02840278072009a026c0390099014601c8050813f263c04f401b8036027a00cc019013d005e00b809e8047282c01149e793e6008a4f1c9eb0045277e4f1802293b7283c01149d793f6008a4eaca130045262e5038022931327bc011498793b6008a4c2ca030045260e4ff802292fb277c011497b93ce008a4bcc9f7004525d64eb802292d727540114095812a008a049c0930045011e0238022808b011401140418082008a01bc0370045251e4c58022812f025c01140438086008a034c94700d1003e4a3800e9233251c48c4907928e241a045c9750115233e4ba88ce92bf25d44af48e593062392469c98311a523364c188cc929b260c4a648dd93062372378c9850de1232e4c288ca923f261448f4903930a240a47dc98511f5236e4c288da92b726244be4941931225aa496c98912b524ae4c4892c923b262448e48f9931223e2491c987128123fe4c3892a91e7261c49148f1930e23fa378c9790de123a64bd86f0811723cc04548e591e2022a034c8e900d1238e471806891a72394034400f91a6003a467c8cf001d2336466800e9197232c00747478dfa1d1a6ccc0471b3133d60698cf499070e546414d97808e365a221c76f0885368e1a08da29b5721cc7144bf790e636aa5cec62117ed16460238b9c863f029c18f431d814e0c720ecc0a503b1077605281dc83b702940ed40e9805203a218dc0a70635088e0158222820b00ec082423d807a08f211fc03d047d131601f84c4893700b424d4499805a126224ec02d0939013e0548590804f009c027404d804e0132028c02700a137461698dd085a302bc16845a9816216a2269c04709a5133e02384ce89a3011c26844b7806a12da02cc04100b1169e05885a68b4b02c42d240f1806203c2079c03101e503d601880f4864b02bc1924329815e0ca20f3c0ad03cd0156020805483d702b40f540578082015a5cbc047172d043e021810e8227010c08941118086044212cc04504b1094e0228252822b010c08a44b3806a12ca193c0af064d08ce019823283d302b40f44257808a095a12dc04504b509560228254897300d425c44b5806a12d225dc035097508c60198230845f00cc117422d806608b26e6c0311b9935be2a68d6e881300d42044e2b8c2a3302168c2d1064d38a619f8daa9c4f075c1ca84589c4b01ec2054e238a52194a710c40d17c1387e029850a9bcb37945724e1d84ea141a70dc4a317a1386621588969c2f014c0a74e15897a1d52709c79f0cb138460df83d49c1f1f543eb807c9c1b0a9c1e94e0b830e21fa475c8eb0115382642888b29c0f0b5c1594e058b1e20b2701c2cd06a5380633b8dff87fa21fa6fec42d0d2a22626fdc0e107fa0d526fcc32d070e37de1fe887f1beb061c1aa4df38d1e1b2a473c06912ea239a6f8c6991bdf16d42fb4ded90921c5a6f5c86307a937a65718de790122b826f2cae31bc71eb443e4de18cc22b6a6efc30b0519377611a80f706c9231e463800e88db11b44274ddb8cc230da5b3c31b00d22d9c49c494b930a252a6ecc2ed05d60d826ebc2ad07a537561ee80d906a9374e3d58ae29ba3080c1184dcf80a605126e6c0c9031e03d26e5c209040e0f4a6e4c2b307a5371e029850c9b8b2024571473d98462b7239bc73710a61cf26e1c59d0db9370615783d29b7f1eb45714dbd890a1c6a6ddc66119fd36e61ee887c9b6f1ef443e4db58cc221ea6d9c5b515b536c6256873297e71ea441747e78fce2fca67ac0d519e936be04588eb126d25464c389509b5b1c6438f86e9093136ae12483749b531d7465f4da7969a225c6d2c4151511368e127837c9b4301e403b87f09b3f16fc4468bc9088b194c1718191171a01f2221c6f309961d521bdc4450132110a1b9c37b10ba0dca6cec67710fe06043644d9b885a1a8c44c4cb38dfe21cc6594cc3867e21941e983d9086a330a6ccc579099d365e21a8b969b2b0c0c1594d938d1a1b2c6c8c55d0bed363e03c807b080936360e284469b171eb44134d898c0632d26c3caad07ca2b025cfcb9f1b0b00d439c4d83866a360620783609aff0cac4324d7d844e1cd25f5c04517d535ee30b85af197935e621f88b29aef0b6c2024d75865e0cb45434d45803e00846a24d738caa195c240852e9ae31b9c58748eb930e23aa6b7c4770a5d35b6018819717cd35ae01880350bd935a64618a4e9acf051c6b2c4bd1abd358e045810511e2260c4824d61865e0d4a6afc0f70bf5357621b837c9ab70cb45bb4d59863220ba6abc33f06f9355618c845c9aa70cb41c383628f4b1e941ed4d51943e106c5134d4f81a605c25dcc99513ae2ee26a6c08d00d60cfc1a181709a97103444b4d49843e0d5a6a3c0b10156275c048850b0a1a12842694d45869221926a1c04b04d935063128d3f8096139a69ec7570eca2ed45154cf1881a106c20a8cf09a77293c69cc699112934de2da86850c1a17da5dac0b101562ed269ac58f09c534ce30e85d29a6313841384d2f8d0a33f2696c415112d34ae3ff8809148e290c26d875b0e3934a600e80210b91349e19783549a4b084c6344d2394861eac690c4db1a3f1b9c38c4d1d8ee21cca477c8ef0115346e3b6873299b333645174d198dde))) (q (q (ReplayFast.packedGroup 6 0x3bec2454b23885239fa482cd2d158923a659188e91e5224145424f4587be389a7a1cac7081e2a72482ca4d1422273c19786370736186478c8ed9158e0f7c6348355042a037c7a089051e3e056c1dd4905873618641978a4d1422273c56383df06aa039406f8c69042a3b6478c840f0822104c799868d0b5a17e42fb8105098624127a0c90d121e232c469866f09153cfe1a0834313693ca67328f289e7b1a3c6664f3b892a175a79cc0a3014e09c279bc1510ca91d8e24a87630ba621245d24f338c323cca79ac469109d3cce47588ef1676318c77d848b16de232a794cf270d1e3ca273bc619065e087c3b08ef71ced2dbe2d98b6e891716c424585d29e6305441dd4f2f8ba61b94796c4850e753ca619788990852109c20a8a2513d2269c30c8f191db2399c79481d901ca0d5c1aa821f07ba2af4795c86711193ca6488891311d63bec60086c69e4f34b45384f2581be175a791c4950e3d2ea60ad8ba905313c864148827061e397278fc3df1e3b073c22c4f1b8f7e16342a44f19865e0fa478bc0e706a92c8e4748b2318462c8278ac01b002e0112789c04b04dd1e663c9853b0f31242e485892b05320efc788c0b702b53c2e37a87dd0e753c0e02584ea9b3f1bcc3b6873496470ebc59189d1149e2a1457485bf10d20e6c4468889088a0f741718f0f161a1f64781840496472c8c6cf4f058f7e16344134d9f8d1e3c12591cf0b07363c2c434888d11120b8c1ee85bf1ad60ebc44a86831b3e2f24329806f01222c8c78785ed14761f646b74f0f843e3582786c21f0e3d3c2e43485bf1ad6286c5e984449e1301a44b78680888b223444484450ca93c1e68f8ae29e0b302c55b4f038322065c32c85ed1e0315cc6b74eff85be08b277ec427112d3bee339866f16d13be61cd8ed9865e3b6277bc3570b9f21242e7871a9deb085410d8c869de7080c39d4ef18b6216cc5b14edf8cde3b7a622c61b188916f62de88ca9ddf03642f447cd8f9a3bb603489809dd728f45008b6a99ef087c67b4ee98ed62b3a773c1d7024d136626c84d70d8d33de38d8cf706ad3b9637685bb109d3b8e47589489dc3197c76fc5890d8d3b7639c873305c208b276dc31908ad3b661f38ed784360d4a76ac27104de07bc11f495192a22522769c31913dd3abe43587d911113a4658b858f15a523a675788e90e0e39845938e6b16062ba47488af69da312141098bd0920b23344824ecf84a600841008b9e9d9b3b3456e860515993b36301860b15913b2e18c839308ad3b0e47b80e891d33abc7308eb50e0e39841978e6b1606273c5088a8515ee0e6c30685b5109e1b942fb85f908de2b1c1ef8c6906aa084c10a80b5119e3b1c76188e89d9312bc56c4ec790d61cd439c87a90fc612bc58f8ad91d8b1d9c18c8c9c9d872c545268a11139e1d5c3b6876f163e2b642608cfd0b1e198c32f86cb033e209c41687b11d830c3c5b54ebf8c56140a75ec5c10952120a75dc7b116d13abe7308eaf1d7322545864eb7861e20b275ac89516413ace214842716d53ac62da884e9d5f398444a8a8513fe2b1a756c3dd06a53aae57e8ea98dce213a753c0e9119a23f2752c0f706ed3a8e0ab8b5c9d43231c74fc90102093a7647d88e29d37163c2744e99815202943654e858c863a1431f4e978dce2aac74ac80915593a4e519801b002e00644bc4e91865e16b432e884f0bee3a343634e8f8936003c4a74e8d88de15742e984d70a7a3a026f4c6e71bd13a2e3738aef1d1320245784e87865e213a734ce6902b13a162fb85f91d06069442781590662232c4864e838dd639e2740c49b129225442624e7f884e358a73ec34104a939ee2aa88889cf300fc2b084c5001e255a73bc32f109e0d5c6b086e90dd6039c06f83e716c6318c73ac66f1ce7125c2e94e7191962572737c80915f939b6459886f15dd39ae73088949cd3242c59d4e678d922fa43378b6a9ccb0e5c1cd8a709cc70e6c1c38a6c93ff0f7c4ff4e619cc21a3c34c8aea9cc32c0c3428af68adb15b42bb850a9cbf103c1f284569cbb16342c38b6a9cb72ab4560840f077539664c18c8b1315395e54b87b3152539561d2804b04e1394e581866115ed394658687611509393e18183070421393604980970d69392e2b685a89c9315dc2694e3b9b4a38ea723c415084a2a226d2c8991a223692720ce411c8b2c6c3d98b0c9c8706fc0b84e41963638dc5864e3f858228ea71ecd710f661c5a71dca9f18222a1a71cc98b130638de37387169ba3374458b87b3161136160198d849c6b15ec40f8e3381321ada718c09701261ada717c5c10e022192716c1c3021d38a6255850480b302ac02c4dd18f5a1ef45834da395f219845764d2394ba03fc5474ceb8c1a185452f49e793ce284e1f5887c941f25e433089d494170d24021804506e5281e03c817093d7080c4f54a03843e2e9a4f3c9e710f527fe197839319d527ee207838908ad27de37a85bf095227ce295848293df075c1cf845e93d70b4c11649e7954e1984552474790d61d1a4f1c7591a45008e4e4802293bf26c44f349db9352278a4ebc9a113bd27364e689da93ab26e44eb49b593a227524c5c9c5131526264d68988930f26644c34985938226124c1c9bd130525f64ce897c92f726944bd4979936a25e24c7c8731b45027e4ca809e92eb26544ba496b932625aa020c02f0081) (ReplayFast.packedGroup 6 0x153425a48e99f4217b2236c76f17dd09964828a8504ca30e4581839b1ea62ba472986610b7e11b47b14265920a2a145268a11139e2c0c1cd826515d223a473b8b0c91d324145908b03150a09945748ef9073623a47f58ac707be31a47968f2e9e8316b45744f2f95d2084c3f188670c320cbc2d68f2e9e5b293450889cf0d7e3bec22c84111f113c262c68545104d2cc61098f2c91d324145818a8511d222fc57489cf065e0e6c56383df06aa037c30c8f93149a3be45088c69042a3d0410987e310ce3c2458d8b310d921b1c0e78f5d1e5f3cbc4274f5d98d208541ef8f931df20e6c19785af1dea3d742bf83bb08223cca784c6f5106e1cd2763c6ed109d2cc6337890b8b9a238c42786ed119509964828a8507362c844748feb158e0f7c7878b0d04ca2cc45358fdf0d062b1c1ef832f07360d5406c8c69042a084c77c87e310d2172c5268a11139e2c0c1d78e610c6e3e7c32986550bda2d44315850f02a206442428ad91d8e2c6c1dd890b082203747c48fb9118d3b1e56386f5106e3b1a485c1510d220ebc1dd84111f1223e448580e90f1602cc6b7809b02e12cc656383df065e2a141cd835501b20ebc08b8fdf0d0621a47308f091f3d09964828b03150a2c8456385cb1422273c1328b3115ee0f7c1cd832f0c1a16d44278c6906aa3ec42fb82151eee11bc7534b318b7e0f7c1cd8869065e29ac7878b0d0b9628444e78b03166231a41aa821501b23ddc7f3862b15b227bc07488f716c63b2625f8fdc93df07540c386c884cb0e6c1ef8f0f161a293450889cf065e188c66b81d71df231a41aa8c710d9611644f780d901b614fc208841304ca3b247b58f610b763fb66c98b3a9fd722fc4744fe981b217b27d9c8690bd93c267d985ec9d932c8443485cb149a273c57b8f090b7e150c29f85ed1e063b227f3c8691fcb16fc2f44fe38b7e3db27d4c53f104d3dce7d481da83fb07f47b94f8791ce24cc1f5832f1f0d3f862c78a729faf0e6461d4f87974e3e1c7eb4fdf8b7e39827eec5b70bed3f6e18a87c510513f66014802b06b139760548e5c9faf0efc10a82989fab16b42fb4fd388de13127b0c39918e23d827e8c3df1d953f3e2b585a69f9b390c32c4fcb87ba0d527d5cfab0ca53f263e887329f8f23ec0744fc58e7627ac3d34fc38b8e0d0c4324fc191fe0a627dfc76d0de61f8c39a4fb18cc63ec27dec4151e89182e3058fbb8b1e33f40c186ca9f7316dc37684bf08e53ede2c587af104d3ed61a0870310c93ece25786349f63054c3214faf8c8614e43244fad9f4219627d5c1bf0cb13ea647289169f4f1b2c29f86c89f4b03dc0924fa388de17da7d0c18f019203c274dc03f00723a6c4f64f9f90d216fc6b585e50bd22f2432980d9031e03240b884770a9a0d5404d808d07ba14bc5aa8b5087d30cbc1f44905984624127cdc6eb0dd2151c5ae4b239f1e3e6c29f8b68801b109c21284291f1e2c8c24588ef16d200344aa85ad0bf6174c7cec491098937d643387d911210fa61f48df49f373e3c413854716d13e6610a83569f2f1f6439d4c71865e0fa46384f95815202943664f9387363c627c8c3ed10fa0b0c1dc4f8f8852109c59d4f838b0613042744f6f8a822daa7acc49109d523a64748f591ede394c61c4f6f9eb223a47c1839b1edd37863388de09edf3d644748f6f1f0729e47c18a769edf3d644748f6f1f1e2bac1f5832f18720eec31d889897df1bcc5f74f8f9db22bac2138429146a26dc4fc83af13ce30e42a3866d16d22cec7c5c69d11293dee3338c389edf3d644748f6f1f0626cc5188f7a9edf3e0c51889f513663dba7c1c66118713d667c18a8507363d647c18ae90b7e2a14581863711d23e2c7b14f8d834a02f40ad4f6398720fac197835501b23b645748f0f161a21ac7008a4d139e19d42f485ed11c6180425788fb07762b647b180b7034a0674074804b024d3e2e7ac8f8315d216fc5428b0308da23a2272c583098213927c4c1af0d1a2cea7c3c1a71ec511b61f58c391c0221f433a83eb15d23c3c586886b065e293450889cf1ac23b641aa821511c6239c06c88fb126617a42f68601090a12bc56c876b1f0e03a47b5804b09ce11bc2364f87816e02ec1df884f05e23dca7c1cf590c6e23a46118a7907363e0a7c2c67d11a625b27c1c3eb146a26dc1978c3910fa37d47c0c5470cfa25bc76c80689eff00644be4f7d816e03a2612cc25133d3a7674e80e89ef70cbc1f58c391c020eec44c86750d2a3d8a7bcc8f102093dde05a85b90bf13dd62c186ca9ee71e3c14c4f71895e1cda7b7cc390cea380421384291db22da45f48b3a9edb21ac25785e49ed7358476c8f69842a2d727b3c5b9017a17e27b2c4a90bc93d8e1978ed906aa234c05b890f02b53d8676c8b689eb323a47ac8f5316053d667ac88969ebf24246314f5d865e3c641aa80df02b53d667ac88e89eb71a8444a4f599eb23d4c53c4f59884e10a431b8f5313f226dc51a8f5787360cbc1f58c3910fa3be46b08f1906aa151c10a80df0b9a318c47188cb109e242447f86ed02b63d5614c83be9ea719c461c448b91d6122c59d4f5181c604a2245cc630916231a7a7c92d16753d367a5884f0e360cec4644f4b8dd61ba446348e991d22c0c482cd2d157523a6474890516413d2677d8c451e8f16c42d988c69e531bd439a4e7f91d62cec47788cb18c6)) (q (ReplayFast.packedGroup 6 0x215c00a80130022430436486732179435e00a8013002242d4011832b1326263401285870b1a3974631810320a943561888828a1a3218c42b80150026004432e90bca103004400a8013139a42045a489daa14b03fc091415d802a004c008817b02ba275c19f89a50656218c42b8035006226a41ef835501be42925bac815013d05ee008801500260e5c4ed415d870e040486889b9219a26c45ba90cd1362181c1958363081a43344d885b321aa2744212842d01be03142eb835706aa05ec16583dd16de215c4c9801500260094008854318c6223448489cd0cce057286ac85d11661a0c2fc50d19b0a4342864c76f1309361600a8013002242d4011885710c21d5c3ac8d8496eb005400980112192274419588b7135227341fa8b74a1a343344d885b3218217e41958363219a26c486890d38d0600540098011216a008c42b865d0ce21af44bc89cd104e1ea44d48891081e2e2c4bd50d1a18243345b789b0a19f103c4d250cd90ae218c6b550cb9cba209a864c32b13520e5c20d90c782020d8a840c0150026004485a802310ae218401a80332101431611083f106a5430e4eb8415067e25ea860c015002600444318857006a00c430086190bd6277a85fc0150026004433890bd9ad6277a85dcc3f139942e64318857006a00c400a8013002216b485250b78d0638ea85ac9a9002a004c00890a313a234b44bd833f216730644d050aba15621ea858c84f215f1c3c2eb50ad8ba20d5a855c84f0e16174a854c6e718a536166c289bca14f1b9c75850a58bda277a851c011002a004c3ff8984a143215c444509f8eea261284ec5a30a19426e3b0821f0e3142660e281bf07ad425e07b81c9028942560e48458a12719544bc50918dd21bac5b1508f80e600bc0198289051a0be419349fb863227ea846c69913a1422e2d68609198142260a7814b036a07a27e7c5091f9e1432843cb6f04420864842c0e72107125c2478b5ca1031ea43de873b137941fe43181e9036641dc32a507d8ae6196283dc1bd088141e60f581e70da206dc4595077837207a283ac7c907ee220268fc2211a3d1f6e3ee87db00f941ce08088caa0e311fc2b584d29cf710042018e7b00f941be201807ca0db16b4835c6091fe541a62d1850aa0cf11d426950658b461b8a831c2d707b141861ea82d507b5417e0d986dca0bb0c6482dc76710594166372885f20461c5a82bc3f903a2117a82ac363206e106447550538e3241464258352a09f06e40f3504d886e0f4a825c5370931412651b8019002e2752823c8550ca92d6e10c8b5aa08b0fec3e4887ca0871bac820c331109d40fe01f8b69207540f61f58354a077159481cc1af167540de1b182f306c940d62db84bf0bf540ce06d8f7b86660d527abc0530a113d36394872f0aad3c3e00c801b00850c7e787831f082a109c2148f7b134e27a45128f569e1f0c7c1f584151e4e0e6c55b8f0f157a21ac43e8ba70f523d32818c213174d40be1cd8f0ea05b00c401a85eea04712142f2431f882a3c9c1329023063d40ae2588d1aa05302a405184eb14513c1e3f18bc190ce222218fc415158a1054213842510463be4783831f17813c1e45d901f10d2219c56f821f0ec2223c3d487d31e0d409e10f87611a3d409634c8aeca0472b141cd83dd1e1e105455e8baf90ce2eba5e0cabd10ce2f027a6c2131b3e2afa18fc39b065e1c1c10f876117860d5c80480df0b9e3d3418f884ea04316bc321431f8dd6249449c823f063e09a280fc8bb11193c9e0068f26a03b0ee480dc1f1057e0a6280cc75914f53d5607281229d6707d41114d0584263412006c00d04ca22547aa8eb29fb31ef44134f878b16209a7c0c86b1fc93d561f5832f07361d9c61c887d1f720d4c77e87c30f5a085444b83e9065e0fac7ec900518c63e1c47f863b1ea93ace35d8a09138e291477c889718720fac43e854707360fa421484271d661a747ab8f80a02f181c7ea501582ae054c07450138622115a808c3951875403e2d68a74a01b0b8c202500b88fa15c42674ffb843e1c72006c00d1e4d2c8e4b1804e801b0994591839b001a3fea804c039007a27f4803c21f04d9401605480a710592f563f68bd4a0073ce410f8a3883bb067c0ee50018922138a7ffc031006a17bc4d84ffd815a02c43714b2384ca0e6c5918ffb963a3ffc5624b23964622527fcc03f007617ea7fbc02704e209b4175831e9feb19945ae4b6596ca318a006c39b112a3fd47fb87671db2003444b4f9f892219942e9400d882a295c4f48a25065e2f0c34183af0d32003455c8ab70c523e7a7fbcff507360cbc3b38ed9178631c47fb8ff9144a27a47fd8ab49fef1d9c20a8a2513d22ad402586251ffa3fda7ffc4151ff13fee3128ffa9ffb30042b284e89ff731c476c86a1112e3fde759858b104e15147814b239fea2c8c44b839b0ece3be420a89e9144a269c341832f075e1a640068ff715712c8e7fa8b23112d3fe61ef8eda96470e643b38ef918e210544f48a25134e1a0c19783af0d42185434c8b231572311c7fbcab70c4e3e7a7facd2d15853fce07285d6801b1a8478c860716462dbc0064fe38c4e3f8a7f8cfb91fd6318c7f7c6750f8621ea7f5c67707de21fa7dcc3ed1f271f1443e4f63859a21f27b0c4af10d61cca7aec7bb10f93cbe257886b1db93cb61cf81d708b939de2f28bef88ee) (ReplayFast.packedGroup 6 0x42744c44709934241d44d8832d0b5a1c244274c97809a325a84ec035005e1dfc84e47098432088483a89b10c0e09742d68a0f1326263401a802f002a004c01280110e1e1ba438687090bae270407380df118e2d8c46c8c63009a439c27589890eee14342d18827004541d650789990c5240b281dc031005e00440a5814f036a0452816c035006243fa507c6151342283c4dc90750022005400989a907020cb487d89cd2242277c07f83f513262634012903306a637ec1b1903706ca10640f7911310aa16ac81685fb1982189c81d89ad224b40d446351139326263401a8031004a17b42f3886b0c4e26f44d682210ebe40d446388cb1676238c2609112a1f726a44d08381141e26e487d912510d226c4072861f224e113c852512793420cb44d4838116ed44964d489a10702283c4dc832d21f60f7444688b713a2448e20d8b76a1f70cb44c9898d002a004c01280111876277c434902d1ad6180431385ab135a03fc819835306c640dc1b285fb206a33040f788c7207542ee1e38654a0eb41d466389b0a0eb283c4dc8015002600444d0832d13520e044c9898d006a00c401290bb12f2443c2df89cd0bce17b41fa86010c4e21ac4d689bd01fe220483a8353206637ec1b290350f8e07bc5ae50bb934243e4341908d141e26e400a80130022045c4d490bb1fff172c039807110d23ffc45b8d6b111a216c202907911661b8421c843b0ade027a7aad10f0d0a25e2507c0110026005450789cd134243ec7aa89b0a1f70054009801110d2443c6b589790b563dbe3428e2a941f00540098011134226a40eb86bb065a0e040ae8993131a01cc038802510ee0fd48908dfb08160d4c71389df18fa10342078417083225ec1e983d51ede19d450790bf16d205b44358b3b21f639627b7c1d70c46264c4c6802519ae2204366855f1edd44861fa8c3aa17f26e400a8013002242fc5074f758d1a3dd288fc30307b53d564d080ff0c1e26a40eb83811ea944761f8903e9c731ecc71c510584362da2879c03500661d5c8794d8593be44148878d85137110b62168363035a226288dc7c71e1a150c43d5119816e056288bc1170c6943ee2ac90faa22b0fec7c940fb81f60d8a889c4930a7e138a888c7771309443e4348035006244362df85eca2171c3c4274c17982e1d64884c8671379441e2a3871ea20b004400a801313be21a43148ffea2071dc45e851018cf221ea87fd02d10aa179a85fc0150026004433890bf0b7e277a87ec4650a2d36de1f58db6a1f70ab404f50f98b6a38aa87bc77d0a0d43d608185f8982f1d5c01a80330eb2305a879cbd1138143c63598652a1df005403a879b0a5d43b60b68654a1d705b432b90e18f460f6a85ac051024942063ae8ffa82bb05ec0ae4d859a2a25e20aed0e11372004400a801302ba275c19f89a510ae218c6b589b11e3242046c290b5004626340398071004a26a420288910f52209c4148311062e397478fc4131e3d43a61ce8c3aa1c3004400a801302ba275c840833f00e601c442b90e1080a2232870c33f134a420445b89d11a5a26a2869c6a1113505760098015002205744ed50cd8c0e32a285ec32b06a941fe22e818108ad0f0e3b8898482bb00540098011216a008c6c2907f217a05744dc835d2102217442b88270f5243344e888b71166222c1e18348a19b434c44b50b9862220b283fc015002600441c390d32102361485a802310ae42e4188907f21a942e6195838721a60d8c08190cd136243844c9898d004a181c85c90e521ce318c475855f1b21439e29e853f196943968718459030605fc65450e383120614654415da1c20cac00a801300220e1c869836306c242d4011898d004a05742c789892182438c0818e5ca1c7434c1c390d183aa0fcc22c50c1846a01cc017803305ce08e4193899d13821ddc143415da1a600540098011070e42046c290b50046215c0ae882f20ff115c3d48c5a82bb01c40ae86bb0022005400990d112f241fc1c390cd21820cac8698361046a0d8c07b90b5004600c4017803306160c644ce828721c61b2c0eb8999028e18bc3bb89c0a1c7057400a801300220e1c86990811b0a42d401188570d7e11641ee8c8f104d05761c390cd13624304870832b21a60d840ae8993131a009436686c7034607548718dd908aa0d4c0f7868d0915438e00a80130022361485a882d004543868698015002600441c390b500460c5c1f88456a1bb1a1436350d981ce1752869c0130022005486e89d1210242f442e840d116626a420c8417116e26e41c38d85216a008c42b8861006a00cc86689b121a6161c2c790d9131226f439c873b0efa1ea465f897ca1a743744e89081217a217420688b3116e26e486089a9002a004c0088d85216a008c41690df08a6434c36550d99326263459d88eb21b1437e41684530d99437600a80130022106c4ed50d9802a004c008815d216a008c1958993131a009486c8f4b0f821efc4278c631e8e039c10c8356a1b305746c2832b131a009486c50db912a274286ccf4b109e1c6410c8f46a17b42f486bcbd313a142f61c3908110ae42f43d488a511110f261e482b0a17b005400980110d06361485a80231052209c86c89b9217a276c00a801300220cac6ec90b500460c5c86b50bd802a004c00890bd03aa276a86cc57b002a004c00886af013e20544c250bd90c6)))) (q (q (q (ReplayFast.packedGroup 6 0x26b41318417182e139400485b902020d942fc868d213a23ba272c5cb0c1a264c4c6858911b23e2459d804d0b0613047ba8f8309ca1b1c2fb8f550ebe150c2db88fd129a12722c4c5cb1326263447c8f551eea36bc2c44f5583aa113c07483548b1323e42e58993002a004c01280111a1603a41aa83f507e227345b4910f0b1225e434286ca9a17018c1f9835508be061c685831c982f26a44d08263082e07fc4dc860d21f6283c4cc8993131a00c4017825d0752305c7c48b3b09823dd484b85fc982f09741d48011002a004c46e897b04c610342e589a103fe26e430689a90702283c4cc832d02ba01cc0388031005e23e489580f7182e05141f981e903660d541ea89ef1eaa102a895c011002a004c131840d134207fc4dc860d13520e04196898d004a0d9481a82371382231c43785b90bf21a0c34288b312f21ffc88788c0982f26840ff89a90702004400a801311ba25ec5078999065a05740388031005e03dc080814501d207a40d9835507ba0f52131c9a103fe26e44d48381141e26641968071006200bc1b180f721a2098c12e83a9028a1c260e481e9036e06cc384426393420cb44d4838103fe26e4306836302020d842e590fb1326263400a8013004a004413183f507e2273488789790b6a1a1477085f716d2238c26084bf167608ec465426393420cb44d4838103fe26e4306836302020d8487d8a0f132626341aa826308ad23764d081ff1372283c4cc832d13520e044c9898d002a004c008840f07be44ac4ef8c170c0218ac4d6845903aa073c6b0835517c60d8c22b80b504be098e1318dd901d223dc47e88eb11ba01347c1512ba256305e0398071075e10144d483df1342103c5078999070200c40178c16a25726a44d0838107be35842078be3046a07fc2e5802f002a004c00880330c5e115c185825f133a44441434709935226841c0815d002a004c008845918ca0f7438451298d123042893c3f11df5444e196910987023212882c2ad07b543fe48f8222a17319c461f4b7590262dd20fdc1fb213941d6156843907b53e6e3338c3e8b930fd422b429b85660f620ffd0751362268435d8a0f13320cb44d4838103fe18b44d685c913a242e478b90fb1f36105c6ec845d03b6244c48a88db053543ee19683810832433e08183629f3726a44d08381065a41d44d88015002600443038a0f133207fc31685c913a242e478b89ad0b5a264c4c68031005e3e6c46c8b3b098217dc2fd855f01ee040427184e9092a1244243804d137a09741d481450db2433c1a983dd07ea3cac4e650cf932626340128f6984363da27cdc9a913420e0419690751362181c507899903fe18b42e489d121723c5c4d685ad13262634012829b11ae236c47584c10bee17ec2af810109c6124424388e3118e0fc410b83529e2f0fcc78b429b8c0e16b44c9801500260094008829b07ba0fd41f889cd16d222dc24885d701be0d444468f9b221142e64d68765138242ce3ff89c88537181c1aa835301be264c4c680252166231c10a8217009a0a6a859c993004a121c25f8cb509c6139c29f9105009940ee4c6802506be07bc8924263861608d401780330eae098c143899c9eb31a8426085f68b9342cc4d4429b96d2439c7ac41ffa0ea26c400a80130022181c4d08a0f13320cb44d4838113262634018802f004a00cc81d83a903fe215442d85c90536274420d836306c2439407b8103046a051c0e4845908ba0f741fa83f1061637644e68287111a22ec3ab889100461ea48698b3b16d2439c413429b935226840ae807300e2005400980110d520a6c206840f116625ec45b840b07aa0f4c0b690b88537283c4cc89a913420e040398071006200bc00a801300220a6c45b89cd08160fd460bc459182e301e0e48146853726845078999065a26a41c08031005e0054009801106c603dc0a381c908b20f741fa888d139907fe507899920760ea40ff825d20ea26c430385ad1342283c4cc832d13520e044c9898d006200bc008829b180e051c07b8115182e40dc1b285f90bf6066c1ee856506a623bc0f7909d924e08f2603c9a913420054009801103923194603897a98cb0e042078c64980f283c4cc81e3039226844d4838102ba01cc03880130022301c1ee8459081a106c4e8909d02e60f6c85cc303013e203c159509d916e1aa444486530db615bc8774c07a13a301c44b89d0a13b26a44d0841b180e274214dc9a9141e26640398071006200bc00a80130022273420583f5182e0a6c0a34c1793420cb44d4838102ba0054009801101ee04540dd83630382103c384c3d512f507fe00a8013002226845078999065a26a41c0815d00e601c4018802f03fe26f443389cd08160fd414d814701ee04540dd836303820f54867429b941e26644d489a1070205740398071002a004c00881c903c61164206840f083625ec4e883d507a605cc35483030566388c04f41ff941e266481d83a920ea1c1c4368c1720ea26c430389a1065a26a41c08993131a0094384835306ae31a41f883f301be3e6c24b848f11ce238c49988cb0dd61c640ff8495135907fe37589a1065a26a4039802f002a004c0088033213a008c3d590fb0afa42e414d81ff046a27043bb828705fa0c9a87dc035005e00540098011222214327cdc993131a009465a871f1f361c6a60bc0150026004460b875f1392) (ReplayFast.packedGroup 6 0x443ab8075137a26a40ff815d10462c944be8783043e0c647fd89ff10e609a44c5897b046a0dd421a84331016027a592c823002a004c008898503fe0574039802f00662c9276dc6711db542361888e5c9db744844268c449ad7427435d80150022004c76d898700ea26f42e589a902f6264c012908d139a0fd4645898b1ad6103422c81d12182274461f8b4917ba41143e38f84a18307fc21f843d101e027a6b5c0150026004403a89bd07ea322c4c589871ad6274485fc809130935ae35d8013002200542e58075137a07fc0ae8993004a30fc5a490450f8e40b431389ad217e25e47c285bf190635ac07b885106ed42fe4c9898d004a16d45ee866d1eb21074851c41f16d5423600a80130022427476d81ff02ba00d40188869221e25e42f685b510b6160c1bb80f71c5a17e47ff908c8b07004400a8013221e25e40ff840d17ba274421f8fff087a160a84ec0150022004c76d8987135205ec0ff815d006a00c401789b903ae427485189cd10d2443c4bc85b50d0a17dc36584bd0afa17b4816885b0c6a0ddc283840d08b23d141ee897b1122223421b8841117d428e0bd81ff02ba0fd422c840d06ee214485f8c3ea13b26e476d9092a12f22d4459509381ee004c0088015021e38b40dd8d0d179225e276dc075137a004c0088015135207fc0ae8031005e2704439902d0c5226e4702814501ee042c68689790b7e443c4e683f51916262c76d837504a2209404f4edb80ea26f40bd81ff005e00540098011006610341b7845706160a0c4be89ff12f62f8421b89d09c0b07fc0ae8071026607a40db837696eb19c465a4b5d8b5a17ea592c24917ee40ec14148258a520f0e2bd865280eb004c00a801113b60054009801116ba219c4e683c313a230fc5928edb16ba21ac4d880110026005443389cd10aa21440ff815d006a01d401986710cce26e44bc86a9104a195432983070aea06ec29790ef06ee202439b827b04a90f0e039807116ba219c2058b251db600540098011139a3814011886b136205744c9898d006a00940198b49187e44543d487c30cf6199c39b8c6312f20f0c20f8415083a25ec47583d507a615640b682ff013d2c9676d801116ba219c702886b136221440ff815d06fa0dd407b8b7513a2181c66686830d1e424c4dc810f026e04c445e86de932b06840d18898904b2d7476d8855132a01cc038801500ea19543298b250aea20942974b75802a004c0088b751309424e00a801300222d7443589b10c0e219c4e6885503fe042c0dd898701ca08dc8494b7596ba214476d81ff02ba0dd41be80f710d626c442985ad0c0e17ec25e87550ee22dd47cbc10b07593b6e2068015002600445ae8867139a38140118f9713520e5c1fa90971db625f284bc073207607fc0178033211e0db4143503b85f60c9a7cbc40d002a004c00889db07870054009801116ba219c4e68e0500460e5c1fa845706320f0c4ce4e05802a004c0088e0513093e0e41b88b29c0b2d7400a80130022219c4e6803500661db439b87a9169226a26d7c30504a935961838254980f35941be4b5d938200cc01a8bd1002a004c008876d0de61cec5ae897d21e6301a60bc1bb021d301e0098011002a1ea40118cbf13b52d7600a801300222d744c242eb85e60baa0fcc1f903de0d4a175c2eb08ad2d7601a80332205283e37a8f9686730ce42d9884e934302d45ae494d892a308442485d691bb19c443f482582ba203c40890eb013d1c26412845e8b13072463045838d5a027a272c66710fd08de2d786670ba907fe4d481ff134208dc4e88c131371098e18c8e04846f004400a8013046e098c81689de84c726a40ff89b9134218341c082370e12098c1968993131a00942d68f170b060d9466685fb129a3e24272858901be32d481d8491223a0d4a2c1c5ad0022005400988dd12f626a40ff89b9134218341c082370e12103413190fb141e2664196815d132626340388031005e009407b8147182e07240f481b31b261b241ea8b3b07ba160c77d4709934207fc5078999065a26a41c08071006200bc1b180f70e12051a131c9a1141e266419689a9070200c401784171bb240dc22e80f7180d08de4d081ff137226a41c08a0f13320cb413189b11b5e09741d48f83046e105c11c8360846f26a44d08381065a07fc4dc860d1dae3c5c87d8011002a004c46e897b132626340128b3b1e663bec5b4823721ce0d8460b86c69f0716b43068031005e1a346c99097199d3b5e1f88ed69b5f07fc131862f134226a41c0832d1b5e105c1b090a3218136be4ce89a913420e0419681ff13720054009801104c626c478b862f21f623744bd815d00e600bc0198daf06c60d8408082351eea3e0c0f7835313820f743bb82870ffe0b44193843907a53e0e2d6860d132626340128f330d1a17dc476c4c311da08f27bac3f106a63d5616284569b5f07fc131862f1372005400980110c1a26c42d688dd12f6305c2fb84bd130a00d401780750eee141c3ff88130b4d305e206815d00e6005400980110d0a25e44e08b75102a20240b682b307b525364d489a107020cb40ff89b90c1a16b487d8993131a33342fd8f890d1a23bc4aa8589196a118c26245899326009435f8efb07e2160e63e835289cb18344c9802506aa449c6544263934226a40ff89b90c1a0e0487d8a0f13320cb44c9898d0c56)) (q (ReplayFast.packedGroup 6 0xcac6b54b5b86562d6c6b5cea913152d6e008885d10c6011c5ad83c90f52215c43080451ad617942428f0d12fa26143bb87549ad700441e487df10c6011c411832b10ae010404b862b0c4e261c2d3839d138217b428380d906ae087c4e8d11112f92706008885d10c2011402384fd132526e6171886310ae1fc46d084ab0bca17b44d2c62b01e1268631581468793004404a885711220f244e089db134a218c4308097137217b46c287a71342087440e49a180220cac4d2802310ae22444ed89d10c020f7443189b90bda121404a83c910c2025c4e08d850f4e262c4628983072e0d4c4bc85b5109e07d41aa84af131200dc4b5894713aa343434285f71ad63eec77084bf057626826b5c01110c6215c44889db134a008c4dc85ed090a02541e48861012e27046c287a7131623144c184b112ea41bc6b54d858a9a14b26b5c011138225e44bd89d510ae22444ed89d10c0226e434285b51f6217dc68688630bda0f741958043008200dc4b58947095e10141a489890c6a0e5c0ca8ee1097e05141aa83a7016a3dac4be43c985aa0f225ecc2db064d2d6e008885d10c201140238757132527464318857137217a24e0c01110ae222444889db012627044e886cf13723f924e8c0110126215c44889c1111226944e2c8a5117d26e61ee832b01b20e5c1aa49a58022215c0498097134a224465389b90d6e27064318655171626f60c881709373276c4da89b913aa2f344bc49b98836430a4d4c2b905c9269642b8bac93330b4c15849938eaa26124c6c6190ba9173e1c38cfa8acb157c81c451b8d4611ce20f889a843b22dc44441ff87ea22020bdc497091e2d6a0aecb511baa17b204fc51b08e501d62d187730a0d01ce2fd85650bf101c62fc8589024500ce6cd88ea805f16b42eb821f002a123c1ab835b10960ccc871871911960b3c471402580220114021832b065a0cbc4eb897b10e2357200ac21906620d5a009c32f1d51004601286070022005400989df004a1804816402580ea26f40ff8015002600440bd802f006626641d3897d1352087c3b089a513a200944e286e721361ecc3db89cd1b0a01d44de871b17b2173c073908f109d00960088015002601d44de81ff005e00cc4cc83a712fa087c4d48c6912f62704012880b1c0900960088015002601d44de81ff005e00cc4cc83a712fa087c4d48c6912f627040ae807300e235ac716880b101a027c0b6802507aa277c887840a804b27040ff803313320054008801302f600bc4d48075137a0e9c4be8761134a274410f8c6912f621cc0ae8993131a00940cd810b02da0df41ea81c7046a0f740e481e3043a09a41ad89b9061a039c3478e669c5b004400a801312f226944e88699134a436a6b5d0d7134b27048598011002a004c03a89bd03fe00bc0198999074e25f43b089c11ff620244c545838f920fdc43e40339ad6004400a80130066277c08b89a5139a07fc4e0887302ba43ac7168fff06fa1034713858313713ffe08b89c1005e07fc12483ac9c5b004400a80130066277c08b89a5139a38b407b8011002a004c8878979212626e47ff89ad13a143ae0088015002600cc4ef815d03fe27044398117134a27348878979005e0f741ef897b075a0924875837d182e0f52875c1ff081a10dc5ee89d0a16b20d437049a5938226945a44d6b8022005400989da939321a443249a5802200540098075137a1ef43d989a5139100ce00a80130022276c0728075137a05ec8608117005e00cc12e83ac97b301d44de8993004a0d5c1ad884d07e6175c24b8d6a806705ec0728075137a00cc1ab8f1704322f6424b8495091e42d2019c0e500ea26f44c98025109a175c24b8495091e00cc46b8c6300a2074409450b5932626340128c6316d22d8c46c80f9216943061f8822106b5427e07e909e8363055420981b0a13f1a6c666421d862608741344261824e098422e509d8c520eb2847c075137a264c01285451ad7123c0198c6296cb0ff4070835a964b0bb444b49b182e219524d6c5b5213d26963fb898a806b1224374871a80672634012833300630cc45b1402f805e2d944d6402f935200540098011164a00c4011908f12fa00cc01a802f0a0e15f482e40339ad626c42d690eb03fe057425e85fb138203dc26583771c0a00ca4cec57d0a0d00c68758031134a26a40098011002a0f7c1978075137a35ac4d8817b03fe05745b28989218200cc1bb837513fe0d544ce80e5048e42744cc4033934a26a41ef8b2500ea26f40bd802f00661034817899d051a0c2c22b50c1964a00540098011006a00bc2cc850709962612702c1ff086a10cc04f4b65964a005400980111ad626c44d4817b00ea26f40ff802f00662d92018c013002200540198b2500ea26f46b589b1135205ec0ff802f006226b45b2c75f16ca4302018cd6b136216b48758b2503fe057401884bd0bf603dc4e0837706f209442658435013d00c64d881ff006a00c401785070a12168c2cc86311c0a26e40a280f702163cf404f880713a143ae0098011002a07fc4398984a183267414482491309427e34c85f8a13b042c04f4b2582f6005400980111ad626c44d48b251392427484f899ca13b1d5c00a801300222d944c4877313092d9603a89bd043e264c4c68025092a2e943b18f0d1092212c37586e90a8e175c78b8ed716c92c960bd80150026) (ReplayFast.packedGroup 6 0x1ada6eec0b101561d5c285874d147d342646a8d01a21e293a46ac87711aa28fc3fac06d00de1bec37987f491ab342446a885f10a637742f28a2f1a0238fe047808d012219c43338a370d523a4a6eec85f10a6023c04680911bba340489f86a91d26199c5178a3f0bda1bec3798e3ea27f217c429862f0c6a17b40758b949a0330dc52186f51a0137766ee91411475377630086830dca023c04680910eb21ef438b8e0f10f644fc51b86a90c4e3774749513f8a86135405089910ce219dc24c894f208a01a2684c47b090a1b940379141147612d46848a47227e1d5c3bf8cf31435342624286e50eb234228a0c6f3147d44fe05880af114a211a89ec66710f544ee3388c36a27311ec25c4c4f90be313a89bc16f0cb144d623d84b4a26311ec716512f901220a4865c7ad14851c4e1ae91310e260ea26eec667145d317e30680ad0156023c04680910b5a19c42ea80d9028e03dc08a85f91a1a034406786830caa3a4a389c35d22620dfc8878a4f144e37741fa8a4b0e2628dc45b8ffc8e27443c527835d2262289c1bf87131bba0fd452587ff148e0fcc1f883dd21f6183462f87a92195317e448880918bd432e4e9899121aa432a6eec32d015e02b405585cf06aa084c06c82871bba051a69ec80914851c4e1ae9131065a289c1bf910f149e02b4055912f01ee051c06c87131a7a28ba899c3f506a934f63ff8ca5148e34f451d47138c0e336c1aa8357090a1c4c1fa82131476292c37988670e7144c605680ab011a449a897d10f149e02c405587ff148e1d643b28a3b14562ed42858a2f097a44b63038b5ca25702bc0558249074e0a2a7ccc3311f31226e215889a99b702b405585ad19b6175a893c14f029a031c08a511d874a012c0924d4987363522888c87310c9443e44a80b1015a1a0c34786dd146d440e7d08bc8a1e71c6c4258356a1df142c833850ca1d715e424150db8f561e4265ec61d197936be1bc8daf06ed435e15787a6a1930d141a389d6a18721ec43f87c307de318a859c3090896026c40e50938b8e17144eb45bd8b7616f2847c33b109d39a6324863f034e05f47345087911a22242018b92a0fb168c31386daa0e3287c00c80170036275a760c8271fb620a47db85851d8141be43f90398d7e1162816cac51562360454d494d8c3a25327ffc02d00561c7a19cc339066e232a7fdc06913021f2a7eec70d20a13eee2df907d17913d263018e7a9e2b285c00c801b002e261a787c32d07020d8273dc1d50ce61b22733c86310b60dd41bc81c1021d03ce28690710a11033606680f293a322dc4e84e31862e2daa707c4631fb93816047808d012216ac2df85f71ad71a147494011802239ea65dc0111e1d2f560088bd48fb700443ed44458022111265cc0111e290256008809497cf004471840938022024a021c0110085282e0088a0a812f004404b404580220112023c011008d1f9e00887e6974300447074b9380222f9a5b6c01117252d5e0088ba080fb004403e4b5580222d52519c01116d927062d68cde842f03940eb8015218204a47a488d900a101c64e980a113220e9c50f8a27065a040c86a835311de2cec465821716d100be7fe85ad0c0e31cc05880ad0156023c04680910c5a285c07285d7090a274437080711d261a0c07c85f7005e32ba4dccca90b5a175c2a18463090a130424a8a3f147626e451989d1146e19c45258867138222341998fca93a302c40568cba9383274c4c88867111a22241ee87a90fb20d54521884b0662232c4ae85170f2126e637989d30142264411b86691496219c44683dd06aa0d6c19983310426232c39c88e30ee2086c50d49938b96264c048808d011e3a4c2da86830c0202c40558633142e03942fb85f901f232e4017c0e509aa16d463989d3014226443ab8ce90cca19a42eb846313720f744468867147600bc50d8777147d26e64e980a113220d541ad833102f63a3a4c9c091011a023c74985b50d062d5a4bcd08719510f26008885d10c201140238993002227444e083c910c6215c4ba8979111a35ac27e85ed1ada065c5aa89b89ad7215c4bc888d13a227041e487a910c625d47028d6b13aa18a471685ed1c9b065c0784e2d8aaa12d2702c86310ae1fa46b68dd5896a17b26b5c9890eae2d6e5b8802292f300444e889c113060f24420802312f21b3c4528e3093a300444e089830792218c42b89750bca12144e88be716aa008c462898a93a300441e4886310ae17942aa89c1096a12142f489830f52011c0208197111a2d6c28587571e1a27425adc0111382260c1e480971086008c2d386d312f12706008809707921f643f6852f12ea2f544318857138235ac5ad84af0c4e17b4726818f0cb135ae008809707921f643f6852f12ea2f544318857012617a40c781970cb2223472688b70d712d6e00883c910ba218c42b8861008a011c5ad85ed0e4e264a5adc011079227044ba8bd510ae03bc0cb888d0d9e18d24e0c01107921fb43f1897517aa2174431885710c2011402389c1130a1d543938dd49383004443180470082025c7b684af0c4e169c864850692f3004443183c910ae025c4ba870716b616d44bc86550ca6153c2978b55031e17b42f489c109692d6e008870710c60f2442b897516b635ac5aa87df096a37562f685e510c6215c0cb80ef031e223431a8655116e25e469c89b49ad7))) (q (q (ReplayFast.packedGroup 6 0x448450b4b798b8e2de2607c9d30142107420f8b3a873f1da4025839f181d2cc623185fa89b714ac26d494d8f5200bc63d474d87ca21f2038c55f104d00be05680b1005e22dc45d8c4b0d061b745278a47011e023404886991d261d3451d89e300e228bc43486290b7e194c2958b3080e300bc05680b1116e22ec62586830dba1804046808f0122293c34c8e930e9a28ec52386a10d46289c35d89d3014226442d6894d18860f741cb8071022e18b46278a2b083a106c24a9043167623bc2eb890301be04148924071805e289c048808f011a22ec45b8c4b149e1a64749874d129a310c05680b10d061b743008a3b072e0f742e589d30142264450b8633206603945fc84d500e20d6a4e8d123143d01c6038817a937342bc676494d805e289c05680b1116e22ec62586830dba1aec5238a4f0d461a84046808f01221a64749874d14761ea44a6862d142e0e8c3ac89b90e32212c67649b9805e289c05680b1116e22ec62586830dba1aec5238a4f0d461a84046808f01221a64749874d14761ea44a6862d142e0e8c26a85ad0c02274c050899101ca175c3878c53066605ec1a5807180e2320a4a6c5cb0c021d645158633092a30844a681170e3e28fc4dc837f13a12cf6295865293a3274c050899101be0d447a58c4f083a2cea4dcc7590c021c7c1098117072e3c341a88a1b189e326c6a840718b5a18044e980a1132228ac3168a1701f2039462385d706b60054247817b043e231c0c188d900a204a2017ccd9167a1ea405880ad0dc21a0c7fe860113a60284047808d132202444e88e9300e222344348867145e28ec652802f14561254610894d0e3e32d476486eb01be039c1108ff480e32cf43d48ffd147e01c451d8ca5101234845214993865a0d82038ca3f167a0234047809113a23a4c2da87a9016202b437086831ffa18043f18a4700e218a43138a171456343c513886f058233042fb8829143e12f418c8a1b0a931dc45994071967a1f6452187e3148e0234047809113a23a4c05880ad0dc21ea43418ffd0c0228bc4c9862d145616d466785f71d9231cc26080f71a1e0f7405680ab1372036406f80e7028a15240388a1b197e289a2a4d0e70a221994248854899c70c6422f4993932628ba59eccd91ffa08746718b3c99b3293c668c0b1015a2f4c3704c43811e02340488c431a763a4a657c6831895310e527910f111e2244367885510ae2cf451386550ca614ac6968a2302de25d41578c42966302b405886dd00de189c2df91031ba91d3605680b118961a0c36e8a2710ce1d345178629179216fc3298caf1bea14ac527808f011a02446968a23078e05bc0878975103e263c5984caf8b7e194c035809100de35bc29785ed18df007c078474d9896291c04780910e9a20724adc08f011a01b444b8d2d081a33c45118d4d02de0f4c1598dcb147e21cc4ad474d944e293c3a68b319832287a3a6cdf5144e293c036806b0e9a10124adc98f06ea04dc087474d9bea0f743ec878b10ce1c1c05680b10d061b7430088770d760b044e980a1072e1d345988a170d461a84627840d083a2cec475895b122231bc22f831914360e9c6d58a3e98df114c0ed882900c601943e74c4f93a6028422b845921ca0c447b94c3b9222076a598c61f01ca2fe43facb3106b51d3616087570eca1d9c39a8a3f1456286c109846d225633641ad47418ece32fa26dc2af12e90b061608a2f228228ec3a08a2b092a1d34037913909b633443fa8a4b10a61b9461d8a470e2e1ea46538c4a98770b04517914114761d045158a3f0df6290c3728c6e8e83136c51f806f22820b0489c80b1015614343a085048e9b136c0378091147e1bec37e852f10be02c4056808f011a1a0c36e86531ad628da26dc06f012228fc37d86fd0a5e136c51b8caf189e30ec6b444db947e1bec8a08a3b09b601bc1609139145e1b9405880ab194628ac8a287190eae1d342835145947e1bec52187f51496450451d88530f521eac5d68a46995f450451f8c3b148e180403782c1227228bc05880ab0c5e16b43b98caf0bed30ee51f86fb2282278c51d47098e121b2a5fcc39d187603945fc5143819e1952160d143058137761be827b06ed33be11a82868583290c6ee82c1090a450451d87f51496214c372910f149e32948a28cef194d45168a08a3b118a291a6eec06f22820b0489a848514761b943138a372286136c38d8c23194a293a160c8532282217c2f68a3b0bca450c1604d47881a389a681c0b1015612bc2834b958832073422c48d582de0f623fac0b1015a1fd446a86dd146e183446a885f10a601bc5ca8a2f0bca450489a8ddd00de217c46a8853172a28bc2f29141226a28ec24286e50e361c5c3de87b3148e290c37d8d47043e340a5cac7f5015a02c446a86dd146e19c45ca80d90baa2e543fa85cb10be023c04680910b5e3a4c6e68654972b2e5450b87f5015a02c446a86dd146e214c42f85e9145e19c430c8c46972b02b446a885310be17a451780ab028e2e543fa80ad0162235436e8a370212317a46ad14111aa450e37d8a3ea07b0cbc81e513f8f8e21ea705c66b10f534261fe8e0b06b5235646a8a3b0dca290c26d8c418f661c6246aca3b015e02ac03687570ec228fc50d86ff0e9e08c414347f590ee1b94046809111aa34248a08a3b147e1bec3fa8a4309b61ecc38c8c410d9e) (ReplayFast.packedGroup 6 0x2192695c41b1e1d348619f8c029a1f18346864d018c5617a2678c24306e9327e2078c9e99cf0cb413648c3918628fa18ec45908be0bb418e4cd19bda174a4f1c58f0ebe209a461c9d1149e278c5158cd10eb6230a66cc02f1c0a28da668c9d1149e278c515802f146e1ffc4048a471486332e2c78c998f56209a4f1c9d1149e1ffc5238ccb101202c40558a4313c62314242850d0eee3262665c9d1149e1ffc5238d3d0e3b1d6438e4ca5868a0f4a635c587104d303e16482cf08bd11ce34a8472976f2da446c802693a300bc635494d872a3b6a3a3c6031e79136e3e08c628253171c2e2897480df1f4c444402f825228bc0178a2b0c4e340403780ad016204a4517802f1456189c4e8402f805e292c51384db14460f945db8a4f129a1d1c43e4bb7944e0e5c0178a4b09b62edc51148d1830611623a3cc0f143e289c1cb802f1496234426d8a2307ca01bc0948a2f058202c405688b9148e1d1c3de8a3b194a1b74665873b04263582665c2c10bba12a45dc8864994b22940374c0f944e0e5c0178a4b09b6288c72f84db14460cd4513840f072e00bc52583e50d7602844c8887d05922f5c1dd8b770a8e05f4469891708b206740ed48d1944e0e5c0178a4b09b6288c4688a4f176f10541f28129145e1aec0508991221e18a422c887d142e07445eb8bdd08ae151c1648f8491a3136c5118a2700de04a451780b1015a21c44508a1f0dba0e5c20783350c52234226dc4db149e303c6738bb6981f01bc26d8a4f1172291c453802f149604a451785bf0b8617044ba8cc510c60f541ed83dd055e432c43e4bb7825228bc5db862900de136c52788b9148e1d1c160806b10ca0d141a3897501e217b42548ccb147d2ede26d8a4f00de02c405689d1914a1b724adc3f5126f0cb41aa44db80de224c0178a27117a208c5258129145e1aec4e980a1011e0234048910f0c2218a43678a170746225444b851b13a21a8434c840d083a303c4758e93128224dc2df8653194a256c26d887f0a8e19f40319057030e060c5db831c89b702844c883dd07f20fdc1e98b690f72136c521495b825228bc03786cf194a16fc329802f1496225c20d8a1f081a21f41ee895b09b60f4a657c7ad169132960b78bc893a30cac19f89d08e8f00bc5258a27025228bc4358b4b147509be0c38f8484db3fa41aa406f816202b4370806f0d5232ba037c129145e3ff43138a2b0c52285c05880ad0dc21a0c30089d30142023c046899101223a4c2da8ca5148e1d9466085f90bee3b2450f80fd01f228fc260806f046a092450d83a5009609b4137830f16760854463406f825228bc7fe80b1015a1b84048808d0d7218a450b8601011e3a4c2da8683005e32946608a1f10e2189c5158a3f0bf203dc036806f11622024695837d0fe614c451d88630e8e2ee2652c08d012202c405686e1184e1ae2094c129144d25de44c8971835617e20d6c8990d462cea094c02f149604a44b886010c5a28ac2d68c7b12ee06b263dc3f90cf621fa0d6c1ad149e00bc5258f5b014226446528b6918f532961fb887d0f761f145218a470fee28fa628c3f710fa0b2422f49778cf212442e94971835a34021b3c0ad015601ac0a7814d018e03d20d6c129005e292c16080b1015a25dc45c8a47144e181c2d68c510cf619e471f86dd0c5a28ac3b28a3f10de06b466785fb00e612f44b881af225e0c6450d836719a21d521b3c2350492287c1c6836692e300bc525912f0d4b274c050899108b70c4471841ad947e25dc303802f149604a445c8a47015a31440588e3f0dba18b451587650cce19e433d85ad144e224c08b86bb014226446528c6311c625c446d81ad0bee130435281030356067c50f845b0632286c8958cd18ee2332e6958a3a88b720a443c845a8d4b00bc52589d3014223ac188912e835b1d940d685f50d4a1614274905d009932963e283171051326e1bb8e7d06e53146628897698e7181c65a4c4381ee051a4bbc02f149625dc6138a47186e33925cac7330e7609fc3c34977805e292c05880ad1c7e1b824b9d0ab093504a609480b1015a1b844b98a4f142e18240178a4b1c7e311a4b9c12919a1098610383da8253285c09483a3144d04a60178a4b199619e4333867b0b5a285c30486bb014226440948a1f01fe33042fd807312e6289c1fb806912ee09840428417112e1a92130c0a113a626446319055066e239c4948b69207e2cec1b381cd04c208f24b9c0ff00e633040178a4b0d7621f451380a1132225cc164806912ee30645ca86a492e7274c0508457082e106c20c88f512ee1a92094c02f1496285c046808f0122332c3338e930cf219ec2e580b1015a02844c88a27188625cc04380891eb6293c45c86a9148e1b74599863311ce2da44a288d902520fd422b835d065e10c2094c4d5063201440948c7310f904a622a812898e71eb467241298c1203940944973805e292c50b8609144e023404780911996199c74986790cf616b42e580b1015a02844c88c7311721aa452386dd0c6613545998b6911b225cc07e81cd0bf2049c0d78d5500a12cce1fb8f9292e721c444986bb0582274c050896512e62cec02786a5062217dc25e905d105a286c3ab8b33147d31ce5138a4f18e631ee607889698e7285c0178a4b144e332c33c867b014226445b483f710fa313e1668c4b81ca0d6a621c02f1496)) (q (ReplayFast.packedGroup 6 0xb040358a2f176a340c30084bd18d2308c66c8a23149e0cfc438886480d700bc51b8a270142044c1ae8367015a02ac30c849100da0cac426832f144602bc523806b06b603640728a17016202340a283a714361d9c18c827104d2117c22b802705d6073c46b892313a210c2046c02f146e0b04047808d012203dc09b87471a1a293c749887119522194100812881630d9c51580b1015a02ac6b3850a815f3134525802f146e02c40578c3d108e22d4633406d8922313452588c314760b040368a47187a3854399406d81420d4c035c8230922044c51388c314760b041ef8a23067e1c4c432806b00da00741138201022e0eb47334713989a292c1ee802f022621c4352c8bf111901b6352806b8226289c04783df14460cfc1608c4d149621941ee88c3147601b40358129198637d415946a5944e044c1ef8a23067e313452583f107e60f7441184910142230c51d82270406286c8268bb70f52317a248c02f144e023c0508113189a292c1b38a2b118628ec16080af015601b439a87390f5230f452184a318d2291c5dc8a2309223c5c1a98ced07ba0fc444688bf209a0acc1038287176e286a248c091011e02345138113118628ec1b38a2b05821ce42518bb90e6a30f45238485005e28dc30c884d0bae174c073834d0cba19bc7498c23149e21c443281290e26116435286910356333a050c3671456230c51d802f146e0b041098739095e28bc248884d069e186405089918ce61752248c8c314760d9c51582c104261ce42578a2f144e3c5c050c8c314760d9c51582c104261ce42578a2f0e6a1ea424888c314760d9c51582c104261ce42578a2f005e28dc30c84850b5a175c1a882c1118628ec10987390122023c0468367145612bc517802f146e289c39a8c3d148e186432e8e930cde044c2518bb9014226446118a4f10e2219409481ed0e2631f422f88e3063243fa389c5cd005e28dc35f85f7097a32cc51f4113989a292c51388c3147600bc51b82c1015e02b40558a1f07020cb4089860118aa28bc78b8713022e16b487d8cdb090a175c6c480d90cde385439a87a9187a291c4e983510d4a1afc3628ccf01ee05141d48287046a397e787845310551a96513802f146e364c352845e93a7289c1c0802f146e43ec2d6832d1e2e274c05780ab014226441a983f1176e3bec50d8287046a3c3c20b844f1fd938564618a3b04261cc462d835299b7287c5138381005e28dc089860106ce28ac62a8a2f21f616b41968f17118628ec16089d3016202ac05089910e721ccc28382130f5230f425e83530922291c2fb83f10cde3bec34686bf0d4a2cec20b845c98ab289c50f83810226180419683671456230c51d82c1095e340c39c84bd042633647f483568e27289c1d58a17143e0e040898601065a230c51d82c1015e02ac0728ced04261ce414684851c2a286a089c02f146e023450f83671456230c51d80b1015614345da8485145e186462a87130226336a62ac367145602c4055850d0122419c2854c4d989a1ea472f8a2f005e315451b4c4b87ea0e546254e5f86ce28ac4618a3b05823d8271fc6ed1ed538c643584af0bd938560178a3713a602844c885d70bb6213433786731dea0d5a702cd4b06e937b63388d8899f70fd4613c38119f50d9e0178a3718ce309c1b34d55868a21921b3c3671aa9339681f84e298bf00bc45f888a86cf0d9c672497590ce21ac4ba8a4a86cf317c52388c3147637b452588671122291c62f8ded14961d940178a370c42230c51d8867144e163c1b3848505820f7451f886f20ba286c3b887350426173c50f82491c2a138a6f6c7ad1899317e0178c5f146d37562c78765104d35a606d83569aab00bc6338a36998b35bc3294367805e28dc16088c3147633141b3873318bf30f4523858f0eca30f452387a9104d0d9e0178cc509aa230c51d886710d6292c3178c4d221e1ea45278737118628ec4338a4b005e28dc4358a2f0ce216b4035885700da33a450b83671872317c51183a7086e102c4f583d2998b230c51d8a3f0ee21db45238a1b005e28dc2c7905d144d290e4618a3b0f521f645214ca990e20cfc21b8374988f00740784c3d918628ec3d487e3148731345254975a17228ba2adc01f02e11246048808f011a00bc51b861916de172c4618a3b189a292c43382c100da16b46238d891952285c24280e7187a291c4e88a4f12ea289c4318491144635a43ec8a431bda355439c822702520acc7498cc50d0a3434810863f07b60f6436381a50a22156c20683dd0d4a115a6b4c8c3147631345258867005e28dc16087331ad21d5c50d8319193a37545154975989a292c0178a370c3230f45238ca901ce36242d68b6f144e124451189751bdb1d0450d4dd5918628ec16087331ad71dbc51f4c3d805e28dc6c48485118628ec43382c10fc630f43994bb7805e28dc30c80a113221d9c18c8d59193a09c48738bb692eb00bc51b8619188e285c4618a3b10ce25d26b4c8c3147600bc16087330e761df413f862f06cd25d60178a371b1212142e588c314760b0405880ab1aaa1ce41138a3f1a7644ac1a38a1f12ea1c4c31784c90a0d35564618a3b0ee228fa248c32f07be213c234832f090a230c51d88670582274c050899106a6084c39c8a3f0ee21dbc50d8a2b09223daa6a8c76916e135365b485649a7b075c8524d3b90de) (ReplayFast.packedGroup 6 0x18bc0a5912313262a528f2c6b1114e204c3c084fb23ce13f436d91e4a3cf1ac42df85750ca54796242840908da478e8ef8dd123c32d2443d8ab70ce22aea8efcb1d23bb2c644628b0aa3b7147401091d70caa0f1c45e91d991222d4439584b8a3af215482588bca3ab1aac0db86dc89f313e48e9c551096547461bf838706f241c28e7c095012e21dc4498823103a13542df88950d06194c29185a5239b22f436d51cb9052209c43e887b0b1606248e4c2c71f09471e29f8f84a38b059c0cb83d8a38707040dd83daa3830c1422451bf8376033c08a51bd9626199c57751bb8ef23d8259ec5c5167946e62108423167545ae00c916aa36f1ef438c45b1974a2dbc2ed85b10ba546d62df8fbb1ade19628d9d1af070e21ac41183dd158e22fc63283552212036408c8fe5236318a453551af8b7e21ac4468bc10fb22f540c881971f7619646b785eca35b189c7b651758de609148ba51ab8de61dc48d4c227173d25164a284309d47054c75151a78812141a8d2c661187d468e08483aca3430d0c1a083c8a33f3f0c049519d8b1e41728cdc1bf067e0f6c70882d50565466653c876715fd465e1a08092a32b24240ac5193961e46466f18b10a31f10f421f801aa31b091c1b9412f8bda04bc2f2518b8d9e17928c4c77709922d3a8c3c3a72301461632e8aeea3073d145315181887e45fe0858372a2fb1eb4509517b87ea11628bcc3a700b2051a8b6d16922d945de51b87548a931bcc2a451758ee21d528b9c3a7228145c61ef8ab2a2df1974622516d838a15ec184916b802e006c4da51698af607148b3c30900313d460e88f50a2cb12144625163901a202c5db51619002200c5db515f923e238a8aec52b0561456e3d68cbea2b306540f351578f5a20a21f1c3e31cb9455646088b2a2a73cdc1dd515185160a2416c8326a29f01f425885e4a29b2ed443f514b8dfe1bf40214d43874a350a8a4c6290bd1451e4098815176d451602c814b028a1b643174e1587ca0eea479c6ab1c290bbe0f782ef057e23ca800d0e720014506124887306f133e6306868f0ce221fc67c8be0a273199c3234845908a2104172512fa25e1952898c5bf179244be32981670a4601f2895c3f505d6115c1a98f7504be23ce11e88f3044544962e285c7130938362008e0ca247448452b838d14a544861d183911511446653283a31581413e371904f0db5443e16a82b4a2071d9c41350dd844e1ce2796c3191e5936666cc8754a1b7201400c4cd9881e3362865c3e51bc50aae1558018a16b10545e6509f9c9e0ad2843c4150771415e12782430f0d415648b81daa09b215442f873b0962412e448902b88063ff6200807c9feb22344448fed88062f527e0c51116d53e4e45a802e9eff22ec0174f5585963d5279ec7fb0ffa005a793cb050ec229f277acb0b0ec22a0a017c02f210d00460178010997700bc65d4bd5805e2f523edc02f0fb511160178444803300bc00c4017805e005a00dc02f00351f9e01787e69b2f00bc6cb4ba1805e2e826b6c02f1ad92e4e0178b928b2300bc2c84b6d805e2db25abc02f16ad0156017805480af00bc02b4b97805e2e5a03ec02f00f92d560178b54946700bc5194eeb805e215c1e983d5054e059c03e4edf862220aa620c6e718813b6e1ca90329daf28dc1be4ebd963e106c5614cd9871a336247cc8f912253a362078cd89d0b00bc2018401078e01f429186569d0720cc85a4e7d805e006c7bf4a3b805e21cc1bc8a3b0ea939e621c830307a538460e28e109ccf17a42f6862709690ac63d38303056139560178019002e006c4bd4e3d8ae211f429645278042149c1594e15805e148c03e81630ca92ee60dd8bb890871b7c42186dc9ad7064c0f34d35838a34d26b3c40d1139356e42b816707b134d60de865491e723cc48d4d1f87ee340e18b845691030fe4468888099b7318c86a88ea99b30f9419a8bd70e9a3ee45f183bb0772151c0be87ad18c60bac0fb8fc08c63014c3184cb98c8e18fc0d4911898cf1dfc4234c5f8dce3082083c10701250306060815898ab0b7c1e94c4d8c06437261ecaa9043e29ba60bc8550ca52fe6281847d09a52fae55787bd15512ee606781708eb730fc56146178eb6125430b8d34976f00bc00b8cba929b2b8457d8abf129a298a5dacde115ba199c5754b5f89e213d42ab45b18b6208645af4a4f8ad2152c2d34a4b8812194a523c1970815290e184881a947f00bc00c801b002e273251dc1c1172d28de183808d805e0232517c8491d19003612e800c9457224c7934a278716448a511c78b1c790e161c28d5a918721ac4614a1f8f6e347a40cc02f031e01f240bc817013a206250dc5b51d090ce64258338863f097418f4a178c3e2fe2006c893001905ee015817a93a726fc77549d18dce436a4ccc39522411826304909e92eb0e4c76b48c38fca40aa389c6171dbd15ae2358e7888e311c474145658ed63952248c0a90ac911b638190d686cf21ac23642c188ca412a0fec33f209904a616181fc82271bdc75e40b18e4644c2057c203133102b6284856b0a1902ae0178019002e006c4c240a1805e006400b801b13b502460678c16811f00bc5f5408d803232e2035c02704e100be0178a37118628ec513897506ce28ac4618a3b1ad601aa036c22d0e7501ae51383970142044c51383671456230c51d802f146e))))) (q (q (q (ReplayFast.packedGroup 6 0x10342429245081a1d5c3ba8899161a2c6c3739210a447222444788552445288e8ea924f011e288a8f5c0170045288e92a8409081a12143ab9259090a1d5c8f58a22a4b347ac92c525b8036005c92b525996f2194c2e292579316260c462802294471024242875716f2194c2e284b7139a262c4c1877314454956204923b090a1d5c929801b002e479e51f8e39931638e44c151d5a49e102491d808f081a121404e8439249a196432983c70d06495444791e723a949562428d678d06359a927c08f0612493a1e1d2510785493e204923b088e10249298a07249d494e358865324a317142e38096a49f22c432b4a078036005c50384b8a3cf22ec35b455b911e363c0c8855b097130d606491e697072e0c6e8871715be30d457c524d8b8a171c04a4b8396162c645c18b1ca497374443e524993fe2a0a25dc4b70976007c503524789f6154425d516787ea2af21b7c40d090a359a047c36f011e459c920c1c5037a2f2291cc31915790c166e892391615023e1b78021011e490437c872f247a0c1400c816d038a195c6b7852309661dbc3bc881e860b0d1418292438552084291ec4390876006291ccb190f562c72911c3c70cb1475644c8fcd961a2c6c4628b1e811f008400e808f10be1c8425c840900f23f34329408f86de48f427d84ff09fa1214920872b0e5e1dbc3be8779011e35bc184801923aa07141848019037a19542d59239164e22fc5e09222a473218c184899304b21e8c1084bfd954643a452a408f881a48e49218683038a006404783010422218c19583410cb205440c8818d11222ff4922c89916292ff60e2840d0d520ea48938b1317022ff491252438cae058c00c808f060208444318652a4830dbc204923b22cd48fe3038ae8a47b008425b84b30df21cbc03c854d247348e491dc1c5037a195a91cc01d0032023c0b883010cb2218c1084993887e10f400c436f93260dbc04d809d088d48de1328aaaa3cf063c0b84d678eae359a1b7d1e706dd48d61978bfca46729bc7868aa8a4632c4c5fe8aaaa45f2194108887104b10dbe2ba836ea45b29f45558fd1157d48ae1d08458a453052c0a6819301e9460e57d8aab23062afa913c5ad15c148862d68ae497032c9c57092051702175a90fcae518da299a1b7c993243e026c04e836f089615ec91052258b5a2a8a910d2210136008400e84850cae194c0b885ab00f206440c684b309fa13ec36e91d9164e488e9009212a4430d0439786f9013a0084405876f049e12cc108807b05690dbe90f872f0df2264c04e809b0042007420686b12436194c0b8886300f201dc0c8818d23b212cc27e84ff09f61dbc3be87790dba203c15a821104b20dbc1b6814d129a2c745808a83158a3cb453451f1a3e22b7a90fc9930136102400e8021097201e40b8921d8af6195a90dc6b10cad47ae3418d67913239024c9c09d068a264c8f58fbb0b7e0f446b386f90e561cbc3bd876d042221941b88258a42f470438d8a23043e29fa6b3d1eb1f760f1c5a892170ae611b43ab8485132620146b38e40a42f264c8f58fbb078e20142df87570ca614a490b52198f66426a90bcb51090a352c720ce411641485645c86daa3d715ec8f5521396422ba49028b02a3d7264c909880500421de425985510eda1dec206848523d620dc90a86e10392225c5908ac71cca45ea90ad201240f481c59052138042264c2048757090a12dc3b9877f08da33ce8e08a7d19e62c12908ca8519e62c32905c86504220dc443a520198462bea8ffcb210d1e2c028eec68f15f5476e58f868f15fd47066b88b049327264c1a2809b23ba1be439791db1f7612bc1e8821120ae47028edc57b23ba264c010840d090a47ac8ff84fd09f61dbc90091db2416483e590920d98462c02905d20724132f8457d5207960637b457452058ce2174a900c46d102d47fe39786f913260d1401084b30a9a11b432b881707a2478e3a48210a3bb264c01091dd1f7647fc28e864f0ad212d427e91e323b7476c36d51e3932647747dd83d1078e47fc010851d096a059c03e84fd0a522d441a284850eae478c3c1822505ca09e410891df1ba2214c9008e4120b247da8f1c77723c647e658e8b191616420454151e3881a1d5c8f18dd10eae390434791f914f2087c57c5203962e2a048138b08a3ff47747dd83c716a216fc4c9848508da194c8ff91dea403225472051ff8d0610343ab91e2a3f7183458151e3913239028eec993090a102423691e310aa16ac8ee86a723f647f645f8888a3f7477c59391f30ba619c48f7d1ef15fd477624289930812008425b84b909fa478c42f846d0aa20d143ab91eb0cae0f4440b87490422084c8e691dca3f3390438f91f78d1e2be28f1c46d0ca6196435383c723c622fc44751f18ce22be28eed1f723ba2c9c8fb91f123e547de58b8b0923eb1b9c38d51f395be2b8c4628ae4a3e32dd48f7caf9118a2bf28f6ca65118a29824c9c0210d62264c8f5d1e50a3a40ac8ec51e58ca6195c42a83c71121264e1a291e50df21cac39789931f7616fc25784b107a20f1c0b38d3b0f0e084403e827905c9264e8f2872f0df21ac421b8345013a026c453881313261df412c821107a247a62ba865693271cbc37c8437068a008400e840d09661e1c03c854d0aa2195c1e88115042208d413d827d01ea264c37081c916262cac8bd8abe9327) (q (ReplayFast.packedGroup 6 0x23c24287571496215442d8f83194e4b2a525c08f1496329c42888691f06201c20486b30d62281c32c4a4b811e12143ab8a4b2597201c71cc6b10d6638e2525ca4b1f06214496352c9802e05c290ac6a924294b1e329912b013635ba962c80700314b0e19783eb077d4b060b88807002d4afe10f91f4a57b2a5c6c38e5aa577103c55e516da2da21fc6248d86853710cc19f829aa573231457151f398e647ca95bc33f222120ee41d82e4a56b1dec3bf84b4a5670d1411752b1986e1d6a957cc7315c14ab60e08bb6a5572a5c3d68a98a5532a9c953cc2315650a060a382810291385661c8e1510f54a962d68ae6a50f025494352a3954628ac57452a1a4fa28ac5518aa10c0a4a82225c09b08954a8655192250ba54a7e1088094a53b30e4555529b8c2a181c52d5299986e262a6dfc3eb15452e0600e8115028e2e0491085ad1b7d4a5e2bd86b6a5272ac45808a9b183e2c82947c87b18722faa920c1c1037a024c1a180d6a3cb035c049516d95522f5c55e513184ca2ab45548ab1187a3102225c09d089538e651f801b0032005c71c48ad86820d0c04b489d8c1a2c021e8c57b00350f0e65a8ade85f731cc573408f881a023c17d83c322da1cac397830907a212a492088ad226215cc44e5131915a16fc1848b7922622f2404b82a7078e0f3c1728c0310761d1440f48ad916216fc5e483cf115a300a1e8c3d1038a0c248f2808f252d0f4617d916d06120f0c0478b3d16f20f449478097250248ae3b780aaa3cb22c41e1843b05f60c240478b3d16f2025c8f2516da52645b49158309011e490494bc40d0af6006c94a5293a2da4904915830905f61ac48f2527990d22222915d16d07860bec0478b3d16f248ac6a589b4a457023c17d83c316f22cf404a8097248247928b6c3c305f6103420483d11162225c8b643d18ca6195c42f83d10f4d0f0e1e1922b0952023c92082fb061249e42bd840d25264a5600b889ca52748ac92082fb07860c2404784a924f215ec8f25279861210345e4929102a205c44bd819116a248d44e6522b87860c240478485245607142bd9293147e49e45e05293838a005c00d8683081a49dc943c0170036277c354928716ea4122915c2fb07861c84184808f081a121459e836f09fa13ec3be8779251e4a444be8023245637d41ee8ecb13b54a462e38e23002d4a3e0de80930b8e1952915c40d13be273404b897b12fa181c2d685d30ce2412436e81c913b60f94915436fa5020dbc259527b967a277c04b85ad090a194c32a928102e213f427d818d0dba181c93d52799152111a1e1c309011e0bec1e19241088e023c17d83c324820c242df8b5323cb2024055512b8b7e194c32a8bef186a13f42f44a239a4e2aca1e1c40924760c241e188af8812281c00d86590972217c1b7c07b05610bee047836f0e561cbc51182fb115e2f0444883c70802100c8da807d0a9a12b425391e511524a3a457c08f06de288c390872b081a44ac25485bf236a49cc0b783cf10ca22bc44ec89d136944ae047836f0e5e288c17d912aa4ef22644da527396f2499c329512b8e0e44ac939927908910bee04e830105f649346b791370cb202541e38167094e49da93cc707225649e4939840d08664a443b784a3130a15ce00b8573226d4a463418485251e006c3538899240d4a3e9409137012e26143b6881ca26f171c89b5279881a2de493386530b8a225c4da512ba4e6121421c9279086e10e4939840d16f2499c92980a120e228fc1c6832d07ea3c3c0fc912aa51b225c58a4de590fe19c46f2528b94562aaa93ecab324fa2c82944cb2116362ba458f913b16054a1e59386a70036005c30389dea50b45ac5158e54a50718443038ac8a503153423b84b2a4ff2ac4590800d150549f658d917d163d49ee9029048a4f31ac46f6c6a90036005c51f90491bda277a93bc2e500f9288e9398a2324d30c242234997980a265a70acaad0f5a2aba6b3cb1b0f5a2c7a511c36f0e421cac047840d1ace12a42df91b502a2288c45488af235e219419580d313b6273470a897a944749a44388a229acf359c457836f0e4249cc35886a91ade22a45e0872b011e1214593927710ca19640698349087a463c72a8a3f20923d4c4ef4e2ba44a38ac52a52778b5617142e39275939a277c90289d4a4e7026c6b7923a99c30cbc670527184ca2aca937c32f24db0f7c874526b865e26626b3c08f1ace49a42e285c7249a024c22052698caa194c0de8d6f23cf02742204d6786de1c84395808f087e21c451188630b8a171c02280410086499c1bc8657186a05c403c818d096613f43be81470759288e43286550ca6034c933436f944616fc1b7808f236a05bc9338653078e2d44920840d090a359c3ab843924a6006c8f352679ade11dc04b436f944649042df836f10d246d44448c351fce13f45f7865311521b3c223809d0d6d49961c38354a4c72a6c1c28a68a4c30e1c54e524f97de194a662caad155230f48fa436f944649049278447198a1a0c1b74cc5944616fc04e8cc4a4bf0f74925525d88ea133a92dc0cf021d49663d99026a49f22c49275255890a49548ef8dd1142549565568aa9118a2aba927ca23248b16fc911c653242315d46b751d5880e0b92511d24f0812288c8ea808f090a48448f29223115248ec45f86a724b5484692784091446479491188a90d06) (ReplayFast.packedGroup 6 0x21946a780d3031a48148df83a9028948161a0898485030eec1df840f0842108c14a89a713d22cfa0a5c2b10e5e1c8414086a90296171c6f68dbf0cae4a042ba922a9b7f05c403c818d096613f427d86dc82970a0435482b10e421cac3298655250230d427e84ff09f61df436e818d03ce2ee46a7814b10ca21c41d442818562023c24282810b56171c5938dbf101e204400c9049147e48144ef4dbf8b8e218c3978721090a36fc358894d24f7393c00c523990c6216c125837ca17b2c4c5708b7515f536fe2e3885b0b5612147c192110cae05c403c84b30ede2c4c5938afb1bca48146df4ded90c6393c92642819bda0a0282fce99146938ae4ef89d51ea625ea6f6cb53090a38ac40880191bd938ae5a98811002e006493d8a3e97034a041b7932500312536358928713990a061588e2b090a417c90886530cb24b9435882811a9e034c03c818d103612cc04a84fd09fe0d045898b8123c10a06390872b10ca21c414084fd09fe1df4589865925ca46fc1d4814b12990a0694084b30c5e2c4c3c386530cb24b9403c907717720a044a6505f8e421cac3b7886f250212cc432865900f2353a715c2b10ef24a0425986530cb201e435892c09bd32b0c2078a989b4b4ae45464a078bae061c2e949c59aea213a457c829057348e453d42b19bd20ac42df84b910aa44c2158cde905720ac47d5840917de21a427e84fb111222bc45f86ab20be1952457cde905623eac2048bef09fa3f9c06c88691112026c6b7852323b20f7427f86b30caa06cc0dd8fa10f42227c0a689c906fe42f2158cde90572281c4579321056221a45a8888922560f7436786830d4e3f9406c92e5032e148c5f7807d09fe0b6c16f89c50f0628dc141837f112a288a4e2cde905622d445038869115e44ac35383dd2616203400b80191caa39f481789828563281c45793211bd20ae404784b9096e1024983807900f613f427f86530cb24b943c18d4f02e22ee434186a7003a0ac44298859111232ec36a8147138a36945748a9d211629aa4e2ce2b150d22be5038de905724a3c45788691112271489540c7818e010a457c4b9081201e4329865902e238d400e86b1102222ba95cc40f156d4a3e5038de910164c1c434912b10121ada503cde905724b1c50386a9250b1a0c919c48525ed281e6f492c70d060ae40478485140e1e043c184fd09fe4b8425c840900f2196497292f7177205c46a792e1090a1ac49198851197635d459391c103d2051c90f8c5324ab4ae456f52339112228467a4a079bd24b1c34182b9090a4bdc6f492c70d6235bc32c92e5140e2d447f384fd1b1e12d2503c815140d37a615c808f090a4954942885f0b7e171c25c84b7248e102403c807b09fa13fc3d39325056248746f486ab260937a604d828f0b8e16fc431885b0b561d5c5939233103e1acc32b8151036606ec97980f5028e35d46f48ae71fe629a26f4d28f262a47c46f493098ce22bea919c75710121ddc919521d82e248741555285a6124a14355924f0caa13f427d905ea50b4954984932126461a0c94292d6a64b0c0c3d35285a4aa4c2499093230d4e0ae4985880d25094c8e15c925526124c8492788bd259d4c863548b53249e195427e84fb0dba06cc0c6931f90224b2298ec5e910ae035a98dc241042149969328a92a633499454c531795ce31b45345315a51e47c438b8beb10f20efa989c22504214c4604c881ea61f05ac04951978686465a984d25526124c2c15c930d960a2c4c5558db716214c2e3bb880b17de12d4927865900f220340df92c8a613495415c84850f0620243ab9233a4fe09945f59232a60f1bec40584b9081201ec3d38fab05560ac2982c6570dba06cc0b84cbb99764c0e123837506fa0e9c92d52d590ae214496a5301860a21f48ef52ff860a121420486530d522c9c8f991df23e21c5c71b884915c6481457e52fd917a1b8497dc1b303cd4be634192f7912a3f3292ac2b924a94bd620d8458a5e3215441b806ea5db2a7c525c41b150d0ae615c8a4b10be16fc25c84b7081201ec3b9877f0f4e20dc15887f90ff60aac91b86ab259d4b6e38182a50f4d292e15c8a4b256a1dfc03c854d25b6493a525ca4b05724b743b992ed25e14bce0dd816b06fa081c04951a386fa0dd48d18042a5e31ff43fd80aaa5db20dc97686830d564bbe132889515654bb696792eb84ca4aa2974cac725cf308c55d52e58ca64b7c32c52dd8fee1e1296dc659037e3cf47214a4b8ff20ae22adc3eb205d0f066ba8aab077e0f041f58ac5081e2a6a15cc4850eae292c15c88550b7e171c25c84b7248e102427e877f0ab644c66c788909c832bf49658be08ab701e496d855a998b2254720455b8cae05c40d986dd22610ae615c92c725ba13f497084090cb206fc66288bb0ab54b8e10f8a6c998b4b74525877f090a1d5c1328cc4a5c346d47f392df837e30d296ec2b9096a12dc6c78b50a58f194c2048869258d0ae652587570572121496dcbd31c814b663088a58a5af225458a52d584a20df265dc017197602341be52cf89fa13ec36d45f38be6213a422ca93152e395c71b42b9a59e194c32a924f1ade15342b4840909fa1dfc04d809d20fa1b740c6840700fa05c400e822f05722112969caa9082a2af2968ca7d063e2aaa967d24f0efe292c3ab9130a59b2ac420a8ac4a5972ab420a8ac09497))) (q (q (ReplayFast.packedGroup 6 0x83406580170bd21b4499a420d8b7e0d24915820d04120bf4172931500fa4bce0779148a52722f497e86290db542765979292a07b0ac42578145090a2eec0a28a0b162622f49678e358d0638ec526932a9417282c998814505621c84395808f0ee221cc994887310164a041b78b810f4e0d044c792f30386195a505ca0b26620514158872f0e421cac0478787243a40f471a921d0b7e2f2432985290c6a0e9c40f824706e6033c02183411c9d2f5e8ff91dd17ad3fae20a8ce58d1e2a9a5ebd029139e2acc58f8b03158e2b643a68bd716663fac35e92350822151c672503d8b7e17a406c92e50a5242745e48683207a2ac45628c0b164140f681e933b872e2afa99cc397158d40f681e9337a4124cce55f8415155540f681e8ab2a13b4c4461a4a0b828a22f499882b10e421cac04793370ee2202c43993390b7e12c443285a5232e0d041a18a0b213a4cca99cc80b09660dbc5c08551131e1aac0da86e0a66f051445e9331080e0ac439787210e56023c3c3921d0b7e12c47f892310b4a4ccc2f0862925fa1b4499a80a11caa34b48b55335a64a193c0cc807d05420c8417252fd917a2f24370818d25f94cce2f486e31ad604ec075812b06e6415c0225331828a0ac424284fd09f612bc3b78bbb117a1b6c997c68325ad34465908d111535487694084b306de1e9c9928079003a487404d881ea65b06446a75293a0524a4c995ce3b139e2acc58f8ac719b22a72994c5bf240f481c432529f9c6a194a933c09b262148c67f89310a40f3cfc1a08343145625ea7f8c5290d4e194a64dca37253e207a5ddcb27240e4824140841515622a9c67c8aa285032adc5628b751575051615887210e5605144448891194e087464d92311776499c99381911a9e219445086531ade15644378d75137a02cc0a883dd090a1d5c7f88b2f26522a5472d9029155616dc1405329965e35d48148a951556213c72d86ed05013fc627e84ff095e1df47f853278caa19643588d6e9fe30f746ba8191186a46fc0f48ff0a4cf21c443283410686499c4de8658a4630ac43958145111222949185323877e4c861dc930b834e056a918cc9b16a61e2c158872b028a22441ee8889043a329c39087070caa20243298151032215345dc807d0576204496481b302d6227c049886503da0cac8cb930b0f0e09749188aaaa62b015c1d58282a61713f427f84af0efa37347f8c14717fa460c6d28de921d2294c52889fb14ad326e158872b028a222444885c719363fc44de88a5258d4c1e6608a62a60b3304532523990c6216c1be808d24720112963d2110cad3fc62df82b10e5e1c844078b810ede37b40554c9b85621cac0a2821d0b7e171c4488ca70d662eec049880919363bb66c784b2993707b43c580990b7e218c42d85ab0e5622441ee88770e5e1c84383808f090a1d5c3be84ad21e21e9c108865104b2066c04c8b271cca326c08581c70392077c03e8ff905763bb46c98ff1148a271c5578ae51586281c799841108b13fc673291d49ddb29e457f8ce31575326e59383ad193603dc1e08997243e17e47f885d31dda1af4960c82d0592209a7f8ca5b14ea3b4c55b4eeda00a281c2e9866f0d7a01a441389810f9d0f0656e8c6d14bd0516158872f0e421c1c0478485028a0264359814b17761e2c4048ff10b56216c43185bf0b8e22cc04988c1078213f427d877d095a1b7419490f1039207840da81e3042201f412c82bb05ca0ddc1ee837f25363bb458e8a8319c62b12776c99710fa21fc2a38eed23ab2afc6718a7c85330efc1dd82f105313bb65228ae50f96281c77643c185621c8404792810f4e195c147815125e60f02878c7a3054a195c0b1807c9fe3051435982b102962eec40480990e5e1c8439590f10caa15340b1816b00fa024c3d18ff110ba0844917827923a93fc60a286b30caa05ac04981ed02c643c42a6807d0576023c158814b177606ec0d9815110121e2c04d87210e5612143ab863710ca22cc19591971fe2172c25785a511821aec36e86010c524b045588ac5153629a48918c90a58340a4555912317860fac1dd887d10fe37a43e1928f87d23e12918ca95077e0eec1788299125e247c11185ce9fe3153403e82bb0caa05442428757250203d427e84ff09f61df40a386dd19d64c5c6758e6317863fc41f5909f954e2dd45514ff199d62ff41df83bb10fa21fc17882990a8e24cc47f921f200a239c7f8867b15b92eee359809901361cbc3908d6f0ca6218c2df85c70126206c3b787490966084403d909e82971acc04d808f1f06216c87887f91add051615887210e56052c2df81450d761aa4329928f25822d4c5dd8871250e48c25ddc5bf16a62f242e5863710ca353c069881102ee48c400c8e55147e02845dd802312d60fac43e8b330f863e1443f52c18d52488a95cc3eb07ea2a7a947c7f924214a1e4088016a4632044915c0191caa28fc05090710046251c4b58cd8828b052c2df814516a63a3640488ab902202aa0a2c2b1029616fc8da8151028a22ac43788711aea48aa455c1510e421cac432922301a60cac4558e8d245748c45898a95155648166f483eb1bc6396a746c6b10ee220544a18e7d0032395451f80a120e20e84011896b1d1922ae1a08023139a25ec8be898a828b0ac40a584af0e5616fc8da8c350bd21c84922863511561dec02c876d186a) (ReplayFast.packedGroup 6 0x215442f936084fb171c2df886310b616ac047848504fa1dc43b780590da2277c0228989008618148eb46d184fa45142df876f0966154494087710eda1cbc4318143011e1214236903d0da23b0246fcde3186e1eb40c488290f261e5c16386ed11bd3b062df85ab0eae2c9c5ba9029251222548ed86a31ff21a3c58089b7159a2b7453c8c370f5a19ec7605371a5d22b929b2c86310be1d242bd821123c70f3432b503d90c6217c963903d1b96204c92151458b7e171c3b784b300f203d43b8886310b616ac42a808f090a22248f189df008a262402191a30c0a175c1d480e5228a261a8f1c855028622442df876f25021db4397886310be11b481e91fd268e1a9c32b83cd23c540f6431885f268a478a13ed03d04fa4d9489281430b7e12cc2a8807b00f2023c9b6936f8816218c1ea864d106e1b6a9b6c5bf2502050c236936b96264da65879367957e32bc58853658b7e09f42d5848526c72c9c57092370ba509f62df903d2502171c42a885f028609f49b0cf7f043a4d569a08816a453218c42f935484fb16fc2e3903d096601e407a85ab090a2c9c13e804113be010c04985d701ca07a40a3898684fb2154444903d0e5e20dc13e5209a412464655f841b152909f62df9281028611b442a889107ba171c259807901ea218c42f84850f0e47f4963934503d2084413d827d029e2b8450b8a62a07b16fc42a8143095a412c0a1808f0ef246442e385ab090a2c9c93a8b27090a48a4900903ca453218c914864b0c9a11b41ea934507b548a642d9154a3231df427f85c710c6216c2d5808f090a46444ef80450086181c8ebc37d0bae03944c383a9245146463bc84ad0efa13ec4318143011e46448eb86a70d5619345c88018a3af13ec0a191d70db5464643186a90dba07249b0846d0cae059c03e82a307a60f745898e6523222c5c5608ce314fd4d8643192110ca24d7e15783daa6bb22544da535b957a1ecc56053598d4e49ea9abc6a91f06216c32953558032090492152c782da1acc9634b83964e2e0c3738b74a6a700641259242a6a31c6c1e1cb27161647c41e1534f82da1aac32b5345879a0aa4963921b26894d365888ae1161e48dc61b53478e5e1c849a446d18e561cbc6cf88bd0e42050c89b86db0da21a0c353934726924a5643292b70e964d2c92189db012a4a5420d89d6a487490c00c534b936a490c8b553499bda20729a3d325112a45aa9a2c6b30031456e89b86a91026195c404881502da006473e8a3f0142262c8ad8022a687184456852f595824bd454b534188da025c99fd325103d38ce04e8e32a67b024c055533784a20dd299aca6d1fa22a22998c5bf25ca46d46b7932b813630d2994d325104a207a984cb0514fa27fc55f522da45a427e55f840f15293b36766909f15614bf691b8ae0a5d32c743388afea46f4c2458951b398e62ada776d2b910fd0ac670a8b12828b042c5db414385624ba43b8876d028a050c3958891246e0f7439091b31dd94bbe99b8b14a5d3051496cd2d1162946ce2df91b325b2468643991a110c946ce2df8ab3163e0cbc8d98a9d1e7e444296ccda714de2abc54f8a8708363b2a968d333112d4a8e6058abea46f1dbc3be8779246d050e0a282b102861db43bd8b1525434b44946529386ea04b41be52398c2a4b62909caa1082a2ad28e4c18308bd42f659790bc96eb2c6457e8b7515c5427634188ada6662262155c08d176e0dca106cf410bad050e155820d028a0ac40a188ac9e7b1eb46dfca13155522b64568f3d0eae172c31b927d184635d493f8e63213a484c5e19005239122b679e9239090a22b493e8bd324724a0432b8dbf0b8e194a79ec7711e794a3e5a48a9ea4731dbc3be9237a5162c520a1c2b1028a08340a18771102d48764cb928ea40f171c91c4143841a0514158808f0e561c843979331028616fc3c38873240d484e5158aaea3931eb46f18c371052209c0c4853f239142765158aac9703033c02148ada54649fc95082650ce22a9a0a1c8bd170212cc2a8807925021e1c0a18bb90cae1a9c40e8ded0cb1050e439909d103a1a9c45686db0dc20ddc0a18632a13b263c4398251012a0d0c1be482184ca2a9a155c20d028a0ac4155876d10413d0e7a18ab2a0df2ac45538671154540f67a092129043026404d88208557083404d8d6f028a0ac415585bf1f553cf658a8e35952a2d345554bbb83862eea5c0cb8124f92eee0dd86568557026c6b782ab0966154445e86d117024a22155c76f09f6026c6b7848505550dbe44a9288855722f43688bba841b0ac415585bf104a0514106877b06de1ff479e8e5522d639f418f889686df0ac41558145041a1db43bd836f246d2e069748a0b9a5a308c553436f8d562f240d9883710721b82155c2b1041a1dec3bc81450e42121494084b306de1e9c41b85510ff60aac7d586d10b562c9c909826519ca4bba106c2b10e420514505820d0ee2202c3b78b810962169493f903d1c6a4a4a81ece6504ca28845538ab3150e2a7c99583f5083641ba5c0c485250212cc5c085511f5616ac45e86d1164e484c1408d2d1497292c44b46d18d56195c0d986e0841b0514505840705621cbc390872b090a1d5c81e8787243a16fc258882524ce083435b86d097af03bc2f446d1a4ce08342df8bc9186a17a4300815117ae4272106c5bf1fe21694949887510ca)) (q (ReplayFast.packedGroup 6 0xd14432872f090a1b543be89b51bca3c0432c8fab02ce01f4258908b24861a9c85e508ba0ae21d26f2c6530caa15340b3807c936b0d146a8905725111d1654b841b15811b569978787117a2c5496792008783050c39580330e421b441a288650e5e04cc0478485264e21c40b681670daa194c35886a91142490c00c8bc11b9609041ee878709fa13fc2578dcd164e2c4c0f483a9029e37941e046d5a64e059c3958721068a219443881ed0e5e1c1c24287570a9a35bc03e809d0ab20aec1518d51245e0f4c11a825d0efa0f749408a95165631e419685cf06aa00ec1b0822301b206ac48d85e90c0240a44758417157d1b460998033028649cc78084b9a26e2612126c42d10c904ce0a1808f0266202c406824d0da212e41a282af003205b41ed46d18ee61dd496e44b98266202412686fb0066050c25c86d10d061d149ae8347226e219443484088da300cc0a18653225e153420091d8897304cc404824d028600cc25c877717de493c89b868326b912e60998809049a050c40686fb006612143ab878909fa12e43a2868326ba0d1c0b791370ae6219420481c30bc64c7225ccb790da10936099803302861cac12683450e8a300a126c0330266050c40686fb0e564adc404876f0ee201643b6880b049a37d45e091fd0802100c1d4912f00fa1a0c36786d50d5612c42b99071224e277c8458986849b00cc0998143101a1bec39592b71012202c047824d0d0609f42a6864f097221741ea83db05aa01f40cb89b5038647924dac68322d641c460880a08973300c216c34726b909f689b935c849b00cc09981430df61cac95b88090eda1dbc3b887570c6e2de4329912f006e251c4b58023136a26244eb89cd25020aec731832d0b96225470c842d18461a844ea91cb1676473c3e18b690c5237ec4c34133806604cc0a1827d0ee62fbc7d587570eea44dc25c84b500f608cc1a28801049921165838a7f152e1d2e10f85ce89731214422401190d2004213ec1330066050c04784850eae09f48da816d02de12e43a591450eee493c341915b239a21448fe8cc4a39b1bfc1a2886510d2477c2bd80190552497c1e9515b8dfe0d14353801905520f4c1ee874510ca21a49805145868a46d40b384850f1212ac03e909385460f4c1ee840126011d2e24292568973121491186b124ae0dbe40a801884fb04cc0198143090a12e425b840900f61ddc89b8fab0ca608cc92b857b04f70d14126c6ff2486093400c41338066050c39587210e5e1db43b8876f026646d4258816d02de059c03e827b04fa21943a5836f1aa30a8c108436f84fa025c94a927284f705bc69d922307960d1435488911312008c4be898b139a27543d68d5082671dbc3b88059028600cc3958721256e1db4397848509664a0403c91370cb23eac32980f50d0604cc13e88650e9609ec444889123fa1b3c36a83cd0752053c108898713be422c4eb427b84fa1a0c13d86a706dd0f0e6118afe84fb0d1413e427b90ca1d2c44a934a826734ec1e5834511222532019c5bf090a1d5c01984b702660f0c13d92f1207b1dfc6794ec1a3222262422c98312fa4afc4c5427b90aa050c1e18891111204cc2df80330812171c42f827b0f4e4d0445291e284f704cc40b848510c6171c0198133028621541e1925723821e0c44883dd0b7e12e403c80f5096e13f4204885f0eae08749a292c7164e07a413d8211042609fc654871b0b9e2a4a13dc78304f6385c90f8b05118a2c3a1e1c1330b7e00cc20485c702860f0c23689848787023c0a18033026621142df84b900f612dc3bf84fd00f2491c242875726de47041e19351242e2e0e10f8a82908b04cc2df8033096e13fc27e8409248e171c42f8143011e1d5c3c193550b7e10242e3885f108a11b4992880f267921162df84b900f601e424292c7224a47042df85ab170648a404e86b1060a211438b83c2908b1b740f3840b064e372c14183a723be213c19688449707218c17b840b07a504ce2df8033097201ec20484b70b8e218c42d88550286023c3b98777046604cc44883dd170647f49a78ec1101611b44068e7d008a260c8d1821f0b9e424a760c5c710be09f49b29348970716fc25c807b096e1ddc11987730812171c0a1808f101240f446fc98309f3008c4be9081131504ce01985bf097201ec25b877704661dcc27e8409248e171c0a184850eae04cc27c846d0da3260c4e6802312fa1ef478644f990be4d243ab85bf09f22e0c1e144f98d4e473213ec095012e2072099c0330b7e12e403d84b70eee08cc3b984090b8e16ac0a1808f090a1d5c404915b207a2c9c93a40338b8e16fc431885b0b56050c04784850eae09f430084fd09664a0431785350da21db43b891450266277c0228043006e251c4b589cd004625f41be9093140e3f6c631915b136a3d6c70c803282671b448a287710eda050c2df827d09fa4a04259853509f21cbc431808f090a1d5c236903d268e4d941e9828f0b7e18bc35386330c0222f437081c90266263c732902911be2c647608b1a91bf15642df8637183a237c5628b2118322a6a46fc8df163e4bd644b8ebd9d7a2a62368d12502861cbc13e84fd0b7e13e4940862f0da24d3c259807b00f2218c42f808f26da4d642df862f26ae18cc431885b0816372c41b86e102660df4944cb1523af464444b4ec195820fd497a46d18b8e) (ReplayFast.packedGroup 6 0x10d421980189077025c0498095055620ea870c817055a20dc5e048d5868e235285ec5c5239d0f062069276855b438437a90bd21d615ec1568309038a02aa156c57b267e14ac327864b0a46253415683c0a1d7438437a90bd21d617142e393410a521944892894d0612207a875c033217a43848e686f516f243ac114912ea1d700cc87551cd8dea473439d51cf8a56120c2bc933ea39b215c8e6885516f243aa8e6c46d055e08442948307103d43ae8e6852921d6025a8e6d33f0a5626128e5c5c522b7195432981670a3e01f28a2c50f0ca5438685e8816898f131c04b45018dc2140436f4b45968a025a85ed0bd162937964f58de5045942f65e990bd0ffa1fec3bd80330dea451439d885521c145164f58897081a02ac870816d10c60f6a870d0ed0155432619f90c89baf0c246eb4c5598aa08b285ecb1517a642f27aec3fb1eb9432e1fd887ea17b2c549008ecd10d616fc0198bc90bca17b43148fa0a127480458a50758a4a025a81ec52500353ff637b86f913093b3658a889716262c3c5708abf16921eec3dc8c7b083e10747ad89d29cb70b7c2054e47881a4a326f2c2df07ad370661f8ac699e7171400d816d0cb5222e459885111152e1e7238f4296eb025440d472b95ba163c56444bb987e2b0225bca7515c6420456f42fb8d621acc140c815003509f62008b8682872c9c17d827d186e2dd207ace371e1a29fa019c03308ee1714329803308f611dc2e2801f028603d432c8fab011e26f4447889116a21cac45284851f56196425d92850eae1dcc81e40f5828600cc23d84770b8a1d5c7d5808f01ea1ac4354801b096e2054140878109424bfa140c485094612a4597827d05022dd476690cb162533166318b63067a314a3d2c8790f66396a24fd2bb155110b654e8cc114d5050e01984770b8a19640b3842d0f4a3eac0a186b1003620544038781093e01f420088a5111d050e216803308f611dc04785c50cb2059c3d29285006611dc2e28fab02864cba64dc21f14e92e2e5a884a51ff926d67608b148f4b1cac2538ffd112110b6019847708f6023c2e2865902ce3eac3ab80f50d621aa400d842d096e4bfc25088150f0112de01985c508ee03d47d586b1100e006a216c4850e5e128c25484a700fa0a7c4038815165e2dd49b18787162648841908de307ba0b9207ac03308ee11ec04780f517a62c846b383d190fa0fd4563427d95ca4dc4639424d957a3044549414b871a0e3c538414390060f4207ac03308ee11ec04780f50d0626d2099cac118222a5a07ac76d265d023e2e28fab104a4c9400d403381ea04cc0198143011e052c5c5824d04fa12dc3d291371f56025404b80aa849b023c0a180f502962e2c341824d256a153489b87f926b9093613e808f028603d40a58b8b049a04cc019842c971711b4327894c885b0f74216885910c21e9489b8045008625f44c1837d043e20ee2e789d68f4b218432787a4885b10b441d427d81ea050c047827d09f70d146e0427d8266052c07a8143011e10b413e424d829603d409980330286023c390872f104a09343bd84fb096f13f42a684fd0c9e253421682ad89fa193c4a6882517160f6c15382ad00fa065c4c284b70ae52e2e1a38095103d13ee5c583c1085b07a44c243c18d064cfc327842d07a909363978721029603d40998143011e13ec12683c117170d141578dcb04210f063fc827d8d0609f432783d5068e2612126c0f509f637d40198721104a1cbc395814b0d0604cc0a1808f090a1e1c25783c1267e193c1ea894d10ba093227dc721029603d40198143011e13ec3fc84fd0c9e253441dc683085a13f432790e089fb19641e687a689f71cbc390872b029603d409980330286023c242878709fa13ec25784ad205620941e0933f0c9e20ec4a6c34526bd20ee4128683049a21741ed82a700fa06540cb88bd0dc62f9c35b84b78386035a1e0c6b303d225341a2927a83d31acc1a3816f20ea15ca0a5c0f5026600cc0a1808f16f2194c32a912f0a9a14a40b682a702964ad40f483d3068a025405541e9854e05b45bc8b8b05be07a464d8703130907a60b688aa8297052c07a8143006644bc153865502da194c2948133011e1e0c0f483d3256620ea0f4cb7917160b7c4c2870324f5052e0a180f5006644bc1538b790266023c0a583d3068a26120a5c0f5028600cc32985290caa05b48978721146e1cbc5bc8133171635444c240f58782052c0a180f503d21dfc25b8b51106e00420f4c133029612143ab8cf281eb07a434180f5029626d6242875719891b4658287b3161d0f060a580f502861b44019808f090a4be41e044ff84860dd413f821081eb03d40a18033264e05b436881e90d624b120f4c033244503d60a18033264e059c0b686d1068a00740a58133011e12143c1878109fa13fc1e086b10d52006415483d307ba26d4200807d03d212ac07a8b271bca422e4388cba9bcb46fc0a3921f24aa285c8f649b5868a4c9c0b683c10d62006415483d307ba121498043c1868a12148498de4829704cc39587210e5e1b441e0877b0296050c019834510ca488c7808fab10ea15ec9a946d5865a43a20a5c14300660d140a586d50d6249ea36ac3450ca637946b782a3013a48ba1e0c1430e5600cc39086d1068a2194397813307821b548fe88910802379435386ab26a621d236ac72b0e42)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c35582a1074e3b02150c14d224e2edc19f8433254109de11881e50c5a014c44888551fe248c413b92d084ff369c5258a9e84ef01e48ee8eeb176e2cd4224423196aa224442988551fe24ca4291807d24624dbc172828f054e0a8472a90870141053e15687d50f0635343c0862d00a60bdc13b827f103e01dc0f28231029e081406c91c5157e2aac1cb83df1a4d207e5aa889110a2215442b8825103e375c71a53739a5a2aaa9b7c7e105a20c843d38575103d421e1ef832f210d38d618483751c694db62ce92ba9a9b353458a43d196421ef41e85365a3ee22529b1c84f26c30d3c38d4d4d855a2c143ea889516262c443ab87bd137e280451e887b10fa06244148827112e0b1c592853f1a994d7e034935d92de19fa9acc2af04214d5e3818210a6ab2d2c55f45b1974a08842d84ee39dc612629a8cd6d11111f563ea8b149aa30d146a8521980120cec0f883b9077e104c0ad51e5868a0f628eec8571ab6059c180c30107a90a7e14f83d2a32321a4615806f11122e4c6b68191236a44328adc5ad15193fce109835a9def006c8244cdd9dee213a644ccdd068e21923eacbd3055a2c143ea92d08b630cbc10c85b11912213a3eac2ad24321dfc3ea919123820974587889515a21d5c7f988691efe47727f9c9bf140228f4570861d092a328c1098c7f18421ea43db82190b62456c57d86730d7a3bec63184eb11b23bc47f9804ca2b72de445d8f7f111e214c42a88570802411c815865322b605b428e91e4a68316fc9a047d791b21f5a9a5d02b111d464644a91910fa94d260a88ce0a68f0f7c1cb8456a3231a0c8ee88bb00de21548c88896a68b0cbc553534190d21792678c34119e14cf614783be8fab1f5444a532f869e175a2d8c4950b61321e2ed85d301ce321a3eac2ad160a2c4c99787d5161e16fc3419144a65f0ab458287d5055a470490c877f16262b8458787b318422b42993c0970a5d36fe6df8b128fab1f54968531da53a2bec3388ae0a2bb0084380915ca6271b6c37081e50c654c4611282a505c91f5e02684ea8fab1a0c3ea87d71742059c58987a910fa0f748f647d58faa4772984c9df0ce227523eac0330d0648643ea931100fa2cf45bc816726122612988c2a716c22de44c28703068a4c4c12191d6a613352c4a647d58b421f52017c02f02ce411a980c8972147107485152ffa6122aaa90cd21911294b3e5bd910ca4330ab43c292190d064b3c8ee52fb814a029c22e52cf906e41f290cd21911294b1600b8e7ca57f417c516861914694a861ea83d302ce4b3a90cc2ad24321e1434192a1257e47728c8c40d2666464419f8e0d225d4a8696292a116254abe44b82ed05e609a2950cabf0b062b844df8a01147a1a8495792a125f3107444b52af95c2125c33c92ae93e71c044f952f18d261a5459d8b690cee0fe443f52dd8a8e1c5a967c2a700f91f563ea92ba91a30fe4468887ea58f0e6c80152c5855a2c1295fc7d31176168c037888f0a021b6c42a81950c5a4bec32a52bb8a46155a95ac54510f544fe33a913ea56716fc31385e4a14731ec85152a18d46181c59d8b690cf64a82951c67b0c0e4a86871887ea52b125c3e38716a51b34b4554528b8ac643f290cc2ad24321e149848aab112a1a0c8ee88bb0b463dfc36d86e1208e4a2631681e7836606340f352858bca49ee886862b1f41486658982ad161e470453e9219160949de10f8c40a28b45145cc5275957e31d4582525f87362df2156c2ad1629495e55f925598d22aaa923caa31a5a2ada914c7a915a22c445b88afa9bd72c5c57e8e91104d0ab615692d08783026c3558d72855b0f041568bd50806059c44a88970d0610346f58654a43f22ec5e0483b9e6e48d21e0c3c11629109633d867918c50426084804287830f0490f84250efa4a2a212d229243e109441d885710aa21443c38897081a225434188250caa4c4465d483b8782487c9148787084a2aac37a8e47112e1034589883b10b6218c2e285c71bba010c917c2270e761ea4509483b9c8e0f0490f92290f0e2aac951840d0dea1a0c59e83eb14262df43d4837f0e76194c32a8213044e08ac291924710752df65098ba70f522df2212d22f112e109454a524782ca01f2917c3c1155548a640b921f962a0f043bd92a09d9b0fac19783b89c8f1c9c01943c1855a1ea472387db0fba059c90f833f1d9a0f648f6879f0d060f0290fc2ad1c8e1f6c58a81671d821a0c90bc79b0cad0f0689b865910c617141ec83d5055e0f028f6d12f0cae218c3cf83d8a39f1a0c76050dba3fe2252766c3dd10fa2c4a723c817055a1f443f38ecd0d06059c3d490db067e473c72383d4a39f1ea41ee889510fa2c8286dcec121793b360b38bc91d9942f61e88b2096831ac435991d88ae71dec15690bd10a2215442b872d0ae610e421b843b04b2473405590db0d622d0410845739f061ac435992c50d621acc4038573239d479693d8984a39b15cc5bc50dba0ea02aa85ec0330e761dec15690bd045a27ac8e6834521b542f63bd89eb055a0b7c11488d520ea42f421c91e3887602aa83ad07524a542f64f58de5217a06fc2bd91d9900e02aa8e7c01b1309436e1ed880702da436a8e6c4390876438640280aaa17b0f4c42e8f82855b00cc156886721c21bd439d8bc1106e42f48e68df5080601f429191372681473616f8df4a1d7) (ReplayFast.packedGroup 6 0x2ac47984d113e6196c3d1865502d644aa32dc65b25b64c3a5cacb95162523ce4798652972b053c6db86f51c8e2cf44078b9510b6218c2e38811212a024c113928f0e75425637a8a371caa2edc8e88b7c972b053c70a8db70dea391c932877d167a15cc715880f0ca6195429188f30b4a01f4989816510221e6c51b88a7176e48ac5ca83729c57391c7f192750f0d38566db85731c5642544358e14a12b38ac2b98e150ae638ac8e285731c5636dc04d90951c29471640d80991b6e42567238ff09c2b38545894e2b9b6e15cc0a786f5253a1df48e2909510a2215442b872d167a2c4c408880f1c56497c12c86530caa1e8c0b59236a12b2c4c8e28db7253a1df40a786f51c8e4a844389094a54347146db929d0efa053c408880f0dea391c2b98e2b24be425294fc09302d6195292fc43f22a938ae00d8e2aa38b2c4c6db8e47253a1df443586f5238939f672a801724be39f294ecb131b6e391c2b9878724ea47b2947c7db250b1e6c0b18656a4eb16fc4359265179244343298523103149961158f0a9c2b4bf470a4e2b8032005c7154e3590e222cc1848e34a46f08440494b37a4422cdc54c51d9a50a2f22895c093080e09e6112821104f24c426dbcb130ae62c445828db7155536fe8958ff099632ac45738cb1153521061828dbe8b63331c5734573829e15cc35986b10b6120c607786348b6347640a745738b6221049329237106215ca91bc14f0dee1be44039236a4cb20140a75237815648c65bc8092a41722d45e04841829e2d0442051ed95c23cde91b929c908316c40a788411ce3219c3f18ca6908316c43bd8e47029e39c47c1885910a221c4420883110723cdc5898805100e216c98e86550dc242ee0d9818d25913cde39d82131e6d21060a785b10ef639c47c1884110e22c4c45c885110b2391c84aceed1cc62df48374841829e39c47c1814f10e216c4723885110b2210439d82130ef63cde6ba8e63259d39c6589814f212a39c479b90baa38b29f492f8aaaa17720e440390878dc206dc2204f37887e10f48704e71a10e053c2d8877b1c8e3cdc42888551ce2195279bc40d1e6d4256589814f1172421c206909510aa3bb441d906ea12b103484385b1029e22e43bd8e471e6f3994776906f16fa48d442f8f36a10f16c4723886b20b32f2488681bd18693fc65e48c35221933165718aad19622a5a19dc33b1989369e3038ae69a9b006400d89828b63053c5a0814f1b4e16c46a6802f1f262e4c4288855111e42ec7c14eeb99161ecc1ee8c589b4f053c45a8d4d9a9a2c3c93a8b128b63053c5a0814f0b62369c6a68eea9e63314c5704cada592006c6564eeb9dd6214442d84449dd720147c18831100e329c44788551b1e194c69a903d0a5d39c60a888051f06201c20681bd246a395271ac43f147d369e6d38b129c272af43a68aa88b63053c2d886831a9a22d445c91c11b4e2c64580860d15622b145858a49141a272c3ab832f072e0f7c6348a1f109e0d5410c85b70b7227bc4658dbf0f6a238a6d3cd4d0da2324a3d2c5d10e3516c60a788b5108200cc45c8d4d23821d5c3d28d5b139628345248b0b158a2ac45808b1915ce27fc30c8c7f0b622a0c3bf8ad69ab745b483791f114261ecc57e8f5315c51e962df8bc902a21e945628ab107be0e5c670832f04da10344288f828f4b2f240a8916d1ab6443406c8c35037a3e0c4388c931aea21e472b87a524c9356e4288f83081a48d45548aad18ea2a7a6a6c7f9029d324e509928e811f1c04295808e93e717144f94c01887648f400d801713bd053e0a78b14949703bc6804a238f7e318c00a83571de21c542eb49b981be05ea3eac7bf190d164e55983df14450ab633f8c728543067c0ed414f855a053c5824231909a3c5a0c9cb55146608c4446414f8faa0ab43ab86370b261ea45008b11029e47045878717104e20a44e88895112e14f46008b2521fa24b4248414f8eae053c3ea8b11055a1e046a6859324022d540bb8a63137e280451e87a910ee18dc35d89b915c216fc43486271fca0a8482c8fa1032e064c076848509421964525871f130a1e7c109894d068a482a4dcc39d01ca187c4128849109626e2412cb590e2e088424b817b00d24d745b74593855a1f543ab86370b26470450089bf16222c3c3d588c5104e2d6444a8c930a7a157c10c85ab13a2213c87e8465066639c22c9c033029e353415687d50f02298c1ce8615104a356c2918592904b4db41508ae118da16b44128aab065e3a1c3878cec904b40ac4488eeb10aa0c2469a88250155356e57d8abf117e3ef4447902b1555164e95d8593267e217c94f48d5854e2352649c9d1112a143c6494d278b5a3a1c553414fa4021d5c3ea82ad0f0213540a791c1162218dc35d8b0f0f56231441388950a7a157c027879112c6256487e4b3584860a0a0a7cd4d029e356c59a4d018b7e340259ac7d51a4e22fc0a78d4d1112214c42a93290a462cd2693c14f1a9a349c6adca3325a1349e15687d50f02053c6a6803326da2cd681592d0854321a4959414f9a9a1f540a788bf111a223c5aa8231157e4ccc5558a4b072e0f7c84a427787be2aba118c85502ce384c6ad414f9a9a0ab43ea87810f06053c11881e504ee0a84525cabf26662aac1cb83df065e0d5406c8f310331207e0778fe48543079403b80790c5a014c0b391ed0d06)) (q (ReplayFast.packedGroup 6 0x44726a1c76b1a85466e35d8904a27307148cd50018b5e44e266dcfff19b5288e3e08a22842f0e5410b4d0b83aa342a790d0051e4125e601689789b5b3ffc6d646058c0a400276bc8711dad0c7e449831e89ff0d0427f52a1a5c24d028d0c86923414a7e3b28c9ca33702648cd44c7a4a2131a903c5c5240d490e1a09352a3570d149215179804246aa0a4d179029146de3ac91b6989b1974626529d872e434240fc629103d07a60f48b78a51721cc99b50fd8b7e19627ccc39b1f312e1e1d78b868a6f14dc945454990e61522293c09d0a4d361629b90fc91871bcc461447788ee3612947cf0909350b1616282cd18fa1b0c4174f1d88263c72942c0e70ce64332940c0a5014e117a932c7d924c949ee4388cf1048610f48a852758d2249ae0e786c8a4cb219c794525f887e395292dc0b7053148de37a87d90e66305e60b8734a45f0f7c613522d960a2bec5888b0f23a22b42915d1c1109d267625e899ca4534c1c54a5227a40a22440c88404a40b153c3f851e98ae2142a8f3cabb15822ad48e8c7ab13c532562a78732992316e464a4c17a50202be99280af0f4d0e2e19a838b192126c642a80170036305c84a80791361471653c8f4514a146ce00b8982a347125456a51978b6229a28aec01923d5450e36d912b8ad2152c2d250f1892a2b626a6c0171a99385610080449bdb2c145878b991625353e2df886908892dd63f68bc093731ebc631472982160df2392cb3d253d09e607389b8819b03340a7857304f2353c723872510be2dd487885c510c6216c4338757209201e484a865702a206444468891114e1ea43948ded056a450c27f8e14a1e3219c3f782290e751c962b982790cb6053c3298575146e03346a78867088a227c453865521e2391c3ab912b0e4a1ea48a1ca7d162232fc55f512b955648b4588510998d22b02878c14f019a15cc13c8e2b1a9e219c32d87570efa111432a8653114e227c0a885751c2a32ec9969229112142562ba852ea093219c5ea88910e763ff616f840496ef2ddc5324b95881e2e545554e2b916e196c715885510b6171c44688b3137a47a45214e2b916e38aa6a7c2791a9e16ac7fe4b758b8e17149288b749ffb2aac8e08e869c57194c222857510a2290c4594d4f8ae609e432d80cd1a9e38ac4348dbe9a9f15cc13c865b0f0603340a788710caa194c2ba8a4310364c0c42b932d1cfa353a70ace1515560f7c55f4f5fa3822aac9138e869e632b0c38e8abc9e172b041c68a969c2b2aac6ba8e149cfb36844484e2b9aea47047984cc58136479a4f9cdf50caa0b7c41dc19100f909e6066857304f21e0c43386f50fb2391c39d821324ad14060508c691ca909e606682791c8e219c3ec86f524ca1cec8ae8213044e37d420281910caa171c4ed8c6912f509e60668573029e1e0413c88b70a02203c40890bb0caa195c3d0c8550f36087213cc757029e0334407881104f216fc2e385c510c6216c2d5885510be15cc31b8aab0f4235d4595883b012627cc448928516a927ce0f68d750f1618dc1ee884f13e60ee482883bb057e33141aa817d016e2ea455f483b978600640509049107641c473e896b0046260c4ef8f171e0a3dd488487a39ebe3e323d0c80f0f422d543cd865702c6064465d88a711191e86408880f111222444538d8f1bba2edc02190f109fd09e60a78811101e03343d0885310a2215c32a8b3d0ca60544291879b0f4638ac5558e7d1a6a09e444188b29cfb028441d8ce084f3058c0b5807d04f2024a715ce2b146e005c5db89bd06fa229c4474e2b9a6a06ec6ee47a1829e03342228655167a194c44f81510f421e6c43288910656034c1ee89bd232e2aac70ac9f3077536de93d9340998b0d4c1aa81f1016e05e45d48abd13d2289455b817b23652ea622b845905d206745d44bb98a864b725cacce1157d27ce84f8aaa9077028420790708677123c19d42e587be2b0a066cb131c2a15cc1728787019a27cc428885510ae2aac32d8a130ca619542ba8151148628dc41d837d1772496c0c6862d0dba15f45b087ad16212d8658b8a7f20ba2b024f9cdb70ae60b940668e47029e2aac73289f310be2df24f9c65b14261ea432986550aea05445218a37107621c4392483b94260fac6ba92ab240a0eea392c72510ca1cec1a08d4f00ee08b2392c8610dee1be48d142e5962615cc06682e510aa2aac3928a951076103c55f47258cb6215c42a8851182e15d45218cbb0ca919469358a6685cb36dc723814f0ca221644388a9515560b945894651962636dc72386511556217c91791248ca315cc066865b0ca236dc7238aab14261ea439d821318d22afa32dc09b0132206a328c573019a36dc55586e51c8e3fc43288cc522fa2cda328cdb71ffa2aac430883b081a450c6ee42e5870e2df2066ce151b6e15cc0a7865b101e033442a87250e5a0b92194c91303b50b9640880ab11e60ca420382e50f46194a066cb13029e204470a8db70dea203c72380cd10b602ac94788f30e760b4c11489f2819b053c4088e151b6e1bd42b9865b0f0e203c7158e471cfa2d8494785c50b8e024c43188110dea1cec10980af045208043d385230ca201f40f08501114e3994203819901b203349498d7506ad2d8637a886511e61f7478582d3040a27ce5b0929e8cb7053c5ca88111b6e1bd4392880f10ae21543be8e151c8e) (ReplayFast.packedGroup 6 0x14bc96e89c886df1ffc1b74d8b916a46421b7d0751fc21ac4359836f1cb21bf440a86a90d661ac477b92fd002e35343af8d8aa4e72ad454589fb14e5440e5488d831575396683a86b30d6221bc72c50758eae1aa435886b306de20549f08ef725fa005c6c5c0231316163c35886b3114a32646a691af1b1628fa7c9cab119c22b1227cc01f06910bee40487ff05f5133637e84cd00350f3e4348f9285f70bec43785bf09f2440c43586f3064a21bc2df8865068e20549398655221a179483a816d02ce0f3c078801b116618a49c388c0a20713e42df924f22054fb631480f0a207440c27c881505f616fc329865516f2143c0b6938710260dbc9f5d3e913154e1e43491510e7e34ea8a8c3450791440e27c88150b7e1bf426690ed003513e617d886f0b7e1ac435986a906de13e443586f30ee221941a3881527c23bdc97e92c50792008c4c5858f147e1eb48814ccb97aa22449c3938a89f30bec35486b30d620dbc3ab881527c2353400b8ef725fa008c665898a85f721bc2df82fb16b6493c3ff84f896b721ac37984a9064a2d6c43244f985f6121443786b10d663c041b7925d22ee214c37e86f3016244dc04a802313061d6445288891c710bee3ff82fb10de454427c881510de16fc5e4865316f205b4287903d0aea0dbc9ec852f1316214c9f488b717194fa66a68b99147d45462df886b0de60c949c8886523962d6e1a393ae89f30bec40a85bf16b64d0432a8fb30ca62de431a816d028204fc81e857506de35348a884f896b70bec2df881316f20c1440a865502da0dbc97e8ef700362d6a17dcfe10ffe0bea9f3c75f0ec229ca7f0c6b30d6221bc3798e598b2245da5adcd4d0ebe2d6a17dc6a91cb24d047d9863502820bea7d9c5bf1f65396635886b306de20549f080a1002e237e51f83f51cb10bee354863511be21a435886b306de16fc2f680eb027e30a417d414ba406052c4becabd15824204538414b9fc24f9c373814b12f94f9e57e8ad31d8a29fa7f0cacf15f23b1453d414b8b96426c536899b143229fc0a5826d118a0fcc2a1868112da0fc4469497d93563f84373897c9fc32bf467e8ad293572b3c67e8af892fb25f484d8a7892fb36a49f348df8d621acc1b78305102a4f8405080171a9a01048a880231b5225f2065c0cb06910bee17d88de822305b408842b9935637ac4138829057242047f08a78a7cf33f45394cad902a204c3a491811959419e8338508a7cb02441be53e38dca3f0c4c24b8586822e129f0c6b10d66006a30dcb110c36356453e4041802e006c02053df802e006c0114c9184323242614d151146e30a29eeca13153d4f6e5318aab07162a52726ce4d07ad4f662679176a7af15d423e917685034ebc4098280a7ab0bfc5fa53d38132024c1a3937aa7a3200c00c53cf958a106c54d53cda44217da9bdd37b07b54f2e5748b1f16362c346648ad8a79332fc96253c795260e1453053c5953a0e1453553c3892a4f0610f8a72a76b31049da53bf9ae6389603c8e24a77b0a8c1ec4b97972e45da9ddc309103907ae0b69046822304440f581c6a75f0114023875496872bf458b93af160d13362668b42a7730c0c40e53b798462b329dacf2315a54ece1968a92a7631d54183881c93c72a4454589e315254ebe30b8ad2a7531bcc26793a9173d3fb62bc8754994b32947f68732a75b32540b38bd50e6622449d5c4ad20554ea670a8754992b195c6b9854d19294e9e2b88502a7074e0c1e95073a0e6238a9d2c01b0032005c0508023195e262a9d1c6f70df202529d0c6f70df2025a9cfcd7d098d4e769be9382898f131c251809697eb0d1c5fa4ca58e723b744f58ca4853f0a7c03e539b90b619529ccc0211db94e5e37a82a70fb61e9a9cad3910e66153c03e5393932a11629c8c73905c21cca8f6ccf302da2de44a6809299e7026404d8cf29aab270c5028a4116d5211e4dd89fd14722daa123c323048e0a2a2a8d1ed16250c9637c8d5486030c041ec42fd908e0bf419245098a1614242a885a6a71f2be457f8acd19922bf29c6caa104c629ba8a8c08d22a1186e5888a7d0ed22b4210bc61b042d12de25b8ae498b31ea44428c58a71722442ab902aa3cf2b0c8f38abc98ef0e0463b538995262a5c3d58a98a70f147c815538585be08ca9c1c2e308154e068158523226d494629492510cb10ce62478338a6ff10dc67847e58fca36c29bec07900ee1fca019c73b00661cd2918c811101e48c40554c1588ae11741ee86c5182a22426aec08d00362edc83890c91ab94dee83082b2a6f30c6454247098f521b1444883dd0e114dde20b831108b94dd62c7845b10594dbe46b8c63004e086c138536d820231e29aec6b326a710ec459533f9e562dd65ba902a83a7074c3645337887648c60b6894d246146ce21c923d0876006c8d9523181321acc6799230a65b10e421d80a099e714ac6794c0188723002994c8ab161d4c7613c835284b70a3414482f904b53f2637a8fc8a31b0e9c8c65313958e40445355311957a404453049df802e006c4ef530383f20e4a97ec017003600644c452e19e2a204453249df8032277a753c381184e0d5410c8ea6a5bb00841a452cf8aa6169a964c62d03c61b7a1c9cc6311c62d8c48f80df06aa0d641c98222a577104c670499181ce26424bcc60712f1430e7dc90c29b6f21a46db511d8c4a))) (q (q (ReplayFast.packedGroup 6 0x2c4c1a487650b1e209c43887bd160a21ac37a884113ee467a67ac80f01e10d265888aab16260d2454a85cf10fa084c3d487bd160a21ac7944b4181a604bc06680f10b7e353c43486550ca62d0429181630e4a01f45aa870311221e041ee889f17de21947da832b165609b2665c8df01e2034c4078cada66e02aa3f0c8690fc210044484b418b7e3fc492784b113e6499246fc81101e10dbe147932286434c2c1df42b19aba21c4838412f81a603c435986b1115504b6555836f162103c609685bf025e03c43298bc9056222e419085a10b3614bc6b78807207a42ec0de86df116618a442888e8856304bc0788dbf025a1aec06985cb0c6e237c3148b4115562c4c5208b17158244645998a1305621f0c90e4b41a6ce2c4a46fc5bf025e194c5e480d304de196c61a412d825e03c40968bc902da16fc32983210b42166c297880720790c8645c8bc9242a09f6370862903cd04b6069812d161d09be2df8f8117de179a096c5bf025e03c45e4865302da04b41908dbf02ce05bc35d80d30b9618dc13e82bb04dd04b6438833f086e15d49088a3706ea422c1be83ad025a18a42f3426f96562a5455f8b49187e0fd4657832d0f724a0498c89c704dd09f68e5840b00fa147413e8984864304bc0788dbf01a62c4a078c0f10b7e04bc911414b958a2a6c558840f1f2503c61908d8b0b7e034c2b980f1029604bc329850f1bd91e0637c82290e69186e00c88df01410c862df812f0ca64844069812f01e2033430d85bf0ca6143c0a5832081e3034c07885bf025e194c32a8b7902da40f44c285750031186e2df812f0ca6034c434861b019a1e04908814a91472f5403e889105be1cd23c0cbef04b5186e434812f1a9e03c42df86550ca6034c5bc816702da40f48a88b41195a228c1e389c9112202c45ea8fb326822afc3c08fa1028204fc30d4cad87a640ac28e80aa96830f345b6889086432ca465640f1900e03c446085bf025e194c04e8d6f0132034c55f8b4110d63fc421c88b310e20c8454a4b41860a2d2458940f1813a16a42df812f0ca635bc04c865501a621a47d993411fe2063c06480f1028204fc5a08ccb17aa4e8c04a873b0e66089c3c34b418f022afc30dcad1161e2bec5888b050f561c742c7929f0c36084c6ef48a9839e116a420c8711709052e43585bf221a1794972863501de03ac9ca86f70df225ec0a589da8c9f0e5c89944b996560d52097c12f01a62d0213ec34500320aa491e83d2825f09f4069812f15562c44587836fa2fa2c4a1a4c3eb162504be0978283914a46ba13ec12f10d61acc35880d304fa0a0c7238f01095212c48da913702ce01f44c2834504520064154923d0df24e0c39a428384fa034c2df828310e22a54097886b06432cac5898abf065a0fd41364283825e034c1a485bf10d60c9488686a90bca18d4075813f01de050406986b109a21acc04a93a30906147c9ca807d0f0e08ac1908a3705050d2635986b1015509f6097886b0d52392c06985bf235e22a4450832504fa3c0425484b884fb21ac2df910d0bca18d407780eb17aa332c9c59151012a193c9bd412f825e1acc069827d090a46d41a4886906de228423dc889111a36848064349965247041a4436f90d233d44de8e7d1c8509f609780d3108204bc06985bf10d2096e5558abf02970cbc1ef839704d904be0698b29238204bc42888a110e23f8488680d925ba22341ee8a95165624da097c0d306de09f4430825b025e11ec38282a907a60f740a5924b1625052e069836f04fa218412d812f08f61c1415483d3114a0042097c0d304fa2184429836f0d521a0c2df8637221a179406c8635025e050409f837702964b7654a8b13065a0e1c8998abe8297214c2f28635025e21841bb814a84b71acc35893e100321c120a5c87710c2214c3c08a9516560cb41aa835707ba084c44883d30f52083c12d814a84fb034c59491c1114a09f47f0c485069232264348011111909f6069836f04fa0c145898b49157d0dbe35986b1087202aa1a4c3050e2e2c1213ec0d30d62134435485bf10d227247d99341191218d48a880ef27c2120c327851f04fa01f217dcb0b21362a0a069c8090ffe0bec1a485bf10d6034c1b786531cb31bcc2ba8d6f0e664df49ca42fb86921bcc1b782fb0b7e194c9088e588693034c1b782fb10de16fc1a48dbf0ca6143c5f78fe1116622e46f552278eca2b3a1a4c7ff06913f862df86530aea3f821a4c2fb06de034c2df865317de0d2443788131fc245528c8cb1d0eb22c2a8c0c6fd0dfe024a82cc9b11fe13f862df865520b206f44298b96869316fc3298bef0caa21bc3ff88691f663fc491380d90192026c03d852f00421bf423e886506560d245a782b90f521cfe44883dd09f339941aa42b98572480a069c73f1c8e21bc43585bf0de621941b782fb0ca619540698ff1221a17940b187491fc2024c9f684f8a0eb2c745418cbf158913e631a84f9028246027f0c021040a42542a7873a9cb316fc32a886b1fe2058c824473f8ffe1cfa709cc8b15591cfe1b782fb0b7e194c287873f1b7e37ae1828deb2496361c5cc8e129bd72c7458c89d1161536fe45b8d4e8e7f16fc1b786530a1e1d5c39f8cad860a37ac3c886e716122b3c5b88af88e7f16fc1b7865317de195417d886f10d24d047d98dbf0c6a03240a0818f244e026c03d873f195a) (ReplayFast.packedGroup 6 0x2f6c02292bf087209cc38384d51626219c99f88a104ae261c4d089ab0b0e364c26186c7105a4b0422a866f2605095e19282ff17ea4e8c4c2886509460cfc241922904ae293c02990f6935732bc5898867072e333c07b85ad130e26842c38d9320ba20b40eb845314fa298c1b0918d1529268607b8fd50b5a3fe45ed82e7064a261c4d084c508c2383c4d4c0950bae05bc1a38b389343254c4ab88f524ea06ac7ba8efa930f0cac196837d152922ae0228ae0907f2c9c59487dd1ebd20ce2d687e19d0e2aaa3eec2e71622141658792bf15c22c1438e82190f563ffc63f8a1f075e3f5457d928518c623fc4ac82970a0918be0098aae8c370f74613457395fa2be48408a788693011459386830c5e0d2440a829f15562c4455f8afb072e0f7c1978ae115a20d548748cfd0b1e03642e886cb09d607240248a631886333226ccb2723e6096c95f86c71d2215cc26c89ab0fba1b9c30d44d995aa13649e647dd8f5626aa30dc61b0c9b2b546108b088c3726ac74d89790e3115ce3958ae4869310e4452881506064dac1a4922c8a0b1e5c6658e3686932dd45c7429f95a21d94588427390c619345c8924c84b74e3c56e40d3a0560a7c4484045808a1fe4069416b8c1a1b2a0b2c1271429034e069825b2489052e02989a081a715cc0228d8b080e059412d80d3069216fc329865509a2214442b85050122052c402905902d606f4459837d06ee20cc41f83ad048609cc4d48b448297034c2df825b0caa01141a485730ca61344428850510d605446c58d7502961f748a292bc8a0b18ac2f38505186a06f4459883d0ffe2fe22b9c25b0ae634f4069457382ca096c0228d8b0b7e194c32a8b7902da15d42b94599856607f21c1ca8307062a6a2b9c01b0c3514162cc93a6897318ac7ab43c980a60a1a1a4c7730ae50b6e3f391ba84b71acc358804502ca08263ff80aa83d321c421e824b06820df20b2c807008b096c2df80450d522f245a9820902ca07a40b5931e8413096c02286a90b7e2d4c59e88110412202402286a91b7e16fc12d8b53266e034c7f1930c8413006485f40458412011400e825b0b7e1c9440892908413011412d86b10d664a1a0b8c7611501011612d8bff101e0114434881101564cdc6ae404584b6034c1a48505008a4cdc5ff84af261901160698349095e22ac5ff84ab0942096c2df8d4f0caa01140b681630126033403e8b550e0636dc4488d7507ba0b6c16f889f10ca08240b883ab050a39945558d610fba087c5368a51071629c20b8cd0101b212e2022c5bf115619541a48bff01a612ac250825b02e2059c525810f008905c603e87e102e101166f588711f6a25ec4ea8045130e0f244ed837d07be351a6f5d3db157d377e4388fc29b6f21c47da434981a616fc455865504b613446db834910123576435930c869316fc455865504b62d4c0b683489aaf1df486e4bff9012096a455c6b30d62141612d8349901222ac12d40f1a35e03c212dc5bf04b61aa491185bf04b61aa4329850f01a63f8c6df8deb01a6096c35486270b7e194c2f38bc925663e8428288571fc636fc0b68349060a2c4c1c88db91cf114162cb85710a090d263548bc902da034c31385bf0bce3e843298815099a0d2429785970996141636e81390a090d2628e859d17fd096e1a485bf04b6488a1a4c25b01a60d2469ec86b09a133d63b786f32721324658c89a50f250d2606983490b7e096c32986551b6e143c6f54b45968a324403e932702c6006a648c0790a3e024c0b844d18b7e47621a4c25b01a6134443584af0b7e19545bc81670691290e21d816d20c1134612d85bf0ca619545bc850f02da134442888690aea324452191549923205400d801927d52ffe40a85910032010428244d18b7e096c32a81670ca62de4069921106910e469d28a3e85830e4469e42838de634ea12dc2c110d6034c257910d0b7e3db43158fa10cb20a0c648825b058221ac2df80d3095e44347b6862b1f4219645ff86b30d62034c9f0801709a214ba5ffc86b01a612bc21c830317fd32463b78e5885070a0c160412395fe299c561839d03ae42940918a9901ee355a5ffcbf517fd2e8e278828685831acc35880d309aa172c31b88a501e232449f08ef7002e00646a6802313161d6464c93e91c72161c1608ba31b093246181881501a6229407888b119222fd49864c91902a2ca48e080d3114a03c46488485060a1c5c8ef8b07161232bc55e4c91902a034c45280f119224c32665c5611b09324618180d3114a03c44588bff116220548e086b30d62215c58293291dd62c4a5ffc5bf0bca44343158fa11c9903c64348889111a03c417187f096831b9c6488e8693ef150c29e86c6934b2c643738b0a91e7132424148df8dca34ec8e0484190de27223eeca93093e4f1a268c07909560d2214fc85723ba0a7a1a4c5bf0bca2694886426f8eee0a12097ca9114a62ffc54440f18b7e12ac2a78db70cb1034e07887f909a221ac078812f06922cf45e480d30b7e332c066826f11e605ac3ee8781012509be069812f1996033407884d10dea21ac2df83490ca62d4c6df8bc9186a09bc31488110f3628fc72a8f150e6a0e7481844d1825e0d242df80f116a613440698dbf266e4c32268c0d301e216fc5a988aa869303c43fc80d301e204bc46f8ccb168233d405584d1019a16fc5688afb1622)) (q (ReplayFast.packedGroup 6 0x325e59387770e9712dc64b8a9916121d2c5404c97908a306c2b987971ff24e243d887ab13222af453d8ecb20ba105c72e44d98d62171c2e2886310aa217c43780d3102622cc3ff8257008a13649d48e47173a05b49e983db07aa080c442873a973b006466544d990de034c40986b10b8a133c2e388630b56217c3ff8045164e095c64e816d27a6195c1ed83d503da143c297828f040e0f7420185350eaa04443ab8789022e097426c8ae5148a28244e38aff15322c2456a8b2b092a0cb41aa85cf23e6281c06f82211df6318c46c8c9716c51366593872b23ce066c12d8e9b1712018c33984d8971340145c489bb159e163c9ba868d0982159a5c4cb9d15a61b9c5c44b9da00a2e7430b84c126e91ac643780d310262de46588ccd10ce0c943b786f30d624ebc2518ca4999b32c40698b790ffe095c8768b45902602842c8801b00323534020898b00461eac4628da90eb2209c24292c50afa2d12658c86f01a6204c5bc87ff04ae32c4433832521da332e37980a11dee006c97e93d90046163c3b8905d258932c60698b7904ae43b464e44d989b22d1e61a8b090ebe2b5226cd1f309b22b948d18b0889b32c9c8f98b47005a066c39591e709b2278c65881c90d86071c86f80f71aa5278e9c489e299630e1c74d86cd26ee4a1472e472b95c61cac64c8ade968f2b745a38af8993b3bdc00d801925fa35344c591d1004531ae5518619154d2d4e19a83e522a51e8e4d78a2d15ce2a8c5718ab7151a0f9419a838d11a221f43dc87bb07761e8c1b146318812293c5a986310a05310e5538a91081e2aea61ac759244d30a65ba8ce117ff2ad46648abc96eb2a846648aa884af201c12b49a9a69a2c4a12bc257102a20444d48b7497f32d5c115807c97eb1a4487a49ab969234142e749859ab6269465847dd8b5a261212bc815100e2afc40a8811162220545ba82570fba2bec0698867019a2c3c55589ab0eca1d9c5688a7d140228f44df85ad05ce026404e926f11da298c54a83a700a630a24d5cb0f0b5a0b9c41948ed871a103c19a8d8106c6213c08081030dda1bbc4638925167626ac11e4833940228f44df933b065e0f7c78f8e8718d20d5437286ed0dde084c06f88c70e6a2cec3d48c6a8fbb20443ee42c597b60b1459d42ab965635d42d68a3d15f62aac54a840f1b0243ec78c90c7055623b42fb47dd902a2dd412b91c11065095e21c8811102a027406987dd06062fd49d1825716221d943b38ad10d6229f212bc7dd0872034c1818bf527462dd440885ad102a01145938bdb1ff2095c173809d147a2c3c57d8b110d221a34942844f15a21ac453e8987997e41743d88e5c889f3edc9ba4257808a2c9c40a8b750b5a3fe43ee843901a60c0c5fa93a3267e227c04e8099146e219c40885f90bee03dc12b905f15f62c4454a898721f6113a12bc099013a481c12b444f9cf62c3c5ed82e7013a113c3588a7d172b25d45b5ce5d20b91f765ba88110b5a20540228b2705ce18dc5948bdb1ff22dac3ee4b8f97b616b47fc8b6b947a2c3c5828c7f161e2bec58286910d1a287c9428b6a96eb20544554b53949e469a358c8670efa4eb2162d0e505890aae34686910b5a0e345ed8ff921ca4bec4728b3b11d6243c0ad82ab066a2f8c5a986b118c52d4e1f08457057a0eda358c0670cde122c0f78c68858b4bec22d8b6907c2115a155caaf15521d6473a8f4b16d20b143e0871880d70c6403540d381a61ac435982ab01552ce62d693e31d0d0aae06980450d621acc77b801927c2005c40482ab147e4c245ba8947802e006494c42ab8d661ac459c82ab014122c619790a885574f8435986b1002e0064404898b06ba0ac472a804513be180c4a38037176e1a0c4588ed705560cac1bf8c5307be49bc37686ef06aa3c747bb8ea1199d2ce69f086b30d62005c00c9071167239540508b5316eb1ffc0114b53866a4f8435986b1002e006404680471012262c437804513be103c62986e50dce1d546a688a50ee23cac96283dd1d952ce635986b127c2005c00c87ff00462ce40504b458eee141a59cc6b30d6241c402289df0d06180c66781031cf64f8400b80191012262c4b58037114a4cfc6a687590f5631fc64c88290b0e0c5c66d49d58076358a4d5c58720b923b601f83df1eea3f440fc88ed1e65034e40880d293532c445878afb22762c4a4d0cb37155d26167438a9e91532aac1978f0724552286568875f1609034e40380d2907f2ab45548aa1187a1b9c651471395c62adc56f8c7515cd113e73d8ad10e2613041a487b113a50d262c784c1193a22a43654273a2062a9a069c81501a62c4212bc33f13562192069c0d3102a011457085ad15f61a0c5938bdb1faa3fe49428b0f0d06333c31b85ad157e4cec55583df1e3a0cbc743926f06aa11bc37780df118e232c480890d020a3e345ca40d38c6e0114341834909aa205441f8b27087209cc4c2875715c21d9c4df8a3d14022bec55f933b14fa16b47a493691faa333c58984bd01ee219c99f88a104ae0c944d089871352161c6c986c703ae19bc531918d152a04040698f7506c23054631845503f22d8a069c44f08a6309c41582130f521cdc25680d2930b20544c28b0e93574e8c9ea837c9353118423189a8930b011459388150c6e1a0c1a4883f11562bec55f8caf072e4a143418ccf01ee3f5425e85ad1ff2) (ReplayFast.packedGroup 6 0x1b0c6438e0f251d1b162d68a95132240145ed85ad17ea105c59d85050f5e3aea282d00517b620a441390e708b513e69cf816717a90cee0228b27104604445948ae1157e011431b8b050f5620a41888b8f0a09048e411881a82231ffc0228b270222048c19d8ae515fe2abc58b922109f118c621f8993231e47aa27ccac3138e2824522835d05ca0e5c19792851e3a314c87486e70dda1bbc533835516120ed406f8a81118e3dac48089530cde041465a80731f3a17ea1d8c21300650cee091811101a6011412b833b156e2aec5608a9f076213e45388767065e219c51289a713d2314c37686ef250a3be4318819b1e4226e43d48b6301be1cfa318c813014113e62a48579186a16421d8c8b1156d0cee1cb833b024604443ff804507622b8c4e18a0515fa2ab4942926f1e3e29941da8a7f1fa23be42088e5d16c10ed62a48249230e16421d8c045164e0cec433812306ba044406987ff04ae18c404d819b087e30d41d883b525f62d740cd835d09f21d9c18c8fd120ba0c5422e907f17b62a9c36186c503ae26e46678b6f1ef113e653783df19c2471422c8151021607240e343b596ba0ed43b3831920ba32fc18a90050a8213e41978bc507be3c6420890e911a6117c72e905489f332fc3d483190de6489455389a313224e3472e876f05e61cd41098268876b2d74537900f1336286419783df24de10445ca43b1935e27c456e8aa314ea0ed41d883df06323be482e841109f2117c72e86c313dd18c64098280876b2a8c7e88a7486770e5c022812302222c9c12b8637102610840cd8b410c620ed461492fb16ba066c19d8b9d0eb2231464c89d11736161c6c282931e9d2e7619783df1fa24c445ce8a7a86772d7457c875906750ed60cd83b518532c1c4ff926f14fe29945cec249230d0ed65ae835d07692d7601f803b16b90ed620885ad17b60ed451c832f07be49bc5cace8706aa1bb437780df1196231c477890116d7041403943b58b5a1b9c5cd83b5109d18c651689f115ba2b8c56f86310eb2231420889d119323c1423285870b1e3b8a5a0caa3244a2a9c4d189e514422ab455487590f5631fc64c88290b0e264422d433ba1ca2f6c97d86e70e3a231463f8c531eaa0cea4c3d2fb065e0f7c78f8ce1268e3a1c1aa80b706221bb43778b3e8c6326bc4f88add15c62b7c38e832f253a0f7c7a28b4119c20d5447b8f7c884318c44ef412382221ffc0228b270c6e048c5728a09138e2abc5618b171bd22a6419a838d18a61bb4377836321ca0404465890d1f1a3382091cb2b1852011406982570ffe0444409812305022c9c5ca898715762a242108be3186a2dac11c8a70884310845b543158f620c5441449b993723c825c4c8eb16c604040394b6b95820cd42d6884f0dde1bb451289a713d2066c61a8a71250a1d9c77c8f331e4201cc3d79072930f04446ba8b6a87630c643b384110762117c0ea898696d72e5461480d304ae1ffc088881302460a045b58b89186a4cd25c4c1110246095c3ff8813050230a45ca8b8916d7034c4098c43081e10444cf89e1033630d453692851df22daa5cac111172a2a7a140c6f310de005c00c82810ede2e725cac1111aea095c08880d3102639545438aa71852048c64e8361186a29bc11c8b94993b105c5cac19b13ca268c9428c35172a29ba61ac6f310ce1dc464a816317aa44c44514c29808a2adc546838d02222a8c19a8da502462e263838b4386c224d61ef8c690e573f4417783b8824704443ff804502462b945578b1715321cac584412382221ffc091472b8b5a0b1619a8ea88247011440982570c6e35d45958bc302460b14318819b0e562ab456083df108a1ddc5a1472b91623c5c3958f7525f624d25a1cb4316eb2b04458cabd11622a7a5a1cb2b1aea2f0c78b872b1eea4bec49a8aad152e2ddc884934717c6014c109830b19dd24d649a8b750eb22aa44fe8b4296eb1d2c4f18aa916872a4c2d69347062223b24f1c7ab193242344144935954e22c457c472b9886127c3ac874b0e5620fe556840f152d1d2e01f803b2259127e24f8a928e571eac64c8a1f10520bb472e4631802e006c00c8e551a9a16b4009898a858b048c31889e30d62066c162840f16ea2ab2162cb27024630d412d8631058a09747e8883e8c632ffc56042c596563a6c97d8631155a2d0c5838ad30b5a4d1c2608e7506220b12318cb2b1aea3c5c7ba8e9b17862dd4614934707be31a418883b906aa397414a80df02b6243464c90fe82472cac6ba8bc313e22b745518ae3156e36945468adf07164a741b1871d07be2d040808ec306a9044606987ff10de0114593825702220d7421b833f102622cc158819b02da411c5f683db26f640ac442828f0406081c37f898f0cae195429a854d195203dc08585ab0e760eb43188ae514ce039409146318a1e2c9c3958777126a18c2395cb27186a1cac8f3825b1d3626445c4411182221d2c453933e992f1d943b38a728e97044421d87ff04ae1d2c40980171689290e21d923d27bd1d2e088843b0ffe095c40986b1802e327226cc6ff048a3fb2193c6e71381044606988130d62217c42a84d902221dbc9d6411189b21ac42e385c510c616ac06987ff008a2c9c12b8b45033605b49e98a430cae0f6c1ea83270a1e0a3c101820707ba100c0888c9707921d2a0b8cca502e22c22652c7672031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c57043c782462afc091802f11722c441e0ccaf0221048e409812286731d6471b83391d51048e01788b90f46206c088802f0f460f0421d816d0d522de48c088d5005e22e443b830502da00bc354865510c636e409143c1805e22e49d241118f4604441e083c6884300bc354816d27364d721e3cb13008a2b9c01786a910de204c4598a3f1c6a1ffc21d872487830f043d1802f0d52011426383c71c5620145d78420878f131c1e087a3015600bc3548445116615d4329921b10aa0f1c44644c7878200bc3d186a91026131c00b89b1111a26f432b8b8d1ae50f0601786a9088a22cc69a81bd247621545c683c0898f00bc35487ff1026111445987a3008a4d74600933f1486473491e801b1a9a2d144c58cc91311044601788b71626044401788b7156222e40228ae7158a1c94197804515ce16b458e8b19098e3aa44768a8307421d9c50689cb149201145738c530dda1bbc65f83150f5e1e52476c3b524da29a23cac3df1e320e4a392c5ad15622c745628a9b071a1c9419a840f0e0e24d481641118f4623b401788b7163222e43548437067e2de44098a3f02da46041ed828f0222195c18289a50a1e1e52476c045005e22dc57385ad0f461aa454d88a710262de451f918102da235447648259e2e2092476c32d098d235601786a9022122c618c82391ee61172455c02f0d52111418488b2906721c421e88b28f4720543d1880716211e8e40a8b0f102a22ac79e87a3115600bc3548439060622cc42e83db07a606441ee880710ee21f43d483051cb620ca455c81511562c4c01786a9100e205471548ab8f4600bc3548439102a22cc589844590b6214401786a9088922a66578a988f4700bc45c881526d21e8a419c85110b200ca3d1c02f116e2054589473f9d522aa2392cab1066a131a359c8710d6635e2362d10915591af65578aa9156241bc67f42aba63a174a069c15b03e20efa017c02f0d8a034c15544259f72109486142ab90121af2069c02f101e034a12bc213245d034e01780d30d8a095c155873f0fb22f0445380451012219c37a80cd24ca084c3ec92370e6612b46ef84a31c2a21c46fa88a313e614040b1819510c61c940e38375044e3e5a39fc02f0556095c404873f005e0aac3d186c510651c9604985c70e4920ce0698257101202ac438883315562afc97f8cf124de0e9c5314833a24a1c923d1c0451bce00ba39fc43f01550aae01780d30d8a202406682ab24ca35d459582131d5a37d2155c02f0ff220240228b270d8a1cfc31b8a95157e2f6c5558335071a103c1558dd9268d0aae1558b108e7f01146f3470986ba10dc40791ed05611b16017880f0e1210ec36282571dee10ec51f8045180242e49964709805e202491846c5805e203c12b880923c6034c12b8809015633cc0b6894d224a024c897938111a91af64558f371625108e0b6939a87df0ed453c43ed8f5a0cd42d68c5310fa1bb437783ef07da30dc33c85510846433a358c01b128d15464718c6311962e240809036898f2694427444f96c6232c631890d05220f9c11dc15b077d04468238655192a195c6b988631c8e153c9bd8ef307b500be01780450222113c2a84111847600bc088825701a6131c3ff88711182204c459918f087e18c44a386711ded131e017811101a61ffc46088131c6908ee0178111008a2b84022825701a608ec3ff88c0847721c4409823b1165113e088887106ba00bc12b80d3086e0cfc45988c1100a0ac40b693bf02450a065518da50f45048e0b6843b07a90446017811111562afc58990b915f504460888045005e1ffc5728ac3163a4ba461f4111808a00bc088882313510446017882311820114069886f116604444c281231386290458c8ac1152e33645564123824618dc022840d0f460a0489d8ac48503048c3838637008a10343d1828122762a6c1c6833516850a0689d8ab0824726dc51a8b01154e2a4466c8aba822300bc460886f1026095c9ae8281002e2d14358402f82460444017423b887e277a017c25701a601145708b11005e16b43624123822208ec09180d3019a208c12b8afb15562afc40d844f0eca1d9c5948ad114fa219c55f804515c2208c197926f18a6298c37283a700a6377c93d84c6889f15640228ae10b5a2aac066844e89f3118c2eb444f961e28044df8397065e261c915841110ce20ca11dc04502460444593882304ae034c40d85590aea0d740228ae115f62c3c55f933b09f208ec227469185a60aca11dc8230eca1d9c5948ad1047629f2227d2850b5a280451e89bf0676141422789e30f5e2c145b488e308b6219c480894b105a1a445b78cc718e60414598928e8d231af4384423b8efa08ea27cc33f086e21c434881cf199e03dc0d5925306fa11641ee8dca8247048c08884f9115616b458886c5916a22a227cc0d304ae0444091802f962222d40178b93111221449ae90e0824704445878111008a2c9c0918ae115f62f6c3a585ad147a2aac55f8a9511da427c1c68089130d0cee18b87b11051048e0888abf0222034c19d882304ae048c3ab87650ece2b4453e823b1035115641584550d9908ee2ba886716f2195c9d084f8824704445958045164e0cec4558afb16ba219c3838257024615643628559152a43948028bdb0b5a2fd41968f0f089e14147ba87af16d2116c0348b3b105a117460a894f0476) (q (ReplayFast.packedGroup 6 0x266e9698495242526664008bb693172b144c58a9a9327394c590498b964247fc60849898b5a2b724c3cf41130b00bc454496b881a0f4c4a3cf43170e4bb24a1caa91c262ac249bce57153524d67228b2091db2bb457a87b315e1235656b849516150bf62d082fc91572a3c20d8ab8915316b46d948a5958a199c55b4881970e2f8a412d061148e0f52384d02b0e120f523d1ca9114a62a247de8a868f433af45618c7715311e561a293bc89b71efc26d474d84023662384c34722a1074e33181d28da7214444846c5976a2bd4580865d15cd1ad65b183f318c51ace84886ed0f951ac682183311a321f2a354c47d212918c60e18440841b083457445018992128c283444590ce01f45ea8db088831ad401786b6829f00bc0a7442195e6343457f43c18d0a0f021f6c39d066635a21f2cc410432287c3738c4919162ee41a583fd109e238c2de8f8487971bcc3b787328783181c6c48d370d8e12144ce42b99112154c37141f782f6175a0e3c5b51edd04b645288a7038d044645d907c81e31b9c66f40458342067c1b14037806e1a0c01789b4806f1a0c01780450d0600bc75a803701e21c1c341802f0221048e3038ab6822335d45958895153a3d0c5638b43156503c601b86f301e200bc99f88bf0d9e1b4c35d86a70d5604443ab86830ece1d9444a8683005e48fc7a08a8515b217dc21684bd1c3d044601b8683005e04440998b1a82232cac3838683005e18dc44a8ae9139e28445268a9d158e48fc7a0916b0bee0b9c19690fb1e2e04443d787b100d24d7c5b4894f18e62cec70784c1093504460178a11078e1412078c867005e16fc8d788bf0d9e462c95084b1236a391c0b388a2806f1a0c01780450d0600bc75a8683005e3ae43ac8683005e3ae401b80f10d761a0c017812d0d062254017863715d2273c5088a4d153a2b1c91f838d0f561b9c196882481e304440178683025a3ae43d588c501e222548b88ac68223044442b8683005e048c096c8951635048e341802f1d721eac341802f118a03c41ee8e11252d044601788bf0d0622243d488bf111a0f7497b80f182222b8c5028a41152e3c2c58380f10b9d044675c86e716562d6444a92bf15d2284454e80f184f224da066cae921e22c3201bc683005e00dc75a802f2542033436788be819b21a423d4045963e2b0c6088a98806f00dc341802f1d6a16fc4348045191222349a08fb3205618a45c68fac808b21a42df8683005e48cc8c540378d0600bc75a802f117e16fc43480f1191247f44468fb30f520f7481580d9171a3eac32c913707960f3471984cd17ce1bfc01b82130422091415c403796560d6a017c037101e00ba020c809162100be01b802f10121fe4588402f806e048c0178111101218dc09688110d6602aa017c02f0d521fe422288ab11660f940fb80a10f1600bc3548045088a22ac4048b3d116610341e080cd07ca39544ef801700321104020802507be0e5c87492e10a023b2c22b8213258a0c2c1d3828c87cb00bc69a87a124750f060c98e85111d048e01b880f02450a061cb8ac4824700bc45c80371012048c58841f780364572091c03710122afc01b812303ee0a041e0802f1022202435d804515c202ac2d6832f033628f44df83e5109e1d347dc872518f61ef45b488e31226247c92b933b133207d411181db04ba47521e0c02f116e2024589433988220c449a3428190122aaa0fbc02f0d5220443844123805e22e401b8123162200bc45b81110c6e04b63c58b13152a2afc0968335155504b61c68aab07ca103c7dc8d81190a23441dc83bb03ee02f45d44123901200da088c811101232b201bc12310262c3c0918805022200dc091881310ee04b2091c111006e048c3d182810ca22ab43598a971482270c5608cd9162e1ffc587428186720a0455f43398f46048c14083390d66028219cc045156e04443ff80370c0e2a7c5618a2513d2269c5448b2b07d90a060888037024601143d1802f0d520ce414088710d6639544ef801b003226c459c4281805e1aa414088b3152a216c01786a91556427c5a94281808a21dc31b828120f62a542d683c110be215401786a9019a2aac19a8c9524550f0601786a90ca90ce63d18111008a048c01b802f0d5221bc459840d0ffe0ce46578630867322a46578aaf166e0f9419a87950e9900de01b81230f4610843288813161d00de3d1811102460ce401b84210156201458843918f721eec4714339806e32bc55f42b190e210dc4594037884200bc354804510de204c45989df0562006c00b80190ffe250c20685ad12d600dc01189db0f5a1ac41c688810cf22ccc471833923661bcc5cb87570ee24f22091c1110f46048c1e08391161d194600d80170032262a1c8c02f11722b046c3924b155a270c58b8a4119b22a5c1c8911907420ed453f4391955a270c0178ac111722c5c520804515c618dc5998c7b084a242447f88131b0e2b04556887707221b140cd9219065e0d5478882988783044409183c1005e22e456187ad27b90c3e18788ea8783044409187a307820e5c01788b9008a2b9455783e510ee21f418287b918f623543288813162119461f280452442271c5048a4515ca206c3288a81065e3a1c1aa80df1c7d19461da865091ab2abc54c89a11bd20cd43cac78f07710f1e0388d91104d048e09183c7161d1c963e19100898f) (ReplayFast.packedGroup 6 0x21cc7e18fb50125226e3388c448e971d2c4f8479f844e4c6a35bd01715cd07be72687db02ce07bc35586a7002e1e6c729924d0cb107be0f78e4d0fb61ea443e816707ba332c017879f038a494435b479f87ba0f5c1ea879f10c619620f7c7d91c9a1f6c0b38b0103de2b9c2df86591f7614ac3cf83471b020f6a0f7c02f16421a0c0f78a9b18222b120f7c16703de0f74665889a83df1a0c0b38e5303de2a6c44dd251113507be5248a0d005e2c844e5817703de2b1244dc167067e33bc00b843507b61e7c0b19137188107be1cb841b065a309c44d8f0f17e211647ba81ef039e3cca729d169129939363ed8167242d392e33c83f5260223ac607891112d2076a1a3c345068d391e1ee8ff2931b21344c64e3f8d761a1471f91da830306040c489cc9c8b38fc58f4e438dbe1b8c35685a49c7f00bc5794e39838a2e5a71ac1d50d9538ae5f78d6f0ad2014c8f449a193422a4270fc1971ff9033e19f8437056215ec32d881b1dae0c0c0fe83db0806033c0b94e15956e2aec6228a569bdb203c7464de795f22bf43d58afe999b33345744ddf8df246a26e9ca6315de45bc57d4dc98a263f026dfc5b5151d36de2da8af69b6730ac9a889f292bf20144af8807014136c61978a6e9b532ae420a8aa481af035c04947a38f462a724afc80708fe425a086c32f1565010e08680428d3f158c14b893312be022c34f85368fcb1de43f24da594fe1ecc53d4d99984629e26c8c62d0dc51ad600a90c10d6a0d6a6c6cd2d14dd362e909889687c7363422386dd013616921f0c41108260f841f14d878df644426c0c1c50881346e3798d1a9af32a3420d8bdc9ad313b48e9447f8d5a11fa6b1cd2906491abe2bd844088ff1abc00b4347868e024a1b4c77510e6092423f8f3f1aba0e9c535836906fa358c8a5810d22c1358e79f887306fa03dc3aa84bd17c606ec0e186150bf616ac2da865515ed0da623f8f3f1aba2b1c58687f716361b9c12488730eea358c3aa8fed172e365c559832f06fe2efc1b44d6390be11fc79f8d5d158e0dfc5f1843506d22aca6aecbf7228207048b049bd964224d443e447f8eea21cc12486fd0eaa2f8c23a847f100600843fb8b0d137a2b1a6abc3a722fd26f658d86e7072e26f45908d5715660cbc74383df130e0d544348fe89aaf0cfc6cb837d03764dea6a6c0210dfe36626a3cfed0eaa366492e9398907320e441b86e303721b6a69ec7fb0ffa005a511c8691efd285e8608357002a0d6c19983f32105283e4338a0e87db187c072839d0f820fb42eb8a17109a288a1f6c0e5073a005438a83ed06b606248414d05836e06d41be448d918e12345b44cfd8aea1e9a679c5f70bf61a146914cef886644123aec3190eba09a2666c65d15ed0a6e14d83d488930f641e981bd089110e621d8439002d03b6076809299970abc8f24cc58b861704049885510be32c62578d56995b13242508502993b06d436e4c35986a2bb264acfff1375321e0e19126990b202c63cc80d002d313e7f6881c8b8f171c620c5c5012530d63ac8af2812f16d4162409595da2bc438e8af28127024c04b8095002d30a620693c4982b251c9e2416382c61962600cf9b15d12f9e5a48b20944706245114be39006200400b45ef8dc21b7c2d18632835b3e3c0d645e78bce21542f74bdb8a7e35625e2cadf0eb22b9207dc335104e20a42c28dd9237203ec59d42538402094a5dcc62913e5061610c8009002a0d4c0c28e9c976f2b1c0178ab8973b10f45cac43f171f204c00b4b398f1a18fa4f0c03b007a31e44f049cd8c1a1b2240cc77d1ec11b56407801684c734e454e42098fb22f02055d0110daa2a22050c43f002d0236662857b1165011e2f285e90aaa2062012cd9908fe1d52011c8691481006e56787ab15a500666e98ade802f005c00c801b008e009496280ab011a45ac437820900462ce45c78d4d0de645dc3b792fd0ca2273443380a1197e098c3d4821d1ded1946055801b011a45ac00b80190412008c59c88090ca2009496287ad197e02825c7c08d22d6006400b801b0412008c05588090ca2009484092c484130234104916a97131ee443d4b8793ee174a5bcc62720d12d8603d822c96bb219c3ec86f51f892d4e4378b458ee21bcc3aa4b43843216f44274b3797aa1fbc3ec84031b91275e59b8888804b0234012916a92d325a42a38c63189e19f24bdc1d1063902360508bb7003600640468017168a275c44b840d082a25ec8648b42968b30640504b4386fa21cc0554b4196aa224259ec661219500960178e930032006c00b80249307197486640258b6a009442780ab10de1b9400c801b002e011c04688090eaa19443b886e713052ce600c801b002e011c04687570eb2353405586f310de1d5259bca3311192cc61968a26948703bc0f2814694833024171821c947f167471449f390d217a24f1c5b71d8d277e31489b893b72ba43388b2081c7038c2ea436d80aa14321b4c36d06d2103463483df065e084c1dc8355051e036492086ff042126f663a8ac6937321ac7b249b5805e2bcc3fc8af092e728c40178a4c8d6316bc272887b0ba60b3c0c2854518c601a44a78981136a25cc1a686b10d66213a4b9c00b017225ca4dac5af0ba6121c358c5d30a8a2dbc3588b629363002c05b9001204226a62b1851893431a3c3428a9d005e2a3a4cec2930771))) (q (q (ReplayFast.packedGroup 6 0x2aca018c03115460b26434886b15622aa454f82c916962aba164c86915624ae44358aa90fee384a018c3f715621b54559886715520b244d18a2113ca2a7c01887cd11762aba3e6c5ad072e1f3236ac2c9150e214436a808c87ef2a7c1fb8ab3005e3e6c55243f7953e0b241cb85ef1eb6146c44b8c7b0d76268c51089e5083a428c1fb887d10fe13947254a41998a3db24e2c6fb17e126d60e0810e93631da46ac473f840208b21e0c2191436410a046caad011a219c55486e710d22a8c45b873f06ba0f0239fc02f154a16bc4e2408d916e023439f847f136a165c72a8aab10de26c44598d75036e223436f92c907ba189c5fe49b58e7e11fc45b8aab10de26c484388b28e7f2054555408d805e2a9445b8aad0b6a26d46048a41043a363c2028195011a1d8c3f18d750e7d02360178aa51c8618a45558a5510de26c4543808d21f2169463049b595462a840178aa5153e22dc55689a31442279455589b1150e35d44da87ff155d26d61cb86110b6a1d946ef89c121f63b9478b86ef067615424d8c86f102a11fc409925f1165266e43886d4932b21a48fe495f90d2292a470c24910e6170c1be48c98b5e190c31f89b102b2021c28c476390e2257a071c67b01c515c62b886528d6320a44158765009d17be33c92b518e500c616486bb134628844f28a9f07822acc1cb803110ce21ac5588aa307ea21f461f86670cf63d6c44b851b0ec500c65548aab150e2a7c1e08ab30d620e5c41182c910ae2144429803104921fdc3ba88030eaa2ab47f68e55097a1b9c68288c911c2265455192250c0e405c6298683069e175c44b899b259217ba470caa9155a1b9c46488e115462656434894291c32aa480b8ca30d062a842d186e091932a7c4d18a2113ca4ae41f883f3156221a455192250c0e314c1998331069a420c2eb403195522a7c4d18a2113ca29bc61e876111924ae41f883f3156221a455192250c0e3a8482180312106441c2e948c98a361d844d18a2113ca0d6c828909b0e3615144648aa310d22ac444b8c3f208a10740c38c631eb623aa464c0e70ba230fc0184763883a392a358c3c1153e2abc1cb86b11546489455989a3144227943b18ab110ce2aa43e6c8330eb2181c7ad904325f2146c59d87cd00ca1efc24b8f25091920ce3e083f1044241445ac47cd96d23c5c503833311911d8e55989a314422794599872511c11ac6434886b15622d2c55443c1953e2a1c42b83c1155e1ac404e8099087a20444198ed7155a1a0c07b8ccf154621a46578ab08d630b24543885108fe22cc21f8e5510262aaa1e0c2c9150e2144403847f116610fc4028e5485932a9c16483c10cc22a9401792a68d2b1a544ca86c887830f04551886b15520b245538c4910f62ab45f586b11a2a1fe455946b185922a9c1e08aa310f621ac5548c490f7a26d495343c187820b2211bc6b1046d0f0655386711dd90b265538a87156221a44338aa3155218643b183c114de30f43b0839b143639d44c8803187361d8475089a3144227943e6849518d6039401887190dd63a148284031891e12547508a1b134628844f280312086420a018c2cf05920d4c018936e98d70e6c7cc835706b6420c42582cf21351f361cd87611e1a1c6c8fa87cd059e3f721e0caaf156221a45518aa70c32219c5548c6b156600bc55285af0cba17540728a551af62a843bf8053078131ae558886915462a9c12e88671552268c51089e5153e31ac1d38a55042e12548364c6b956221a4551874701ee215c4288e2106ed1d8e5588869154e2a1c3b18cdd244a31aa66ec397153d31ae55888691546219c5548619132229bc6358cdd0666037c8584cdd94422ac44348aa310ce2aa430c8991134639d4635822118c6279484881f7069e213a635cab110ce2aa43ac88691546268c51089e518d62d6438d84db091e3a8466e8b629d430ccc06f835699bb2ac44339043155131ae4338aa90eb221a4551885710a2214c4d18a2113ca212c1ab8ced1556037c52a824921220e9c26d83751e4628ec3bb8aa08ec721a44338aa910a2087c3b192a6943721244268cdc8ec742045568aa3150e268c4f2802f154a16bc36a8aa718d619744c887630ba62dbc247868514351b5645b86d510223a2e23f88b29d0b424484182c726dd24a6494823c891b3d2c38c8717043212324cec56b0dde1e4a458c3351196231c47791b913391d0e8a7878101d5137631485e9137203aa26bc4d709ba174a359c743049e05cc4324389871222c2067c02f019d001600286b29ab721dc6ad488186ba220264cc7591931377e30e8e8497f700846ef460f8c422fea160c60f058117160b493d2899b17142664cef867e33ba4dcc5c11371170e8c4815e868700bc74541738b820d0a0afc34102e5024e0af809282d305a404940eb81d6024a0b7c16f0125035606a80928687170c04940c98192024a0b9c343012503460688092816702cc049401f803e05ca0bac01f02e9007600e8172821f00740874115803a045274eca831a862b5a74dca770cce29d2748c8a5157129465338a5714a23f4452a4e8d8cba49aa742c5af1f3d39f607784af0bcd39ee34d8103199d39e61a38c02831b06540c68cca9ba7374c5704e59a79e2c8272bc1c908bd394e0b0894c9c9b079472146d5902210fc36a4d81a4e62a82622d1bd15c131064ed8b0297e3) (ReplayFast.packedGroup 6 0xb1e10f8767073601ac2bf82c721224dba035c8e711c624fc46d806b07fd13f64c9887f1641058e29187df09f9035e2e3819702c614ac06b414590e64a2c0a283769bff29dc0068aa49bf303ac2f54dd180421c0c68c4dcf85be065c03e4da594ce2b0c1c58a989af72bc43338ae29ae71674256850c98b3103462c4d5b845201f25c5c5c10bd217940778b55171534663d385750a59341e4b3804e99bb0f4c21a8433002d2cfe04e80990d7103f607e80f9167d06c607e81b092f32ae43308ac489db03bc2f342cb89da179a10bc7f71629031601787070b96033424b8495090a1eac373878b10460f7452689cf142221dc1f8909b018a2a1466e8b03117e293c58a82170eee29ac029888f0a0e153c35440c590ee00bc38385cb019a125c24a87ab0dce1e2c41183dd149a273c50883f107e6426c6318a8516b208641a8834b02f63bc44bc8b03117e085c53582cb111e21546d086530cb241dc01b81511b9a0e9c06280f71b9d25e643b802f149a273c31b86bb26be4332165c877005e125c41183dd0c6e29344e78a11111a22fc35d86070e3a0b2c871935f12f1337635d87ab0dce00bc52689cf0c6e0fcc9af8b5906a24332120c09d048246aa650c3fb1ec64142636cbdd163d319e42b88630bc930ce3bb8c32976f205474548259f422092234c6850d1e2eda1d8c32f0eca172c61c8a131bc644543d487bd0f862b0455e86f510d611a40c3866d06b20ec455c4469957a2b0437a832f134e289463188e311fe23ec48f846918d6319c2db811b109d11a655e832f06aa0d641cd821308d2088a635c0e90012496a633c32f13d2269c1ce903306a62d8c109846983ea00cc7588ab8823712fc23490350236139a630c34705052e564378b9506f93126254873a8f47188c3428d0d023227322bfc7c116b109be343865f0afe1b1a070c3ab16560ebc070802f18d2251c3d182651102084c9a3823506164c54137814f050903861ef8b2b075e35d45e18c6906aa27849408c49151e294c5488a9901c2188c7138f1f03ae104422f8c7d1cba1b2c36686870cbe116a624cc6904262cac1d78d7507be0d541d5840f222631946c19347023208d41858a51050a4c543bb918297fb2a2c8ce8a8880db01ec3f6806c97e311fc9a9801696f32c745cd8b1892870b5c1eb49378cda238a468c0d519411ece18492ac8da32b4c6f18ad48ca33b3c6a3463394ba039456d45778b6a1a6c07e85f8846f199c11b45718662088a1d9c41f27250b3e342866110fe0b3c30685b50bf206044e68f95109e190c0cf80bf18c60ecc8ca45038b46319a21fc66d1bfd0c36368857110ee01d449b843f005e24d470c830d1d2e066c6fc86a11af510fe6e888771a32225421f8503002e066c43b88ed1ba201d449b830d0ffe24d434e8e191bf235ea2b8c8771ba2225468c45039002374221fc8031ba110260c18bca861b1f1c3dc8b06836b12f495b81b5099e11f49a78653002e1a0c2198d0725a906d62bb857080eb21dc6e887ff126a2f8c401880100ea13546b987b31846225c69c889518d6103447686830c664b2a03acdd1100231240da88771ba2132443987730ffe24d437e917700ea2fc46118c6b0b4618b41868503195a12146b78c6118e6199c9a788ec80eb21dc6e884c90ee61ffc49a8e85022e01546118c6b00ea2de4242906d18c106d662484091d0a06d402a8bf11ba21dcc30a8e5500ea2de42428c6d18c10c360cd88771d0a2ff46d28dd11a3245b42a3887926b621dc4a18c0b082a1a844688457061a35ea0dacdd1036a3ab43b98cb302be21cc21f837706fa09443288cdd0b4618b40f1850b027a4ae443b86dd0d5606fc47680d709ca05cc6304cdda6b621dc6358c3f0cc2356c47680eb02e64c3c06b443f9ba221dc2068cdd18d62f8c21f8be112693ab63b98cb302be21cc756837d04a217143284ead886a2f8a709d02f155933766e8862d0b462f8c0f181c50db91026624815f036a21dc4398dd10ffe1d4c49a8d4b06f906d66e88409097a132c2648e1317e203dc43b86150bf616d447685fd005e1a0c49a81b519b9384e08593d1021106d66e885a310ee16b42da8c6111da189c36e81b527a22e040638bbba08e3f92204ce851ba23a5c08580550ffe21dc49a80f71ba21dcc7098b7900ea4a6c20489ad177623b2709c8771c2624d274bcbe31ba13a166e887ff10ee24d45f1819b1d0a4d6c1d38bf10c2a30fc2a38897112a103420e86a111c235ec07b8c829d0b170c6ae4d7389aa225c44a840d0d0640948fb92d30c670cfc0b6937b1792263c9a78d73021606d42a586330db9395643b8dd11c2634663ff8934866f0cdc68c4c6b98d62be2709ccdd112935ee6bd8b070f9235526bdc7bb0f66211a66ec68f23ee31ae3d98afc92ef1a8c4bb4bfd97fa0e6c6d24c6195c61ecc56f4c4995a61ecc5674bfd87362a0a5f8ca650f6629825f5cbeb037600725f5cb810376007a543cc6309b6088438f4a4b917601ba3ebca3b06e9176e3bb814e89d7019c2a3853f091a3c343eb404d892a1d7c30e88490e36308410f822104323bc446b8c630a8e15042ed84eb01ca01323e6c771029d0b261968eb080632aac16480308dab1c3c85643f7a19a174c5b7908485932a7c1648aa30daa2aa44338ab1187e199c552802f07ed1b561648aa313823a5c1fbc35d04fe)) (q (ReplayFast.packedGroup 6 0x213a1b7ccb7005e0fac43b8a1310fe1ea43628da310d60e1c575836f0f5a2bcc3b48ba712f3084c6684769805e0e5c4bc436f805e0e1c5758e0107d621fc65b8da310ee1b1457887691a6a1bd44d9886b07d621fc50985470f521d0c1978ba706aa2df416680bb096212a46318d1912120dba3b4ccb7005e0fac43f8da3070e2bc437a8aeb1c0226cc43b86c510d6172c50985470e860cbc4278d4f174e0d545be8ca118ae121425788e711c63fec565893311f61da42c786211e0631aa6a7c02f1a690e1e01783eb10fe32dc6d188770d8a2ef41c383eb177a26dc4fc887f0cda21ac2e58a130a8e1d0c1978ba706aa0b3447388e3126623ec6db884f0dca315c0fa8b7d090a12bc5668ccd18d60a64312804b1a9e3a8a666cee50f1e33326dbc63d0b7a07c49614d4f88de264a1c3c387073a39945488a5f076a2bea69ac387073a39945478d0b94ba34061da8aee99a3367c5774ccd9d460efa65bc02f196e1c1c50987f906192d0e1f5832f072e31a47ee8b42996f0fac50987bd15fe2ef45794c57859a457c5014c418af638e25b8c08502b51d0e02f805b0102020c02e807f0e86211c50987bd148a2dc4186416b946a0294054868f02d52dc6041808100fe017c02d805d0fee274a3a1cc4112e61d0c4824931814a02a46f9481f90d603641ac821300661cdc37a93308e87310450987a9126228b451885bf10d62dc41cd839d143228543e6862913be207c3a18fe496e3284c3d48083010201fc02f805b00ba2dc437989d2988316d4509832f109e1b943d48b7118730e5c5124b71926228b44358ba716fa084c24284af0e6a28a43ab8611205124c661c85ad1262286419783eb0cce284c3d48a31109e2dc406f835904261c3451c87cd0e6e181c65b4b71865e213c509808100fe016c5b8890d125e056c09492c296e30cbc427805d123e280c6348a2494071c3475949318cce25cc509808100fe016c1f5832f07360c7c1aa8ecd246a037c2e6815b109e243c498812887330e641f5832f06aa03647eb9033140631c412e8f6b13e227f45b889f9007e264c4f68bbf895e189c2f34b718d7609945de8a1b805e27d24c9c76b09cd119e2338f34931b18645b785d31322420a4a8c3a7012123761cd8a8491030d344c6414f8eea053a3f9c5870d0e1b1a3eac76f162919c67d584410ca513f639993910fe5031656380c517ce13f40628b1f16422b645638671188230fa338cb210f7a2c343d48367162913f60628b21158e2c7c3ea8b0d11021ea43e187c51ace1bd458184d5164229344e7839707ea13f446e821306b60d4c6848c3f01b20ccc4718c410ce223ec43585bf01d2445c2f448dd96062c841fa84fd006621ac46e8ae89103031485e47d5818a0f4458f468b93ee383c238c4c512a21262185c68b1d19058e375908e81c3161c64c40c5818a2acc56388bf163e2c0c9389339021a0f7c0b18ae910d231a41aa8213061603647578b0d0faa135444084711f66340425080e1138a2c52238cac7160631a41ef835523f6398457b84d5149a273c50889ef0eb216d42388d3691031d645818a4d139e28442d585bf1fbe2bdc3068d3713de11c67bb884f08e24244387863f0cbe2a1a3eacad9117e2c0c0629271267204340b18ae915662b1c58f8c6904260c2c7578b0d0eb221a444487a916e10c2e58d80c5160622fc9389339021a058c5748ab3158e0f7c58f830b161a23143738355090a213c06c8fb31b6d0c2e4348b150de61dc45e88735095e1ea46ea8ad882c72acc56383df163e43a45358c6906aa037c0b18b0d162a219c5598ac707be0d5406f82131e3e172c379877104121cd458d87a905ea0c2c37789871d0d0c2e4e78a110faa0c2a17ac31105d6104414982f48fab231c7a38ec6861709745268a11124a2cec11e8587110220ac54e830b074e09241424163958e2acc78c8c690c32172c12e83df163e29344e78a110eb220cc10c817b0faa19bc77d8ccd18c6249484887170f52222442a885702c62c5450d83a71325286e12e8ac717ee264e54e888105d608f20b1cd3524d1031656388bf163e2c0c52689cf142203144c98b0d0eb2058c4348ae9267218644198bbf0ba61f5410c8a1a977f2c0c5639339177e2c7c58688330c322dbc3ac8a4d139e28441e09082977f039c4c68f168fab1f546684163917e058c4eb8b1a96ff213419890830ba5264e45f933e82c72c0c45f80c502c64cfc586493f90c20cac5bf4163958e2c7c37387ab0eb229344e78a11072e23145ac8163072e1b9c52689cf1422213c49f80bb0b660d5457483dd185524fe1cb88c50dce1d6442784670f562d6410c82212136233c007893d129e3c2433983f31e2e075424c845f0c420c446854163843208841958333069e0d2c0b18f090ce5058e37387ab03aa11640c5840d02a2315c1ed40c5958e2c7c52689cf14224cfc58680c513ae22244468b1b0f520b8c1ee902b0dce481429a855526722d6446282210432058c5748193066619cc33181d515ee3ecc6a7934121fa3e84341862b0c1e2b62339c8e3119611944e84193977e09b20b1c673127d031658f933f161a2b1c5268a1110a621544348ccd15d24ce43398163111e064c58d8fcd0e3a031449f4163961a2c7c5268a1107ba40ac0b18b1b1f9a1c7449fc5d11ef605ea1ffc8d311c6243c46584651971) (ReplayFast.packedGroup 6 0x213c0618085001207c4190417d890a179a0a7c11f01a60fac43f933907d1034e0be825d029e4a8c069417d87d621fc8cd8e65120a08ec18f414f87d621fc50987a90252003419783af04ba034c33b817d07d219b41dd92c3073a0e5c55c81f114ae2b0c55b89e91576053c31483b1084a4b4a069ca1307d621fc2a38129059a00ac3a1832f11a6315c487884f018610a420a89e906b2021400480d281870fac43f81291d9a48d40f8863d010b04a450982cd07d621fc2a387430056239c49988e3123e234c487832f0446322c14c80c302b602140d3849c884b207c7c043b1859a00ac645870d0532213c49985b90b6e233a1ccc02b11a6238c62b890f1196213c2dd815a863f0fa4003c32f0e8604a401583eb10fe284c2a38c57109e16ac16688e712661aec1aa85cd1f0a0d6431e800713e2333414c423b8252284c16683eb10fe151c015800d0e860cbc2ad831f073648d41aa83e91ff610942e6823a86b304a450982cd07d621fc2a3802b0e860ec449b42c3805219e4485423b8c7a3e12094c32f07d60d640148d61001a1d0c509887f0a8e061c11d8707058604a44698ffb121e23f41ce884f0f1e0ee41df81a7016e0e640ad442594260cbc427831f0f1e3b32094c32f14263e443dd8129023e31a41d78ac725961fdc99942c3865e0fac1ac887f030e284c6b087430b9a02ec21282c31f220efc0d3863d02b6243447d8426884b02ec2e681870a8e00a446988fd084d08ee19783eb06b221fc0c380291ac208ec2e680bb084a109e1ce80e8884b0fac43f8a130a8e047c3a1832f11ee23f448488d3208a0b0c7c88b0d077e10a431e815a84770fac6b0839d065e284c186878b07d60d64094823b0fee2c121ccc4e501d108ee1f5887f030e284c2a380290e860cbc822904311a6239c48788fd126631ac14c8667047504a60068c69158500363a183eb065e284c43f8de3222a151c21285cb025219b40068d6106b200a446988e711fa24cc31d400d82520fac08f88231bc6445443f8a130a8e1d0c336802b11ce24cc1cc81570c7a248446988fd084a172c3de832f109e280c12e800d04ca284446e8b0d0ece3dac1aa846f08ce03646358bbf1a822b62094c4250b960fac08f887f1426151c88a8743025200ac213825d073609941f486bb1f09109e0948a130f7a0fac43f91151bc6109a212c7cb023e208c50987bd222a0fac6f1887f02521094574800d084f109c0be92c3073207c487f892e884f00ac50987bd07d621fc2a391151bc61d0c19788d311ce315c48789211266213c11183990186109a212c1290056284c3de83eb10fe151c88a8de30e860cbc951842511ce242447f8921073208ec1aa839b04460024213c1f1264108ee95183eb10fe284c19785cd01be213c0ad81a7130104a61f5811f10ee208c43f8a130a8e1ea488a8de30e860cbc1d78d6106b20dfc1ce8029030e399446988e7121e23f44998c6b0b9a037c4278981081a04a493e8af724c2023c0af8bf7162904a62138429025208ea4c0cecd246a2dc409447cb87d6047c411887f1426151c88a8de30e860cbc272866d15d226bc4f888d311ce238c47e8933001a0ec46b083590c770e7463543b187d621fc3368a130a8e1d0c1978db719a1047e3a183eb10ee0cbc0178b7d142621fc2a383b117862e9c1aa83e9059a234c473890f11fa24cc08f8e910242378c1cc80b70f96056c272863b20291f2e0428413093b406c766412195e61394572411f865e00bc1b78b7d07622f0c1f5887f07d21d0c5098547174e0b34034898111c61aec2e58f85023e28245618cb716861f2a08fc3eb16fa21fc017836f07620fa43a1832f1786284c2a38ba7059a1aec2e58f8511ce24cc49088d311fa0d5406c8de30f7a31ac1cc863d023e213c31281211406338c69a439987d60cbc1dd92c305e2406a08fcb7d142600bc1b783b1174e0b341f5887f07d20cbc5e185470e86234c47e88e712660d542e58de318d61ef435d8f85124201a44a7863d109e280c0fa811f1d46127401c8398823f0fac017836f16fa0ec45098ba7059a21fc1f4832f1786151c3a188d311fa239c49983550b96378c63590331a32248450187670f7a2da449280d908ce34fc69a8cd906323f4422f8411023e3b5269acabd177e2ad268ccb7d142600bc1d88ba7059a0fac43f83e90a8e1d0c1978bc311ce2484501803f08de3daa31dc3eb005e2df41d8903310fe0fa450985470e860cbc5e18ba7059a239c49989210b6a18544278a0303ea0a647fc863b1f463daa1d8c3eb10fe284c3d48877072e39945618e911bc61ef45608abd0dea206455a86110761334662b884e996f1d0c1f58a1310fe19b465b8390999b284c3c5830d10d6172c3dd83eb191621fc2a386bb0e860cbc5e18ba706aa0fa41368f8501b20e442428ee50bd2247c3008629196e001c01c89d90732088a65bc5470e860fac1978ccd1b6e213a5beccb716fa0fac43f8a130a8e208c3a1832f072e31a44278bc306aa0fa46508fdd03ea238c7fd86ed0f1e0efc05b88cb0ffe2802666c6ef0f76333265bc7ff157d2df60178b7d0b6a2ae25bec3eb10fe284c2a3836f0d761d0c1978b7d072e31a45e1835507d20b342e68f8511c627c46db4b7d8b960dbc35d83eb10fe284c2a38743065e0e5c6348bc307d20b342da8f848ed31ffc9154387930e)))) (q (q (q (ReplayFast.packedGroup 6 0xe401d803f0c52049c4f689930bf612142d585e4824f1d2c314803b007e3db42d585fa812301d44ee83a1012204964fe87612011024630a89d90c2227b4300874b14020d9c73e87a90fce1d0450440758e9601d409289d9184627e431480910c2229044f64091940201d43a58c2313f215243798090824b1854092835913f1049603a861514021524379874b012334b40d389e50b7e3f8c0da407593fa02444f6875f0e96280401c803f0c22139c1ac848513f201d44ec83a7025618a4633914080eb27f404889ed0ebe0e5c449874b140200e401d803f064218944fc84e709d2049409384850afa03640e485fd1be21a0c4fa8fb30dc2283445e8b490fee01d2095c74b007200ec01f861109ce13a41ac85fd090a15f44fc86830c521b7409585e68123280412487770b860e3c26584c9059602444ec83a7028a042437f8a3a81231d2c01c803b007e045c1d183210c2a02444fc86270bfa37c4092868313ea03645dd42cb9402170c3a58039007600fc8a0837f074e2764190861513f2189c2fe8125024e1a0c06c81c905961b721c7ca010eee092443987551966214c37d86fd140a0e3c6a588e0871f1d2c500803b008604245f189d914120e8c1908615118a27e44d68485256627d21afc8671f7d0d6601d803f0bfa34343478a1b14210c8601c803b0c463b9a18fc39713c10c6e254815e861f18547fc426790d20872054c6f90dee37e2053c43b07a60a9c1ea816100fa029c708843b09f605a4380816116aa222c45b87f9036606ec404802f013622445a88dcd10aa02a42ab84830b522d7c27988a9028e374a054c02f090a2c9c4548ae10ba6461457d40a7855e0a9c0b481610a4201f2051c0990136337422440838e7211d45cf40818cf239ca03fc86f03d5017e42986ff1bf101764338f7e804b217c012405b84ce029c041808100fe017c02d80a900ba0c6c52280a30136026418f8a39061e355440e882b0f521eb452488b717810c3e51e8809061d0c7e3ac90048147289451e831f002e204c051431f902a028e0518a4c863728f43ff830f949a2894051c0a3143a30e420d92fa83d722e4403880517e105ae8158c0882cb2e3481540a590b62144314914901de453a051cc39014e020c040807f00be029402d805d144a07ac940845d07be1034510833f061e028c43989d2814705ac50c80a3014a0dd41be83a702c90c3e0b58a190106020403f805f00b6017412489d284d70dd44a8837c83d7289461c816b143218543038a15145a0e9c0f5885b02e609ac67841eb8c0e28b43008a251872029c052928108ba07ac1ee83df081a2924510886916a20cfc1e983d5008f0b5c023426b881a4bea133ca350c1a099a0b2c0f702c9099e74c86850d1e25ca117c15f0942319a0b5c07f01020174041805b00be274c05380a904ce28941cd822f0eda05ac1f5826a82d728941cd816b04d729240f5c3f5250105ae12e81eb040a08b416f822f0eda218442b8edd0e622f0465588bb02d62932117c1eb10ae0174041805f0102016c03f83591aaa097442392591492109c102822e847712842f241eb80ba017c03f80810106016c0f588470ec24b1a0f5c23b14521dac0f58213063d08ee0f5823b04d60c3c4378873149a28745f18895169a34e43418a21084628c2187c23b03d60c3c13586f30ede1d5410087ff149a225434c8a310b8e2192135c30f042629143b786f30ece09ac4398a1d071e0c82135c0a701461d5411a826a8477029c054823b04cf416c522423b8ea2099c11d87ff149908ee11d86010c4e24c451a423b9eda16fc11d4267945a16b430384bd03d6084c05380a30736099c2fd823501ee1ffc5268897081a0d7c1be8a1c861f1bcc109805d0106017c040805b00fe0d646aa80a701462144433872d10d62924516839b0636291479c82670ed608d451484250ea907ae02e808300be020402d807f06b235541878a490636291492c8a3907d21d0c5108be30ffe293444a86830d3207ac51844258e86288442a84bd099613243038fd50d0611bc2128a3088df43b432a93d102dd109627283f514490fa602e808300be020402d807f06b235541878a49063629146cf87a9061e29245a48a248637029c054876707d10c3e1cd80a701520fac3ab8425084e291480186f30ede0c6c187902886370e6c1f5875720061dbc18d44258eae219c80143eb87360174041805f0102016c03f83eb148a109c4338424884f0e6c02e808300be020402d807f1f7e1096423821f0ec23ce21f5c39b0ece400c43386f306410fa63d6882e87630c3443d4321814e02a43b3832104262fcc39a43598fee29143b3900486431d9c79c431f87363ce218dc61114510c3e2428bf30e750b0e8b18378847734e451841a79a7227d20a7cb25063504a610b8759163d047e41483c7061d034e0038ab2810b2f9403e400d90d64bcc3f34007823e0034094821301a62c7c0038a8511ba156c586808502ee3c643f38ae910d6367c58a40c38ad211da002c02b11ce25fc63182151de2037c42780051ed1021608f80d3000e099435d83eb065e23741aa8129150a085477c855b142200ac0068743142621fc2a388d31ff625b465b867d01be0b0a003c11f01a609740a780852672001a042c14f04ba047c069812900561d0c1f5832f16062ef4509887f059a151c4698c57121e) (ReplayFast.packedGroup 6 0xcc2b68e22806718045978b2719d601ec2ed80ad0ff600bc8fd85bf113a1834338852b08fa2bec2df860d0c02178c2f48c850066001c01845e38b7e178c4e2883d9522306455d447d80f6014c7e784b90fee134a056c5bf148202b4338852f1ade11f425c40ad80a602b42b68e2b0ca51fee3008b2f164e29046758053143216fc2ed93410ff638ac338856d0ca51fee017886900ee2d5444489950ff61fdc41e90ee9433183455d83970c022cbc5938a4115f233ac50d8a1915f9286e434807700f62d045aa83dd05aa40ac6e8934502e609b42f484a101d528663068aeb0b6a2c9c434807700f618043738a1915fe2314242884f0bca0cb49a2885f10b605cc548902b0546330a50ccb2710d201ec30687eb194e2d448fd8e612056302c5534a179a7247ea50ad1fb1cc23042508c77715f502a643580a8941b0fd41ad905101b205f438d406b874233ac08b8b2f09aa03645a5821f13fe20cc1ab835b10960fcc03587bf21350b661d3908885170a2416c828a94130e9c70b48e38a3631ec7ad8c3f112e2d2420e88e2940b19dc02d47439bb21d0a501c9eb18a9110604e8099088128060f18107028d1d36379874d0e6927f662385ec93f31fa444749f594ba1a1452f49f18d06195c730494f80d2253a048c341012103ce25780f31ed927b64ac812693d306d44bf87ce93cb1eac55e49e188fe1b824eed02b16a1276621b93e517d927565eb8b54937b1bf447949b5925a0e3a4c9c87302e6093c012498d90b605cc4c0c2451a9910f63ff8b12814310f4050497386422c8a4a8ca85216a29ba4a1c7791ee11f362bb83a303ae116c22e83e108bd18566628e30806f0cfc01b80168a9f1854531424d8a8607be0c4848a81af0c3443e4037886a4dea019c16d179200cc1a385bf038a070c06b8faa806716fc1a390ed1c2200cc01b8869005e0f7434188951379023e7288b1b161a2a1493b8b20806f16fc1a3809b21da07147d5852f00f205b41ed85c50406083c1038e1110ca00bc2df816d236a17942f680d907ba070c0e286830066311c0a0813f06e621d404780370511023e7318895011d00de1ee8683006607bc3ba924b006d07be0b691b507ba00cc73185bf0bda0364017808f049a09b41ad832d25c5023e5868cd5150900ce0b6809b0b7e21ac4a8808f068e25a41ed885917923eac0e180d70a5e17142a782030065035e0b683d520c2148c4a680d700f9023e3e681ef011d1f3625486f700422544435816d0f9a147c5e447cda7221f344a1451f804202642df82b31f5617b484c851f2056291a4b4c3251cf217124a1cde50e760b8c4a1495182da07145e44937855e4d5a498d12306a51ee63dd87b9024d24be32486450b76198c0d3490b87d60d62482c65f0c7d23f6212890e823f0fa4093405b8642049a01cc03900b6047a002c03900b600121ccc03900b60e6247dc05b18ad23d602d8ffa91df00e402d898c91d7016c01c8b7e8ce7016c01c867287ff00e402d83fe858f016c01c82c680d7016c035404d8072016c02644eb8072016c27548e780b6471a11bc03900b608da07ec03900b603f2472c05b150d0fde02d803907ed238e02d80391c9522c601c805b1161234e02d80391b91123602d8039091910be01c805b085d1a7e01c805b0d3d0f8601c83e087db00e402d83ec89b7016c26d418580b606120d6c05b007206b235ac05b00721ad2467c05b00723da2466c05b0072285a07dc05b007203ea465c03900b6420a0fbc05b007207da463c05b12d10f9602d803907c9113e02d8039089d154601c805b0aa1222e01c805b1cfd0e2602d803907110aae02d803905550d2602d80390691141601c85048723016c1c8481f80b627521c9c03900b60e4a403c03900b64dd23e5c0391d4d1d2e01c8e8e8e87016c5b3445b8072016c22d427980b600e413c473180b64d7a396c03900b64c0231ec03900b6428a31dc05b00724bc2312c03900b63a8a311c039212117f602d803919b516f601c805b1cd116ee01c85bc82f700e402d817a892300e424845b780b640fa2d4c0391e8d156e01c8ef089e7016c77d44e980723d2a265c05b00723daa24ec03900b63cca245c05b1f0911de01c805b091511be01c8e5c88d300e402d8f88884f00e4467400f8072003a212c0391199108e01c88c687d700e446543e980722d8a1c7c03900b62cea1acc03900b623ba190c05b007223aa18fc03900b623d2187c03900b62392045c03900b6022a165c05b11a506d602d88e680d3016c03441a780b6238a0a2c05b16d1049e02d8c62824b11a455d4093a7ce3ba453d409186f226d41ba407592ae131201fcaf30cce2b9201ec30d1b6900ee0768093033100e64f4831f072e28043a5803b02e601d4508803d007200fc308861513da27643ff8a09012227743b38cd281231ddc02983a724f500fe01d85ab1ff100ee1cb812713b201d45088091005e27d42da8a0110e61d2c01d803f0c5217ec30889ed1eda04944ee8249074e2e742e18374825718a445b8023181221a42f28bd700221012093c075142200bc4fa85b5061d01d603a809193f218341ac407580ea27741d0803d0072024409389fd0ec2401a093c74b0076049c4ec812b13da3f8c4d689f482571d2c4358a010de60e8401e8039007e1dac6a1821319a6264c50484850eda1ce2093c74b10d6)) (q (ReplayFast.packedGroup 6 0x1924549850f22ea044c0594a21820a24049608144943b0f3c6ba4a1b97fa28663ff8a98859f19846da8b39059d285e23786ca9137202454a4879937217a42f280eb01de12c437c88a2815318ac0544261a27209841be4671814222ca2e4ca77005e2a12000c00b000219c2248c49110f9011620c804508b1124643b8c4515b61eb46bd8de1136620244718af68343115c0d0845e83e72b6c33d86791366213c47d887c83bb2b6c0ee8c4b1571077656d861f01ca17544d985d7090a21dc10981dd090e123c2338acb15da0d2c43e87a90e6e1dbc62241dd81ca187c2ea867b0cf20e7488a81a71296247c0a28913024e07741aa903303e60fa20eec61f01ca0e742ea867b0cf2226c2eb83f50696213c36a81f50936088c5e581dd22390fe63d487d30fc62bc462f8aec874b0e8418c85c907420c641fc8767142e2ec46f08fdb20ba32fc0a288791226117c0d081db14322594248855f05e60e940274a1987420c643b383f9197e21e422f81a1142e2ec47ed8145122637840ed8117024e4174454929b0bee17e42ae811d06420bcc66943f987f2472250bc7c317b50ca60a28328942b076c22f43a5874a3c4a508c38d065a0d547ba8d531c4e069c05a8fc694130e3420d90391821275642881ea939b1a144e649c5900a005a4cac0071555259e196903692bf022c49e494f89da2f523bcc779095e189c2d18a4106d924de5898db515f524ae8158df492531444332863e904b20942f4422b84563dc244ec6751711208682281268ff70abc27d8e251ba11c0605a836285fb01ec17e46e583c6042c0a64259860e096228cc519197119c64a7849a8c07180c7ea8a2f1899183605b817902b117ae47e81588bc705a41ea45db892e199465a459f848624da2b6c6230e35152e027806912cd14861008254897325d42a8447d813210ec9bd44078b1626c21cdc92b071d0d9e71f8afe85b706445f542d988b6117a112c0df01ce047a0efc427125107061ce8a6283732974552839d18e10636891835a82fb21a44ea406b910a21a40cb82e300fa0ae42a985550bca17040b98c470db606e40cb807d027228fc2c88e48806718045978b2719d618340358af9095e00cc0be85e68187179c06c886b018505f60778bd506ce2bea061c85f0e76391c5a84033964e2cbc306806b15f212bc019825d073633ac300889d000e2a9c2f380c3065a2a4407780d910d612bc7b6885f10b616fc08387a90e76084c4f5835b07ba330a083cb491575030e25785e701b221ac1ab82131eda217c39c876f15f501ae30680c315fe00cc12e9199164e180410f806b020e22743de8d490e3e03640be41078c1a00cc383806b1a92036457d80c315fe09742b988090c1a2c9c3008fe7142e2baa035cb270c1a030c57f803304ba087c8cc884b0c021c6c24289b7157601ac2f340c38c0e2cbc26a860d136e00cc06184610c022c9c675818d01522be42e084a1020e21a42f580d9043e1d846a4884b06620ccc84d871b07d215144a48498820f00cc3068601165e2c9c675818d01522be410f876110460e6c4db811709aa2274506904522363424083418d964e030c59784a119d6180427687a9006618343f38ba115f2409c57e4107836a051449e88d91fed02a625791bb10be02a2061cceb164e030c08380ea822b1be416d410799d62c9c07780d9006618345978601020e2a4419681151a920b6c57c411587360974372885310be1be437f8af91e4e33da083c03304ba18346758b27165e18041178afb10e6093c94988010ffe43ac41040c38c1a2c9c59786010bce12bc57c80c30dce2bec3fb8afc818700cc3068b27165e18042f384af15f2087c3b08dbc815b0c345a44033815a1804593860d14f22cbc01980c314822be457e8485020e1ffc57d40ad8c1a18045978b2719d629e406180330956290457c8afd090a2aec083877f015a045450a8a90828f214c42f85e8822b0e9c1178d5d15f5041e4628afe806718343008b2f164e29e45208af901862bf4373803319d6014c2f380ef00fa041c57f8abb195e227443493410bca2bac2d5885b02e634e44278b03065a4d1454883a726fd041e3bf859f0a19030e3068afb164e030c44e80330c1a18045978a7919d6041c255807d12be178a083c77710d2014c2f385e50a1a03bc0b9807d16822d542a5846d0809030e019860d0c022cbc5938a7919d6014c08385e701de01f408a8afb0eee14342a9854b08da030a08ac5e701de01f40b980eb0e0214842ed4107806618343008b2f164e29e467584ab094201f4077810700a604540c68146822b21dc08a818d831a030a08aca09237e04540cc81c11ca6101a083c1070ad9052e1d3810906f1041e07781df020e052a061c007154d00ce3068a790ff622743008b2f164e290457c803315fa31d455d40338c1a2cbc508803300f633ac5978053164e18041128e3d0972030c28542258c022cbc5938ceb00a6183416c817308fa089216cc60d165e2c9c16c84a10e02176e4798afa85b318045978ceb00a62c9c306847d044a03ac16c422580ee01ec11292db17420b747e7850920ce1d4c14342d98c022cbc5938ceb0c1a11f4019807700a60b642f385db0bc7202473591fa8bb72a4467580530c02419c3fc8a15157515b66428afa88fb202c57d403380f633ac5978053164e18042df85db015a) (ReplayFast.packedGroup 6 0xed456d90e914b906e655283df072e2bac0198e611e3a1a342218af3076e103c2088a8f08d206e422f81d70d7e1b0c52e90df20ba30d46808a7683732a942078a8f08220e5c19783df15d60d5406c844315e63c740198319062e114c53b84cd02ee4a140c381b915b61b341d3858f1596014c3159088899b2bcc4d9846f028a1b342a384f31baa209c56d8acb0c2a30d21dbc397065e0f7c1aa8c6921a23dd422b8f4506220edc05b8ce0876f0c3c487832111ee0cbc4d980e902b612740f883b68887110c57b8da9112d109621289168897110c57b436f86de2bd2221c7ff15dd098621b8871067e20143578631037e09821c1d051191646dc5788af306db1fdc57741ff8cf231cc2a281fe86c72c540178aee856f2bb40178b0c84eb040c1b181c5835e333a0decf5b064217bc09341b7865a38644278ca125460d8c2f785fb0b6e333a0c6c0cb09aa2ba44c38a9d14d603fc072861f22464f144b3842d00e617ec0d7835912aa13e42624115868a4d62065c76f0de63d840db899f01961f6c27e876f0de63d840658115095e1e6c479412d865a24c2065c1b7133e12bc3b781151eda18ac4358bd10426185406c8fa1019604b41a380c7037a23841ea83dd031906f63b786f3022a3db425781b710d6071430a899f025a03b40659395235a3184062862b1f4227c45ef412d81961dbc37981151eda18ac25781b710d633d40e286151f42267c5e884c911e631bc1b681bd04ea36542ba83d716a64eea065c12d036e267c379886b038a1854065811510ca21bc43990b2825b06dc4cf8615025a032e2e180ca825b1dbc37981151eda18ac25781b71ec221ac67a86151f42267c8d687a910ca21bc43982b7272a111487e89f102590ade0db876f0de63d8443581c5022a46b49be81bd0d4907160db899f095e1dbc3798115235a21ac67a8f610f521f8c3f381bd088621744378873038a0e0c73082b707aa04b6954812d1a210ade0c78614825b0adc09643838ede1bcc7b087e3088621bc08a91ad10e606dc3f384af133e21ac67a87a909a218543418e3301da133428f92a9142634420e2c76f0de63d84221886f10e621743f388c3036e267c25781151eda18ac4358cf517a2185407688f307062f8c29881c509a10e0e22585270705110e3b786f31ec206dc3f3899f0886132427ec0ed0c29110e0db876f10d612bc5e886f31ec22d1441a8e1c837b065c30a41b78ede04547b6862b235a21ac2578bd1036e230c0de8203040a1ffc97583838bda3e846e783d886f71a0c2688e60837b1dbc3798f2e836f1dbc37981151eda18ac02a886b095e2f447b0836d036e2f542f680ed040a21040de8873170906f63b78115036e12bc43585ed1cc646b45e88213117e4cfc0de436d822a46b4257876f0de63d8428088f30ad24b3a0dbc76f0de604547b6862b00aa21ac2578bd11ec23b7410281b726fa27f20dbc76f0de604548d684af1ec221ac4058865259e1d442834115895e04542f3886b0c4e1dbc37984af17a2331442d8cf50e7e1d540db862b0c0212f42df85ab06da33cc548436d8b7e16ac2fb85fb01fe27d20dbc863143233141d68115095e18ac2f3411590b6331443584af19ea1dbc5e8873f0886218c3798f610bbe06dc08a836d01de4a4c3ed80a127750db6431876f0de63d8466285df036e04541d68a18836f12bc3f3883501de0db208ac5df10b6331443584af0ede2f444f5886304261bcc7b081b7129e3e84731811507b606f66ba8b7a836f0364662876f10d612bc5e889eb0b7e218c42d82130de63d843d481bd022a06da0dec86b095e33d4662885b0ede2f4439f85df088616fc0b988630de63d843d48115037a0dec3ed8c791ca6324c93f437b8bbe216c662886b095e33d43b78bd10e7e110c2df81730de63d8440e937d09fa2cfc6238d730272370a0dec0d90ede21ac2578bd113d6084c3798f610f52202440a937d09fa311c618850d027206dc23f8dc2836f0e0c096c87d07ba0f4c4f341158bbe0364662886b095e33d43b78bd10e7e110c731817304261bcc7b087a918822e5c184812d0a1a01544a780ef022a1f6c40e843b19262b1455883df06b504b60db81bd0f6627ac61888350b4e373c36f83d9025a0dea50cc76f0de621cc3eb886b095e33d43b78bd104921cfa500c7a724ce15d451b499f90d61be4658499d90d22d024a2c1c31939226e0b985e50bd212ac076807c8f9b03ac50040bd8c02226c05e862b0c4e0b3e4d08a91152e0b3c365ca99005e36fc5478a970d96376c54d46cb9532294c0178a8f1a1a03e42bb8d3709aa2a5c449899f151244840eb8cd70cc6197c6c986cb08b61f3422e845f07ba2d443d488b505e226743cb48b581162512345c0e10d162312167c02f1b7e0b3c54d88b5143a213c3738f0715250b3e548802f151e26846df899f0227198431f8511059d02f605e87ff152902f601780bd0c52294c545889b152e2a3c3008a99022615dc54d802f151e30dc336866b0f5a1d944cf882722ae161422d8a8882272a2c05e862911362a5c13387a9116e1d94529802f151e18044cf8a890aee2a544378829104e3edc2be858508b605dc83c86e1102a11fa05ec63511362a5c3008117134200bc6df8a9115162a3c6868d37152a12f44378a1b14da2864770899f0eca163c305860f033e288405f80bd1d52))) (q (q (ReplayFast.packedGroup 6 0x22ec3b18af70076056c55c89b30372107420f8da900ba2bb42d686071eb6410c1ac8321120607cc08b824d01be04141f5903515962bbc9648be2849b181c86690c10bae150c247812707d60ccc78b41f38076181c2e58ab9136629743198cc720da43042a1848f024e03f464141b995e6001454787630b4d05ae4ea8f7e800b0cb455c838d15e600ec35d89b3016e2a940028af511763dfc42881eb15ee106c0b58acb07f23dd41e4888e82d72ae405b8aa51efe21440f58af7083622ec1ae815b0b4631dc691862d0db5001655c83f5065a0e3401d85cb187e21f433d867912b6309c2e682cd000a07ca01dc15b15721aec4d9841900762bdc0b58af507ea02dc55281b915e622e41588a8f0b9e0cb461f887d0a2e0d520dcc16b15ea2ae420c8caf15e200ec0c9caf710122bba0b5cadb083200ec57b815b157221a41338c09116e0f7405b8aa519120ac40b58403151e154c19686db0dc209b4314885b20f100ee55c803b15960bdc0dc876503260c6497c8897083e2b6c0ad905d197e15f42c287a906b2249c76a804b14ba18a41268af516a21b741ee8e56832729dc01d819315da0bdc5478ab915b602dc5528aef062721ac37992b70ee2264a126c1b905ee2a3c55c80b7154a0cfc56d819315da21ac43b83f51bc6225c5a48af1081a1ea43fd858283732ae417b8a8f049a29dc05b8aa5062629741d38897081a06e2189cab915e62b6c0c98aed049a21ac05b8aa51efe2bd41fa86bb136630fc43e85470626122c7ae836d15e10c4e1fa806303a22d946fd831d066224e448e8222849b2bcc01d8acb15b6064c576886b15721aec4d980b7154a3dfc57a8c3f1692225c3d48547083e0934245867d0436303c189896f0aca24640ed424d87ea061c4bc835a83272ae401d8acb0e0e1d7c0c9824d15de2d2c3fb8af2832713e4552803b0e0e0bdc5478ab915b62bd44348f7f15e60e5c419850707ba40ac57784ff15e2064c3d588c5112a2744373879325f20cc434f44ff90e621a419f87df0df6361c0b9899308da0abc3c4857521d613fa283cab900762b2c3af839709f22a9456d8af510d23dfc57982f7151e0cfc44887a90a0e29dc29382130ad223142ef8af08ad32ae427c8aa515ea2b6c293821300762b2c3af88691efe2bcc1cb88910f52141c53b888d05ee2a3c19f870f0ad2177e2cf858382e6361c577456995e2316444b452795b621a444887a91efe2bcc55c839700762b2c3af88330e0e26cc829803516b21c7c1f9884b0dce1bac24981a706ae2bc41f5899d01b6123452e450786323c3410f8d311361123603c88690c5203bc2f38b8b0969046663b832d08b20d540228119016a076c2468912879331dc19683dd205611641aa80450a6a04640bf832885ef306455c403b80762bba11dc1730476226a063c0c70a4e36ba115c77d045500ee56d815b1572032c01d811115ea1fdc4768b48849b2bb455c86bb0b062bb44d98af1061a0ec4645824d1c6d00ee2b48adb01962bb43138ab915e630d42ef8671045e00ec53b82f714ee21a4579887315da37fc8408af10df6361c0b98115055e4e14119807719850bde1d080cb15da08d4283403b9572134412487770c4e08bc439815b007640ac6e184ab0b3a34146e39158807721a40ad82f700762d4217bc2490eee189c11788730136165c26c8fed0dba32b40a58d6b028d00ee12487770c4e08bc43980cb02b6337416882d705ee0f2435f8dc30fe201f46428e2f055e00ea35fcd0503ce0c04749467195722bcc0658aed16962bd22efc15b0d7626cc57b85df15ea20241f28af08bbf21cc45b88130ce1169e44b8af68ad32b6c55c80cb15da169c2d1859d15e62d2c57a85691812008c133816b1012368420245a78c4e056c2d38af50db622dc2b4c56915ed169e0658aed15722d2c57985690ffe2bda2b4cab918322a3a293c0eb0759147e4d98c7b0379145e0c38547059a122a283c21f0eb913f619f8cdd05b70b6c1ed44f9816e2ae20adcbd302b62bda268c0b71549132e4bb838f112a225c17884ca83272bc457686e70f5623141aa8b59090a09e456d88690325132e3c987970dda14e42b189ed0a2d114e0c1848a88330e5c55c43b784322d621ccc419071d07c653b8633074e06e66d58aee833b0f4c1ed840317d5033e16d83d2817722dc438899b176e033a05bc3af000e2bd405b840d1b52103c57b8a8f10e202ec45b88b302b711fc40a8aee81770cbc1ef84d1075e02dc2088413072e0d5405d81b902b502ee575832f07be13441d780b71b522bdc2078a8f033a0e5c22f80bb0d821afc36190de833b1d9c1db8a7682b7114c18b815a8177001c57a80bb10ce2bac05b840f151e0ebc6d48af70822104c6348213072e0cbc1ef835509a226cc22f817f033a29dc4ba846f1ab21ea457786f300661cd47bb86c70ede151c5658ec90995067622f81d71a1502ee57580b70822104c1cb832f07be0d5463484d113662bb481782190442056c0bf845308de20bc26d87bf0e1a23fc42787ab053202ec1cc415b95d626cc01989ef142d02de1ef839708b20cbc1aa817f09a23f4422b8f7518d226cc1dc8ce103e2067405b82e91752056c486890f123e0b2c18782230b023262279c06303b5134657983af088513366298ada88d320b441482cd0a8205121dbc8230eca30d45778acb0196) (ReplayFast.packedGroup 6 0x26cc4098815002e10ec2e2846105b22b6c78b81a707d60dae454833686831ffc5798e8915da1ea44338049151e0cb455c80b7154a26cc3d887af06522b6c16c8c6100da02ca194c00b00120e5c78b8c5b07250b663798ab9000a2bac06584a915961ccc8ce877114ed0aae37b8c4884c310dc4388261212d07161e784cc832707140c98af085070ccc1f541c595ee2bbc3c58ab907ea21dc0248a8f1bc62bcc0e288ed10f907160e2876d0505071643b8005038a2ae2141c6f315720fd443589aa842b2fa41c741b98c5608ea04ac325154901b604a8af515722d240368af1012a2bd442d885510be00843d488ed0f5a2bcc8dd8aef0eda1d3204ac09515ee056e0028c2315d5025655c81b915e6001457580330b5621540368af1004202dc1cb8aa5012a2d441ee902b0a6a056c5768c350f5603844628833090a2bbc0248a8f065a2fd41aa85fd102607540c385330d9a15f49c5415b816e2a9443181b9012a2d441ee885b209a084c10182010b9e2a3c21b815a812b2bcc04a87a915de07ce0028aeb019637545654095800a2bac579803310c616ac42f806d15e22bb461a80950f5603844629081042629dc5778049048a2a3c1088bf521aa0a3c1c7892d1b0a1e5a0dcc3cf088501b60368aee833b064400e406d901200145758af71c422bdc0368a8f033a2bd400281b9154a001460f8aea837321a44eb87f7117d06760028aeb13662d3455284fb112a37f43fb83dd0d26225c579887d10fe10ac3e187c5140901b60ce870300420d044c780f703722bd40038aa5055e01b20dcc005234216ac7ef85f8833b00140194183837e11f2024c049033a21bc0c18ab903e62bd41fa81b9154a10dc19f8419131e0df40b9824914ee0854576821f07050856435828283e7001457a81c58d8a30fa0dcc00506de060e55c804910de060c0dc80b7154a0cfc0ce837c837306e41b5824914ee093c11a8183000a2bac20c8049088200cc34189b3016e2a9450181c515b622a43ff8af30ece0c641348215043e086c57686f310ce2cdc39d8735090a1dbc6c485d7159619bc764822483bb219c14141c582e61d3c42041b98306012443780b7154a0cfc1bb819d8386451a0c1c43709a1012655c84d110de001457589b3102a0cfc21b82b11012204c3ff801715e6066c019804919520df41bf80f70376042c5f6847d14ba0f7437f8ab91182075c441902b256e14d42d5807319060b62024c7ff15e6092453b833f102a204c00b886f086e2024127937b03760ddc1bf85c50e9208d4578908115da2ae43b3800515d64174669919d0afa01242808aca80c718741cb806307e63c5c073835b109a0cc419985d70baa1254243818307d2117c48d8319044501361cb88330099056e0ce837c809b187424a804d20d6175c69980df09d61cc2036d1c322c500ee1ac833d07d500160ad8af500da00ec30385ad157200144d98397016e2a9487281b903ba2bb443381c51fea1fb445b889115ee0f74869845908ae116c351819f0bf107760dc8ab9072e00ec03680050c0e43940ad85ad0d7626cc419873120860fda0dcc03b000a181c411853521ce06e40e2cab9016e2a940ad8af5205601b479588b70b4d06e65768c350f7e209a0adc15b000a01b420c8ab90076347c57b851b25f2147a0adc15b000a01b420c8ab90076181c68f90e50b5a172c35d89b31bda066c0ff81dd065245ea0adcab903720012036c15b000a208c03688bd15ea2ae45778809037332bc57841ab83560712036c1b910ce01b20dccab902b622dc57b841f083a106c43b803b000a106430385ad0d7626cc57681b910661efc24881450e6224041c78cc716de2daa036c15b116e2bdc6d48ab9083e107445588770076001420c86070b5a1aec4d981f307ba2214200902b080614d40368aed037220cc2488731055501b629a88770076181c2d685cb0d762bbc43986f31ac64adc1e487710ede01b456584851eb634cc503838f128219fa1e4c6f310e61cd4222822d049200920f9c15b116e2bdc4558da9067e00ec20685cb07a622443d482d715de21cc0dc8df51ac636520f8c7570a0906e60ad88b715ee36a455c841f083a22ac01d80050832103430385ad104626cc5768c3510660f1c0f8838f21c611340a290e7105d056e55c8397081a056c0dc8e6d15ed06e622583f907922bd401d8ab9000a103430385ad10461aec4d988ab083a107c6d4933f20562bb461a8535106607c47ee8491037207cc155d0cd16de23ac1554491940e039c38a88cc83e300ec55c80050c0e16b42e589b303e1112e1fc83c915ea00ec55c8005081a181c2d688230b96056c4d9888f08961ea457b88ab083a107c6d4933f15da30d40f8c3c706420d648298219043e07c412643f99572001401d83f918e611341ee83c915ea103430385ad1046056c35d888f0f52112c57b841d083e36a499f8aed186a125424b83c712e620ba1fcc3dd07922bd4206815b07f22bdc225ce0911190fe61ee83c915ea223c3d48ab9089a00ec002860721c616b441186bb1366107420f8da9267e2bb461a83c7105e0c8487381f311c90f2655c83f510fe001401d8ab90b961242002caf30896001420c803b15721aec4d988e286db156c427833311960bde9b085d6800b2bd420c800483e7174486087308373174c38d82210e6100160028a8f15e6)) (q (ReplayFast.packedGroup 6 0x3cc1be8121040e0bfc1e6937a82430484115939c824303cc09082b110e20cfc21b874906f90ac6079822b067e10dc43881211bba0df4017865b033a3592090c22b067e10dc1ee887101e60df401b81210492464a090c22b067e10dc43880f306fa0ac4090865b146d048619f843701e608ac1ee8037005e263c3798a030e6a21ac09042b1886e0cfc017809b013a0674409825484570cfc21b83db03220f7407980370fce08ac438833f086e0df4158830705b50ac643881eb067e10dc1ed837d005e1be4100819d037e3e0c39a886b05610b6e3ff8254845706443f3887103d60f7419f843706ee0df41d3824308160ac40b9886b045618d441242b1805e4532079c437067e00bc07982db07a503ce0798437067e00bc1818286824321fc1588120807f00fc158ce9b074a3a42154c6f710aa11e439d4287a6f60acc03b8bea81e710dc19f802f026e0aa40794137a3860672079c28f01e60cfc017843706d632a4143810b026204dc1c18016850f21c414780f303d60b4410182870cb6043a143c33f005e10dc1b58ca9075a00848a3881316a61dc4267828709ea13dc4a24161805e05846bd84ba82c300bc00092b10cce2b82079c33f086e00bc1b58ca9006e058415880f3026b03dc01780011a26343457e81350c721e5c3d68afb0ffe108209ac0f7005e21fc61b83dd08422fb440281bb002d03ce3008ceb164e2cbc09a80cb01e620dc460416181ee1a0c01780010066344a01bc037086e0cfc0b0844b089a447c9bd444d805e2fac03b81911b2a07f2225c437067e21c41be8a3710262c4a0b0c037086e0cfc438802f033a081c0b0837c833b0f4c0ce83da82c30cfc017843706d632a401b8303002e20142bd82b1021e04dc0988383118100de21b833f10e200bc04d809902c206ec27e810b006e0f541cd802106d632a421e865b17b20eb48ba8771050e133c9ce84f10e6d058621b81610b8a263c589416190e20cfc21b837d0132008423e816108961ffc3a987490a922c74541844d08aa381c9c1444d805e00043b38871067e10dc1bb837f06fa08d42268319158911565018736889b16d423089cb090a128c2548ad715ce369c6ef8a070bae037c46782688897026c04c843d1035110e1a385e2885718ac079441992ea11ba1f0c62507c1006e00d8ad487f300bc00043e1925e197c322439b84061a4214bc39b052d0f2619687ca876f16d407841c7838e295a1c9cab70cba2aea1c1c57b0ade1b721b7c077032216621b5c20705b6372a1a1c909024d08ce08a9385046601dc4ce41158e060452083cdb5020d0d0619f8d868653026c04c8036862f116c1c0845f26ee0fc402d42eb8a2a144408f42d98056088410c821f05b20c5c1758947179a2acc3fb8ac7153a0f7c6708b1b1e3e055c77288b104de189218bcb1526662f32175c7070fee0da45e690a725950b664a88a7084e321a44eb42159bae1e9c224857519b907ce1cb90c482bb21a40ae41c59f4e1b24093818707e60d520adc3f5187e21f433b86750f76225c0a28473083a0852000c15b0001064e5c088e0817302e438040b7882a40e460540958ece09c2036c849215d012618c8f2d1da60f741f08c8d105d00164fb849880032bdc55c80b7154a064c57a8aef00922a3c1968001038a2bcc036884f000a02541db406d86862bda002cab9000a2bac05b8aa500922a3c19681c515e626cc3838c3510de212404a90d50e2e119c4048af100da1bfc37e80b307d643ec070835880db1c1c61a8ab915e6001457585ab13660cb40368adb10d2219455c800515d602dc552834715e21c1c61a839715e6212438b84850b5620cc4d9806d15b621a42f68c6704da0f741f988911b4231bc3158acb0b72124c33940958f563a22036c3971e2e20cc04a83c100da156c26d41c58ff207143738af0812b0e5c78b875910660f0403688490b66232c38b406d878218644278e7511de1ba436a82250bad000657b8aef10de064c57a8ab9016e2bb443387ff15e601b40f9809515da2f5455c8005016e2a944338001019605cc004cc61095226e441885ec80032bb45ea81770fb22bc455c8397000a2bac05b8aa50ffe2bcc4338049151e0cb456d8009184e011410982d900020c5c7ba8975253e103453b881515962cdc3b88e1b068d0b661968ab9072e0d5406f800515d6186457980670b1a19bc36386cd1cbe0014575861915720e5c4d981f905d61a344454009800a2bac56d861915720fc4000858d0cde1152000cadb15722bb40248a8f000a2bac4d98127034e0dbc48f846100020dac1f440018c320e5c00480df1d4216cc2eb82231d8a00020f9cab9072e2bbc5768af703262bd44338049151e0cb44d981f3068214d41c18adb07260fc419482d887272ae41cb88670de60124547832d184e0d5410980df0e6a0b643b8897514ed0e0e4338173096205721a0cab9016e2a94433904a83e72bdc55c80b703262bd45778aed00da1ffc579886710de025604a81f31a5101b655c839715de2bb457b80b703262bd43ff8af310ce0124547832d10de26cc3d4834110122bc43d887af05b207b404a85ab00da213c56d86ed1e2e047a16cc8090ffe2bcc43382d886df0124547832d1572001405b8aa5072e26cc63085ab02e600cc19b8adb13c643ec78b855085b32bc455c839700922a3c19680b7154a) (ReplayFast.packedGroup 6 0x89c1d682ea8ad321c41fc886b086e15a44e48173209a0804101889106fa0f6c201810b003915a643886f30dee1be4084837706fa0e9c6b243d3851e40ac1e945658f621ebc093439581ca0e5478b8ced002a049c38a855b0bad153e0a192df000115067808d6f265613e2299c6ff0dfa03aa298c62b17c911069bd844109f114b653381d715fd14ae56189e51581104e64b8a810ed62b520c5c8b703150ef68878210867b006457242eb812203441bc42bd9d3a29a20c5c86f176d060682e8d371a1a161c2c684c512a6108c0a280b51ece07543318181031503ce2ae85b5098a255c48380f30209073e31087650c1e073c2c78e3507f23b8469b84c1100d072e42785b507f1068e2098155077a0eec22b8459057a0a54426833d0396068c175864881531de414387e7015114a6408847e8a4f1ccc39d877d13d5044e2da81128a4b21cc37f824f0fad124e4148541105900be0178abe881718a424c840a807b212401e42678d0a124a08dc6130235000e198800281832134060406b80d6099a291c84b0da91136438844c836307340d8440b90d2102a02fc6fd00bd02ee21b80ba8a3f01dc9cb451d8c6e1ae200ec6370039007e31b801e82eb18dc0ba45178c6e34a2283c6370a61140631b852c89fb18dc29940018cb2000227cc655000105be0b7800089ef1494000416782ce00020b6c16d000113d6325800089e31aac00044eb8d4e0002268c5290001133e28e8000899b14ac00044bb8a46000225bc5c7000112662df8000807b212c01e44938cba180a1ffc02907fd120e33388c8889f0cbc2274185978e231a001c003030911f63798d4688d300ac234406b80d63022238c0210e9911be42b893e88ab00b4466412fa24604ba031c86910f101860308062889b0cfc4ec41b18d3606c2225c8691715110e43986b288430e5c41940e38c3e038a205c8bb1b650e9643388a28737153c91443838a9e4c1a042c62701090e063bd8bf886e716bc4944225805208920a5c15f0295017e42f805e86df118c23840fd980a03f21b5c867246d0d1601588ce868721ac8a742db805a232a161c02d0e9508ee434823a82d70d142cf40bb82d602ea159c38112b50ac601588fa804b216c01242ab867e3372120c09904810a2e4348bac850f18ac73e42558df21e7a128c6291485091e2e089de845721c49bf420f90ce345a0d9c86b055506a64348a4a833b11d46b4413580a618b43728134805f0dfc5958e6503060e7452b802f267209240ce8d4b1aad06761bf8b2b1cca060c1ce8a57005e4ce4439819d15822f8c5618d39112e2254000840d0d062fdc430886302be194c28793d713a21dc455e419d86fe0e7452b802f049221cc0ce8a9f067e0b0a0cec249075e49a48b18372805f09240178001076a32a42da8abd153e0cbc42786e7000e2b044cd8ac4826b014c09a41839cca2cac1bf8397073a2aec52b8abf0492308c563802f00020ed465485b5157a2a7c197880902d33aa4560412180a61ddc09041618ff200da0a1c653000104de32b8000826b170c3bb91410242091c4cc41218492170c619828b20762fda060c63f0c8e06a406040f39ece190a067c34302b100fe5589249161500f637486eb0aa100de01e8037086e0cfc017803f060a05840678137051e324401b802f067e10dc01e8161019e04dc147836b195200fc18280f319520e9c438833f1b722762079c3ad0286042c8a3403f807a21c40f58437067e00bc21e8161019e04dc1478805002e042c6758134807b00f43ff803d067e10dc438837d04a2263c9bd8249007e21544298037005e0c140b887531026005c0b4907524960f740fe82b300f614c4241848501ea459a01ec871067e10dc1be8037005e00040798161006e4704438833f086e0df412a803d060a196c225924b07ba07f41478793161d00fe01b8437067e21c4017803f013204841be81e905fe09441e983db11a2064400f4121807e00bc04e84370241058604c809d086e0cfc0178ed702430c0c27e403f867e00bc21b803f019e0dac6548137041e04841478203075a042c8d58813006e20141828143a3821e4c53f909b160d04860a1812117d9050e21b833f005e04dc147803707ba035c21e830510fa3242090c43710e20cfc017836b04d5033e9bd8287019d00fe01b8437067e21c4017837d007e0924121937b007a196c468836f003d00f643881eb067e10dc1be8249006e00bc01e8000820f0c34083403f90e20cfc21b837d007e2194105874f04a900fe438833f086e0df401b802f000200fc12a80f3840e067432d81eb007b2c4c01e8afa807f10dc4c78173006e00bc00087ff060a47e489e84b6806f10dc19f887101e60df40908dcb03fa2fb417f8e07073600fc01b82550de634ec39d847901a900de079833f086e21c41be81211b9607f417f82b300f601dc01f8143006e09249b44143867e10dc438837d05b637745fc885f0dee25a44e2403f824207f419f843710e203cc1be82ff1b960ddc017889310d600fc0f582db04920e9c4c38dd2807f21ac01b816102420cfc21b887101e60df40fe82ff171e0cfc21b887101e60df4124812103fa372c17f82b300f600bc435885510a62fb401b88930136110c0c181b30a62261c3a98483090a128c2d281430dba180401f85d325622b8a0a1cbb50285048619f843710e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1264434888d133a1afc60a8e3b0d0613e40c781428d7f1264215816717de1ae68c584f8851f153414746b38932065c0c886910bd90a3e1478869111a2d445ea86ab02ce1a92355c49909f21a448c5428f851e15363528011893221a4815854d171a00444748000851f21a44468b51051e1a964a386a48d4f3e8427c428f8a9a1fc415d87a9075e0a3c55e8ac715862a2456086e716b208646cd8f5b0d4a0f5e14b8b9a851f2d1c2a687f105ae36843d4849916561a9c352840d12d60f5c1958fa104da0a3c2f446a78d4a320475e46a5912e4f1234fcaf9154e2a441628afc8d272c0c20a8aa68c6f2c7c20a8aae839b07345ee8ac6839b115c0e6845883a32f7453541cd839a074214acf8b15b2130434b8dee838f2a240e38aba812f2c245578b17012e2a62149cde9155d0a46206840f03162afa0a9c33507720eec5bb829505220a4c0aa81530c4a234c376879089ef21a424c84f70bd100ee91c8b47132e34e456c8ac714d62acc0d8803a80932afc5888afb155629f40248a628a0f18dc2ba85068d23000478084f88b2b21a42ca42a385461e54051801c8b2b16543524681915a2f747f581248b2b2e4c5a8457d97c203122a0cd391f9913de43484990a9e15042f244e796362c3454e80971565058e6968aa6807716d458f8b1b161a3f343d58ea902c60f1c24490d5007511e627b859485a30b442f343c59b4a2aba17fc6891d810bce22681fd086e372c17f8e0685a311e4716428f8d9e2fbc0a1409184860242122c6e70489043e5639339021d09167438ab2821f2c3437385ab109e0ccc50f878b02e607b442a89cf05a2043c542909b2102087c3d487b5163e1c6c5a8888911760f7458180331fbe0d6c70789ef023d043e086832d153a2c34373810f04261c643d58b1f04830da458a410f82e6090c58684990f16218c42d885510be0904108828f048a0f14678837d074e03dc0878d0f01362c0c7bf881c85a324d45f342458dce2d443d4879282d7208c313817310c6217c58d8115161a04745a887a90e3e3c3458a8213150a09143ce8210823b2b1c0b9886310b6217c1ee811d01b2179c255902b156631a44ff8213150a2c54122877704221d541688ba2823b0d541ad8cd5021a0cb41098a8502d62a7208acb1b26721f6408a8ad90c4e12bc0614115963637d41ee87d910aa4ce4563817310c6216c2d58611022a138c27385f70bf615f434180f7023a116422f840d06322a1411385991bba41344a3411d839204748d886dc822b1c1c99c8ac7163607b425e84c1097e2c548ba8a8506323b2c0d0882d09be334c04a823505e6084c08a8359021a1bc442745f9a0ba2a12203ccaf162a2c8464c882720ba2c343d48a8510ce180a17ccb1f15b218443b28b1516360e5c1d785b505f216dc20385130d2e13042c285668b6f06bc4b842f9881a1bcc58f82e721aa0c4420b82f30f522a7417c833f256e2a141348213209a0aa428b80d526f5101e2da8611072e273c1ac838f064222d4493832d066e3b94211810106ca17e42fd823d12ea101c1f980dd06a9101e2b284070b6d19f6439831302e60eb412780908cef0f74815845708b214d40e8c1d108b5153624c86711f42000427c854d231519c624c85e90bda1b3c2a681428cb32fa419046579fe61cea32ac7a90515194e05c80e88733105c1cc464b872e434450846458eb21f043df89c307f216bc2eb8a07024e037c31193628c872af429587168c731fc4434807d0bd2065c4484637894226f21ebc00116da0f5a0c7c49910d22d046fa818f0c672fbc2f646158d020b2c4b642e391122234171814309f22e3441d461389a2050a301c6f31a39178e992846d002e12dc2efc4f1028516fe268846d0b7d173634181428b8f126443585870b3205ba2e0c85517f612da2dfc4b70b6713442cac4eb028505360a68c870dbd10ae0b38000825f12648d640ed8b82267c2ca86150b7e20645ea80ed08c221ac257877d0e72084c06c842b198a46b412e8ceb09aa0d5c4cb832b065a0cc4199842311b2014409785c50b6603122e2c87113911706065842b038116fe66291ad030621ac2ca899f0c2a1bdc0768bd511220f743be84af0e6e084c06c835a8b2b10ac6628595235a18547d080c5112a1a0c69c84f88b670dec44a459587f2032c58980cb198a2c3c58887ad235a24da215c77d0196014c2154503953600dc55844b38de621cc8d08b851dfe06ca253c6f310e6497425393b102be1cbc43284b7049e4ee410843cd8de615243b8925d0e650c8e379824f0af600840af8575256e145c09b8891079a40ac10885951e990c2675289ac860f4adc23c8b6109650be637980a10ee2167a0b7c16f09f104c645d830905f2140c183813085f30c2419182f90263168c45d90a1111221441be8375075a04c46c8459b90aa2eb22bcc50b0af243ba2c8c59b09d61b8223ac3d510c613e2116c6ed0dde0892102c4851a35031e0af80c6840302843798735178208040af8205094e11d411642018de621bc2d98201196614942c883ad114e1ca22d9c22d00f611d603b83a481431bcc43787710b3209242a48733102611d42c880a102be010c1be45a788f235122d2c4b70285167e4398249189d166637c8d7c852f0bc414b458790d61bdc254873287a714d41e987988b07126495b456f82e6413401082eb8402) (ReplayFast.packedGroup 6 0xf746c781471cce118469c89cf158e4ce458f8ad9161a29ac0868ab306a607cc76d821918e20fac1f484db1f0e069a0a3c03b00f2363c0cb8c6f096a051a03cc01f007604a45a3923910d230ac4ce8b5100f205dc3d48c95039a03642f48e670db206640ba819b1a722b1c58f8ad9052a209c414858b08b5073600f803b025234e40c7cac72672164a0a9c6991159051e01d886902a62b1c99c810d028e2aca0a9c03b003e34e4094414787be09b2094c869025204ac6c7840516aa0b54444817f0bda462c353412b832e06442f68bef000104a64348c2b01722fbc0c786b88173153c0a186cf0bd100ee00f8057007602e40b980fb205613fc03540fb855e13ec155840d10162f7458a40b980ae007c01d8869068201ae69c8b14807709c443480110d7e267200fcb4710d2007c36085410162408a00fc01f00761264434847b0d9e18cc355401f968e015c434833f0162007c4448b510dae00442a0802d090a17b4035809d872e00ba035cb51205614d420183dd10d23e842f08c6f188e4e2c27e809d0ab24dec206806a803f1ea464a801e8163126469c80a3821e2c6a00fcda100ae0cfc434801f07ba0044442902b191214d42a985ed1f42311c1948d6b0dc2147404e855926f610340e8806b074600ba035cc6d039a074200fc33f003e01ec2aa85ed1f42311c14d401f867e01f416b83d90556028c7d08e67003e11e202bc8690252302410e88b700ae2e4c0ca806b0c4e4192035c8690252087460480571ada39c40358869043a18a4168812a80d704a402b81a9144639c4434821d181235b43f48a1d00d616ac3b4406b8bda399c05885a710de37aa02bc129116e21a410e80231812015c313806b0bce12bc255807d0fe2065429486de80af21a4094821d116e302402b880916aa28cc3ef81951c8618a46f54057825222dc434821d00ae18a405c8bd50fda393205cc12b02e6218c31488b710d2087401183f90fe211ec6d0855305721b6c0f186ad08fe007421c8b9080af04a4434821d0f5230241ee88b707f22cac1d58c25028e2f543f6933f032a35d404683c51c860d5405e829116ee0d8405c83bb02a63b940fc815500ae22c43ab8581104d015e1b0823506aa02e4498821300ae03ec144841281f70f14612805716ee0d84772823503f20a242118a5101f636020a3c12918120f7445b8869043a008c59587f11b4215542a9904f017a0cb42e7826d0426217c42d886302e641e472789e082530a3c3148147025222ec2d186e303ca2e4c93c4129828e0a3c3148b2b10d209ec58f8a9d065a0a1c586848d02521e2c329811d823a05ac4ce848509d90a1e3148286891b2c7c58687590da909ee0a3828f0c522cac273827b0b9a35d44a3848d0ca72ee406c80ef1f9626722e6c6f102fb21a4298817d13b9139e3148b2b050f46b4257828717aa030a13dc28f0c521bec3788147051e18a44348bb90a621794077902b0c72128444882e105ae0d1c07580a308920a8c04e827b1ade17347604147828e288c4a38d75051e102c0d48b2b0ca62b1c55983df09ce1f8c2cd835501b22ee2329cbdd081505fe5f791350f4d051e1478629165621a4366878b028e37d41ee817f1aea194c56c8b1f0eca0d5406c85e90bce121408a4653851e18a4366814702fe09fa246cbdd093105fe3ec8df516561b9481584b10185051e366828f022e2cac35d85cb0e022b1c54e832d028e251c5598c7707be31941aa817f054223e432941478c5221a4246899d16aa0f741aa80d90bd2179c0a3817317de435a380c6cd051e18a4434844b128e38ec3418bdd0ce3126473b8142889718a4434848d089609c44ce8b55205634e425d867108da03aa366c28f0c521b3438089cf158e2b6458d8a9d065a184487d8709128e13dc5598eb113c631dc14a83df0dde0404458470995b243ec58a8611065a2c6c4e788690dca12640b982f91dca0a540f68f0f18ee08d4080802508461dc41c7823915091c0637886e50df734e427b46f19a721262372c8690bca018c258872713b91b36147862910d22d1c36686d596363f3408790228d9b0a3c31488691a7212642f2854d97de2f4c0a1428f90d20a3c313854d11761b1e2d1904f0dc6065480f46a5a0560d1c31c906316a1153614786271656153435291ad095e1f6406146a58a9a1e2c1478627165621a43528b0d163e3054094823b0bd21b162f3848502d51a9669c86a484773e8436281970802311c11d46c5933a332c03b823a8d4b1534147862710d212642f289f309423e8400084f909a21a0c27880170d4a38ec60a46a580220d1c180454d851e189c360854d235a12bc4dc81730bce311c7d080790d4a34e461487088d8321a424c85e513e63e84348428f851e22ec5118947278a22643418bdd06cb21a424c82e2851f1b041478b2b2472265c3628df507ba34e45638a6b15b22a749e2903301fe0cb414a8365206a0e640fc84228d8b48e44cb828f0d8a34e45638b0d14d62c7c54e8c15278a10842bb829501fe105c8158321190614d409346c58d820a3c4ce8b5102ee1ea469c8b4724722b1c5868a6b15b22c7c2108577052a3e1c2fe46c1851e1b044348d39158e305417c93c48d830a3c2a6cd39076f2c3458d83b715390a3e14786c10a9a37d2360c49910d21b040088c151c761a0c27c863382863e8431946c1851e)) (q (ReplayFast.packedGroup 6 0x2c340628b03075e000c26a8869006601bc34280b91636042c1a08b1482171a142da842d01f718ac0be40b99a2634dc2da8b0d0dce410c427832d06662a7458a8b0d139e0da42b58e510c7e192450f865f0cc60694067406f802200cc5818ac7139e172c43b806f01f629ac0eb8111153a0cfc05c840d253a042c713411183ae0cb407f81f3190600ea087cd39021d002e005846b0b79043e008800300de2252085c3f1007503ee434862b0a6217a481580ef0b2902e60518869017240ac20184ab0a6217b47d08c47088102e62ca80b182ce0f52051c86904e222fc3e98891000240aa037c8690d0613e40b38595205612ac1bd40038022000c0378b0d018a2b643af8217014501be378800280771b247d3861480070044597803b000601bc0588ac7267204345598b0d16060f7c16c8d60816334e403740918d262aea037c00300222cbc434806f0122273c5639339021a2acc58d8b0d16062b641ef86e70ebe3c74136884f06aa278c2428bef0b7231a438b814304321ed434189ef089d01be001803b002221a403787d316a20f746c7812b080a35dc16a82df02fe17b42f280d90c6a04fc0a08837051a099461e818306b50246008800309ee18d401d8869012217b45f78691028606fc35740918022060c27b88690bc203bc5c98091115a38ec43985331afe0572048cce5065e0572001c03b10d2000c3e988912056085c69c80018976000403cc16d1a79000e01d8011165e060c03c89cf158e2c6c5868b0315b21b9c3af8a1f00061a147708d0f0b6a3ac476480bf20860fac0d383f313de0242001c079163600445978183161a2b643af8a1f16062b1c4e7803b10d2172c02b859507ba40ac29a809101b217a42f6863517de045c0a180030d063b244f78f77023d0246586835519aa0cb45428241153901e669c801110d201e42f68bef0d22050c0b686ae80f3004443480570b2a0f742a68085012201e490040918306225467389a0810b18d47d086910bc9015e0b386910bda20c42f2403b8022031469c8011117e0314011cbd306c90046434805700221d8c60480bb0046087445b899b1b1e01f43f88197032a007c5df81730042218c42f8d8f10e2390c31485dd05d61ce472790570779007e43485ed09521c8c0af85c48023004401d801f081618a445d81110b461b8c0f1857b0a3900ee008803b003f007c3f1828a807722ec43486270d8d007e00881a9003e126469c8ad9161a1d7c051401f8022288c0d4801f090a2fbc01d8085161a04348538b1a810b004451181a90d32226490992d325961d7c32a8e368077288c4348001203e0a2c0c887eb0809007e00888690bda21a480f8d6d05150046008803b0196007c03584988077007c24c85ab002200ec69c8ac726722c7c586810d15661d647548c69221605aa01dc01f0022189c01d86f126722c7c58687590146043c08e4063874e048201dc01f02e6126442d80570022189c01d8d39163e2c343ac80a3021e08ec362403b86fe0244732401f80ae004400f88690c4e179425089f301b208bc0c7803b01de03ac04280631b0e26745aa8703054a387c500821080c7004431389f300ae007c06c86fb031d00ee69c89f31f42015c43486c109f2361c84e401f90d2189c2f284a1095627cc8d6822f20562d4400f817d01de03ac03c86a50c7200ec15182e105ba165c27581430dba1aa409d81390a162cd43c1401f90d2179425084ab04763e8435240118022126469c80b100c618a408b801102e6126443185ab10be007c02b88690b96273c5639339163e2b640868ab30eca18441ef829506aa213c06c90510bce084c242811503460bd458a83211326110c47b8211202a4cf2058c0630c52004400f80570162399437880b913262c5205cc0b9209a1cbc06140b98e4e253a058c17310c6216c42f83a70486089c1ba904d1aa240ec4a787270509018e008817303da126400f80572472018c69c89cf158e4ce458f8ad914d604345598765052a06c41ef903306aa02e47584063893219f40354011803e015c4348011016218a41238bb900c617940af80eb01de1c9c39787210962415c1a18211053a0b543699293088e078c1f140b1802248e40588d39139e2b1c99c8b1f15b229ac0868ab30eca16d42bb83df18d20a54427903306aa07d405cc11b08460ce41c740b181f6015c00f80b10dea21a40088eaf017213348d0836281f7015c00f80b10dea21a40088eaf017213348d092d08163004400f805725b221a437991a1095241242f686b31f421aac4464011803e004431486e4802321a402b801f008e01ac00840478de64ada008d33f10d200446fa8b510d56059c5ea401f80ae007c023885b10c612640b980b11a722b1c5868ab307be40bc54283a7048633c41bc810b24d102c60b98499016203ec225902b09fe2c52058cb470161011e00f862910d22ee42f280ef090a2fbc023854f0a822d544ce8d8f080a0b540bf404790d2007c5dc8057008e01ac03cc533256d011e434801f0c52179402b833f17de2ee433880010d0613c42758017086600ec81584a501d6092c949887325ad00ee4348b51008e0aaa00fcb47247200ec00f84991a72273c5639339163e2b645868a6b021a2acc0f982950aee31c41ef8c691db63ac4311870d09d2049c1c7858b062220ba00fc03b003e2d1c434812900f2) (ReplayFast.packedGroup 6 0x2c245838a9307be34342da8fd11e1e0bd419b89e30202077a01dc033181a16d4427869f1d521ba43428d0d155a2b0454b8cc102023ec41ef83c8801f010401d800f02e6218c42d8003002220240708075160903861578021079e10dc0fe894d1bda203c8158a330376134c255846d06fa0ddc5278243075a1e0c75f407580060044020880907f201d469b8afa80eb003c0b980410022000c2d5803b0306202407083cf165226fc1fc8b11157e2a5401981ed15f604746868685084212f426a90fb02020e6c2b58075120a00f2070c259046501d6315886900a601d43d4846d1122293c714902a80eb0f1c38b89f70bf90106007885b002200cc00183f9079e16ac0b980411a1a03dc01d886310ee01d400e80cf960a033c54a401d87f210dc1be82071b960f6c201865b0039033e1968ea9161d01d601983f91a6e34342f880f70d0a13541d7881500be01d455e8b07023a04aa03ac3f9006601d469b84bd1a1a17c434284d503da172c06781170c561a2c54b810101c2211453f8ac11a6e15ac342811d0842060416384630cbe3c6a070c0530eee136428440cf80660b3c1968ea9260901d65848b1701e22a6202fc24f172901060198183075e0fe444989b715762be457f8afd1bce15cc03a87591d520f1c86a8a5f065a15dc54888b5048619dc226403b801e00ec0088b2f00060f3c42d804100be202455f83f91a1a17c4342811a80bf202457d403b8076004400183cf07f226fc55f8afb0d0a048201dc01100060f3c1fc803b13762af45678af900de2c2201dc0110306000c1e78b47001e2cbc0b981ed10c6216c2d583f90b9600ec02f80750d0a343469b80f70be202cc30581cf0c1e3b244be9173019102ce3458ad280eb2bf42b98ea9065a2a441d3822a80bf2cbc0f683f915fe0d9c5618d0d023a03dc08a8437131d00ee0088003079e2d1c0078b2f02e607b42d583f90b96265c01d805f156a2b345698a590d0a34dc46280e103ae3e9c1b7405f87f22d1c59789970076017c55d81251582295c68681d31dc2231450f80f90ce5017e4cb83f900be01be34281ce80bf265c57e91ef1bce297c7548489078e43542bb8333121500ee5978aff06ce2b54561852d14ce2c5c68681d31f4e3b2450f80f9023d003e02f8b0500060f3c02f8b29002200cc4df8075007601bc00783f90b6a13541d78869208604a407d833f10e210dc7da8e2f1c1a02cc0dc85b50bee2afc2b58a63023a108432485771e0a033a07dc3f90b6a2a5407d83828253000c1fc85b520860f3c59489bf1a1e03dc2e591c1109e0cac1968333152a21c421b85c506fa082c382846107d2252400287170c86047426d405f80ea0044019818300060fe42da806f0bee00ec0078d0f01ee13541e783af10d221bc40a88090be2017c55e8b07023a04ac19f812911be4102095c5b515264ecc87d810102230cdc772856b07d61924486815880bf0fe4687886f0be203dc2da85f709aa410c094805f022205a2094c3f9067e4adc21b898f0dfa4dec05981510ad61922088c42107f204742da90431a1e21bc2f8805f109e3aa437488df152e0d1c87d85510a6a141a02fc32b065a34ec3658a97017a459402f40758022000c037803b079e0fe401985b50bee2c441e78b092086135443488151012271c1fc8b170dce213c195832d066634ec54c856b0dfe10dc324815126f5003e57d803307f216d426a83cf10122be482185f715fe1d644db8afd23de379c7548e0f078e0ccc007807480df004401d8003079e0fe443483670d0a2bec57c881500de0cac1968d3b16e6268437f86fd0ae610dc0c9937a80df0fe42da806e8077004400183cf165e0fe4434803b157a2ad455d8125158616d46878ec90c1e182c82180f7157e21bc064833f068210dc1be824912f903260cf89a7038e2a2408b8101084a076201dc01100060f3c434803b022203244dd8acf039e2c22064c8690022000c1e7803b022203244df81219622046e0e78ad0819321a40088003079e2d1c01d811107f221bc40a811b067e0d0495b84370dfe1bf4059937b02a203242da8d371a1e04748218faf0c9217c4235856b0bda0fa40e78485024e2c5c11091f4823700440018869079e060c5a3803b02222cbc1e783f90b6a410c08d811d83aa198c4e6411b901204561fc85b5184a04540e78a8b01e22b4a08ac5b5184a2b5458b8a991d923b8450f832d21f61542088cb2f07f22be457f8d1301ee2bec437811115220cfc1a0843706fa09242b9411187f216d4088403b80060fe4342801115f6000c0088af9079e0fe42da90430d2e1a6c1b38421075e00ec14b880917362bf201dc00310de004457c83cf06ce060c434803b022a0d0495b85730dfe1bf43a7814a822b0fe42da89a102230cb4037cea91cdd00ee1fc86970d3626dc52f83850cee2684226874f256d000e008800300de04445639339021a2acc58680c5160631a401d849923f60b6201dc10d26722acc56383df00220d5406c81f318d20314411927104ba2c0c8fd82d91e3e0f7c4e788690b9621dc2f4862b14d6075c7a28c7100760c74208868d12bd0446008810b1a7201bc0088895021f1a0c0928ce509f202e620a934880df000c26a8011075e01bc24c8fdf021e031458191fb0172085c58d410f80de0044085cfdf1129002e1ac800b12aa1312037c011021e))) (q (q (ReplayFast.packedGroup 6 0x6e053884f0036328c1a78f3a817b2d1c04e80bd10961b9c5e18ac115a62c5c5718061009903265a393cb13762af45838acf16122b7c7db80c78a363d6c061d2f900c20cec02d40bda506029c295801b067a328c24a802b059a47cc2d68547016b124439840a7968e1c641108219009201c45698c2115c501c644a889700e206bc1eb40498c9a2b92011c4b702dd007e55e8b0d18322a4a00ec81308710046692835e80131dc4301898d16b5000e00180090022032c55f401180122afc0118009156a202400880090006008c7388ac303060fe4560801d153e2aec310832f1dca163c3b289a7024a3ac46868d370c163b8430786ef097a067c064854914e23b6475b88d307c100760048ac10012008c1e78ac307f2004455d8621000621a40928ec91a1a182c307801f1d621bbc064801d008d007e195832d03ba2a2400ec05f02e500260018009003a12bc065801f141e084c92a401f800600440c1802300120074738801f01da032c2578c0d15560cbc1ef835501b2179c3158a7d0ece012200fc0cb1621007600480230022060c05a801f003a30340378ad0803b029c00e401f816a007401187f91012007a05ac01d00222bec053c809004501062ba8500803b008c008801d15f6010441180e115a101060088023003a2bec0018e71003f038456a401d8012008c00881830b96007400f81730066017c6ba80b50081007e00f801d0006002401180110306029c3798841065600cc60680b5234212a423783df00de2a82053c01f003a000c379802310820cac0048011030621a42e580410142468425984a9041e09dc2374041806630341fc87ff05262a645578b170b6a010200fc01d004621bc00480110306000c5ea87e302ee007c2d58173006607b403a805f1aea02d407d8ad4803f000c00e8009004600440c180a70de621041958bd5006602d400f91a101de18d44dc40b5981a0fe42e5806f15422b4c54585b5081e0102037c06f07f1029e00186f30046210419587e3001200440c1870710d22abc172826d095246846f48a99268e0ee47878c2704be0bba00ec00300460044053801d24162bfa00ec00900222a9c9a280030de6008c0c1870710d231a4109801d03661cd48d0815f088605cc5a88211102a443a053c0230012004455383df268a000c37981830e0e1fbc3f18aff06aa03646348213003a007c4c9886302e6415c10888150569007655383df18861cac1394009804600440c1800310d24cfc00484af019600743ec86f51022283c40c8527113e37b445382130a42021407488630186029c31580bd07ba04b2042c33f23860df200ec003001212bc0118011030621a400e808510b6218c82680330426030c448862b07ba15bc2e782ce810b00740018023079e00240768003019612bc0118011030621a4448815d1eda17b4201832d0c5602f46238c6f10e2031a00ec0850006008c1e7800901964cfc1fc801110d2221401980b50b56216c43181730d0a343407b801d073612bc315894e816b032c2578f6d0bda18ac06c82f3059e0b045314085800600240658084801300245688023001202d41e780e187f21a144df81cf1621002605a80230022060c001886910de00240708173209a00cc23882130e5e224406183dd0b9e017c05e4009804621bc05a8003079e00440c188690f522f540bb80090b5605cc01981ed00ea104c02f8c2501f62b545398a8b21aa356419690fb083103ee61283f90d0a073c7708ec915022a6419690fb097102d601180110306000c05a8afa81d31bd43ec886911220f7481584b10bda036432b40b5816a03844378acd079e2bfc434886302e6413403a8213112229e41cf83dd14be309c2b48a9081c31bcc43788691392318419584a902b902d64378acd079e2bfc3b288690f522f54004817300ea32fc53c40758ee22602011c07500222b1c55d8d1500ea2b1c0018023016a2afa011c011117e008a03ac07501c203a458a80110d0103e6109926481d3038458a801101c201d424c810f18162aaa03ac07501c201aa051c331050502160088afa80eb000c03a87e30022060c4348499014622441ee902b096217b406c835b0cae084c37b86f9128603ac04240e18022000c03a835f0426038405a8c691566345455340e180061f8c46189dc816b1db43f1886911861bcc5a883a50fee1aca03ac0110006031445f933f00ea10542be816280eb2a9c68a80228077055495d400f8822404a001c03b160a00ec55f803b0022060c007800307f202d43c587f9137e2bec070832f07be02cc0f983550dd601d458840e1801e00ec55540b5a3822aac059c32f039500ee0018809007501d603a80b51a1d01d63748759084e24cc14c8f050c4901061ef80450c960cdc772826f06aa31dc05a88b08077003c008818300060fe42e58033007602cc02080210dfe46842d5807500bf00840af83f91a1a03dc0f4805e816700cc6068abd15f22aa45838685023a16d41978c6907be3a1c4f1835503ea3ddc1f488f701d2075c63e81c4808305cc00187ff007600440c18033001e000c1fc85b500ea010454f8013158101061fc8d37097a1a142da8041181a21a42e581cf01661a2c556832f13fe213c53f88df0eee2d3a03ad3451d5501065578013162d00ee00180110306003c0198c0d07f2172c6ba87ff00762af457c8aa9093e) (ReplayFast.packedGroup 6 0x6430385ad1052209c28d831121ce020a00cc01915c5025656189c7162e2b9458492030dce097404e89c118a62a64199806314ce41b4072848f08aa4304051834b02f624ec4bd4083878e25ca026c84f265e2e92024c04d01062c7c0248b150006261c5748ad90c3a1d9456386bb024a06ac04a836b15661dc420888dd150a0c640588d33140e37d41ee845f026604e414a8321071e2444234839f03b504e6001836b0ee22a1455989cf0d7621dc77c87308267162c2a3882e816302545598ac7090a02c204ac00315d22b6409281ab130e18743b28ac7139e1aec03a8ddf012a08345038df507ba4ce483680df052a116c22f81db1222244c48a88f10642105c0828469206a028c1a94095812a2b62092c003158e04941b58ab30ee23f4454241258006261c5748ad90c3a2b1c4e780751bbe02545038df507ba4ce422c8457052a030c22d40958fb2219c5638485141e180c10988dd150a0c6404a84e10bf103361c68d82809b020c58f8125000603345868ae915b218743b28ac7139e1aec4c3820d140e06ac02685db2672108483688e501be0a54165862308b6245c65181db06a2117a092c003019a2c345748ad90c3a1d9456389cf0d76261c1068a07009a176c99c842120da239406f82cb0c46245c651835108b2030c0ed404d8eca273c35d88770099020e0248083156a049444b813300060dac9998a9f0ee228aa099c04901062ad4053812580062adc56189a70d7621dc55e889702362a7c2148efd092a18743b285ad1eb632d469c81ad140e0c844a0867f09b63e1a08dc8950d0634e40638abe8107012408d87d910ce225c20d841d082a107c041878b0d76000c43b80a706d62a847ad830f06b2022c48b892712fe22441ee8124825b09743c341258eae1c1c555877114de0e8418c8cbf1daa124c22f87cf009613ca08dc897010601245a3841d082a107c00192830236049455489a302422a82092c003024a34e40878ad0824b4a0c092812b9a72043c5824125892a049444a8683018e26fc090c4950b5a0482094ccef002d04962d78bab0bb62254503869d0642116c26d882882433d6c5038321023f136c282411b8006491c08acd3915c2043e063880d101613c400b40fb8a0a116c3e080e18a9620b2063c80d1016005c0b6813709f212ec3cd8855209502c66928a0e8107020c6968aae8107000c0248897081a107c75e841d067e383404180a79a7201d2041c33f15aa2b9435d8b09092a2b9430e887724423d646398d39140e0c3c4b6867f0a6a40ac058807c80eb1bd43ec88670b7e22442f184bb20550126053804916364b2c44b404980ea2b640538049017a000c57487650c3a2acc56389cf10ce261c58a833b1f6e031c1ae808311ba2a1418c905d0b0a3f440d5841106b20e3c49381451daa138450340838de615243b88d250105031e5598ac7139e251c54e838d066a0cdc13a90e513c61542061c69b033e333a03ac0a7017a01d43b28d8a80eb000c0538049017a362c44a8d3904fe1a0c92380c3153e2afc4398a2b00ea152480585a48187225c7db84151346031a05ecac30c6e225c58f4049814e000c02493cb1b16225c9698cc9248d01265a386bb000621dc58f8ad515ca2c2430e84950dce012463f87b715ca271c69c922123e6281c398401980322b7c3738b5904420864038401b95aa2b9430e8b1716121b9c00d40a7814e219c0019283017a273c56393391636261c5748b1f162a2b64030876501c2030c17c8ddf01d22a7407d869b199e405c0cf84bd08ba15249bc40fb88b6115c1ee8c8f0a0903a61968e7b066e3b947ba855081874a0c58d8b1f15b21d9406180e195b213042c284e3090a101a061d28315b22c5458f8ae9130e2c6c4e78867075e030c54e8873008e032425b889122f211c419183dd0b920c64765881d03420b9c45a40c38eca01841968275066e278c7db833b0aa102f669c80c3053e104c3ab8003014e219c2e08047017a1d9455a8c19151502f606180bd053d030e00180a7267e34e40708abf15c230745888867112a225c341840d01da22448158535161e3d6c0618ad081c3000c05388670d7602f407480e115822b4c04e80610a364be47ad830f071e0d6448b892701f60d7402384b703da45e411f8a7f063211a413440fb9582146c03089c30e8a2a5c0998d53070a17d41508605062d03860538867267e000c94180bd112a1a0c44b840d01da2244815853507ba06bc07486f3183a16b47ad80e1156a027419d92f9071e051450380e70fe9038600180bd1eb630740538867267e22543418897081a03b4448902b0a6a0f740d780e9075e03841ae8873008e12dc2388323103a0b9c061842e81c33d6c2d68895112e06bc59580c315120cb470c833713c603841aa40c3912a225c0d780c281db2f54442816708e903a69418ac9156e225c60c851b1eb64be404e840d151a0d6402389270b5612dc0f69179131e08fc53a80f719a6417426f85fa817b029c37980032506219c56189c715aa2c5c5729221013a146c7ad80bd10e6011c25b81ed019211c4191889121d60f74815898f103a129c07b82e70cae40d4070c38f01be108a064c867008e12dc19f933f17aa22140b383d521d613ac2ba8136817b2b0c28d89c715321e841968e19066e04044f1890a814f0ebc35d800310ee4f2c0648d390179)) (q (ReplayFast.packedGroup 6 0x29e2d188bb111a22245c98195216e1b8204ac6991c7501d645d888d11122e4c0ca86e109e22f8a032c02f1efe21544018801002e01440018049112e106c131405182da13c427c404180060104027cae9161a2a741938b1a8083000c0208049956e2b0455e8327151101060019283112e1d1420d8a8b1526456c5468f3b0ebe1254373871b069e314a017c09d00ca00bc0248003009e014404a8b15008201d204ac04f162a013c028800315d201940248b1b15662c7c56389cf06ba13540868c5313c60f7c377901106aa4c4c00780df00c60fa42118a8511ae24943b38319004e3b52028c003009e2b1c032802f009201440768b1480a3025458f8b1516362ba43038987139e219c26a86bb0ede1bcc0238517014e2a1476e876720ba0c54242811b140e0142053c5491b2e032204ac09516290146873854a809f00bc024804f00a2029c0a980418dea1f64433876f0796499425684a3008202ba053c051005e013c3ec806510ce0124001889107ba01d49b98a9f145635843be80f880eb1f6403a886711221bd43b783cb24ca0e9425180af032a057c6c384b709ea32cc277819d0db9014601780a7009f019402480030186491c0278123153e16b47ad8977112e3bf4206832111ae2afc001812300a1013e01780650186012405e86bb1eb6146c97c832112c64b4443384d5112e10340688d8d0ece0c6482e8493009d034643986f30ede170c2a4859f11c2219418184c904aa0342061c065005e012469c80c28193011c2a488e10a2e132406840c3902e0256064809480cb2cac03240758b3a12b40a54065805e0124032807501862b1c54e87d51566095c93240c384fe01d603280ed162a01940768abf00ca00bc03a83af00921354001800b018503b601787d910ce01241e584ad1255002e2d78699202e3d6c28d889925f2002a061cd7900e90196017804900ca2b1c69c827f112e225499f840d0d0603b404a8abe80cb1aec00180c3128e09fc4e78b1b15d22c7c4c38a9d1566181c19a89e3066e439464f8d83071604041f5842307d22454492856500ca1d0411e40c381862c5400180c315d2181c54e8987163e2c6c4e783af0092135407d8e7b066e0cb44e08f171dca03a408ac1150a261a5c0398649020217aa08ac417022a0e62074c32d1e2e0cdc73d86071aa603a47ba81010f5e14441b9866521ce1e5c34b847705d220aa08ac359084625540808fd30bf503ee01780490ede2a740018ae9267e219c04a8bd5110a06340b381e5033203645e78ed10bad030e8eb8d39009200bc04a933f112e2254206868301d90256433889127560f2a017c02f2672030c0178003161a2c7c3ac8ae90c0e261c5638049012a021c1e387c10f7e03ec08d905d150a045458a411b8aba157c80b4115963e2b1c4e78063027229aa07dcab30c0e2b1c4e78947153a439419a803d18a5025604a802f161a030c5598003163e2ba4563804901f6066c6428b1481f71d6430389cf09aa1aec78c80fb0f7e1412087c10d18a5030e0179339005e000c5868987012a045454e8b1500062c7c3ac8ae90c0e2b1c4e7804909aa1aec08780c30bb6046c07d85590d2e01cc80b80f70aba203482e8017150a10d4470411b8336321208ac003012a00bc5868987162a0ebc0018b1f0eb22ba43038ac7139e012426a86bb021e39ec2ed80c301f61a5c1e38073202e1f0426d81010ac2130c01e890907d2056410c80150f4a1902061c10f00062ba433480e72199020e0d580c308b90196188937720fe0a82017c1150092000c0328ab702462a7c2d68f5b112e09fc77e8977081a0c8455f88d700062adc091802f00a328ac26a825d00c62384028808314ad01960a0800326e6135435d92471a5a146c44a88970c0e2abc4d186a1083a1d6419088d712c6047c032804f20ba20b4537805108a23d4409f40e18926038208ac0950236025408a812a827715142a38cb4822b045409d804909aa1aec0018c1d028d052e25d8556828f146c2d686070eb23d6c97c832106b2258c08f8065140e013c24788270e16028c4274115812a000c08a413b812a34e40878b10826713ac00b412584f20d5204ac13300921aec0018877012a2c6c58689870489025609d8bc51652051c04e8ac3024a025209dc14109aa05440a58ac10a5604ea0a5c14b1a5a2ab20a5c15109aa052a0a8cb17244218ba0a5c7ab0275051e3ac8141a51a2af209fc27f1a5a018c52a413b912a2314413855f0a7a013c4b189d11a72256429b41398f7e1f0430f83ed072a2134674413380921aec001801902662c6c58f87ab161904ce43b80030d76012400c809d067a14ac26a81250266181c58387b10f5e146c7ad92f9108e0e3c19090e31e2e039c48e896306b60cc4027905d044504ce60d85ad0c0e1eac3e087bf09223d6c97c851b1aa9049660d85ad0c0e2c5c58487b70f6a410c1fb8491003d02c6388835a803f34e43984019875e135400f8b1516222c1400c8abe803f0ebc00f89cf158e2c6c5748b1f161a261c99c86e70c0e1d647e68b59078e088410c90d51d5201c624786070666028c16d83590356439200fc095003e2adc5608abd0b5a3aa4798875906620884038401f812a135400c8adf0c0e02747ad851b003e225c97c8359081a236c0588171115d02c626a825d00c629844708051010703947d240198eb2) (ReplayFast.packedGroup 6 0x31343d18e0f09ae03ca020c0030e822ada016cb9d0315006e19a800f13f60eec0ab81de80332c5c1628a9880232dbc02040018022000c5938011010a000400c801b0fa6000c0488ae9160616bc32e85d3090a00b443386f50e66283c3bd89eb24e22d7467e883702ca0aaa016cae9160616bc32e85d31306037c563830b139e2c3413c8c69005a01062d785d3091e410c47e80408123225434c80018002006400d87f7157d000600c801b042e006400d80850002024420a87f7155502465f080850022006400d816300031f4c03c80910976000423684b6812333bc19f902b19960f541ec84b7086a0a9c00b807d09a210aa042c091010a2c52048d1d7010b006c3fb801880eb19bc5c3401b8022000c59380750032006c3f188670022000c0428ae9160619742d785d3090a346c58a4085810a01d400c801b0fc6219c0088003014e024432e85af0ba608143404091802202140488bdd00e9029e56e8ab7216a2a8a042c085014e2c5205fc5af0c7e010428a80a31219029e03a8003010a2ba40088b030cba16bc00c801b0fc6219c053408580ea345404240418b5e0102042c08500222bea042c075010a0cfc00c801b0fc6219c001835f0eda1bcc68d804711221004201844517ba103428b80c9060d02160088003164e0212053c2050ba5021603a8003010a2ba40538b14810b01d40088003010a029c17f8afa814f16bc00c801b0fc6219c008800306be346c10984850ba619741c988910c362a42042cadd156e44a454640758022000c593808500ea006c00880bf25dd0216053801b0032021458a80190036029c042801124010216433808506bd029e03a801900361f8c43380c3158e2a7458a838d014d030e03a801b0022482405fc0190022060c3f18867014f0d7c1098c5b20a101d605f8075014e2c5400c801b10ce0d7c042810e817f029c03a801b0022480400c886700220d7c10980850fba22546348ce4810b1bcc3b68873256e12dc127820319662f8c6cb8084814f029c58a8ac7153a006400d87e310ce0d7c1098c5b184d029e03a8c2300222704548407580ea000c00d8ae100062adc574801115ba219c00c835f0eda1bcc1098c6915464adc2d584b719661a3c5d9407580062ba455b801115ba304c546405d99da039462e402d8d0a2c0a015c02b143e1b9c1e0855b109e0ccc16d85d7069e47d200dc01b162a006c58d8ac700320044001805d06d223741b48a851ca22ba45818619161a1b9c4c3884f005a410c1998a1f043e0b6c8fa405d8006006c02740418baa1834810402f8e8e314c05f81048037225434c801a805731fc03a401b8d1e004457e801115f21b9c0018add1a4e004435186a10006262457c86e715ba2aec4db88770306314c1958331112e103420e83d3061e0d64190896d0146093424780e70559006600c8011117e082400d802b157d00b611889908057000c00880c50036060c57d89bf15c21864020802f160900a60168029005643ca00dc01b0022308c062404180220f0c062401b8022031400c8897012222543418d39018d006600880190036282c062402f8eb2108497c847317d20f041c7849d0b52264200cc011117e4cfc0178011018a000c9b2801b018a00646118de680374b9c0624019818a0ebc00c8b471ffe006a00ccc230031006e2d6803304b62d1c9db801b1cea4a1430b868f069100be00880c500061cf2008c02f0022085c01780110082181c02e4041805e010400880c3014e4b42057c32f07be407463440a7957e02bc02e80a70b5e3dfc42887d3067e22ec582933b112e0194206888f07ba40ac07c8a6301a20bf40768d3d0c5a20e207cc0e51db607dc1ad40d194c60e9c18440c3805e1fdc00840af8fa6487a02ec00300431fdc570401180422c54010802f015e01745598011158d02be01080af162902e619982db05ed02be0108b0d158e01040178369150a02bc4ff8ab2815f00bc020802100062ba43038369150a39445868b1b0186025610f85af0dce3aa41988333143e1c6c03282da804300bc45d8f071a72008203aca1f024d01962d7866921b1008603a91c10006025401087dd156d008604a8075005e22ec03288ad0d0602bc42a84b70b36407c0108b930322065409b85910a5d02be17184f9017200c204ac02f00ea010445d8f7f067e214442a80af00a2223c815809501da2afc1ee833f01a103b63c282fc812b22ec19f80af111e40ac2d08f7f10aa014404a84eb0262005a068c09d0b4203442068bd309f2050c2678cba81a322642c4845880eb00bc0208d3901a2000c03a8b75156d01d645d80d100ca01d407680f91a5a00c207cc8bb1112407c3d483dd251a03e43738e1314fd03e684d8db118a501d64398775049201d442988550eaa2f8c35485de80eb22ec444883500e903b6001924681a334e406140c990e609245f1837d1aae03dc94d89ac81873dfc42a80bd80a22f8a057cf7f10aa01445c9888702ce0c0409984f880cb363c4fc40418082019458a40a79efe21543e988bb00024d2a032d1d7008300bc3fb802f175e000c027802f0082168c45d80652382029c05788ad1aea1a0c42785ab012902be03280a7005e01042d188bb1efe21548e78094814f1a6476040958db61b8494484f880cb01040178065012a168c45d80a710aa2004401801709e24b2437081e709f1)))) (q (q (q (ReplayFast.packedGroup 6 0x19e1b48066803f021400f9045061a2d2452b8ac120da16b43738040803f000494d809d010a265c4d28a69254a2b148cb93171eb6213c07290432182125c038801f083a4392042c001157a02b458540678002023a020c84f003b038c198833305b5006e313850c802712a447440118c2613e40b68016800716d41cd400180220004738801300062c9c00d8041003a004a020c011000222dc7958d8f00261804433886f0de6062c10e8bd5032a1b7c721876f1881006e0098003164e004400088b7267d00660a281b507320e3c49083610472088a009c00100320fe400d80130b5e01041ae80908083000400c801107f2006c3838013012e2a5200cc013157e004c57d8001008221c41ae899b003600041fc85af116e004499f808d065e3cac1ee8013013a43a4427806517560d4c1aa803b03ea037c00c840d11661a0c58786ed08463a7c667404180262bec00d800107f216bc00888b71e560f7499f8d75013a219c874884f00ca0d4c1aa81f501be010403387d90439019e000809d184a004445b8f2b07ba0fe499f8d75011a20fc00c40418022000445b8f2b07ba4cfc6ba809d06a607d461283f900261e2c0468a95081e006200dc01300062b82009c011000239c4009800100221c1c1fc801b0b5e02ac020800106ba0fe400d85af010a029c0098afd0002004404e80130036010457f80bb07f21bcc433878b0172028403340bb87f218240418a5f06320fba05cc11b0d2e144c2b3905d097a152453c40678b5e213c37789e31756019405c80670f5e19948738b6f1dbe11da05cc45b01723a8406f82130bae121439d87390f5207c205cc42307d225942b286b081430004008886707f2000c195934503ba10dc40a8517166e4dec05080d514060aa2020c00107f2004c00d85af00221c1c02080ab957601d4561404180020fe400d8bab00ca16bc00887070082260c32e830b01be174c05380ab15322a5c3f980b91dca213c377842307d20e3c2b28311253e20ac2c682c2817300041fc809d0cba1fcc2d785d31306037c1858bab00ca224c195884b1aea0cbc1988881017e02e4188845f08ae1b0c206882b07a61ec41ff40b9893a22d468140ab8e0e025a053c8090001025e19685af04ce213a020c00100262a440208e6e80df0f1c282405f827627a41f88e02808300041fc801b1cf6004c57f800107f2006c04e802d8b5e0cdc1968ee5109e2eac032802d0eca03a42078114805b0cb47728bab00ca16bc02083e9005a15941e34041865a16bc06f8b6f06aa19941f885508037000c000801300221bcc43383f9135e2b7455b8ae500362614342806f00be17dc56484bd0ede152476e8a7504021ea4020401b8006006c546402d87d60fa41ac856521a9006e000832d00062b9455b801315ba26bc00886f310de0fe444989870d0a047403790fb1a1e17dc5648101097a1dbc3aa8809046a2b8c0668110802700440008e710002062c20688b700224cfc79583dd005a0fe4404808d1aea1aec04e88671126000c10e8bd502ee261c009884f175602ac1a9835507720eec0fa80df057e055400c8a8915823b9411688b10d2e0dca00cc3bb02aa0ee422c845703b60ba448888ff07d23b940574013935e2adc5468ae515c63b9419b801a8023004c0018b27012e2afc04b8b05014e004c0c18097003200041fc801100020fe42d787f91ae209843f0401180ca16bc59480b90cba260c1858b6f0ba605ec634802b002207cc03640118b5e19742e9848f0bb601945d580a3002224344ae86870a3100ae0328bab005502e62d780b915fd029e0018ae1012f00641ae801300020fe40018985012e029c55e808515f1029e04b80030002006400987ff0306202405340b9884201b6032806d208602e442740a7930a0fe40538ac107262b0c5ff897d00c63852053c3f906ba029c3ac808500ca2eac0158afc814f0d741fc808515fd025e0018001003226140098adf0006000404b87ff15c9025e4048add10e22b8c3738ea91d0e1c741958aa3193610dc124881504d6017c9bd4019802600040018019164e1fe40c183f9184a20245828ae1157e16bc04b40758cba1fcc2e986851a6e34bc70780751d01025e821806d109e0cb45488a990cba1084477406d9096176c0f990430dd200f6112806d06ad006600080031126006401e801300062c9a01ec00300020fe40098893130e025c05387ff1096060c612806501761b9c75585db162e2a5c5608bf5084200f205dc26715f1029e00180011126261c1fc884f065a2a240428a90812f2b8c54680f115bd004e0008013133602ec046832f005a47044498003070d007600184c68027004c000809d07f2224c001801d0ff2025c6ba89bf130e2c444278b050dd61ba455f8a9515560f7c207801b8036360a04bc8b713ae204423f8ded0876382200ec0130002224c0018019930e033a009c013000200746ba8607000600044048893130e029a009c0010186202400e808d031610343ff83f90b5e00645608013157900661fc85af013a00644dd8b07152603a4584401987be0fe42d78d75012e4e2400c87ab0c8a04942e7409787be16bc6ba86bb012e1d647548c2506aa2a5c07384210231030e000801d1aea224c00189870006000440480a6803b00740c540a795c63aa456f4091957e0216185865d0ba617543428d371a1e) (ReplayFast.packedGroup 6 0x3f62002c04d26ca013400d803d194a445469c80150b961ef467f80891ffe21f40f783fd034e252c0028dd5011d001600a85cb09aa0012026c03d002a34e424c801b0b961aec02688231456014c036c0711551014e35d8ca5222a1ef467f8fff10fa3ea40f7404d8002329488a8823002a172c182924b076232541fe88e7104d00f6000920d003634e400a8f5b000201343c58499007901360008b0b10462c648ef8b7913a2225444b82f10ac614dc0d789b4807b2b1497c851b011624cc0388001158a2ac496680ae803f1f0c705401b8002006c58f8b21158e007c5a4401b80da000400d8015009a126401e8b1d15860fd40298aff10fe02dc504887d112e2abc54c830d081a21cc124833f101620341be86310021014e0008b1d15860fd400a804d0932001c9258071155d00fe0038aae807b013401f80530fee00542e5830d007902065538c0d153e056c3fb8e4080a7005424c80bd00a501563088ab480a74ae43fb80d6807f02440268021002a126405e403580023964931402180022b146968ab08037000400d8b0b16122af45a4800100a5006e000804d002a172c00d8171163a271c5408ac3043e0fd45a4887f0f921f1c0108a0d20a20d4c957848b034e180438d80a30c76383a00dc015009a172c00d8035003e00f65a4887b134e2aec33a8080806b000402690db00371aec00a85cb0036007c01a8761007900d643d8fff1692411443e8a71223607ba00dc0010036015417d401b80022b143fb89a500362a6c72c832d182217cc6a9401b80022b1401f8b83002a21cc19f801b00022e0c77a8ad7006a2b1401f833f139600544d28b190e361ed424280950c52179c06c835706661ad204ac00117060eb415e82351c09006e0008ef50036121438d80558fee269200dc7730c4e168c656801b0bce015409e852501d5024e6fe8e190cb1024600090da811f4f046d64089a27e446c53c408190fa21ec8228c2303dd001600287611b310016019802910fa21ec82280051e1a3662002c1890a8607bc0d3868f1296383c0024071901a3214278801080db2c243fb8084809b013469c8b1f0fee0da41db402b9c3200aa026c04d1a722c32029c01f1615013669c8e5100022c84542927716361fdc58f403d969229c2015cd9b1f160e3a00dc7730b46006a010c18703120d6a00ac01515c200540108b04802b00040158ae715be00540368ae48057000400a803d10da00840008b0b23e22be430c8b091ea61af495191150e4a0ec40158809161900ae0008b0b10fe0f741d88be90d2a211c70c889515261a240294021807a060c000802b002a00f459380210eb24dc43ad402b807a060c0008015007a46445808b1d139600ac1fc804c80570f0430c85af0cba260c032802b0bb61fcc5b785d311de09e4247857f20a20fac1f3890d12ba1462026c04d007b00f456f801515ca0004573806d96962ada01ec001002a00f4585916700022c2c03684e5056d01b65848001157a2c2c4dd887f0cf2225c88a8f5b0c7900f600a803d011a01769aa8b10807b005402e83f9013a01b401e86670eb21d6a036c00107f216bc8c88b1d158a10846d3806c80bb005404e805d007a05c45a3875915862c7c1fa807100c6306454c40718eb2299c07280b110f900f604e803c80bb00045908001002a464458e8ac50d76017400092f91396369c7ad851b0242209c18f90e71a0d01760008015013a46445628b1d08421aec3df80010782272c6d392a500da02d41fb4053868212dc27d880b21d501060448b2501c100f63038021a08a0084014805c8043212c01e4015802a008402040158002005402983f90ff216bc08389a5109e0cb403880371535014e00a8053011a2bec85c8abe80a70054029801f23c101c6000832f268a2ac44c1830d069a21f201ec8490dd600f2029c015009b0004907403d8dd2020401e401f8fee0c3200ac015003e2b8200ec7f90761005600f8b05003e00544509283011a26fc56885ad092a4a8c65e8f3b0cf2037c02686231041005600a809d003e014c00e405d8782023a029c9bf00e218b42d18a7d0efe014c2bc401d8002007c5894015803e4a6c046801514c60e742d6805d20da411400e4015937e070482292a30782023c424884b010242ac00a8a62811f4114951929506da049a046c0011625007e3ff801f0fee0102038c761043e0f0482292a322363a8409382db0ad9019e4bb81bc809316b42f78f5b12ee0514396838f1c322a2200fc7f70c0e019c1868823003e26ec5838b0d0b5a17bc43e83fb07fa08dc7ad814509960ec200fc067061a007c038808d011e0c3443e83f50091023e1248be310fa355c21a92b8811b0c3404993b5278603d2038c30d003e023443e83f500e20122046c30d10fa0fd4560925914e1019e000801f1632269495280010502000458586bb00ce023446a8ad70ebe0132046c00113822a6c038c3a70269019e0008b0b13963bd45418b83012a426c75487b50f6e0cc41fb871b0e6217440c48cd4803f1ffc00f404f800e2a8a020c0010e25005600a8126803f007c3fb804115d2296c5468b310091010694d8067009e0c34595887d184a0fec1fe83b10cf2049c0208a61152616b407f81b680830054532832714a5005607280150ab6175c291804080cf000454d89a5254a337a00fc6bb0fee0004033801f0e25)) (q (ReplayFast.packedGroup 6 0x15e00680050052032c461886b0eda1bcc00980110e0e26341c0817700ae48e46128d3900ba2b1c54e8a6b0fee30fc1fa85b501fe0cb458d866b10fa0cdc02289310f7601cc00c4043801a001401480130022026c021802597c6078c0124043928e010a04dc00d128e001401480cb0eda004c008898d00ae010e9e28699017d0036002886b00521db4379801110e6003405b833f017610d404d83ad0a4a0ddc76e84a90085026e04d88730196230c43586f3070209241e681e106fa070c74140b7800a00a40658011118621ac37980b7070220045f183cd03c21ea47418683112a324c02e40b78eda02f2006c76d0196264c439886b0c5200342c3847102122f8c07581e3029100963148099019621ac3b68059016e094c012847d001a02942c387810f9902de314886b0eda1bcc5ab80b70386094205fc899278902f6065886b0de621cc4c98b8510ca0c6c76e40bb97c600a205bc86b1086367a049c05d18022b1a03cc051134e048c11b8ab680a33e6c5704031811a2b847cd8abe80532c5469c8013800a004c008802917c601e4018805080f300140b684f10de6014409b885509021f943fb909480631db424c88030b821bcc42a885b096e0094127865080530204010801100261aec00292b9005201e491c887d0f52001c7768031153e2a8452a88971b3e146c20e82131a120d4c0c2884d1eb20c8203cd2b901260012014c76d012602dc0038031005201e205bc86b11861264314800d0bd2367c02380ef1ab5024e06587f7000e01e64d18aa3153e01e45564017929a024a009cb150026005c4df808d161e2afc57083f500f317bc43e87bb00d73d6c396401780d6004400287d100f216fc3fe8017112e014420680b1929a12da049c4b700a10206069805c80531f4437a8c171f91004e58a8011000a01ac0468029093221ac43a8ec1064a1a0c02384f90026008a014c0290152020424c80510b961aec0499239132e2b445878a6314fa2afc7ae8c3f1692151c24581870811024e1ae80a910d6045c31480470bd207b437c832501b2029411492431aa215641b88dcb07ba2f1c1aa884d06664d0c4bb8ad1157e4be41c7881f206a108a040c49900a221ac04080930fce059c35984f90d0613ac7608017067e0c02049c77b17a6171a040c0bb018501ae4ca808c80af21ac00680470ef61662023c86b09b9004602380111a722c0a023c01100d62aec1fa8b03136e011c56e8c3f10fa19ec44b83b3083a3d6c0de832118a224440c281da808f00445819093000a21ac24c805704ca2a9c023883c80af0014065806b01020c4c41e40118022015c02e91a5158d015e69c801180ae004400290930eda1bcc43584990fee02c40499271158e4adc1fa8a9d0b9e032406640b1893221ac13286f3002a4adc05b4093800a424c008886b0fee126437980b1256e3094063815b017a024c54440b184ca2a7c4d1815b155900460088057984602c402e4011800a424c379886b118612641c0801100ba1fdc56383f510fa1ea43018007017e2aca008c0052126230c379886b070212640658011011600840b3831309f230bc0474011800a424c46186f310d60e0424c80cb0102004402b4081800e0202067c7b91c16049a066c21316ad0326065886b00ad02c60588dc0809f013c04240c390ea030a05ece01113a02f2008c10b0021031e3a2889680231ff444a86830d120042061c77b0fa2030c2c3834681871dec43587d1180616640b940bf82ce1a4205ecf5d024d02ee24c805100f216cc094400180021ada01bc001006d02e6000843c816f00044c540b580022292059c001254902c600089da815f000471240ad800241d2055c0011b4d029e00085b08147000472d40a1800247fa04bc0011395025600088bc8123000458c408f80022a6a045c001158902260008a68810b0004573407f80022c72035c001160101760008b20809b000456b401d80022a0a00ac0011561001600280151609006e24c8142802b0004002801500360fe45898afb0cc233fc00e8b10803700540029092802b001400a80011626017400087f923822c4c1fc8007155605841648a94802b001400a801b009a172c35d8b29137e411458887bd19fe21f40c4806b01110136026801b000a0054003807f00522aaa03fc00500d5013600d8005002a172c4df8b15161e34e418686bb208a0ec443e81ef0a722e62014c49900a234f200dc001162600160028809010a00141fc80150b9601343ac802900362d2c6dd83e500db2024560401b800a202400083f9134a006a029c00100a50136036804d000a0fe43ff8aff0cc220241d8406d809a001403f806d16922b0a03fc005009a1fe403f830d192501b6404830c809b00040028b1d0ff226940264053909e3a1c1968502809b000458e87f907f2006e0598ab1006e0b2454d400580360014586800107a100f63a18828800b01349b28015003634e401e800504ba172c5a587590f7a33fc64a911510fa0ff4044913f036a24f40a78828809b013402980151a7200f424c800700d9013669c86bb007a006c00a85cb0eb21ef467f8c95222a013443e408991ce3f62029c001002a172c00d8d39007a1aec0298823160e0c1424c8895112e3d6c34186a325a60ebc0a1850f0f221e5c3779115052d014e0008823060a1d6467f8c95222a492c026c1ef0a7e) (ReplayFast.packedGroup 6 0x5a003c0070032003443783f900660274002886b0196009400883f5000621fc00f86610cda2d2488a8caf185a1ea416581451012002448b85b514fe1b4495583191d961844196804508be0e640ed80ff00e50066019802b013a001400680cb0b96009400883f50e0e000c4e780c515b22a7435d8611065a21fc6fb85cf008a2ccc43e87c309163ac414a81f5003100ce015809d000a0034065802500220fd400189c7163e2a6456a83f9065a16d43088c3f008a19ac336884f101233ec65081f5162e1bb42a840078056001c01f402b805600cc012801107ea02740068039093232bc61683b325f2031c02d8071107900ce449802500064bd2015c27f004b0044006802b006600f40128c01006f202401b4025806600ac00883f5004900ce015800d10e600441fa809d000a1bcc001886b007a00cc19f802910fa1ea46b383411c5e05cc157846d0aea08540578500806700cc01e8007801a00440038caf1d2a2aca019c033007b34e40154033813a00140018033163d00e600883f5013a21fc3369115178e0ecc97c8058806300441fa809d0006271c57281ff19f230fc018887c805700ac1fc8011001a000c5a4803d002e03146b38c8500e205b421a80b0802f0fe401e809d002200e4657911507ea21fc5a48547178e003444b83b325f2103402d806b15c6005c56e403d813a00e488a801107ea21fc5a48547178e0204035804e8073000c00883f5013a21fc5a48547178e2c7c5728c2300633d6c44b83b30cf61cb420e809280571264006809d000a01dc43585cb07f200441fa800310fe001c43e8bc7155e2acc3e187c50f5a225c97c83b32596016c6c3848b065637da008c09d000a00340018ac3134e00c43b28ab501962adc0088a89007a02d40158038807b0044001809d000a003456180310eca2ad40658ab72546269c1fc8ac7024644540244011813a00140068003158600c43b28ab501962adc3b38a710022152403184bd0246295c2d685fb21d203dc95c8d9711c100e661b806d158d00c64d38011013a000c6fb8ac3222a00c455b87250596243c0348961000e00e405a85af186e43346398079197100e604e8003000e2a7c56189a700622adc88a80111bee00341fc8ac70246308c2d68abb00ce2c9444b9157081a2b0400bcc8502da005a018c09d0006001c54f8ac3222a00446fb89a7000a00340658041003e069c093895500622a240218ac700aa16d47588057007a29c40238ac10f5a00e2023c809001900c604e800700622a7a020c09d000a00340018007153e2b0c4d383f900ee02545638a891c32366c02d8099157500460018ac3001a0274002832b109a0cbc1968a9f151221cc02087670eca29c455a82490a9200440658d9706fa12f494d8d5e80830cb4544832f153e0ccc198884d134e000c561809d222a00c455b87252546069c16583eb121e010405a84e501820d3423285d88083269c001809d10960cbc54f832d151200c455b92a315864454392806912c20ccc19881a707d621341fc8ac70246308c7ad8067164a01048ab8487097e027a018c005001a00a403b8d39158d0036006808700620fe2006c08d010e014454a832d001a2afc1fa8b2b000a21ac1fc8003003e21fc2e7864f1bee198410980d915f62d246578bbf0f522c3c37a8eb10e6a04b40234051811a026c55f808700a20fe2052c3191429028e7cd8ae481370234043809d000a00a44ca4033807e00a619f8037086e21c41fc886b1c5e00cc0b984fb129a203c05781910a0200a204cc003112a34e43418499025e050c27c912b04fa1b6a043cb15011a021c0069115137e2afc570872500d5024e62882cd0642312c61d4087811a172c84986bb013a021c55f83f5001a445461f8b49178e151c8ea8d3908a5021e04e80050e0e000c12e8abf07ea30fc5a483b30a8e225c20e8b11222a3d6c1c789d3123a37dc2b88d08807f000c01f407d9a7201da03dc32d13c61bbc211823d26d9008e341802280f3119c03c4043865a37dc88a8c2d008501e64d48482808738646cd80588057010c015403d90d621bc12e80090f5200f203bc6f310d6160a02dd1151c022fa41c78fef028901667c5801f00b5015e2da80870d36040c68985ff0c223f4a023c5cf056221f2021d1150e4a4a8c0a2403390e2348401b40298a3e01f2006cb110007027400187ff0019000e0468823001a0fe40018078804b13940274003801a0fe400280250ff200a45878707184a10fc55f83f5187e2d2433587bb152a000c2da90fb065a309c34b8337003100960128005015221ac00688b90ff20fe44498033132a0ebc0f5885910b6029415d807b00ee0e04587886b0c52010c02c83a9184a10fc0678923157e0fd45a48391008e17a40a681ed01b207242dd82b308b2117c2db82ed0861010e02a8b2d065a3bbc3274033801a1fe4014c0371329009600680b9001a1ffc41180050e0e00341fc87f9005226fc0128afa805300cc57e89c30cc21a142da8db51b3a2cf431f853b11e900963428112802709242a48d97180d003600680131a72024a008c549074e365c6d5400d800a00a43b686f30026004443588c30196003402180570fee009404d81770fce2d5c03e80a317c6161c1698099068e112204dcd3900ba2b1c56c8a9d150a29ac58d8c3f07ea03fc196911d0cd63b9449880db0689))) (q (q (ReplayFast.packedGroup 4 0x117c828802f03b5002e006809d000a001c00480b301560214010801101164be428d8f5b06b2252c46d833f075e1c1c026800b004e1dbc08b80a720da0eb42a18525093611840118e0e80230cfc43980128013000c003807f0116025c04e8005001a032c02687650012023c19690fb0c22005c02e83f90b6a004404889e3066e00641f883f31f6e154200cc007013a001400680cb000601fc02687650012005c02e83f90b6a023c0088091066e0cb44f18eb10c22022c87d80970b9e0d5400c83c721aa0c841c783591222108c493810101ba3b6c03d8d0f014900662da87af059a1e342a8818702f2191a008c007013a001400680cb0012004400bc08f0006022c449841b1822025401a8bdd0d06028400d86292285002604e8003000e01fc002800d019601343b2808b012e1844004805d07f200a42da801507be0cbc0078c6900763ac40fa80170122278c00c83c7071e108c8198089076a02b200cc1f50f5e0b343c78625077d005e003809d000a0034004801190120172004c00d00fa0082003c0030022001c004801707ea003443f8caf00320fe43338dc480330044001809d16921ea41fa8009000e009400680050de60254062808115d2300454e8d67065a3214405931309e2078c2f192c922561b8200bc0a31c89002600380310072) (ReplayFast.packedGroup 3 0x2740038009010a022c001800b011e0cb478b90fb015602cc03f8097000a1c1c02e83f9005a017c037400fa1f63d6c97c8d2b03f60d62005c0070012021404e8003015602cc03f808b000a1c1c006800b00ba0fe403280750002007418c8083001e00dc00a400f87be0cbc634845f21d2076c234891280030fe405580b3000601fc045800d0a920ed40088809097a022400a809100a600042fd83df001e1bb4377869701f9002e1ae80070012021404e8003015602cc03f808b012e0014006851b1eb64be40108359061e0e3c4818927122e004400e83191daa002c030804b0026051409d858b1ab1004e28d83f10436)) (q (ReplayFast.packedGroup 2 0x14003808b00fe002404280ab00161d9c00e800f00ba0fe4000808f101243ec0168090801f001c001807f00161d9c00e8009010a027405580b301160014008808f001e2702008c00d00220082005c0070012021404e800300fe022c005808f065a270487d8f1700263d6c20d8a27182634ac1c4800e8027) (ReplayFast.packedGroup 0 0x68003013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311898 : (runProg 6 (evenMask 217) (s2311898,get4 s2311898 0) p2311898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h110 h119 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311898 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u119 Z2838 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),(R Z3967 u51 51),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2223⟩,⟨⟨(R u7 Z286 7),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z997,Z4044,Z997,Z997⟩,(R u65 Z1684 65),Z2354⟩,⟨⟨(R u43 Z490 43),Z3424,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1150 71),Z4145,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1842,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z647 6),Z3817,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1376 26),Z2014,(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u119 Z2858 119),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z863 26),Z3987,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1545,(R u60 Z2240 60)⟩,⟨⟨Z315,Z3243,Z315,Z315⟩,⟨Z1034,Z4078,Z1034,Z1034⟩,Z1721,(R u43 Z2399 43)⟩,⟨⟨Z540,Z3495,Z540,Z540⟩,⟨Z1190,Z4167,Z1190,Z1190⟩,Z1884,Z2570⟩,⟨⟨(R u7 Z694 7),Z3910,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 Z1393 60),Z2051,(R u119 Z2738 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z4005,Z925,Z925⟩,(R Z1581 u96 96),(R Z2298 u173 173)⟩,⟨⟨(R u1 Z385 1),(R (R Z3316 u96 96) u124 124),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),(R Z4097 u96 96),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1751 43),Z2442⟩,⟨⟨Z569,Z3606,Z569,Z569⟩,(R u121 Z1257 121),(R u6 Z1921 6),Z2623⟩,⟨⟨(R u71 Z729 71),(R Z3928 u51 51),(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2098 121),Z2766⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z2943 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z957,Z4025,Z957,Z957⟩,Z1640,Z2332⟩,⟨⟨(R u26 Z433 26),Z3373,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1102 70),(R Z4117 u51 51),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,(R Z2485 u110 110)⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1971 7),(R u60 Z2662 60)⟩,⟨⟨Z769,Z3949,Z769,Z769⟩,Z1483,Z2158,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u119 Z2843 119),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3971,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1530 u90 90) u96 96),(R u43 Z2227 43)⟩,⟨⟨(R u7 Z297 7),(R (R Z3205 u110 110) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,(R Z4064 u96 96),Z1001,Z1001⟩,Z1696,Z2385⟩,⟨⟨Z503,Z3441,Z503,Z503⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4149,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1849,Z2545⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1380,Z2022,(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3991,Z878,Z878⟩,Z1550,Z2262⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3247,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z4083,Z1041,Z1041⟩,Z1727,Z2411⟩,⟨⟨(R Z553 u140 140),Z3505,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1214 u96 96),Z1892,Z2580⟩,⟨⟨(R u7 Z701 7),(R Z3914 u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R (R Z1423 u90 90) u96 96) u124 124),Z2062,Z2753⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨Z933,Z4011,Z933,Z933⟩,(R Z1585 u96 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4102,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1775,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,(R Z1263 u90 90),(R Z1926 u166 166),(R u119 Z2627 119)⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,Z1459,(R Z2112 u107 107),Z2771⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2978 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z973 u148 148),Z4030,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1650 1),Z2336⟩,⟨⟨Z443,Z3380,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1824 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z618,Z3742,Z618,Z618⟩,Z1349,(R u71 Z1988 71),Z2666⟩,⟨⟨(R Z789 u96 96),(R Z3953 u96 96),(R Z789 u96 96),(R Z789 u96 96)⟩,(R u26 Z1487 26),(R Z2166 u110 110),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u119 Z2847 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3977,Z840,Z840⟩,Z1536,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨(R u71 Z303 71),(R (R Z3209 u110 110) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z4069,Z1013,Z1013⟩,Z1704,(R u43 Z2389 43)⟩,⟨⟨(R Z524 u107 107),Z3469,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1172,(R Z4154 u51 51),Z1172,Z1172⟩,Z1860,Z2554⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 Z1385 60),Z2033,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u119 Z2886 119),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u90 90),Z3997,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1560,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u119 Z3257 119),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z4088,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2422⟩,⟨⟨Z559,Z3522,Z559,Z559⟩,(R u57 (R u26 Z1225 26) 57),(R Z1902 u69 69),Z2586⟩,⟨⟨(R Z709 u143 143),Z3918,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1429,(R u57 Z2072 57),Z2757⟩⟩,⟨⟨⟨Z164,(R u121 Z2930 121),Z164,Z164⟩,⟨Z942,Z4015,Z942,Z942⟩,Z1592,Z2320⟩,⟨⟨(R u65 Z409 65),Z3326,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),(R Z4107 u51 51),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1797 u107 107),Z2468⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,(R u26 Z1286 26),(R u70 Z1944 70),(R u119 Z2637 119)⟩,⟨⟨Z751,Z3938,Z751,Z751⟩,Z1468,Z2135,Z2780⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3038 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),(R Z4035 u96 96),(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1659 1),Z2341⟩,⟨⟨(R Z468 u90 90),Z3386,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1829,(R Z2511 u51 51)⟩,⟨⟨(R Z627 u69 69),Z3750,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1366,(R u71 Z1997 71),Z2677⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1492 26),(R u43 Z2177 43),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u119 Z2854 119),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z854 26),Z3981,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1540,(R u60 Z2235 60)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4073,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1715,(R u43 Z2394 43)⟩,⟨⟨Z528,Z3475,Z528,Z528⟩,⟨Z1181,Z4160,Z1181,Z1181⟩,(R Z1875 u5 5),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z682 u110 110),Z3904,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u26 Z1389 26),Z2043,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u119 Z2891 119),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z4001,Z903,Z903⟩,Z1575,Z2278⟩,⟨⟨(R u1 Z376 1),Z3298,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),(R Z4093 u96 96),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,(R Z2434 u107 107)⟩,⟨⟨Z564,Z3546,Z564,Z564⟩,(R u57 Z1232 57),(R u6 Z1914 6),Z2591⟩,⟨⟨(R u71 Z721 71),Z3924,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 (R u43 Z2080 43) 57),Z2761⟩⟩,⟨⟨⟨Z190,(R u121 Z2936 121),Z190,Z190⟩,⟨Z949,Z4020,Z949,Z949⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4112,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1801,Z2480⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1958,(R u60 Z2658 60)⟩,⟨⟨Z760,Z3943,Z760,Z760⟩,(R Z1479 u125 125),(R (R Z2142 u58 58) u170 170),Z2784⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3178,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z4040,Z984,Z984⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨(R u43 Z478 43),Z3413,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1142 71),Z4140,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1836,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3769,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1372,(R u119 (R u71 Z2003 71) 119),Z2685⟩,⟨⟨(R u1 Z806 1),Z3963,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R (R (R u43 Z2193 43) u59 59) u171 171),(R u119 Z2834 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u119 Z2839 119),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),(R Z3968 u51 51),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u43 Z2224 43)⟩,⟨⟨(R u7 Z287 7),Z3197,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4046,Z998,Z998⟩,Z1687,Z2382⟩,⟨⟨(R u43 Z493 43),Z3425,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u119 (R u71 Z1152 71) 119),Z4146,(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,Z1846,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u26 Z1377 26),Z2016,(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3988,Z868,Z868⟩,Z1546,(R u60 Z2242 60)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3244,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,Z1722,(R u43 Z2401 43)⟩,⟨⟨(R Z550 u140 140),Z3498,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1196,Z1886,Z2573⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 Z1394 60),Z2054,(R u119 Z2742 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2899,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z4006,Z926,Z926⟩,(R Z1582 u96 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),Z3317,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),(R Z4098 u96 96),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u43 Z1757 43),Z2444⟩,⟨⟨Z572,Z3610,Z572,Z572⟩,(R u121 Z1258 121),(R u6 Z1923 6),Z2624⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,(R u121 Z2100 121),Z2767⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2944 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,(R Z4026 u51 51),Z958,Z958⟩,(R u1 Z1644 1),Z2333⟩,⟨⟨Z434,Z3375,Z434,Z434⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u164 164),(R Z2487 u110 110)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1973 7),Z2663⟩,⟨⟨Z772,Z3950,Z772,Z772⟩,Z1484,Z2163,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u119 Z2844 119),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3972,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1533 u90 90) u96 96),(R u43 Z2228 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3206 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,Z1698,Z2386⟩,⟨⟨Z506,Z3443,Z506,Z506⟩,⟨Z1163,Z4151,Z1163,Z1163⟩,Z1850,Z2547⟩,⟨⟨(R Z656 u142 142),Z3896,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1381,Z2023,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3992,Z884,Z884⟩,Z1552,Z2264⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u119 Z3254 119),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,(R Z4084 u51 51),Z1043,Z1043⟩,Z1730,Z2412⟩,⟨⟨Z554,Z3517,Z554,Z554⟩,Z1216,Z1895,Z2581⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R (R Z1424 u90 90) u96 96) u124 124),Z2064,Z2754⟩⟩,⟨⟨⟨Z161,(R u57 Z2927 57),Z161,Z161⟩,⟨Z935,Z4012,Z935,Z935⟩,Z1586,Z2313⟩,⟨⟨(R u65 Z402 65),Z3321,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z4104,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z577,Z3635,Z577,Z577⟩,(R u26 Z1274 26),(R u70 Z1935 70),Z2629⟩,⟨⟨Z742,Z3935,Z742,Z742⟩,Z1460,Z2117,Z2776⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2980 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z974 u148 148),Z4031,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1653 1),Z2337⟩,⟨⟨Z451,Z3382,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4132,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u164 164),(R u57 Z2497 57)⟩,⟨⟨Z619,Z3743,Z619,Z619⟩,Z1350,(R u71 Z1991 71),(R u60 Z2667 60)⟩,⟨⟨(R Z791 u96 96),(R Z3954 u96 96),(R Z791 u96 96),(R Z791 u96 96)⟩,(R u26 Z1488 26),Z2167,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u119 Z2849 119),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3978,Z845,Z845⟩,Z1537,(R u43 Z2232 43)⟩,⟨⟨(R u71 Z308 71),Z3211,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1019,Z4070,Z1019,Z1019⟩,Z1705,Z2390⟩,⟨⟨(R Z525 u107 107),Z3470,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1174,(R Z4156 u51 51),Z1174,Z1174⟩,Z1866,Z2557⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u26 Z1386 26),Z2038,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u119 Z2887 119),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u90 90),Z3998,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1571,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨Z368,(R Z3260 u125 125),Z368,Z368⟩,⟨(R Z1053 u69 69),Z4089,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,Z2424⟩,⟨⟨Z560,Z3524,Z560,Z560⟩,(R u57 (R u26 Z1226 26) 57),(R Z1904 u69 69),Z2588⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,(R u57 Z2074 57),Z2758⟩⟩,⟨⟨⟨Z187,(R u121 Z2932 121),Z187,Z187⟩,⟨Z945,Z4017,Z945,Z945⟩,Z1595,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3327,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1798 u107 107),Z2469⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1947 70),(R u119 Z2639 119)⟩,⟨⟨Z752,Z3940,Z752,Z752⟩,(R Z1476 u125 125),(R (R Z2138 u58 58) u170 170),Z2781⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3040 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4036,Z979,Z979⟩,(R Z1661 u161 161),Z2342⟩,⟨⟨(R Z471 u90 90),Z3388,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1830,(R u121 Z2516 121)⟩,⟨⟨(R Z628 u69 69),Z3752,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1369,(R u71 Z1999 71),Z2679⟩,⟨⟨(R u1 Z800 1),Z3958,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1493 26),(R u43 Z2183 43),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u119 Z2855 119),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z856 26),Z3982,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1541,Z2236⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4075,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1716,(R u43 Z2395 43)⟩,⟨⟨Z529,Z3488,Z529,Z529⟩,⟨Z1184,Z4161,Z1184,Z1184⟩,(R Z1876 u5 5),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,(R u60 (R u26 Z1390 26) 60),Z2045,(R u119 Z2729 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u119 Z2892 119),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,Z4002,Z909,Z909⟩,Z1576,Z2280⟩,⟨⟨(R u1 Z377 1),Z3304,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,(R Z4094 u96 96),Z1057,Z1057⟩,Z1745,Z2435⟩,⟨⟨Z565,Z3547,Z565,Z565⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2592⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2081 57),Z2762⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z2937 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z950,Z4021,Z950,Z950⟩,(R (R Z1611 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨(R u26 Z424 26),Z3353,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1097 70),Z4114,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,(R Z2482 u110 110)⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1962 7),Z2659⟩,⟨⟨Z761,Z3944,Z761,Z761⟩,(R Z1480 u125 125),(R (R Z2143 u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4041,Z986,Z986⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨Z480,Z3415,Z480,Z480⟩,⟨(R u71 Z1144 71),(R Z4141 u51 51),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1837,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z641 6),Z3773,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1373,(R u119 (R u71 Z2004 71) 119),Z2686⟩,⟨⟨(R u1 Z808 1),Z3964,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u26 Z1499 26),(R (R (R u43 Z2194 43) u59 59) u171 171),(R u119 Z2835 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u119 Z2840 119),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z826 65),Z3969,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1528 u90 90) u96 96),(R u43 Z2225 43)⟩,⟨⟨(R u7 Z295 7),Z3199,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4047,Z999,Z999⟩,Z1693,(R u43 Z2383 43)⟩,⟨⟨Z495,Z3427,Z495,Z495⟩,⟨(R u71 Z1153 71),(R Z4147 u51 51),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1847,Z2537⟩,⟨⟨(R u6 Z650 6),Z3854,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1378 26),Z2017,(R Z2697 u124 124)⟩⟩,⟨⟨⟨Z35,Z2875,Z35,Z35⟩,⟨Z872,(R Z3989 u96 96),Z872,Z872⟩,Z1547,(R u60 Z2243 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u119 Z3245 119),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z4081,Z1037,Z1037⟩,Z1724,Z2406⟩,⟨⟨(R Z551 u140 140),Z3500,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1210 u96 96),Z1889,Z2578⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u60 Z1395 60),Z2060,Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z4007,Z928,Z928⟩,(R Z1583 u96 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z3318,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1069 6),(R Z4100 u96 96),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1769 u51 51),Z2450⟩,⟨⟨Z574,Z3611,Z574,Z574⟩,(R u121 Z1260 121),(R u6 Z1924 6),(R u119 Z2625 119)⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,(R u121 Z2107 121),Z2768⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u121 Z2945 121) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z964,Z4027,Z964,Z964⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨(R u26 Z437 26),Z3376,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1105,Z4119,Z1105,Z1105⟩,(R Z1821 u164 164),Z2488⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R u60 Z2664 60)⟩,⟨⟨Z778,Z3951,Z778,Z778⟩,Z1485,(R Z2164 u110 110),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u119 Z2845 119),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3975,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,(R u60 (R u43 Z2229 43) 60)⟩,⟨⟨(R u71 Z301 71),(R (R Z3207 u110 110) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4066,Z1003,Z1003⟩,Z1699,(R u43 Z2387 43)⟩,⟨⟨Z512,Z3445,Z512,Z512⟩,⟨Z1168,Z4152,Z1168,Z1168⟩,Z1851,Z2548⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1382 60),Z2025,Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z892 u90 90),Z3993,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1553,Z2267⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u119 Z3255 119),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z4085,Z1045,Z1045⟩,Z1731,Z2416⟩,⟨⟨Z556,Z3519,Z556,Z556⟩,(R u57 (R u26 Z1220 26) 57),(R Z1900 u69 69),Z2582⟩,⟨⟨(R u7 Z704 7),Z3916,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R (R Z1427 u90 90) u96 96) u124 124),(R u57 (R u43 Z2067 43) 57),Z2755⟩⟩,⟨⟨⟨Z162,(R u57 Z2928 57),Z162,Z162⟩,⟨Z937,Z4013,Z937,Z937⟩,Z1589,Z2315⟩,⟨⟨(R u65 Z403 65),Z3323,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z4105,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z578,Z3637,Z578,Z578⟩,(R u26 Z1275 26),(R u70 Z1938 70),(R u119 Z2632 119)⟩,⟨⟨Z745,Z3936,Z745,Z745⟩,Z1462,Z2124,Z2777⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z2998 u90 90) u124 124),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),Z4033,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u1 Z1655 1),Z2339⟩,⟨⟨Z454,Z3384,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨Z622,Z3746,Z622,Z622⟩,Z1353,(R u71 Z1993 71),Z2674⟩,⟨⟨Z792,Z3955,Z792,Z792⟩,Z1490,(R Z2168 u110 110),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u119 Z2850 119),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z847 26),Z3979,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1538,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u71 Z309 71),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,(R Z4071 u51 51),Z1022,Z1022⟩,Z1707,Z2392⟩,⟨⟨(R Z526 u107 107),Z3471,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1176,(R Z4157 u51 51),Z1176,Z1176⟩,Z1869,Z2560⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1387 26),Z2039,(R (R Z2723 u55 55) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u119 Z2888 119),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3999,Z898,Z898⟩,Z1572,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u1 Z370 1),Z3292,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),(R Z4090 u96 96),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,(R Z2430 u107 107)⟩,⟨⟨Z561,Z3525,Z561,Z561⟩,(R u57 Z1229 57),Z1905,Z2589⟩,⟨⟨(R u71 Z717 71),Z3922,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1439,(R u57 (R u43 Z2076 43) 57),Z2759⟩⟩,⟨⟨⟨Z188,(R u121 Z2933 121),Z188,Z188⟩,⟨Z947,Z4018,Z947,Z947⟩,Z1601,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u65 Z412 65),Z3328,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z4109,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,Z2471⟩,⟨⟨Z596,Z3645,Z596,Z596⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1950 70),Z2644⟩,⟨⟨Z755,Z3941,Z755,Z755⟩,(R Z1477 u125 125),(R (R Z2140 u58 58) u170 170),Z2782⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3050 u107 107) u124 124),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z4037,Z980,Z980⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨(R Z472 u90 90),Z3390,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R (R Z1132 u55 55) u151 151),Z4138,(R (R Z1132 u55 55) u151 151),(R (R Z1132 u55 55) u151 151)⟩,Z1832,(R u121 Z2519 121)⟩,⟨⟨(R Z632 u69 69),Z3756,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1370,(R u119 (R u71 Z2000 71) 119),Z2680⟩,⟨⟨(R u1 Z802 1),Z3961,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1494 26),(R u43 Z2188 43),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u119 Z2856 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3985,Z858,Z858⟩,Z1543,(R u60 Z2237 60)⟩,⟨⟨(R u71 Z313 71),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z4076,Z1031,Z1031⟩,Z1718,Z2396⟩,⟨⟨Z532,Z3489,Z532,Z532⟩,⟨Z1186,Z4163,Z1186,Z1186⟩,Z1880,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z3906,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 (R u26 Z1391 26) 60),Z2048,(R u119 Z2730 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u119 Z2893 119),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z921 u51 51),(R Z4003 u51 51),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1578,Z2283⟩,⟨⟨(R u1 Z379 1),(R (R Z3312 u96 96) u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),(R Z4095 u96 96),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,Z2437⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2593⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2083 57),Z2764⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2938 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4023,Z951,Z951⟩,(R (R Z1612 u64 64) u160 160),Z2330⟩,⟨⟨(R u26 Z427 26),Z3355,(R u26 Z427 26),(R u26 Z427 26)⟩,⟨(R u70 Z1099 70),Z4115,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1804,(R Z2483 u110 110)⟩,⟨⟨(R Z604 u5 5),Z3665,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1322,(R u7 Z1965 7),Z2660⟩,⟨⟨Z763,Z3945,Z763,Z763⟩,Z1481,Z2145,Z2786⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,(R Z4042 u51 51),Z987,Z987⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨(R u43 Z481 43),Z3417,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4142,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,Z1839,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z642 6),Z3811,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1374,Z2011,Z2689⟩,⟨⟨(R u1 Z811 1),Z3965,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1500 26),(R (R (R u43 Z2195 43) u59 59) u171 171),(R u119 Z2836 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u119 Z2841 119),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1529 u90 90) u96 96),(R u60 (R u43 Z2226 43) 60)⟩,⟨⟨(R u7 Z296 7),Z3202,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,Z1695,Z2384⟩,⟨⟨Z501,Z3430,Z501,Z501⟩,⟨(R u119 (R u71 Z1155 71) 119),Z4148,(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1848,Z2541⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 (R u26 Z1379 26) 60),Z2019,(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,(R Z3990 u96 96),Z875,Z875⟩,Z1549,Z2260⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u119 Z3246 119),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z4082,Z1039,Z1039⟩,Z1725,Z2410⟩,⟨⟨(R Z552 u140 140),Z3501,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1213 u96 96),Z1890,Z2579⟩,⟨⟨(R u7 Z700 7),(R Z3913 u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1409,Z2061,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z4008,Z929,Z929⟩,(R Z1584 u96 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),(R Z4101 u96 96),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z575,Z3613,Z575,Z575⟩,(R u121 Z1261 121),(R u6 Z1925 6),(R u119 Z2626 119)⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1457,(R u121 Z2109 121),Z2770⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2977 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z972 u148 148),Z4028,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1649 1),Z2335⟩,⟨⟨(R u26 Z440 26),Z3378,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R Z1823 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z616,Z3696,Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R (R Z1979 u55 55) u167 167),(R u60 Z2665 60)⟩,⟨⟨(R Z786 u96 96),Z3952,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u26 Z1486 26),(R Z2165 u110 110),Z2792⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u119 Z2846 119),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3976,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1535,(R u43 Z2230 43)⟩,⟨⟨(R u71 Z302 71),(R (R Z3208 u110 110) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,Z1701,(R u43 Z2388 43)⟩,⟨⟨(R Z522 u107 107),Z3446,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1170,(R Z4153 u51 51),Z1170,Z1170⟩,Z1852,Z2551⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1384 60),Z2028,Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2885 u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u90 90),Z3994,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1555,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3256,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z4086,Z1048,Z1048⟩,Z1733,Z2418⟩,⟨⟨Z557,Z3521,Z557,Z557⟩,(R u57 (R u26 Z1223 26) 57),(R Z1901 u69 69),Z2583⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u57 Z2070 57),Z2756⟩⟩,⟨⟨⟨Z163,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z163,Z163⟩,⟨Z939,Z4014,Z939,Z939⟩,Z1590,Z2317⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4106,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1794 u107 107),Z2467⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,(R u26 Z1277 26),(R u70 Z1941 70),(R u119 Z2633 119)⟩,⟨⟨Z749,Z3937,Z749,Z749⟩,Z1466,Z2126,Z2778⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3036 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),Z4034,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1656 1),Z2340⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨(R u7 Z1122 7),(R Z4134 u51 51),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨Z625,Z3749,Z625,Z625⟩,Z1365,(R u119 (R u71 Z1994 71) 119),Z2676⟩,⟨⟨(R u1 Z795 1),Z3956,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R Z2169 u110 110),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u119 Z2853 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z850 26),Z3980,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1539,Z2234⟩,⟨⟨(R u71 Z310 71),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4072,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1710,(R u43 Z2393 43)⟩,⟨⟨Z527,Z3472,Z527,Z527⟩,⟨Z1178,Z4158,Z1178,Z1178⟩,(R Z1874 u5 5),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3903,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 (R u26 Z1388 26) 60),Z2042,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,(R u119 Z2890 119),Z88,Z88⟩,⟨Z900,Z4000,Z900,Z900⟩,Z1573,Z2276⟩,⟨⟨(R u1 Z373 1),Z3293,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),(R Z4091 u96 96),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1743,(R Z2433 u107 107)⟩,⟨⟨Z563,Z3545,Z563,Z563⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2590⟩,⟨⟨(R u71 Z720 71),Z3923,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1449 u157 157),(R u57 (R u43 Z2078 43) 57),Z2760⟩⟩,⟨⟨⟨Z189,(R u121 Z2934 121),Z189,Z189⟩,⟨Z948,(R Z4019 u96 96),Z948,Z948⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z417,Z3351,Z417,Z417⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,Z2478⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R Z1952 u110 110),Z2647⟩,⟨⟨Z758,Z3942,Z758,Z758⟩,(R Z1478 u125 125),(R (R Z2141 u58 58) u170 170),Z2783⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z474,Z3412,Z474,Z474⟩,⟨(R u71 Z1139 71),Z4139,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1834,(R u121 Z2522 121)⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,Z1371,(R u71 Z2002 71),Z2683⟩,⟨⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R (R (R u43 Z2191 43) u59 59) u171 171),(R u119 Z2833 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u119 Z2857 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z860 26),Z3986,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1544,(R u60 Z2239 60)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u119 Z3242 119),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,(R Z4077 u96 96),Z1032,Z1032⟩,Z1720,Z2398⟩,⟨⟨Z538,Z3491,Z538,Z538⟩,⟨Z1187,Z4164,Z1187,Z1187⟩,Z1883,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3909,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,Z2049,Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u119 Z2894 119),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z924 u51 51),(R Z4004 u51 51),(R Z924 u51 51),(R Z924 u51 51)⟩,Z1579,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),(R (R Z3315 u96 96) u124 124),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),(R (R Z4096 u51 51) u96 96),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u43 Z1748 43),Z2439⟩,⟨⟨Z568,Z3603,Z568,Z568⟩,(R u121 Z1255 121),(R u6 Z1920 6),(R u119 Z2621 119)⟩,⟨⟨(R u71 Z727 71),(R Z3927 u51 51),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2096 121),Z2765⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2942 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4024,Z952,Z952⟩,(R (R Z1613 u64 64) u160 160),Z2331⟩,⟨⟨(R u26 Z431 26),Z3372,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1806,(R Z2484 u110 110)⟩,⟨⟨Z607,Z3668,Z607,Z607⟩,Z1339,(R u7 Z1967 7),(R u60 Z2661 60)⟩,⟨⟨Z766,Z3946,Z766,Z766⟩,(R u26 Z1482 26),Z2147,Z2787⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z4043,Z992,Z992⟩,(R u65 Z1681 65),Z2353⟩,⟨⟨(R u43 Z484 43),Z3422,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1148 71),Z4143,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1841,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z644 6),Z3816,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2013,Z2692⟩,⟨⟨(R Z814 u145 145),Z3966,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1505,(R (R (R u43 Z2196 43) u59 59) u171 171),(R u119 Z2837 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311898 ok2311898)
