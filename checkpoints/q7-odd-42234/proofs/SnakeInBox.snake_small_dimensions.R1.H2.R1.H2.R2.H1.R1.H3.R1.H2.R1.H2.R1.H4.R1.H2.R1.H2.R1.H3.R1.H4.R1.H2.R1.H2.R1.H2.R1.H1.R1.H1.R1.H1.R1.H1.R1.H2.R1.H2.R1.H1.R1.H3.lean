import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (lf 548899) (lf 8120639541) (lf 995415378645057692) (lf 3359067)) (node (lf 117108525670547) (lf 105015844126878) (lf 13355938164705535475786) (lf 12482723845)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 109963242962996)) (node (lf 90673421238059478307651620) (lf 696403) (lf 3162395) (lf 90673421238059478307651620))) (node (node (lf 565253) (lf 11584825526706189451290) (lf 6376104017) (lf 3359079)) (node (lf 120409073885339) (lf 13356277955) (lf 68726792429645) (lf 1089656)) (node (lf 1368103) (lf 129207314800843) (lf 208915598639164) (lf 16107651130)) (node (lf 4228243499) (lf 118761551593620) (lf 3309867) (lf 4228243499))) (node (node (lf 1417373) (lf 33539064504349) (lf 59930162520133) (lf 3391859)) (node (lf 14832345243) (lf 117111747322053) (lf 132507057823917) (lf 1966215)) (node (lf 128105521225897) (lf 13758980293) (lf 2105584) (lf 14228062292)) (node (lf 11215841098488869093392) (lf 121510733373595) (lf 3277117) (lf 11215841098488869093392))) (node (node (lf 1187857) (lf 139100906021021) (lf 1612349146651181094) (lf 3441021)) (node (lf 3422855203) (lf 6912860231) (lf 132507192090831) (lf 983057)) (node (lf 102816082649251) (lf 7449731143) (lf 3244301) (lf 15704342630)) (node (lf 11363446580124630417428) (lf 68725718605853) (lf 3195211) (lf 11363446580124630417428)))) (node (node (node (lf 1597573) (lf 466985) (lf 6376087631) (lf 3342685)) (node (lf 954848892909928580) (lf 175926021685296) (lf 131407411765419) (lf 14228168788)) (node (lf 88255274378863047984037892) (lf 58829174300739) (lf 679987) (lf 12080431156)) (node (lf 15906218155) (lf 680003) (lf 3522845) (lf 15906218155))) (node (node (lf 1613957) (lf 103916399583387) (lf 23623090256) (lf 3506535)) (node (lf 120409073868947) (lf 46734412128323) (lf 13429788191944442740780) (lf 1089662)) (node (lf 1324083581899038754) (lf 1053962173263995074) (lf 140754468831452) (lf 116561655005256)) (node (lf 11879702699) (lf 1777864) (lf 3244337) (lf 11879702699))) (node (node (lf 647215) (lf 4094074925) (lf 1603336999258325028) (lf 3375481)) (node (lf 14832607389) (lf 7822338331541218279556) (lf 139104127590573) (lf 11275477032)) (node (lf 1400875) (lf 14832738501) (lf 3219847) (lf 14630568026)) (node (lf 132503030833321) (lf 999920078253801626) (lf 3375425) (lf 132503030833321))) (node (node (lf 1187977) (lf 1135011022429913260) (lf 132506789388489) (lf 3359103)) (node (lf 3422904355) (lf 1646665) (lf 131957436039342) (lf 1187966)) (node (lf 837765199746654370) (lf 14966972619) (lf 3162383) (lf 1032294)) (node (lf 846777897163456660) (lf 8389369933) (lf 3211601) (lf 846777897163456660)))) (node (node (node (lf 1335443) (lf 12416622761) (lf 8523604047) (lf 3440993)) (node (lf 155035032059931) (lf 4765294659) (lf 129758144315562) (lf 15301910628)) (node (lf 125906229436579) (lf 12175328513094859710530) (lf 25233924152) (lf 138550545711156)) (node (lf 15906218149) (lf 1531274456545771588) (lf 3309861) (lf 15906218149))) (node (node (lf 4899282953) (lf 103366643761306) (lf 6778806339) (lf 3195245)) (node (lf 4093878299) (lf 97926090784102505085681668) (lf 132507057873069) (lf 12080701492)) (node (lf 11745419427) (lf 7315497035) (lf 139104060407996) (lf 13422755912)) (node (lf 16040452267) (lf 50033349713947) (lf 3375413) (lf 16040452267))) (node (node (lf 1695889) (lf 8389107741) (lf 130307497435301) (lf 3473785)) (node (lf 14966579355) (lf 8412670172896167501956) (lf 61030076833871) (lf 14630920282)) (node (lf 10994520702001000833058) (lf 1695823) (lf 3416479) (lf 138553095848026)) (node (lf 3959840803) (lf 6241869909) (lf 3547567) (lf 3959840803))) (node (node (lf 10403094675) (lf 1564735) (lf 131957033566408) (lf 3473791)) (node (lf 11476983971) (lf 1477224663142154248) (lf 132507192074417) (lf 125355600674856)) (node (lf 3288703019) (lf 8781650092566125297862) (lf 3293455) (lf 15704506474)) (node (lf 103366241058964) (lf 105181121517887267174711324) (lf 3424597) (lf 103366241058964)))) (node (node (node (lf 1089541) (lf 33539064422427) (lf 8523604047) (lf 3391845)) (node (lf 102815008792731) (lf 5033746499) (lf 59930565189709) (lf 15704563818)) (node (lf 125906229502117) (lf 120410282221763) (lf 2072701) (lf 119859250413626)) (node (lf 3288719399) (lf 119311307415701) (lf 3457321) (lf 3288719399))) (node (node (lf 1417361) (lf 4094124077) (lf 6913024035) (lf 3309935)) (node (lf 6241624093) (lf 125907571876035) (lf 139104127639757) (lf 14630838362)) (node (lf 26940786647049) (lf 6241755205) (lf 210015244501054) (lf 125358553464916)) (node (lf 8781505959783715651750) (lf 12765561280206010400794) (lf 3391803) (lf 8781505959783715651750))) (node (node (lf 1433759) (lf 103916399665325) (lf 129757741613220) (lf 3219847)) (node (lf 10805805200) (lf 5302198343) (lf 69826438291535) (lf 1187942)) (node (lf 129204361732267) (lf 7449747535) (lf 3547567) (lf 16107995236)) (node (lf 33538661834789) (lf 51133398294605) (lf 3227975) (lf 33538661834789))) (node (node (lf 5704491029) (lf 69823216705583) (lf 1925227) (lf 1187845)) (node (lf 55528088969251) (lf 128107132035269) (lf 141303419314353) (lf 11275272232)) (node (lf 7315267629) (lf 12396576851988690042896) (lf 3424537) (lf 16912449656)) (node (lf 12752191654) (lf 139103053766861) (lf 3359063) (lf 12752191654))))) (node (node (node (node (lf 141841429446660) (lf 3825639465) (lf 1135028616360984732) (lf 3391835)) (node (lf 117110136283283) (lf 4228358201) (lf 13355938164705535475754) (lf 12483338298)) (node (lf 55528894308389) (lf 8560262142083443753096) (lf 9445818464107209818288) (lf 116560312827956)) (node (lf 11879686315) (lf 6107603027) (lf 3195163) (lf 11879686315))) (node (node (lf 1122437) (lf 11584834533905444192282) (lf 193520355475536) (lf 3408231)) (node (lf 102815008776339) (lf 13624713411) (lf 68726792429613) (lf 16912449541)) (node (lf 56627600613411) (lf 129207314768067) (lf 1711436585126035516) (lf 12483231802)) (node (lf 4228243495) (lf 120960574849172) (lf 3457325) (lf 4228243495))) (node (node (lf 1679517) (lf 68723570860085) (lf 59930162520101) (lf 3424627)) (node (lf 10805813397) (lf 125907840344261) (lf 139104396091597) (lf 1106040)) (node (lf 6789194545579406164104) (lf 14832738507) (lf 3162371) (lf 138552693194836)) (node (lf 97318524526761) (lf 122610245001371) (lf 3277119) (lf 97318524526761))) (node (node (lf 139273) (lf 139100905971885) (lf 1612345298024710182) (lf 3473789)) (node (lf 6644080675) (lf 12027736546106405347394) (lf 132507192090799) (lf 1187960)) (node (lf 129204361715875) (lf 7449862223) (lf 3260685) (lf 1966182)) (node (lf 11363464596172608667668) (lf 6241820749) (lf 3244363) (lf 11363464596172608667668)))) (node (node (node (lf 1204359) (lf 8120639529) (lf 8523604059) (lf 3318163)) (node (lf 153935386148872) (lf 175926021652528) (lf 130857723322570) (lf 14630469637)) (node (lf 99517145063587) (lf 58829979639883) (lf 203416228479026) (lf 128654940913716)) (node (lf 11879686309) (lf 6107586627) (lf 3359011) (lf 11879686309))) (node (node (lf 1122439) (lf 105015911211163) (lf 23623073872) (lf 3391851)) (node (lf 837756402579759250) (lf 55531042021443) (lf 132507057873125) (lf 1105937)) (node (lf 96218610196643) (lf 1679437) (lf 140754468831420) (lf 125357748158536)) (node (lf 11879702695) (lf 1794139) (lf 3309873) (lf 11879702695))) (node (node (lf 148439304618000) (lf 4094074909) (lf 13134568224772871192612) (lf 3408249)) (node (lf 8117414157133615939732) (lf 8412634141899923931268) (lf 8855504637150434525356) (lf 13422362641)) (node (lf 58827831877675) (lf 15906480325) (lf 3227907) (lf 128657491050586)) (node (lf 797232803100295312) (lf 120960977551514) (lf 3408193) (lf 797232803100295312))) (node (node (lf 1319057) (lf 1135011022429913244) (lf 132506789388457) (lf 3383707)) (node (lf 87650737709102135901454371) (lf 44535120453701) (lf 131407344681134) (lf 98967321215016)) (node (lf 1053937981860438178) (lf 16040714443) (lf 3211535) (lf 16108044394)) (node (lf 103366442524836) (lf 8389369885) (lf 3342673) (lf 103366442524836)))) (node (node (node (lf 1597587) (lf 12416614568) (lf 6376087631) (lf 3490145)) (node (lf 155037179543579) (lf 5033730115) (lf 130857655943338) (lf 835589)) (node (lf 99517413531813) (lf 12175328519692063703115) (lf 25233924152) (lf 12080627764)) (node (lf 15906349229) (lf 1531274456545771540) (lf 3211559) (lf 15906349229))) (node (node (lf 900799099506311300) (lf 104466155389082) (lf 6778806307) (lf 3309933)) (node (lf 6241361947) (lf 97926681079912863791333380) (lf 139104127639781) (lf 12483354682)) (node (lf 783718705347707014) (lf 5436448837) (lf 69826438225983) (lf 138551887888456)) (node (lf 12819226791) (lf 12765570287955625001034) (lf 3391797) (lf 12819226791))) (node (node (lf 1302663) (lf 68723570810925) (lf 129757943210180) (lf 3506553)) (node (lf 14966841503) (lf 1630279) (lf 61030076833839) (lf 15301640209)) (node (lf 10994736874783114616866) (lf 5436465227) (lf 3449251) (lf 14630764634)) (node (lf 1378133375302656034) (lf 6241869901) (lf 3391811) (lf 1378133375302656034))) (node (node (lf 10335977619) (lf 4228341807) (lf 131957033566376) (lf 3506559)) (node (lf 93469629776035) (lf 1477224663142137864) (lf 141303419347177) (lf 11275124776)) (node (lf 7315234859) (lf 1712209) (lf 3326223) (lf 1966200)) (node (lf 1564857) (lf 121510733455565) (lf 3473749) (lf 1564857)))) (node (node (node (lf 73733) (lf 34638576115739) (lf 14967062734) (lf 3424613)) (node (lf 120407194837147) (lf 5570617411) (lf 59930565189677) (lf 1966085)) (node (lf 6641602578041397330052) (lf 129206375243971) (lf 68726792364093) (lf 125356808634426)) (node (lf 4228259887) (lf 121510330671253) (lf 3162411) (lf 4228259887))) (node (node (lf 1679505) (lf 4094124061) (lf 7181459523) (lf 3342703)) (node (lf 10478164998020038606868) (lf 117111747289283) (lf 139104127639725) (lf 15301927012)) (node (lf 10920724719606218145828) (lf 7315497029) (lf 1720444884026638398) (lf 14227914836)) (node (lf 1450033) (lf 12765570287405265141786) (lf 3440955) (lf 1450033))) (node (node (lf 1695903) (lf 103916399665309) (lf 1062977070777794724) (lf 3375485)) (node (lf 1335331) (lf 56630151028807) (lf 69826438291503) (lf 15704342545)) (node (lf 102815948431523) (lf 6375989323) (lf 3383707) (lf 15301804132)) (node (lf 29140480991253) (lf 68725718605909) (lf 3457353) (lf 29140480991253))) (node (node (lf 5704687637) (lf 1432213954964701230) (lf 61030211084363) (lf 1089553)) (node (lf 29140078338083) (lf 128107668906181) (lf 141303419117745) (lf 138549740404776)) (node (lf 4094009381) (lf 132505178595529) (lf 3473689) (lf 1032312)) (node (lf 1515577) (lf 139103053766813) (lf 3408215) (lf 1515577))))) (node (node (node (node (lf 1204357) (lf 66524279119913) (lf 1826911) (lf 3490139)) (node (lf 117110136348821) (lf 1441185969646010416) (lf 13355929156955920744490) (lf 13422862408)) (node (lf 55528894341157) (lf 1663051) (lf 811091) (lf 119858847760436)) (node (lf 11611234469) (lf 5704933443) (lf 3244315) (lf 11611234469))) (node (node (lf 1220741) (lf 105016045559979) (lf 23623090268) (lf 3424615)) (node (lf 120407194820755) (lf 111063963566275) (lf 13429720636300764741676) (lf 16912523388)) (node (lf 56628003282983) (lf 981897982156300482) (lf 141304224653533) (lf 138550948364346)) (node (lf 7449468967) (lf 188022797254726) (lf 3178801) (lf 7449468967))) (node (node (lf 1679533) (lf 68723570860077) (lf 1603340847750594628) (lf 3506547)) (node (lf 12684861589) (lf 125908377215173) (lf 139104396091565) (lf 16912539772)) (node (lf 8560118009301034123428) (lf 15906480331) (lf 3187075) (lf 14228111444)) (node (lf 132503030849709) (lf 122060556427466) (lf 3309887) (lf 132503030849709))) (node (node (lf 401425) (lf 139100905971869) (lf 1612349146650951718) (lf 3506557)) (node (lf 2886000675) (lf 109964519030918) (lf 131957436268750) (lf 16912621692)) (node (lf 129205167055019) (lf 14027448523) (lf 3293453) (lf 983142)) (node (lf 103916265447573) (lf 8389369941) (lf 3342667) (lf 103916265447573)))) (node (node (node (lf 1335431) (lf 991289) (lf 778319) (lf 3375457)) (node (lf 1269787) (lf 175925887434800) (lf 130857723322538) (lf 14630821978)) (node (lf 125905424130211) (lf 58829979607107) (lf 3080313) (lf 16107601972)) (node (lf 12685025453) (lf 1744981) (lf 3178789) (lf 12685025453))) (node (node (lf 1368199) (lf 104466222637226) (lf 6913040483) (lf 3457387)) (node (lf 1286173) (lf 55531042054213) (lf 139104396091627) (lf 1187975)) (node (lf 11342766243) (lf 5436448843) (lf 140754468700348) (lf 13422608456)) (node (lf 12819243183) (lf 52233044189259) (lf 3162419) (lf 12819243183))) (node (node (lf 1302673) (lf 8389107765) (lf 1603340847750348836) (lf 3424633)) (node (lf 12819112095) (lf 8412670170696942895236) (lf 1957999) (lf 13422960712)) (node (lf 58827831894059) (lf 15906611405) (lf 3326211) (lf 16107913306)) (node (lf 3959857203) (lf 122060489179290) (lf 3440961) (lf 3959857203))) (node (node (lf 1450129) (lf 1135011022429847708) (lf 128108474212521) (lf 3408255)) (node (lf 11208532131) (lf 1477224663142154308) (lf 141303419363565) (lf 102265856147496)) (node (lf 1053944579064422562) (lf 14966972615) (lf 3244303) (lf 15704457322)) (node (lf 103366442524820) (lf 68725718556749) (lf 3375445) (lf 103366442524820)))) (node (node (node (lf 1597603) (lf 1531963) (lf 8523604059) (lf 3514795)) (node (lf 155037179789339) (lf 5570601027) (lf 1941613) (lf 1089638)) (node (lf 125905692598437) (lf 120410416455883) (lf 25233924152) (lf 109963645616186)) (node (lf 8707709976289488486564) (lf 1531270608053633044) (lf 3227943) (lf 8707709976289488486564))) (node (node (lf 630813) (lf 1548349) (lf 7181492323) (lf 3342701)) (node (lf 4093878293) (lf 112713432342723) (lf 130307900350669) (lf 13422878792)) (node (lf 1384489) (lf 6241787981) (lf 210015244632158) (lf 13422805064)) (node (lf 16040452263) (lf 12765570287955625000986) (lf 3424565) (lf 16040452263))) (node (node (lf 1433735) (lf 68723570810909) (lf 129757943210148) (lf 3539321)) (node (lf 999903581619609754) (lf 4899528771) (lf 69826438324303) (lf 15302008932)) (node (lf 10994736881380318609451) (lf 5436465223) (lf 3482023) (lf 15301656676)) (node (lf 1482805) (lf 8389369947) (lf 3178821) (lf 1482805))) (node (node (lf 1220629) (lf 8523341883) (lf 128108407095464) (lf 3539327)) (node (lf 1351717) (lf 128106595147973) (lf 141303419347153) (lf 128654135607336)) (node (lf 3288703013) (lf 5436465225) (lf 3227925) (lf 16913399932)) (node (lf 1515687) (lf 139103053766869) (lf 3490133) (lf 1515687)))) (node (node (node (lf 172037) (lf 11584834534455804051498) (lf 14967062686) (lf 3457381)) (node (lf 102814874558611) (lf 6644359235) (lf 68726792478797) (lf 1966213)) (node (lf 8412490009117514285188) (lf 129207314784459) (lf 208915598770268) (lf 12483084346)) (node (lf 7449485359) (lf 120960776315076) (lf 3195179) (lf 7449485359))) (node (node (lf 1286277) (lf 8389107771) (lf 7181459491) (lf 3482023)) (node (lf 10537361557) (lf 125907840311491) (lf 139104396091621) (lf 1106022)) (node (lf 128104447402149) (lf 7315628109) (lf 1720444884026638398) (lf 128657088397396)) (node (lf 3288719401) (lf 122610379350219) (lf 3522875) (lf 3288719401))) (node (node (lf 1695919) (lf 139100906021045) (lf 61029808136231) (lf 3391869)) (node (lf 2617548835) (lf 6912811079) (lf 13503516619794991923246) (lf 15704662122)) (node (lf 129204227498147) (lf 7449731147) (lf 3178765) (lf 138553766936676)) (node (lf 11363464596172608782372) (lf 51133398294557) (lf 3490121) (lf 11363464596172608782372))) (node (node (lf 46732801187861) (lf 12819325103) (lf 61030211084331) (lf 11275378728)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 9445818464107210014928) (lf 11275321384)) (node (lf 7315234853) (lf 132505178579145) (lf 3490073) (lf 16912466044)) (node (lf 3825639465) (lf 139103053717709) (lf 3424599) (lf 3825639465))))) (node (node (node (node (lf 1335429) (lf 8120639541) (lf 778331) (lf 3277149)) (node (lf 810733704834072708) (lf 175926021685304) (lf 13355938164155175485482) (lf 14227767301)) (node (lf 88253503491431971867082756) (lf 58829979623499) (lf 811059) (lf 125356405981236)) (node (lf 12684992683) (lf 745555) (lf 3277083) (lf 12684992683))) (node (node (lf 1351813) (lf 105016045559963) (lf 193520355475536) (lf 3457383)) (node (lf 120409073901723) (lf 1613893) (lf 13429788191944845393964) (lf 1032197)) (node (lf 56628003266595) (lf 1053955576194228418) (lf 141304224522429) (lf 12483280954)) (node (lf 7449600047) (lf 1777876) (lf 3211569) (lf 7449600047))) (node (node (lf 918828892453732484) (lf 68723570860061) (lf 1603340847750594596) (lf 3252619)) (node (lf 14832345237) (lf 125908377247941) (lf 139104127590605) (lf 1106046)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 3195139) (lf 125358956118106)) (node (lf 132503030849705) (lf 122060556427418) (lf 3350935) (lf 132503030849705))) (node (node (lf 663569) (lf 851282596235411612) (lf 13208364209366475784230) (lf 3539325)) (node (lf 3422871587) (lf 113263053914246) (lf 131957436268718) (lf 1032209)) (node (lf 129205167022243) (lf 14966989007) (lf 3326221) (lf 16912449638)) (node (lf 103915996881045) (lf 6241820701) (lf 3178833) (lf 103915996881045)))) (node (node (node (lf 1597575) (lf 8120639529) (lf 1040479) (lf 3408225)) (node (lf 50031738724379) (lf 1597507) (lf 1071986469458493610) (lf 15301640197)) (node (lf 99517413499043) (lf 12175256455500821782594) (lf 25233924152) (lf 12080578612)) (node (lf 12684992677) (lf 46734814781461) (lf 3227941) (lf 12684992677))) (node (node (lf 1630343) (lf 104466222637210) (lf 7181475939) (lf 3178861)) (node (lf 1946378261) (lf 55531042086981) (lf 132507057873101) (lf 11275395112)) (node (lf 11745435815) (lf 5167996997) (lf 1153060608667254972) (lf 128656283091016)) (node (lf 12819226795) (lf 51133398212635) (lf 3309875) (lf 12819226795))) (node (node (lf 1433745) (lf 8389107757) (lf 128108474179749) (lf 3449251)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 69826438324327) (lf 14228267092)) (node (lf 58827831861283) (lf 8707854109071898132676) (lf 3350935) (lf 14630715482)) (node (lf 3557187619) (lf 1810525) (lf 3522881) (lf 3557187619))) (node (node (lf 1712273) (lf 1135011022027194524) (lf 132506789159081) (lf 3441023)) (node (lf 11476967587) (lf 1477220814650114056) (lf 141303419363561) (lf 116559507521576)) (node (lf 1417261) (lf 16040845519) (lf 3260687) (lf 138554169589866)) (node (lf 101167217803412) (lf 68725718556701) (lf 3391829) (lf 101167217803412)))) (node (node (node (lf 873787397950718084) (lf 33539064487963) (lf 69825364451407) (lf 3375461)) (node (lf 87421711769747) (lf 6644342851) (lf 68726792478821) (lf 15704342533)) (node (lf 125906229469349) (lf 129206509478091) (lf 25233924152) (lf 116560715481146)) (node (lf 3288719403) (lf 1531274456545656852) (lf 3309863) (lf 3288719403))) (node (node (lf 9887797121271134814212) (lf 4094124085) (lf 6913024067) (lf 3285391)) (node (lf 6241361941) (lf 117111478853827) (lf 130307900350637) (lf 14228185172)) (node (lf 26940786663433) (lf 7315529805) (lf 210015244632126) (lf 119860995244116)) (node (lf 16040583343) (lf 12765570287955624935450) (lf 3506485) (lf 16040583343))) (node (node (lf 1695879) (lf 95509714816837451367415836) (lf 127558718357668) (lf 3187075)) (node (lf 10805821584) (lf 56629748359235) (lf 69826438324271) (lf 835601)) (node (lf 102816082665643) (lf 6376005711) (lf 3514795) (lf 128658162139236)) (node (lf 31339638579237) (lf 6241869853) (lf 3227973) (lf 31339638579237))) (node (node (lf 3557007381) (lf 8523341871) (lf 131957033337000) (lf 1105925)) (node (lf 29139809902627) (lf 119311039013061) (lf 141303419314385) (lf 16107503656)) (node (lf 4094042157) (lf 5436448841) (lf 3375385) (lf 1966206)) (node (lf 1564839) (lf 121510733455517) (lf 3539285) (lf 1564839)))) (node (node (node (lf 303109) (lf 11584834534455804051482) (lf 14966964382) (lf 3506533)) (node (lf 120407060603027) (lf 97322144410151951708749891) (lf 68726792478765) (lf 983045)) (node (lf 8412526037914533249156) (lf 129206509461699) (lf 208915598770236) (lf 128655343566906)) (node (lf 3154468903) (lf 120960776315028) (lf 3244331) (lf 3154468903))) (node (node (lf 1417349) (lf 33539064504365) (lf 1876069) (lf 3359091)) (node (lf 12684861595) (lf 125908377182403) (lf 132507057823949) (lf 15704580202)) (node (lf 128104984289447) (lf 14027432139) (lf 2105596) (lf 16107864148)) (node (lf 3288703017) (lf 122610379350171) (lf 3178813) (lf 3288703017))) (node (node (lf 927837191354318982) (lf 139100906021037) (lf 1612349146651181126) (lf 3416479)) (node (lf 2885984291) (lf 6912794691) (lf 13503584176538449985582) (lf 1966225)) (node (lf 129205167038635) (lf 6375989319) (lf 3195149) (lf 15301853284)) (node (lf 11363464596172608782356) (lf 68725718605901) (lf 3162443) (lf 11363464596172608782356))) (node (node (lf 10182981059645553156100) (lf 12819325087) (lf 59930564976683) (lf 12080685108)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 9445818464107210014896) (lf 102266661453876)) (node (lf 7315365933) (lf 941365585509941392) (lf 3522841) (lf 7315365933)) (node (lf 466997) (lf 139103053717661) (lf 3473751) (lf 466997))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207e260881e8997010c02084ca920f18441f58424920b0ffc1fe804692071034214835507492406021804504cd23fe28787d908c523f611e871e8c83190428548fb821a1152407c02d101d23e60c6826691ef10b4217876091eb0a8c193483388be20cc22248f3804a03142be48af8a1622bc1d248f1804a00a41d148d5881e22aa2fcc6d911aa0fd437183cf074e17e2477c1cd03b917ce1c885f3089117e636786e90702103c28688430c920a9c33588cd0bf11e2620784248aa3154432e461b8f12186a466c06f00d20b4c16e88cc91db01ec33285f5112517c632785f107211ab632785f08bff193c30d45798c9e15e2181c7b10bfd0b9e03780690d5a01441808303056e0b9a475c7dd0a69235637188d50da123a6459853491cf21942cc48e5870e21b2326c64f0c9a221a421c50d10860e42471c4690c51238620588b691bf183421248dd84ea14da46dc2dd103523660e681de8adb15b402548d785ba189e1d285ff0c7a189c22f48d5879e1434469c64d0c9e184442346c988d61b22468c8d30c9e184446848d38c9a1432468c40b0849233e40884248c27185430948cd85fa1b32465c8650a4123260f880f5088d230e4618424918f08d429048c584861482461c8370c191f963f28512918320fc29048bf907e14d245ec7ff0cc122ee212852111731f8c30748b7909614d245ac07b03c122ce33786258c9e1892458c07b10d321a428948af8bf6197c32047a987020b7415683a50f520e42456c3cf11570834454c5110aa710942a9864c907320e444948a78206078a452c1030fa1228e03d88930bdf17bc2a8c5511143183c212489f9126187630e85ee913b0f9428e489b87020e4244cc4cd0a6915a613885388a8b15142b4804a8f0b142c3c285128c33144432585510c32111a44bc42f088d225613a87e091270e041c9489184ea0a1a447c7b303c52236217884d909a111a2e7c675050e15662ac85ce9117133c22f47878f0e186a444c4cf08c1221e1078516910b0f3c1d148838712150a440c405078921fe24b851e90fb10bc24c82af08891e763ce804a90f7121c2418331061d21e603b81de8fd701ec3f5459385ba118a2a4c1290b26151e2a4854690ef08040e6823703b921d620785348abb157401b4873870221c603d839290df0ab4222486d85ba0e92435c4970a3921a632985f50725219e126852090cb19742a888638c961432430c04b09ba15c4305863884d70a8c1a082ce84d309ac020826890bf14b429583ff0af92176216876490b70d14192485986920b2242bc349059d215610188538062022a428c40b0e9d1e8e1fd87a2909f0804289484d8f6a1432425c66f10931ff428645db8c7a176a423c407084921160ce828a90871f7c32545dd8bba117a2adc55b0bf317e41d248418a3a20fe3ed865a8cd3156c3348816907b103c40b883b8f860e922fec64f0bf920e63d483a4906f19ac2fc48358f4e14d2419c6210c2d200e34988030d1d170e2b786370b8520c608b882f88d61152416c43510570b7422f4807822e11ac25584548ae70d5c403454f8096153c2b948298aa210b430c8448904f090c10f480d901a0e5a412c5ef0cbe183a411c5090729208626c8534903f12fc023481d8fb6185a2abc5570d3d200e010801f0fa118a616284528afb130c4014557803a006c106808b0afa155c32985128bbb1774314481b885a117a40cc42d08c5205e2078538902b1094409c53510231f6c306480f8366017a406c5f10856154e2a986108f4f1e9c334480b8b66172a404c4110852201e1ac85348b67197c2d948058cbe1862401c4c5008d200630a857c88cf133c23347ff8a1e1ff62a9864c8b03195c2c047fb8c9a193c2e647f98a720d8c29b45838cb2160a3fbc40f0a221f7429c47f5874a0d8429a47f38ab619a429c47f184ba08ba3f7c021003a1faa3f6c4350ca21ec423047eb87020e522ccc23d0a4115562aa85988fd30aec1ce47e78992011a3f2c5210c961f8e32f865c8fc3102c29c461d8aa2192c28845f58aae17d22f9c61d0c7a17ca3efc65f0bdd1f7632487db8cd619a23ebc42d0fad1f6631086488faf008400f84490f6a144a3eac3d50a411f4e16d845e8fa310b422447cd8f9a19a22cac6470b291f3e00f801d039a07823e6c55b0f97192428947c98ca6177617785570bb91f1e259852a8f8b0b841d2836308bd1f0e2fe864f0cdd176632385d888270e1c20982e107491ece28987b30b651f06170843509a2117a3dfc1cd04860772310c66b0c411ef61a480468f770ab422445df885a111a1a2c3430689065e0cb815085670a4c197830f0566177c32b85d48f73115c22a834b0982011a3dbc42f090d0d161a285288f6b18643d9c65f0c951ec631e86268f1b1e3400147af81520f1a3d6c2d306e11eae2aa861c8f531e9c2fc479581fa1e522a3c54700051e9e2ad85ec8f4b01ec0ef4795800604143ca47a387f2011a3d0c26109711e7e246849303260d14023479d8ad61e6e01b85490abd150e2a2854300051e6619184908f2f000c3cac0370a86195c2ae44bb897615a23c9c3a50f2317e42ad86490a1912ee32b85e6897312ec25c80468f1f093428f478d8096151c32c856a8f1715ac02547898a3a1e1e2a986608f0b18fc33586488f070a8c2454781841a14423bfc02500e202f4055804d008d) (ReplayFast.packedGroup 6 0x23c41ce839f078e0f1403a80bd00e202ac151834103be016c0268235064e12e429849a3896614c24d0c4b308b109060e6824110f125de0e6897688cb19443d8846492b308144ac499f848a147c0b9821c933b128c321499b84ea266219fc33f01b1266611e828690a3144432587e30b311ece330865b0ffa1f6c28888510a710a7645e88c4853722f4462891d079e0fa43d982430e8a258c3af81cd0dce1a9c0ef807507460a9c16285110e6a192c32885db131200c4177829d053616e24cbc0b7132b1ecc0ef4993801a18024c8c00d0c790dde1f48376931f133c3b2498d86ea10a24c5c0e504411b2e162845a85e70bcc365498991de08fc07b879692b31ecc4ac47f588321fd241dc4191076208249dc93b0cc125ee208897a930f15741558542930b14b429584c90f4524c6498850c93070d841d24431886610c42a34981870a151a4bbc23712ed25fe0ce81a5027525f6288864b0fbe0aa214bc2970b710aa62a2856d0f1615744ad854b070a0aa41c8497b8ae6108a4bcc40f0d7925de03d892d1016077a4bac15d091925ce1f3807d112525c61c0857092df01f40ef496d801e002c016496b89060cc42434969812608824b3c4b708b1259601882f292c7040c3d988ee8fff1afc3ff4609806e18241f84961897214aa4afc36911e9257626b85368b17162c33a495b87ce0f8c3cd4959840a08fe0e6823e871f0784282838f0891255e1c2854292ab129c01b863492a71b5c3ce4951871616e24a7c4cf11d723ac287494d87a60dde1bb8422847f08fc07fc0ff03b9216e259885b120a14a242dc4c90a56063c0c38459091a124415f836b10b5252e35e864d8c9a19ba2adc55b0c91252603d83d10725251e2ac8674928b10d446b4943886a133c2dc89418cda14d2499c71312661c3a49fc2c50e6924f6337893b8ffa213a49cc5b910c524de11b892c84f309e43ce4935840a143a499c6bf0a1e09d4498c6690c9106060808239037e052c0c048578b72215a497c275046e23fe40b86750ab224b2458c0670851222609281230f191b46368800f001600342e946c18d8202422c2c1cf0a9616120c0c49b0301216624d864290af19b435e479f8b7219b2375c3e30d8f0abc1c846c586221b0e2a585e28d83160c3c546bf8416080437546bd84ea14e235dc40f080e1d4a35cc1670f3d0bde17b82fb0a011ade40f80470d6b0b1c22c46b3836206d407946b182ce248c246436d9246122a0c4c05d06d2124c0c48168854b0db41b482a48d5f10d444446998d321aae3b884970ebd1a9606880aa8d331dc4341875e8d1b23dc24b84448d0710bc22246778ed6125c3ac441d804e00940f7441b883a016c20d466b80ae014c20f465f89de13cc24546598306123232bc3d50ba5193e008864e8c8b03bc322464f810607bc0f6818f0239062624581890925191e104828c8c8b061408d46438202177a00bc69d002d190634486428c7f1a94320463d8d4218fa31bc6a90c7918c634c86368c2b1a14318460b8cfe1852302c6950c15180e34886048c0319f430145e18d0618022e9c68d0bc1171e33d85d280bf00642e3402b804600aa007c00f00bd0036006805e8017002c02f40178d82005a321c6b7002d190636280168c7f1b0c00b463d8d8e005a31bc6bf002d18c635a80168c2b1ac400b460b8d7a005a302c6bb002d180e35780168c031acc00b45e18d72005a2e9c6ab002d015602a801680a7014c00b402d805a005a2e3c677002d015e02b8016806f171c01b40038b8e000a025c60b0095158e31b85628a9b18dc2a6454b8c8e152a2c7c6470b1d15d632385748ba3196431845bd8cb217822cec6590b39074e32b81d28b37195c2cd45718c9e15c22dcc65f0c810a7e32f829e8b5f197c30145ad8cbe16e22b7c66b0add03ae33580ea8b4719ac30040bb8ba202ea2c5c5d10b7915fe2e8857e8b13185430241818c7a0602285c6450a1515c6321850a8adf18fc285429f8ba60a7a0e9c5ad03a5159e2d781d28303168c0c040eb8b1603aa05dc5890175012e2b8804a8ac715bc02540378ace00da2b0c561006d15362b1803680071534001454b8a96000a419c42d1065119e10388b086ff10b447f4379886a119a0e0c065038101fe00e807e820f007c0834109803e0422159c02105650ac601082b085cb019c1bc42cd805221620e5c02910ad00be01782e4832f00a416640d980de0dfa043c025010d0226012808881af01b40e5406b80d6035a019c06b01b100ae015803282e305c40cb42c980520b22099c02d02650b3e01482ce859700a416542d180520b4208ec0270239047e013811e8237009c08d48f5868223d2135c02904d524b60ff828692570c84248462d8c7a18b232ec65d0a21246e3ed85348b6b193c2da462b870e20ea2b5c65f0c55157e48e84d5009615ac32c855f1236127c24e803692530b0c22d4927896a122c1a084528cbb1974325492581a208ba491c4af0962011a490c15f0459247e0c4816a923b0fac12a85209237147c28e825504a60fa401b4565806e182c2b24919882a0e1c1d245c38b86012a2ebc6470bad03c6078822c922f0f5428e4915879e109232ec65f0cba147a489c18504592446267853489770de425d804a921f059c11642fd85a60dcc17e490d829208ca485c2c308a5242633785348f3f08cc11680bf0f3d)) (q (ReplayFast.packedGroup 6 0xfc0f04027849204140f140238012001c002863d0a1a192441b80270ba6008c342822585ba00a61c384070749008e0028009000e009c2e980250c7a143432986130c9220dc0148023070e101c1d2842905a60dcc17f846f002d009e0048007000a00f4012863d0a1a192c3f182110c16281c51d863e804b002400380050c021a843488029004600941c683810c7a143432886490ca6176c41b8613074e089430a8027074a0bf42144027881e1aa2012c0050012001c320863d0a1a192c32986550fc6184c2ac823f0ba6281c31f8009000e001431e8601007a28dc33d8025004e084c478842b03e222ac2cc8357046a103c3238287037a170c13d423f8012001c002863d00520094442422585ba0ab44d8403f84961a84348867b00320cec155803f0ab907a612a807703c5051e2678536807f00640e78542807b00240038005002e00fc01e8147083a099c0f44147828e07a651e8689146e002400380050c7a144432488370c961f8c3ef83810c0a1aa4013802503d2182c11f80290046287c20788730c7e0e9443683cf05a61854296853109ea0bfa0a3c23f0012001c002863d147a1a2451b803f007a00a40118027083a1444354860504de192c32483810fbe20dc34e84cd099e18c4256848d044a05943dd840f074a21b4169861503f20bfc09984fb028d1eee0038005001210743058a3d0d1214a41e788728d3b28dc0048007000a18f433fc5110cfb19243ed8874847f0094013867f146e002400380050c7a145c32585b3100a1a843488a3d0d121a7411f867d08de1a1430282ad085a11143dd817d01fa01ec2d987df0cf600641ca83970a12255c19e896f0ab908fe35086910cf600240038019000a040c30287d1055e0aac11f81cf0a9601ec0f182490496158211fc6a1047d23b61f288ed10cd28f60048005000e18f420e860b0052009451e863f140e174c442c407110a22aa51eca370a26192c3f18a3b91e2219a51cc3e5113528de0038005001207ec20e81ff0c1519fe0f7867e946b0f14500c36f09151a8650086a094131f8c2e54a018012001c00280170012001c0028a090c0228040148025004e116424a84bd0c7e143c32587e30a3e1e3c11a81f10cfd28060fd8205140128260038005001228d43058201141128d60128027145b08440f74a09801200140038025004e28b411a81f10c16093431f8017097a2822516c009000a001c51684951412005a2a4c549145f068c5174a338cf600643cb4a3181ce03740ee4a2f83320a12516c009000a001c00b8009000e001450484bd0cba18fa515c42b06ae0b92514c25d03e1289e1ed8520944b0e0c1ed839281ff092407f417582ea0a12511c235045d28861258a10943f0f944334a1d82ca08ca50dc58f021128661af845e942f1f8c4334a15849a0a12509c16b046125be125896e9423144c3fdc7fb050d283e0ef85b50cc2219a506c4d50a89282e19c851c941300a4013846b08b5281e014802507ea0e8a502c40b0a720ed4138808d045d17062a685c094070a4c1874a01883a19fa4ffc28713fb02e405a889293f704144fcc24903b927de0b2848c91e300240038005079e0f94478864088831f8c28e87df0b7211041c849f5870e0eca30cc205020610bc30c423f847e1a424f9c1030c3116364ab858d020d27c6330851e93df12b424549ed9112118a4c3c2af130d225e1b483ca8a47128c1278522896f041444b44b5896e12d402343038606118a4f5c2df05c21e324f4c26304ca011a3dec52b0a52098c13287bc93cf097c1308905008e0d2c29449e5845e061c119419f833e03940a8491f845e08c40d7891e93c7045c22a49e1849a07f408189df8bfe16d422389dd8a0e07724edc32f0561276621981cf0ae1275e12984a30a3d275621981cf0b71274e3cd89d186be1e2a20bc41710410bce153839c80c7019c03182f2939f105c29a4419883220824e6c3830769272e03d8994939307fc3df40e381c604222ddc5bb0cde087423e8536938f196c2d183b28ab70e042ad450b8bea142a3d2c1ff0f490bd617a82a105951f9e26387e6938b10d42dc49c3806e17aa4dfc6bf0a1d269633a899b8ab2258a4c4c2dd12cb117c28283a492c708244cd424787d6091c29043778c22241c1bb855c92b305f428f493f893e147a49ac209051524ce1518341059522d6207894a853b080c499429b93520e8a101c92f04061bf43bd8205053a0a6a11fc1031169080e11f892f040518261c1839084071bf43bd8745126a192c2d981cd046e080a11fc92f0dfa1dec102877d046e258c3af850f0c9616cc11f8237039a1bf43bd820503be01d410a84050d760fd449f89a4847f24bc37e823f0ef50b5616a89be866b02dc212423f840a08dc4b1875f0dce1a9c0e6884f1156256432586510c92194c32a85b30bb620dc309855903be0904214828700ea0cd41398609131208fc1c589030f1524fe4da83a28c130f3c1c686e70d4e182419c83350746259449f49c187ea0e7a101c2030f4926fe1c483a4917322e4211497783fe25da4dec381074926ee2d1860c847f080c120823f0f3526be4d783c4937312ac229429d87ca0a724d9c3d7136526de3b6842f0eb526d616283a89367023c1da49b180620bba4d7c0d1079526b62148335084926ae182848a935302f40388086934f16b42e549a587ea) (q (ReplayFast.packedGroup 6 0xe41b6400d80720032005c0390015003e01c800e8d2b00e434a469180721a42344c0390d1123ce01c88f28d0b00e4342457d807215f233dc0390cf519ae01c866a805700e401540478072011a25cc0390971191e01c864694f30e043c249e3820a177c0bf81dc932300e41fb83f3008d259601c800f1321115e01c811713c6115c1a5896484b700e412d4a7787ca21aa4c9c03909721232492c039001e264a1bac0d312490bc616d837505e129d629d88b3139529ce248848b036205a2538c039001a002c00785e094df00e41fc83fb0f461e52132c03904ca14a218fc015063e05aa442c3d107062212536c0f5032929ae267870a912702441dc47a98fb2272a179c3e5081e1ea41c0866f0cda19cc35685fd0fc6184c44d8893074a1474290823f055e02d417084a305e50cfe1b2833e94d305242414a6791ba20fc36e4a658cc21ab444d4a638cb629863ed8a5f899e21d252ec5b90cda14f245fc8bf10d5296e0c7822c90670b74267883294b31b74430c83f0d790d763ed85a30a7214d41d981a706ba218252bc71b02061bb252ac42d0889294e13583cd078a03041a4840294a317bc438426f818a09ba35bc039001a003c005863e836b06d401c86b6949f04d414e4a4d841622a2346c4790d1912de24d84b689cf00e405e804689cb139402e84e6807b007c01e413b803e04ea4f9c20513e5254e349895281ff07f407f418986de0622445c43511150bfe03382fe93b70a4c4ed435781de0d5a525c039001a002c0078604901f00e440746b7801a1ada524c3e50fc9291e08d84588aff15fc2fb48ef8b6623ba522c43705be117a521c2c507452906337887493630b744d84a3f8fbe226a51ec7b11055119e1f2838108cd28ee0088086942f01d44494421942e17ea176c2ed084221b251bc21103d528ce121851e93d303bc08e49e184ba14c22e0c5c104ad23060b3848c8dd309344f089f0807300e4374419b850e0a340cd81c081bb10cc06e84468dc7136c29b81a313951b6640284448977004c0434061918214da01cc6e30db21434329861313d2136c26c8061081e00e4519842907520ba425d4a338a1a194c30989ac941305e40bf828c940f0cf419b842a931b10444c649e98dc619f633e850c939710b423049c3846a03d40f54983895a14a246bc85303812336274848c90470e0442147f584a20fbc290479f86c6260a3bfc8370fb61fd2372c27709b614da36fc09105260ee236ec23d0a3d1b5604481f08d9f0c8c1e246cd909614da364c207139601ec411467982f20a122fcc50d0f6a1122180c3a907390bce4e182e485cf17a417242d387b61472037c40f11d101b6504828680d302a41e54051916614da027c38111ad01361c3879f0fc100e636c806f00d2103c28686510c921ec441b803900a21b3402786cf07020e94169804d0601014641b806f00da018433c82dd10da23c42828389099a133c26c84630dbe1b7425588890d92140201cc6d500720f3c2fc8a070dc9013e173804d88d21b7a01cc40f0daa143432488370c961f7c0268051083e23341cf82f30a1a19243ed864b100a1ff42168061009e013433c8051088a112424a817d14661b4401c86e510ea241c250841913d100ee1728428807300e401d8531078e1dfc12e89a89467143432488370fb6192c21680610cf20e1c3f088e10b720e940d380e113d52336027804d00a21b3c1c083a5119a0a9c135839107a20f143684a07881e018433c850d0c9619243fe87e30fb6241c28e88750832128c25089e989b61e724f3c04b0b2e04a24d3c25d045926164d3821c92ff059c248496583de07ac062896492db07ac12dc25904b6011a4b2c193008d25862078535074a0d841714923845e08cc0648187008d2416310883711e20e9426c8505071227b2478c621106e259245ec5890ce5225e1a680c9008d158e1c5854a886316bc1d989cd0a720d7405781a70ac615b43c585870a9610c404881d10b712216205850d0c92194c47088430fb6184c15782ad0a7225ec21181a7097521ce12f852a8d830eec1d980b30d81217e296852904c215f2132c4b904ca14b242dc3a308a207c2412c5ff0b6a2774224481f806e18d425247e7912e0f1a3dec07d0f76209444947bb87ce1092002c0050f791ee600289e68f4700144f447a1800a1f9a25ac00509691e5600289608d7300144c246b7800a25b2358c0050d6d1aa6002885a8d430014358469d800a1ae202ac00500a90db6002836c80a700140294057800a015a016c00500591a5600289048d23001440f4689800a248a342c00510bd15f6002857c8cf700143d1466b800a1ee2023c005008d12e600284b88c8f00143d0464386960b2a2e9c4150a69170e1a0832489f70014335441d817e02aa1d3c84b0a710d5e0c2816885ff0d5c3c542fd83f607e211fc40f084504ee15782ab0f290096216803d004a00fc09d40258bbe190c012413b91121e2c09d81790f3500fe092897f08c100f6080802581f21e5a011c0fd039e078200cc8bd0a390026251824f0a3d00160028694800f06fc32340058d421a4451b8007000a002401e80250422182c31e850d0c9616cc011868900f6009c32a85590c9220dc32887b10fbe2014216867b00320e043e28395055e0aac01f80fd1466092c4ff828d0a8e066c3c5403f8d421a4401385df03c6) (ReplayFast.packedGroup 6 0x2c59d4b2996622ca41644b3f874e2592573c3c5078e24cc5778ae6965301145394b21836e122a58bcb17164214c41138aa0964306cc5908b1704e22ca415f8aa10f9202a459dc637080a0e9c31e4b2983662c8458b87c9165209c413e8b3b08d20ae400b8b3d80160da40344b3b880a0a9c595850d0c9619243ef87f316732aec3be4b37857a07cc4b647c98f5e2c741e245dd8eda1cc43b286f9086a133c16e80310bb916ee3bd87350dfa1c4c3b482dd109e00c43e4447d9656143432586510c921ff43f185ad0bb61ec43ed847d0a6e29ac4d881470b761d9a4d8c72f0dea26c43b045bb828e1c740e682430b7628ca23ec7270ee21df439a87130ed20734121851f086a0b7422f847d04392cd629083e50e7d2cce1c088a896630d0415182c8965f1c8c3bd892f0e1d2cb6391870f039a087a595c77b0eda1cc43b2814705ba22cc4454b2980b623d45794b27839a08dc10f4b258e8a1c9c3b887690e261dec0e68201086a29e2591c29d0e4d1f3e3e7868096432c5c0d98aa101522c741e282270a622c6258fc53f0a0611c258cc40504e20a9c58c4b1d91ea0a8c02b4b0b96160a0252bca570dfd29ae535870896371d6c3b687790e6220ce3b2849710652c66567853915a319bc2ff87fd15a12c5e57f828116162c5a4d2c9a50d792c5e02e88f507892c563b784cf0ecd2c4e55e8b1185f20d1c06c404f899e013a560c75f0ee210bc5604af78a1a1ed434646f795ee2c1c29c866f0ffa143c37b4b0f880a2b3c29c866f0cda1ff43f1850d0e821d6c3b68a770ef12c3620e853095df01c457746778cee147a585c05d083d2c264258afc960f1a643be4b0385f20d1c1684b01868e140a18ac043008a09b20d9c1b3062a2bfc580480f849a1c1a0d9c31515fe00340d7880f0366113c0794aff81a62bfa578c6770ee906ce57d8059036600540088aa101562bbc0218ae7059506ce18a801515e22c0c22781b3001a029c06983c911ea0c740b382c9091a11a427441b383662c160b080f296072bc418a826b1606034c5804acd8efa2b3457c4b038792029c580c27d00192be644386fc95e30c5457c844f15e223d457d800d01a62bec0068aff819e0f1a57ecab30a712bee0db81af09192bc65788afd01a62bea57ec3c901362bee006880f035e03ca57cc315002a0b3c1358af300860044055841f0791207640e877a95ef185c3d587db0ca214e457ac50f0ef52bc65788af381a6033c1e44af1802202ac1e54aef817a02aa576c29d0e412bae14e872495d31f6c0a345938ed2164c39a4ae785f60e7a413c1cd104d118621a846095cb0e0439f4ae38e7a10d439d4ae18e7a23a439d4adf95720a7456ec3810e2d2b6e286876c862b0c5402e805b05011f9e1f28738862b1f9c1158315089e07da56cc7570eaa1cac56bc2dd11152b56224868d0e16040c37a43158fce089c298831506d225fc1538acf080a09c429c866f0bfe1ff429882a712fe2b4628686f78eda1d6c3468778862b1bdc3f38227014200541e2831506420dac1b282cb08de011c153853104e214fc28181bb03162b3c40e8ad115a7207435f89bf0c9619243fe88050fb62b4c3b781470ecd2b4e29b8acb0d1a2a2c3854ad192da07ec5688516903b1db43ad87650ef2051c40e868c95a319542ac828a959f1dec3be850d159b1ed434c4ac591ee2b1456585f9131f263c3b64acb8eae133c3aa4ac98ef61df455b8744958f14343b24ac195821c4a562c5370cde17fc3fe84490a1a1d6a233c4670ecd27ce4f9877c958717e43af4ac18ef61bf43af81030bf12afe06b8abd8a7e140a233c7650e76119c38449f38ef61bf43af86ab13e61c4a55ac40f0ef92ace207877691ef23dc3ab84350ea91bde37b844f156a0da455983ca956b1bdc2278ab495732ae43ba4abb94721d1255cc73f0ee62ade1f28842956b0f1c559c22b03ef07dc07946f78fce089c55a83210a6209c415387750cee1ddc2078ab28c331dac37b87590ee618643864ab58fce089c29882a712fe0f143ba8271080a19dc559c7770ed61d642178539103a1112558c5410a512abe09680f2955b10bc2fc436d808e0c741b64aab93961f642874aa9824204b43b486fd0f531ea44434aa7849a2922552c1251547134c2304a93801a2a4a550c7e711ea0f2a4cac3a300ea265254fc3f50d7214a425987a1017e03143f383cb11ea0e8a2e2c50309fa06a40c1846b01ad09ee2e2827a953b023c3cb4a9b81a208cc1ba818702d52a662c08090952f16ac0cd4a95835a140a549c00b001e18da548c58f0ac129a6534822c941b0b1c1ce48139026109a4a2c4d7141922a626789448507103c1f28a910a4222a42078283119e205a548c3e5151f103c2a844f389f213cc0ca4a8d878e0f14050831d008d2a2e12685cd050d2a261068a109243097c4904a878a5614a41fe87a291d3133c47486ae950b042c0f5416382c600323c2c4350f092a0e09684769503098412f804694ff14b429482610f4129f6183879c8d6b1e8435a467982fe19e20bac17b02e929ee27084e30015225e24584910362138449240398072225a491c039124525b601c896c90bf00e442f4005807200123dcc0390f711e8e01c87a28f4300e43d044b5807212d23cac0390f291ae601c86b88d6300e435846a980721aa2350c0390d411a7601c869c86db)))) (q (q (ReplayFast.packedGroup 6 0x107c1a8850d0c92194c3ed86130a7214d45368ab9099e2ab436b86930e761bcc38e81010f7609e237bc77b0ebe1bf43b487270dce23dc20282a7053a14c457c87a30c92194c19582c1106e184c3a28ac30f7600f41c482df0749193e076892b158a062449982cb0796010c29886a5120201c4278c475042228b409e81f883172b343bd40ed8316062456982f908de10141538afb160e03b437b881c81db13c432784fb03f203b40f7839b010a1a9455046f783f61bdc287864b0c9220143ed853515962b945364b07854e2b3a57dc1cb059e09ac1e5804501a2107c02e836f157d2b4e20282a705962b3c1958ad295cb133c346876695a72c6c47b850d0c96194432487fd100a176c3ed80630a7214d456585f9088a007c0be8b150d1a1c7c3b08419120e09e2435c75f0ee21df4583878710d52b161e288fd04d52ae613a871a83172a5452982f90a7e0a9c567881d11fa0f3c0c54a9592660b2c1a483c483170e6c4c8850d0316192c3f181b304ea1c9240ec72304ea2072536c2750e3d2926081871092570fd40e548fd878a2b9c02d88f48d9f17fc3fe868d15b508ae3ad87390fce208a113ca490e7906ce568852110d623f20d6c763099e1daa0c4c1890366089c536867b04be1ae42a081ad031208ac113844f03660afc15c83cf04e20a9c2358b3716561afc367892a94db089c0d98349031206b411582bf002a100c02080a10192284e13e8a1291470f340608402844f06b411388a3056e11c2115c2a309222bec3c1822b079a034c5a148a38366089c1e782a708fb1cfc4118772844f06b41518189036611f44c88a6f036611f44c881ad056e11d40e482a703120a8c1fa827116322b3c1e68ac50456089c536447d835a0a8c0c481b308fa19ec4518a6f82be1242451c47d031206cc33d83fb06920b442378b03035a0a8415183cf054e097c13e801304fe003c138852b09de07cc1b88405011207b456083a70e82228c387447d88fa294a495c1f70e8923561b8800e88fb06b415380d308fa2bec3c184e1001d11f61388b0e835b06cc1a48271035a06dc3b98b090eed06de235846f059506b60db81ad08e60b1423b41b7836606b41fa834903120e6c23e844f15e60b144c883cf054e14fc0db827104fe16ec367815f1256123453d88d50c791b3e4988b2a836f017458881b688fb06cc1a482cb05f206b44c883f5073606241e782a70a7e06dc23e827104fe1b3c0af892b092212341908a7b152624945a5863c8fef12442468321099a14dc54946cf95a62b3a23ec99104b62bcc07a8185021e08c405486030c7a181421685f8835b06cc0c481cb059a11a40e582a703590a0633d825f0a821ae20d6c541035a19ec12f86b8835b2b9455c4189836611f457d81ad002a1b3c0c480d3001d06b623e81ad089e06cc537839b13222bec58587f708d62a5414047f784e20a7439186ed0e4e1bfc10287f6961707cc0f74a6f889e0d2415382cd08da11a41e78b4f018e150453784028d9f004c19186ce88fb2c2c23e488d969e1504002486387021d0a23ec1b308fa004c431450b8e821c8c3b687650e1e0e0444d8435039a142a30ec8230e85031e063861c88fb06b40d9888d08fa0fd41cd82c5089e0f3c23b8a2d118b23143b9447d836622340d6844f08d60fd4162839b04e20a9c595847d04e207c411a8a88911b06b422781b304e20b342368469164a22325a7cb2f169b0a745a3c71715ba210a592c541000a2c9457e866f0ffa26fc3b9488d869222340638402964303cc02a488d86920a9c4464adf8e2e1d144978702918b1dd4286864b0fc61c344628720911b100c56f861d819207c20fbc61d113506b60d981ad03ee034c1de8b21111a1e0c5a1c36f001d22360d681b303ee0ef459080d3111a2644495839b077e2c5e03984fa911b072c00a8189001d07de0d681b3111a0be458b839b13220adc0fb8b43152b016c02c8b4709d225d2495c15d125600320fbc99107ea0f3c2378a95168e05740fb810f053a1c8c37687271697103c5264b47819e2bfe039805295a3166438d488d869222320d6cb0b03592a56140853f036f06dc54a41ad835a2d1c140488d92662bfc165418b911a140c0c5818d039207c4278488d899a2b4429b44f1853a1c7c38d87250e46295c24b888c835b06cc278805d16220fd41e781ad036e14fc28186cc90c70a8c36746cd8ee6218c57886cc968f016c06788f5079913c60d9826b0396004c27883cd1617034c5854b4588922d0639c88230eb5187e30f87ab0bea194459fc50d11361d0258bc26b03962bfe00986cf89e20f32366c7e30a3a1dd2278c0c1019e02aa0d9c1b3162e2d14366844f15f61b3c15f8aff09e22cee59e8057083d13c657d87af151a0f1c02b815f044e12340ca84f109d11b3e58b86cd15f62d140d982710d9e034c59e8b3f05722cea59fc6cf01a62c5c57d81b304e22cc4245836f001e2d02367cb170d9a2d140d986cf0f5e0f145988469002d2bce12d81f08d9b2bcc57f8b450d9a2d1c59e8b17036609c45a582b70c6e015c2028b3e969724cc1e5822b09212d26312882a968f09f45a246cd95fe2d1458b81b30d9e1ebc546815f091a18dc02a805704e21334366896495e72d1458b81b304e209ac5798069078a2d1c245836f001e2cea5a3c1b70f0601525a2caff162e2d0e57d82809683) (ReplayFast.packedGroup 6 0x17ce1a0826b04b6113c116822f15e602a4273815f02b62c7202dc05b15dd0b361c085f281db0f943b3409b81da026c38f83f5059a11b423483f5079e0a9c446471f81360f3c076844f0e3e11a423582cd07361ffc39186f90ef61de42cc899b0ccd218643085988fff0f3c286864b0fc622d43ff86be916b1c943be88b50df51ffe46381f08e3f1dcc04d83cf01da113c38f84770a1a192c3f18775118e28dc35f471f879e0a9c162861d0daf239c5a346bf8a4208f412686fe85df29942cc415d8ffe198204dc15d01da026c29882ef0c9a0574076809b0a5214c417786d7058e1e8c2a0846b0d7e2c8c14e850f0e3e1c5438e892b8ca2133c21a8a3c8daf0bbc15382ed0a1a19243ed88370dae25e456e46d792f21c5438e840f10d90bb63b487350e8a143432488370ca2176c052882305ba0bb20aec0ed013605742358ab082bb14a429882ef046a113c153847709de197c2468341166205240c387a30d6202fc1e384050dae1c8c3bd870f04ea07340ae86bc8daf26fc32886490bb61ec441b8063053a1c54376871d0e4e1a04202886d13120b5416e850509b227b2177c46d058611a43d18aec813703b4495846b08d2026c15382ef0c9b24943bd42ef85de143432487db0c9e21d426786d685df1c9c3be87690dfa1cd432682dd0a1a08f410586510caa176c2ac82ef026e0a324e0c2750e29264e4c18ac70a1a1db43988b330e81260e32586490fbe1f6c29a8983099e1d9c51c873a93071dbc51c873c844f089c3b7494b8a72252c53647858e4e1dec3b887690dfa029438981cd040a1e124a5c4cf034124ae04d892b0eee06b433e8924925724ac07649258e4609d4595464d8ef61dc43b4850d086a19443d8859288cb1c941f2871684db029456441a184ea1c720b1c40f0ef502961c08744813703b40ac809b08d6029458881a10a7e058a0d0c4cd09c629ec5388a93124a259432688dc814b03b40ac809b089e2c4423584690a7e02940b1c5c5091902964d784cd091202941e3840502c621d433785fd0c4a1ff4286873113121d920b1c77b0dfa1434105826d0c910296052805301e604840b188750cde19d43fe85590a1a1c8c37c89630ef1058e3bd87690e6a143416e846482b30c8451a409b83420564076844f08ee058c51b82c70752026a3d3c3211401026e1cf8075159a0c8404d83c7080a1dcc28686490fb61e9c39286bd0ef91e9e3d388d9161209d410086fe91b3080438947a78a1a192c2d987a7119b2c2413a87208f4f1c9c389823d11b1026e04d8aee862b29c435e8a9283430564076844f054e0b1423681a1053a2b7c5758b2f0d7e2a9c37f41a183d607ec0d0877b081e1e9a136c8eb0ed21cd416e88f082c72cc41648b290916124435280430022058c02d84e884d312340da8b2109d10566134831501da113c49582c908ee28b456680c501060c84136818702b22332495c2a7058a11b43b981a18a1a192c3ef8b390a1a19243ed81a115fa082c13a86ec8f4f068439187790e821af43d38a388343145c32487db15fa09d439282830e2d054e110821f0342054a47ec86d0e3923164b2800d0d6e2adc320410f818a01ca076c0ed021e24ac55841079522041a0b1c0ab02c60dbc1e446a5891606c4248410f81da043c20287730a1a19243ed87770d071af4390415982b2015409580f283eb002c0068016821f03b408781f508e2294c16082fb0d060f3c1cd8991118a044c516409b80b213a404d45958b2a04a2341c3c506420e7c5738ac300b213a20fac0ed08e507be578877308fa143432588050eea1f9c341876a821f03b408781f503de0bec23841f58e7e1dd41f286cc83df23f45508279073d05a61b588f4821f0f3c36640ed81da043c4958169036e11bc0218341152a0f2c4d786a514f6122a0b4c0ed08ea0bec087892b130614c42778169058227043d180c504ce061c4c9416984d6122a0aec58b0439043e07682a702d20d240e5839b13220b2c0db82f9155a252c0ae83c10912295c57f810f01e607d40f7415d82ba014c052807282bb0574248494b8a7e252a556c53f1296138c53d84e1001a18dc31f86010bc218f411e820b155309d4508494b8cb2140a0b4c0ed129606dc2378043008a0d0454a83cb135e1a940088a7b091e05a402e81c7162525d64d7831d00b2026c0398aad157d026e04d80a5155a011a4a5c0ed08ea0bec56282c1073e2b344ba894b099a1224569840515f2020c55484fa95f30a74391872715cb1afc4754aa9810a2aa40234ad385820f1c273807100a62aa414e87230e4e1afc33f4aa9821e03cc0908aa90e461d6c3b2877b139622cc46e4aa98242143432886490f621f6c554871b13961c72554c8dd15521d7a4a5c2a7158610144a58a57853a1c8c38d8a570e3a1afc28787d18f6a1f424bac0ed08ea0bec562839f159a0c8420f8ae692970214041804712ea18dc30085e1129618f2566c3c504f20f2a562c2cf04d6010c02283c507961a940088a7295870f1c57384e700e22ab64ba80528def150c1bb46d78de622d438e464f94da205a080c05b00b213ac55f40ed81da24ac562864f05f611bc0c4892b0dae09ac1e582cf00861a9400880d1080a1bdc20f805d026607e40fd8531046a040439186bd128e224236bcaa1138209e60688aee8203101449582a7059e09ac19583cb01a2)) (q (ReplayFast.packedGroup 6 0x225c31e860b0c6e13341bb41b5810e043c0ac812b013606240cbc4e903170f0c117410f8256021c04d818902c20d041e1810102c20f0c119818b02be014c0878046831705841e1823302ca2cea0b0c3cb045212420a0c15909d20f0c080823302be011c0628b168257021c04d8189078a0f1c54683410642057c09581b7045a057c05387af031e09a2095c12b00be021c04d8a8d02be0f1c05383c506420624153822d0f5e063c098869d0d660032098c63d0c16180c3028601137e040c3e8412b810e026c227812b08d60f1419083c7014e2a340af87af04d104ae043809b078a0c841e380a7151a057c24681b5089e017c278816f0f5e072c31e863f137e192c32487e30fb6181402a85c700be182c21f84790c6e1fdc13b88670f1e0cf4252862f08321512043c08705fa036c09888f70136017c0c482a705f610144af83cb135e05040b0813508de065c29887b9046a08a427784f9025600341a8818b00c61b843b68765165609dc4f388e880c723dc286864b0ca2192432a88050bb61ec43ed87f30ab2018c56c85f9088a05f429a8a6b034e08042a285a50335062e3bd88d9031504ae09581b88317143c32a85590c9220dc32887b10e6a1a9c202859305aa15220b0c14105f604c402f8531080a0a9c11a8ac103161c3c3b686f90eb605843b2418b937e192c40288f715ca062c535844902061bcc26786f482830bec202808705fa036c09882a7028211bc56783c90c2a14342f985ba8c2b1db439888330eb517ce47b850d0c96194432988050f62184c56c84450bbb146c21245bb8c96194432487fd0fc6176c3d888370a3e018c56c849709461a5c39782d50ded0e5e26688b6844f1d7c3b882270ef90506098805f01360bec4af83cb0142101417e88f703120a9c23a89f30b7608b40ad804705820e5c115898302821b3c28686610eda29dc3a045bb91ee27cc20282a708ef08d40c581ef0eda089c3bc42fb810e026c17e813103122a541e2847705f205a40ad822d04be17ca0f7c9bf0c96201447b818b15aa050422440878136062402f813105fa021c4af83cb014211c45588405054e1dd417d8677046a08b40ad8047058207ba17dc6610cb617fc3ed8699035706b429a4087878a0f1c13580a108e20bec0088087073d06363b68779044e1d6a098c09b00be0a9c22782fd035611ac23481310a6208d412f82610d6211dc5988405079608a407981210b761774286864b0ca21f7c2ed89b111d22b8436487088263113c17e81ab08d2026c0c4861512be0f2c4d7871f02b608b40c6813106ce0dbc55e471f81420a9c35886f1880a185e4c9826c8c2b0f1423b88f502d2056c1b2822d0be7063455e41ab81360bf402f81891562113c15381ab08da119c23b840512be0f2c0508047058e264c3bb4477878a0f1c1a080a1008d119e54181ca8357113c23b82c5058606ac2028777035a2b943b941ab878e0284023815b039608b409082350eee06b4233877303561fb428642fd813606243e4840512be01a431e86050c6200b44a78636802f01a400b402d805a0bf227dc0a9002d0bc6178804689e3026c1788a8c86ef081447542f184be14c20e5c15b01e5058608181fd099e2094484413d827a06e20a0ca490df504fe2b584828203059c119405f81360624080805f06920e6c4c8825b12262bca02fc10100be0bec04d8399027e0624278413f889e0b1c579405f82020e7c0418085013627840c482a700be0bc41a083c509f6026c08082a7031227841cf80850106017c1788341078a0b040158475135e0d1c0e5810b02c20dbc09f81eb02822c7a09fc47503ca2c7c09f81f885e3096c023822d02b6057c31e88c70c05017e0e5844f058a0b1c23586b112da096c0b781fb045a056c0af863d0c2a017c2e3863f0f9218143008631080a145c21a80310ca21ff42ed87b106ee0bc45528544839717cc16381ca82c3042c00681610256071c11681e5028517ce23882c10397096c023822d02b6005a080c09b031204041a481cb04b6113c11781f1018e02a404443c98ef21df43b3876f0e6624ac286438587ca1cf2080c71f01362c0c0cb81890be6185c2378100844f1a343c3887e83571db437a820b044d062e3ad86f115961ffa080c9e1054e01a4167832b070a25fc0228043031627844bf81010a7e0a9c115806903560f2436a41ab801a220435981ab0a050f264bf8acf00ba2afc266836f079208a407981210f561de437d87a90ecd1eae3678a40872f08ac22485f90c3e1d041f28778845708ac3ae43858c7a1904300860500aa180c2e3863f00ae014c216850d07ca231432585f9070a1f7c3f1803d072e02d429046178e3e026c4f081890be601a4153801712fe07ba0c5c8f700d203d408e80ef045a08d4446818b0892185c3d587db0ca2198c1e284050a6a239c267887f0ecd239e3b688870de9231e3188af70c7d22d6371879c911b23dc34786d30eb61d54378875f0c061d5c06d850d0ca21ec455289eb11152206582800c8e3f026c0c485f313c20a9c38f846908d60b240218045110209b42078992910301a41b6897f099a18f43008637041622044754131801a058409880f28fff082c47544e989161a94274471f813606242f9806913c21c7c22782c900861b5411a87730a1a192c3f18b350ee91c7e22782c304b62bcc11780a10111) (q (ReplayFast.packedGroup 6 0x6c61f484a10a3906ae0c289e8832f1fd43ce418d87de27f4290418b855e1284222418984960a1a0c1c183023219ec4d14183831e12cc08887a3063a29ca0b6c62d0ce10586286815d8c921f6c078c40f01e104f609e89910535056e12181cd04390566126865c82af219428f41418ad6120209ec991078d04ce3ec882c82630b74399412393c2046433d411b84b608ba07bc8410a6d03ce00589648157138c4fb408794b6046a034c08710e9018e26b855e80bf133c313404f81ee073c09180ea805b284c11740178efe254a009c02d002e0f3c153847d005a017c135801706920b3c0278131079a004c1fd80630156016433d83cf00d21e640c3816080d30b4423782cf002a0a9c47b816d0c3e01a400287a309e603d45a24069969a142a031c02d00be09ac00b8349059e013c09883cd0cf62c0c17a818904be29bc053806308e613941b8800f038603ca031c02d00be09ac00b8349059e013c09883cd014e19ec537825f05a22c0c17a83cf03120a9c2378069000a23dc30f813300c62d02099c7650df21d6c452870e80c71124411806280d313bc034822c826300b402f804f14a5026e126870e80bf005c01683cf054e11f401680170262017c04d8349089e0054151801307f6013c1e680ab00b20624235813303f2084c3d186d48263017c0168017079e0a9c0a086d70e820bbc391405f8262005c14080170692062402f804701420324117405f802e04c409e82b900be11b401683cf054e05043b9815d02ad04f601680170692010409883cf054e0b24009813d0ee60504386893b02af1484126870c8263113c016804f002e0d242348b3105920a841e680c1014e011c098825f0d7213dc277806909e504f6227808915e504c60168469166200b400b8349009e228a095c43508c500b600b83f5079e0624016813108e20adc04d812b0d9904c601680171322062422782c5057e026c23384fb13c901a60ab88d4805b005c1fa802d13220e6c1a483cf054e04c415b847500d223dc43583c91636143432586510c921f8c3d887db03662b642fc80f510ea219c5798a6a80d30a8c3c1879914de13340c28a2d00d2058c286864b0c921f8c3ed86bf10ea1df2098c01707ea00b44c88349079e0624153809b00be06dc095886b13ca02a4098815b045a08d40c6840f03dd04ae4c8815f025500b600b83f5079e0624162846b057e026c02f802d02560f2411682350a42198431287fd137e1d943bd873115ae1db2095c99109220f044f2402d857e26441a4815b02be248c054863d0c0a18c431b802d081e253a08fc1870921013e00b815907f619ec095813d009e0efc1a483cf0312004c20282a7023e23dc4f281830e82142c3ad82cd0f4603d436a41838a1a19243ed80f110461d1208fc4050572279408f86490a1a19320acc017025604f402783cf080a0a9c136814102b208ac30f868d13062b6a0acc2a70572185a095c13d002e0fd40ac804f057e04aa0acc189002e0efc4f28990827b013c00a8017077a0d2415387830f321e9c266813d02b229cc0208187080613a40b0c65f0a55056620283cf02be19ec13685350cde1ab43fe8b3e828318743bc413d809e005c1fa8799132206140af82b7057e0e6c3c184cd080a0f3c23a8a2d00d301a43bc87110efa080447540698d7e198432d87fd0fb6143429a877a809f005c1df83490312248c04d4017802e0a8c1e280170546004c0278069079626bc586411f8fb620dc07887350ed202944364069802e013c1518069023e04ae20282a7027a04ac40e413d8e4e1df411e8226823f0ae408f8405027a1dda08fc2bf0572113c00982a3079626bc20e8acd08d6101408f813d924a04ae42580f0823f07c43c240f1929614d2031c70302061bba027c01705460f2c05080f1023e278403489af054e04ac15a82bb08ea04d409e8235083e23dc202835100c61db43bd87650e62013c3a0406380c60bb209ec53101e104ae00b82a30796028417880f0823f0af417840f181e2005c1518069080a1dcc424866f03561dda078c53f01e1043e1c0886c81e7055c09e819481e3005c15183cb135e01a407880a10312047c07982b5008e096c11681570306043c00740f3880a062415384750256003c0e380f3045a08d412d818d044e0d1c1cb8502823f005c15183cb135e01a407880a1080a06241538141056a11bc0238ac108ee005408f8159001e055c0e2819482b3043c0c1822c8283005c15183cb135e01a407880a108ea107c095c2a70de2043c15d81c9008d043e1b3836f0a0503ce0ab81b11602011a078c2a705720afc37840878cde10d45a44069935e0564352800e802f021c04d8189025601a407980690312026c043812b02c2005c0c4809b031604aa034c1890136021c0958161080a043c07881b7068201a41e5863d045200b424784cd11d618da078c10f0312026c043812b02c203c402f847505f205020b0c97f078604020a0c2a702c20d045408161078608cc0af81650912011c062813112ea2cf2087c12b080a021c04d8189121e043c0db8043008a0d0403489af0c7a015402b802d0a1e19243ed836d11322a4a087c12b010e026c02f8189037103c60958087013606240ac80f108d6065c079c16106820502078c44f0256021c04d805f0312043c0da81b902ce03c407941b9880a062c03489af0916) (ReplayFast.packedGroup 6 0x94e129895913b909ae0fe81bd04ee135c13545258a8a25144e74401935209ba1cdc69504c61a5408c81f10d2a04641ff87a10736116208fc4c908021a541fa85250232047c22c440193c210043d04503808a131c5234497829208c20e5c5190396142a22fc28d0376140a0e5c5190c6e125c3c086490fb61b9432587e30daa10640e58592884309441f587e4834b118c0d2845e80db01b42904217880e1082033c40707aa192c32987e30c2614840bf85af070e1acc03385b9076a157410b8a988daf127c48889d311151b56250849d0ead16ee28a87dd0ba510861c383d508420e9224bc755092e1d822c9c5930eae128c2dd4593893e125c2c946d39042136450c46d187aa1b3e20388c304491876355861d04c91b361128714859f03f416789d48d930d8c0ce85448d870e0c04883b487df0fbc03c88688367144c32587e307da06cc0fb40f38fea03cc2ae8197128a14da2bfc1b711690b3e2828509059d025e04b8072860710b418144658afe0e4a041c51908c9017e21a805e80a7020c029409d813a014a04bc09700a5028e0518052815302a402944658dba119204fc09f00a51afe25984ab0ee91ae61c0877e8c3f14c422d82350c3d1ade4d6803a8d6702e421246478d56097c32386950a511aae29683ff0f291aa6062818f03ce099a264ca7f0d2a132443946a58816244234ec30b14f90c0e16e830310d91a6613a871880e701cc02946858e4e0734389412388d2048a21cc4390b72039c231467b881e1c4a33bc8bd0769047e08f8530868701c45144005805a12cc13287c7000a03241a1460b8992182a1b7c36f083d01fe03f808a8caf1384271800a8c83009c01181e30496261a315c27d1439020604080528c53059c11845c787aa10de4e3891680af10dc4a8405588aa114c08c82c7008d014e029805700aa002a273c3db0e8913062a3898105220e5218ac4150c5507d629a81a70a7106d6236862880bf105402f4111873a0e7c1a584e6818f1f6c2d18a04805b0974295852d0f8e1e8426480c1018e0444016400b80162a4a079c3ed093a1472007c333072100361c384150d820e9414c8310801703cc28686490fb6103c18a81f50ca6184c41b800f001a002c2e3853904e209dc20f8a4b14be10642608545135a10a449085e705ca06d411286d083eb1adc32487db03e9178612e8402850712e4298426b8a6e251c50a41f5801e003400580f3102e09d42f0841f1496103c1418875099e22ac32084cd03ea130413586568cd71d141f2877c8cb30e0c1e8840b14a1193603c8392886310c429a4401810a216a08fc34903e2031c1cd8400807300e406483490546047c023435b86b60c4231fc9df13e118f620788170f8626f231bc6ab0ef915fe2bf808a84df2794137822e8c6320dc1124627897a238a30fc0f503c50b6e42a81bf00ee1e6a16bc2d705b61e3230ec039150d185e1e8884689db10b4426413b82760e5225ac68509da14c21a1c4b508b204640888a730686011a30ac15109090f263a283c90ebd12c6258865909fd182e08c84548983003c005800d0c61036623480d8830b1304280416b830a05aa302c2e1081a26f2301c075145118063358115008d154e1f285528ab7156c28943398eba206c3b3433386720ccc21145db8ede10bc3ae426b8bb609aa2f9c11912cd17c628687b514a9142e3b6875b092e1de2249c933092508ce28582328bb7057c258848c82db12040b685368b9f10d424145c3877a1cea2ddc6970db61e722c9c68f0da61e720d7c1af04611636290851f06ce125c3f3458b8a620d3c540455f8852204448842bd857a114a2a4c3811071048e25f890a802712cc091845900261152285c9e502d513ee309823e89f30b7c15844f78a7214d413884cd0d3913ce11b87a489e301f41f3839288630e0c21844a581a61292277ca9f0d5110c600e843089d30b8441d44e5803e1632252c0591535123e1f387bc89130754527447d886a2a9223bc2011441013e21c804e88eb0e0c4a4431f80ba0c7a197c32f1405064e15185c28073064c01c447389661152238c27709b614ea233c1c10511113e13a8a88819b12cc22980cd08a9107613a88dd0b162c9a201c117146d033659880cb8d4a0d5c24840bd928e205a035c0cb019a01aa044c3cf0be101c603880bd01110f26156873487870b7441e406f80de20aa1e0ca6b0e250ef639e84cf0e890e5e1b58326871f045c516438584c60ad20e2c33903890dde3ef8a1683eb003c0fa436d85be152a1b3c3850edd0bf638e871515ba21b217dc8830b710be6361830e85eb173c0a342f18a1225ba177c167155d0bb61f4851c85a3037c4b441af835e08ba167c8050b660e3c2dc401180220222166c84b1221019e033842a85931af437f425990961af20a9c09302a5065625881948227096408981ea856b044c51b42a19276219a0cac2590392057c0898194832f09dc0cb429b89b20b8422f428184fe09f4079426d933a1e1c004426b93222a320e1c25b038509a60b7804684570d54211422986fa0d3a113c7a30a6108762f382e4838708bc11680a10385084e32986130c962014503842b066629520f7c4110f161e6c0e5c3eb04a214820e3c12509b6272a0e2c33d0889070e0af8046837319542ac8251050d06de3f188050942282c52a41b58cf62a320d9c33b0a39))))) (q (q (q (ReplayFast.packedGroup 6 0x19243ed86e50832194c309864b0b66201428c868b05da14d422e80dd0aca165206ec42d0402073c01180fd01ba278c19a85f90a070cec3054291885a08040ba81050a6617e42a38291103511863a481290ea605dc38287c90c921f6c37284190a92167432887b10c9615ac40286990e96244425b86af033e1182094c7470d76140a072c12901ca000443d45038e9205dc38287c90c921f6c34c87190ea614e429a891104e213343a5874d09ee12b424689ef013208bc5408341124e11ac28141778e9e08343e5874f041a1d4c34587db02ee09dc2d287510a26192c32986550ffa1f8c3098559101216fe39b825789fe095c48389ad067116963a987db02ee09c40ea86990e321bdc3f882ed0a6a13343a489110e961d3427b87dc85db103c3a941778ea61a6429c85370ff20bb40bb875085db1d3c10687530d16144c50887b30ca6195412786130ab20a2c0ce825783de281c17641778e9e08340ea85190a26194c32a88010c2615641458287033a1b040bb85a50b7e179c12b8035016a02e421588d705c91a663a7820d0e9e1a643a947f78a6208d44ca47f38a621fb6116815f0d291fa62ae855a80c7018c208854880c7192c32487e30fb6018c29a44618e9610d43a984110e96133c29b896b090e222c23081a305320c3c2de85608fbb02644f742e388da0b8a3dfc3e9093a0062122c49f048a197234cc2150a1e19243ed8699102d03ce35c80f3049e24fa1a1c23b050d060e0c187be863f1fd40d941a986861fc204cc16502be02640058317063e06a23ecc4a108611f5628a874e86db0db421b47858fd21e123e8c42d0da615fa3e4c84f0e9d06ce28986490efe06cc0c947c38e860a843a0413d880a04f435d47bf873a0e7c1608081008d1166101839908b109ee025827a8f7b10b440c81a50b291ee628e85210fea05fc19d86c88f6b094414647af809616aa30fc3a300ea187a1ecc30707b20eca0bac67902ea13b23d5c41909aa1d822d1c41709fd071e20a842d0c42168c2b281c705360ecc16f83fe812310543ed85a30efe1e641da858301211ea61f288ba8f4f13643cc47a587ca233a057c0af01211e762c185488c8712ec32140c3818600ca3cdc30d060e052c332479983ea15223cbc59106711e362b9821c8f1707d421489ad043b13fc10e42a38546114a318c6310c911e1e13a804c8e6f093c504865c813b020404e40878c8a021a36dca630f1d0c9623e832480bb23b439b405980ba016420f45958b2a151202fc2dd00bd027604e807288db17642a243ff8db60c42058c46d07fe1e84058478580a60e7a3c1c3fd09860b0411444bf858e12fa22bc46b0422115a399c6a908b11c7e23486ca85930b2438946f78e0a269c38c4167822e08440b3896c897f12fc22d46f38d4e1a4c26786968de3072c28e46e78ef61d7c55587688dc3127c24e83388dbf0eec1db856307ae10da36dc4b10bc9064e27f833881c7064c071415b8326056a364c193103d0d5e0c983568d8f064c3c6432583260c92292c1930a491a760c9869c8d83064c364457f832615fa079c19301e50b5e0c982d68c83064c320400d8326003216dc19305b51ace0c989868277064c09d41078326041a154c193055119960c987968c17064c4aa41978326065a0f7c19303dd17060c98a9c8b23064c4a242f383260bca1aec19306b9163e0c985c08b13064c442456d83261b022b2c193120900f60c9803c804b064c0124561832627422aec19313d5153e0c9895a8a9b064c4be454983261e2a2a2c1930ad913fe0c985448963064c2a7404b8326012a244c1930a99110e0c98564806f064c01b443783261582218c1930f350ce60c9855c85f7064c44440638326018a168c8b311b5062e0c984e9082a0f6c29c891103ea153c2f2818b0a9226f435985fb055610c20c5c193085a10541ed82df03160c4421b83b3094616243328196856f0b742a440838106147214bc7230ab61c5a121c38307a221a20b3c4bf125102c636581150d29028e0c983d5122e14841d983b502fe0cc4058881e8133059c0af80a301320c6c023420787da1b1a00dc19300361e720c9c1930dc1080e1cd83a3058e1e8c0f841a9813a011a0c9c7810ca6184c458840f0dcd060e15b839c802711cc009860b0966114c065819306822cc434a82268027004c0c140d7891a13fc25881a901ad054e3be8b1506710426515842481c7038c1f083df0ac9038e290851d04a212842b240658406038c09a8297003e01942d687e3048607343ea8a330a4205f419e854d0b0e0422071c5b30482038c103410985a20a5c3f18a3302fa090c290833d00ca007c2b285a10ac2163c2a685870b5a0734084887f02a50a5e2d989c882b71a7c3c640e38fc61e3c433833d0b5a09d441380b3039a267c03282430b66056c14b801d0aca16442ae81ff0f7e037c24480e305f501963738065048609d405e8288852f07fc0ef40e38886038a14ac295052d1b5e1f087e4840f081c3bd46d583fe1c4a30dc20f0df90e8628683d111a50b2e21981d10add00e61cf83a100720b2a1abc54d0ac2161c36f854a864b127436b418f831e03140234051838e136c13b80508317128430d818a858720fc169419388e612cc065845303260b0c15c805d06ae1234248836b064909f6116827f04fa002a359c9bd147e17ea2c9c2ab0891) (ReplayFast.packedGroup 6 0xf341ca445d828e1d92077c43f0a16023c0b4870f01de1c8c387838d087e07cc1bc41af86ae011a077c1690e4610fc285825d011e0e340f581ed00e202ee11881af01dd02563bd876d04ee09c41c685090e4610fc34f83790e1e01ec0e7801b0a9e0f9c2a483cd09aa104441a8394803709dc528801b081610443ce8094803701ec0ff827714a221c423284110bee006c12580ba86f309744d387f100e207b40f8821103550db62a485bd085e1edc43d829911150d06047876d0ef6126c24c842f0d3e058c1c085710c2219bc3dd82f78f2e14d2168c5910a6d05a60b1876d0932126c0478169085e1dec1c0885682d31dec4c781d111ba19cc309816302d108661f3864c82d31dec13a8765019f1a7c31e87bb06d9023e21f850b0e821db43bd8773092a023c1fa8531046a086439182750eca051c33685ad019e0e8c1cf816900ba023459687a30582088c39840cf8ef61c8c13a876d0eca051c336856b0b5a19bc312898f046a10bc13c8305090e05340a780cf078e0da4202877b04ea1db43b281470cea156402c822309d61cc444882890abe08240dd83730df211bc28040cf846a1a7c0468aef165a033c0f281f9024215741bc4279878a09e402e405b92be23d402d83c682d3257c1a0893302d20f1c11382f7017e23e210cc3f50a6208d44f082191501088e3b68765131e0b4452f42198ef6086413883b7044619ba1dbc76d14be1d92111c3f50c4a088a1d7c23300b20f1a111c76d085e1d944c78a5f11b619b4398856b0f060b0418283a3090e26a448642198e1e23fc3bd408f887e142c3bd84950816023c10c822304ee14ec3398613084a1dec20582770a7619d42ac8723079e14c44f08235125a1c3a111c219087e142c04787230ef6102c3b6849b093210bc34f849504460c2c29a866f0cda16d42b58487075e0f3c1eb853113c2110c11a870f0b4205440e780df03fe07721d7c76d0616102c29a866d0b5e27d2111c2190ef6102c3b6849b0932205434f8222871716bc4504219931e1dea047c77b011e19b444a408f8ef61a7c3b68499093608642d7840b09aa135c047822387ae064a10cc56b0b5e1dec13a840b0eda126c24c842f0d3e14ec33a85590446121c1c5814d029e0f5c22e8443043216ac448820908cd088e2d785ad0ef609d4205876d093610bc34f847f076e26cc23083af0446074417344618ef6102c13a85ad076e16bc10a83b50c6601321dbc5090762088a1c5c4870766053c1c58460811f135426b847b076e023c0c946d9839a1e1a319c72303a218ca363ca510e1d17062d785c1061a0eca2e0c5af0b7227340e885c08bdf17bc44d46c3886a28bc5514631886a13443e945c7849e10c22a9c6310a2d106e284889287f70fac2e343ab881e154a04cc8c101310ca61d5832887970eac20d405d879601721e2c3c500b90f1e1e3805c815302a402e409f813e01721f9c3f300b90fde1fb805c87f30fec02e43bf877e0172050c0a100b9029e053805c87eb0fd402e4319863201721abc3f900b90c86190805c86470c8c02e431d863a017200ec01d06ad1aee1ed86c2865b0fa419646b38db21de2320c0210c81163628c858c8387070c391405f870e017a300c46b0c0104a61cd812887b30e0c1ec420f841e214a0b3c46902cd15462ab86c6823f097408f43cd80421aca083c01f020d0dfe106876c86ab1f5c34f42f3879a01720e1c71d06fe1c6a0c5c7790e820f943bd869f08f2058c1c085c710c21c8c0c5805d0f52093c0e1832b06721d9427482eb0cde19b417986ad0fc61aea175c1f509fd070e1f2869f0136093c0e182710a7218f433786730d5a184c51c833308460bac1aa80dc83170e041f2877b08f2062c1ae88de83170f943bd88610e461e9429c82710ba6133427b83810d3e062c3ad85510956148404c8a228857037421546d982621b622e3c25111750cb625083710b8e183c196842289bf0b7c26f8a448db31e4401442ad855a210a033c4a100cd137e0d284de8d771ee444d4699854e1b6204cc48d0132122a31dc4df096312c431d468b8ef22ad43c9466587220e4c03c86b28c671a7c391876d011e0b9a2d2c39b0a59158e16e8387115d11862e0845d8dbe0f4c1db416b85ba0c1a077c0ef02d51146205894106e31f8c48b431586e2002a183c3150fc10bb620b879885cf0c3418386648407144c00f810501fa040c32487db040615bc216876903421f82101c6550ab219243ed8563071616a42a382030e4e08dc0cd420388161f8429a87a70341060e34a8182840308044fd41778c16129c0c4863304ee263402541298746080c1638451044d037621882e680bb1d3c0bb870501ba1d44150874f02ee1c1410080dd0ea204a43a5805d0e8e1d4c34583eb07d21f5432587fd0fc62a2c0048277067207bc27f88eb09b21d22094c1770e0a03743a8874f0ea61a2c031c24d04020a84289865d07d60fa43fe849f151610c413b806280bb05dc382874f04021d4c33f81770e0a03743a8805d0a7e13343a680eb89561234471848b067e171206ec74f02ee1c1410086990ea61f243258649100a16cc3ed874908321b942a4859d025210b4230847901ba0bb40e780fd01d6278c0aa42ed8ea61d3c0bb87050f92192406e868b0fb61d243728129040215741bf40dd88c211e43a7874902521d4c0bb87050f92)) (q (ReplayFast.packedGroup 6 0x24cc1a5805d078a03441b7848b04450bfe31b878f0ef905de397869702ed0bde23c801b0d3e12043cd848282f309d429e81790cda052c2b585ce85b70fc4244860685af0ea41cf415b86420f120a2c30b02b5050e242848309aa0c3a015c143028a11bc01542d1950a014a15fc0a1057e1a8405442bf8646122a15ec91d07d622e2151c07f11f60612147c445089a10cc0bd8106850f0c741e2426b8142017211dc3870ba607d44b0879f08d908b62a0852c83c708340ff870e83a72a0411741bd84de01ca0c2c0a9078d05e61c182750a7a19b42d783d90b8105ce0468230821b1984337810c82a307d4292414982c6158c398411f87160eca00dc01b0ef503061df80a90a620af4540409d88d623ec04e80a101520a8c229860106920f1204ec46b078e0bcc1fc835705460c9c1cb804706ca07240c2407794fe14ac1ab8a8080371db400d80770e82023e3b28089886a25c4337839480ff0afc229407780ee1de4047875b00361db424a80890e1e047c54387230a821d943ad80c104ea0bd40a3823b0ce601fc3098a06811301dc3bc876d0036023c34f81ff125e1c8c04e8a09011224b413883b70cde19b43b2898f0b6a15ac21a814910f211820a4c32b029225aa044c0770ef224bc391876d011e1a7c24a81d3035e02241c383f4813b08b42e4407f8d3e01fc0bf846080ff09d43ad869f018211844488173130901de047875b071a006c3b6869f092a1dcc03b83cf0a360fac04e870f018201fc3b2409d813a01d40b4409d83fe135c0ef40778eda127424f8773011e1d6c1c6801b0d3e125403b81d50eca030404e825100ff054403f88310df10546471873080ff127c24e84370aea00c403f857b0aee1ec43ed83248183082422b86f8813b2a3c29040778d3e1c3c04d81ff117601b4507841104ee01dc0c9401b811e1db43bd809d0df2006c0a881790a121d6c34f81bd04ea09dc391811f01121de424f80c10f12183c3f1852103de094417b40c18cda19cc3f18613018106f60ea838d041214243ad869f037a1c8c08f80890ef2127c0368251086e0ce401b857505a217ac33786730af2184c03f8031021106f634f845d0ce619d43098559140e06f20bcc09d0df21dec047876d0d3e0cf40bc872304ea06f42e487db08b906f61048a0913320a1c11d846082f3023c3ad833d02a2006c04e86f9041214243b6869f023e1de424f851b07d60ce43b2877b05ea09dc27484fe82a3023c3ad801b013a1be43bd85090a0e1db434f84950e1e0a740e78723011205e41e78765035e0544202840b06820f1a0d7c235049a14c43bc41518412133c48882f50cde19b433a82770af216d42b5855914120a340d78077086e0ce42a5859b09fe05441848486835f022c09c81e282f31db4284877b0036027414e872301121c3c0e786f9011e1a7c0bc81af0eca06f40e9c249049611820dec20905ea09dc0de860d0b92109450482ff0ba212a20dec7db0c421e3416b888a835f1c3c104869f013609ac43386610cb6199c2bc87db0ab215cc3c6828d05b615220bcc77b131e058c4094089892a0cac19b833d066212743bc8a810a620fd4205842713760eca00dc09d0df20824047876d0e820224387829d00f605e400d8337067a0cec406417982fa05fc504880b03c5006e3bd88ed0a121a7c23083e7003611fa044c7730e82027437c82090ef61424047876d0d3e1d9404482f5028e05fc337866d0ce619d435687e30c261564503828b037a05e410c846082f30f94060c1ef084902263bd898f0eca023c3ad8089023207543a0809d0df214243b6869f092a09c413a872301821de40bc81d3054e00c4398846908a503064f087f1079e02340608095035d074e13b8275041214241f2846500f21b840e984ff01ce10444744089811e1d6c04e877b0a12141c3b68765131e0224234806f0e6102263b287410df208243bd869f092a116c15381790ef2065c17a8147046a19bc0448530832f1dec138827503521c8a0bcc49f093a0f940cb409d8ef61424047875b0eda1a7c24a81790ee6127c24e846b013a1d0447683e50e1e045c3b2845b054e065e1c885ed0fbe1ab43ed860f0cc225ec086c197028d0276047875b0ee61254418808f0eb605e43b9845908d61db424a870f039e20bc0868115013a011c1638452813b1a7c05686e10a860a3c04e44598e46073422b870e82f3023c3ad84950ef205e42858723039a1c3c08b839b146e116450687a28a171dec264811f0a8211ac285871f097e1cc43b28a810a620f3c36783f48a171c3c0ff846b022a1a542988a81058e187c26bc5b1045b1f6c1db4179811e1de43bd85090eb61a7c24a874102f21c3c0e681ff00f61c8c11680f5022a135c29882351502078c19585b70b6617d42e584f11412118226bc3cf14a2102c24cc3f9035d08b63878741045a058c528422d879e20bc55841798e82023c3bc877b0a121d6c34f8117131e08b4391827511ba0e3c51b866f0cea01d411a87a30d5a1564144832b072605e41f38460845b097451b414982922a04116447f8ef6142434f845d08c219bc35684f088cf1f6c3bf82ea88c300dc31a84a8872b058c4884341935205a61d189b5073d03be18283c4812b142420586770a69023e1a0850902d2023c3b6877b087e142c24d8499012a03bc0e7845d0cde1ab403d887107ce) (q (ReplayFast.packedGroup 6 0xfd40178031001a12b429880bd04ce061c022830080730fd401783a9008500be006802f07ea00e406187130ef61cd44278649106e047a061c69507ea017c398838712421d9413883c280bf0fd434a825f041a1f343f082710fd900e601783f5079e003401c87130ef6234c42740398072017c3984039805e0fd434a825f079e08340fd402f8062003401c84ad0a6208d45408261018a00bc398877b0e1e1d6c061807507460a9c3b28225085a05242fd81db1051030e1c38163001a1c3c3988765044a0f0c21684e9060605242fd827701ce16542d981fd114d00be06283cb041a144c32488370252083428986490fb603143f085d304e2133416b83a9018626a425d839d01aa24cc1a3849302ca00bc18a40c5863a017405fc2bf014e195a01cc0390e621dec02fc2230eb500e6006820d0a26192c32886490ca620142d987b1106e184c02f87130d4e1dc43af8735085e12dc01c8407129a0e1c16a89d50a9610dc1258335017d00e602f8771001a1c4c10685130c961d7c39a842f0c9220dc32887b10b6600e40978235017e01d416b40bf8ebe008c0ef88a70a121da416e87c50f79017e16b8075001a083428986490fb602fc3f082710ba614cc0d386550ab2194c30988370c9616bc2d98805042a14641d489a9073a0a9c117823515020cac08e88f700be1eac2248445020a05dc0ef847b0a1215b205fc2d7001a016e1d489a902d60e7201cc0a102d60c02018c5410eee00341d4803107ea0ff405f805b0d5600e403a80db0ee502fe01883f50a82191c05f877280630ea42a0800d073e0e74018852880b7016c0954031806212e406286aa82bb1bfc096c41504b1017e385870100be1c22095c77b0e1e1c8c4db86d8824307d42a840db841a144c32488370fb6192c2d983870fc210543bf89c115720b540fa82c90046154205fc777035a238205ec0c5017e0e8c499805c815b14c454089a9073218ac2c58317001609fc06a405b8a1a19243ed812d015a1b52029c9d50aa10116499849080830e7c4d48041018a097c51d818280830a0c3148041030500c626586428057031405f816b074500560708106801b014c01887a3008a0ba41fe80bd0656097411a80150056144c32586490ca61fec2d787db106e184c02d8479001a1c9c1398387080e240c10e842880b71f6c078875f0e4e1dc43bb842f070e1e0c203856f060a086c1dd405380621e8c02282c107fa097411a801500560e8c0f28279063a0c6402980db0a26194432487fb0f621f6c138855701e21c9c3b8876904e607e42ae81210255011601887a307fa0cac12e8235002a00ac1d4878501b60114289815d08f2192441b87db0c9616bc3fd805b001b174c00683611231057632488370fb6036c3fd80f100b71c9c39a8273080e00a416a82d90aa101161fe8043008a0e7a006c27704ea15242de800c8087016c1cf40318056005402180310d2a0ad428a86490fb6192c2d7861d07ea0f3c2a081bb070e10542e983b3099a0c144f74043806214c425685410c3900c6018869507ea0f3c00a802b056a06ec28986490fb6079c078403182ba08b40188015005614c424a81f101ea0e8c15388f70a2a010c4268649080e2b2c48d422d82ba00c400a802b0a6204bc1d18495054e07c407a816b014223dc28a8043109a19243ab8ab915d21d520b5c05d12be0f1a0aec015005605ac1e783f50d2a0ad40dd822d02ba144a116c01502d60f3c1fa8695056a06ec01581fb8a2e079e32586490b5e1f6c0c041bb8dfa101c5264181870e28120b5c085025f08b42be8530822304444f0412d8a2e19243ed80ad0eed016e13c805b073904a639a811f844a1da208ec72b044a1d52056c4150d05010e3af85f10ed100c62d280430a8100560158015046a097439180ad0ef5005600a861d08f21a7c3bd8541095a010c298875b079e0fd434a840b056a1be43b28387084a18343ed81c7112a00d40484015802a1a5413182b50df20e6c4db875b0eda0fd41e7801b00561dec205803105d20e1c212811f0c221834186830b0bfa1f6c48c86a503ea0b8a018c7310062109430885ff0af2022c03a88c8817b1e8c12e84c7058e1ccc1d140158ee600ac3bd8015046a097439180ad84ea02f444840158252010c3ad82e90ef61db434f8531098a15f426180ad010a07c40f682110df204740d5801501b6058c097872310be12d427a812c825f1af433786710ce617f40c08613135a10a419c80dd1106240a096c27d0462269c050827106520f2c3d6830682531db43bd802b025208d412e872304ea0bd43b24129875214c42be8085073d011618e8278808712f41cd8227025214c4021804503ce1ac2088c52d0afa1502015c20d03f6082437c838500561e8c023808503d900ae0fd82090df20e1434a802b06120b5a015c043005604442be87728223082437c83850d2a14c2015c25d0e4604b401582c1022104b647987728057097439186a9046a07ec10486f9070a1a543bd811104ea058c40b86730cea184c2ac842905120dcc0dd834f0a521504237802b0a0204bc096836b00a60c6c27541118ef609d43bd8731064a1d940b58110864b082437c838f022e100c04286b50f450c260f683a305821e8a088c1fb0612082437c83f507520c04499827900ba044c08889e086130fd43bd87310eb607ec0f683a30f46) (ReplayFast.packedGroup 6 0x974295401180b2132c1a68010804f1504013806994fe01dc1fc87a0804f150402c83f906ae2a042958011801a125401380470322003400840598086150403489e10a5e08d43ac820d0a261c3432587df070225cc02c4071881e126c233833880d3003424a84cb004e0974088405f87061db421a827500361a7c0bc8a5d0a7a0f740e8866d0ad60bda022c27b034e011202dc5450a9216bc2d989d504020a443de80e70099016603d813b111d015e34284f30e25010e006873e808315242de8545085a0e0440289d50b72157402682ab053e11141988312806709c41bc4031882a0542013c7730d361dac39f87590c321c342178135041a144c53c864b0caa1f7c2d985590fd601ec1558641004e01340ec85a90335004612e8010805f192c1bb8a2880230044514402b89621372014c1190c0500460088071123d0036014802f001a12cc27788e30a8100360158029005e1d943bd800d0e1e006c3b6898f086a00c439181cd04ea107446e816d0cde0a742b883050162290c1d88278806300a401784c90c4e1502017c00d00562cbc015877b005e0164205802909de15043b284b30e62003416e8225060e17f4138866f0ba6010427b8086805f00ac3bd87310eca263c034876c805700a401884bd11c600bc019802900620034106802b00861a9c39a872716461a143b48237026a11ac286864b0ca219542d980570f62156443b80f508e61dc436186310a8a012c2a585ab01f607041464043841a1f2c3ed8837112a1b3438e402b805e00cc0148031097a0034106843f07ea14c411a89010a26192c3288655008616cc2d687b10ab21cd43938b230d0a1da443b813508d61fdc07a8473005605ac3b88047011a1b0c318816f0442151406f8a1a808700cc01783f5005200c425e8531046a0834289864b0ca219242d987b10fb620dc20786bd0e3a1c5423882dd10da262416a850509b2118c5188550805f00a401884bd11c6010c0198031001a083401484bd080e144c32487db106e00bc02d805f097a14e42e9804109ee09c4043c4cd04be2a0413086b1124e11ac043405b805e144c32488370fb6101c26487690d261cb42e98041070e1e7c16a81f51502149c2a282c7009a1fda017c5130c9220dc3ed8407005e016c352805f844a1cd202dc8e50e5d00be28986530c26192441b87db080e1da434987610e5a174c26a894d005e0b540fa89530a8a05bc12486950a622a041638995009b073c2a54043806600a401884bd001a08341fa80590a6208d454082c7074601d444780f50e3e016a019c00d041a1c4c01986ff00861f3444a4043806600a4018800d097a0fd429882350e26113c37f4033805200c400684bd041a00cc02185530e1100ce0148031001a12f4384820d00b20f0438580330087238c38040338266145a018c0290eee150426488cc805f0f5c4234029805200bc3af800d0d0a1b54389872715ea192c2d9877b040221dc32a85590ca6184c5918135040608dc353838d0a3224dc1208031033609cc20687ae805f0034017870f005224bc391402f841a144c01486490fb6103c01786530c2619443d885391572068421682e905361e2a014c00d00661b543af8af50caa156432986130c9220dc017804d070e00a4203876908260b7c00686d515ea194c309864b0d4e1c4c17489d50a8e17a4021803a809b1dec353800d0e260e3428c804d017a09c423b80c31259010629c82710fe500ce020875b001a1c3c34f802f02c6017c32380590a820f2c1c384ad006619bc33686750bfa27642d785590eca02b40d7892d123209dc2ae40ad8c8e0f3c34a8527076a057c0b940338c8e1504256800d0a7213dc13887f312422a0413085270066060a02fc04102c61d6c006870f042a00bc00d876d136e0edc337866d0b5e15ac02f838713b202b413b80d5061a051206ac56d09aa1202056c00d0e1e0edc337876d00be0e1c2b889d90cea1564336856b0bfe006c34f821505d20e344c7848309020c342a585430b3e17540b889db089607640eb828480bf19d42ac86730c26058c006870f0d3e0e3428c81ff017a09c449681890185010606a800d041a00bc17483cb0a2619243ed87e10ba6036c323805f0a820104256853115020984019c2c106fa00cc05683a281b7144c32488370fb6192c2d7821501b6069c29988370fb616bc1c389190efe15142ec80e712c22b2c37989d50ab9039e14c856c81b7069c299870b14be13541c3823b061a15b206ac02f041a013428986490fb615a405e40c3849200c205ec05907ea003405e8a8104c20b041d189a914760eba05ec3f5025e0284117405987ea191c2a084ad0a620314540405381520164119404d87ea003420283c7014204bc12f8a81058204f2022c1a30dcd00e6353828b031200e419c404387a6084a01cc6c109fe06643734031884a26b416d402f801a00bc01c80310e261dec36a86850e4e1d7c42782370c96080c4774031807200bc00680310e1e1d6c39181cd04ea217402640318062010c2568039005e0034106815d0a26192c32486530b661f6c41b86130f9e174c3f089c11572069c299894d008a080c0ee81e1046a02d429883cf0d2a25ec0b78192808b14240e688fc808700e4017800d025608340ae85130c9619243ed8837082a174c3f0864f09aa270455c81f5070e0b5402940398072)))) (q (q (ReplayFast.packedGroup 6 0xb63af850d0caa15643b4817500fa1c9c1a181d50ca21ec432587df0d4e12b423c8519080a00b4373881b06be02440448125024e00e2016c4050a1a19542ac8769005a0f3c4228363010d00ce008802900fa00344988275157209dc3408717011e083437f85130c961c743ef85b3008210b428986490fb619443d8864b100a1b4c16780330a8a153402681050b25023e03e82750e2e083413a807d0e3a143432986130c921f6c32887b104ee103c3dd808e812b143432986130f760f3c1158088812312b4016408f885a12b436988eb099a0224046c227063a122a044c3cf07f20d5c134808789fe144c1aa8213067100b6016822680fb12b405f807d06ae031203ec62b150208bc118827f02be002c023832107f209aa03dc02d078e017e1fc8046807300e437581070c1613b201cc42d12ae139431784ed0bf20abc2534033885a144c32487db0c961064167893913021522014c029001a1d0401983d107061dec205801b0d8e1d041c183d10ef6102c3b68765131e10d4352805f128602543368723011a15ac12e8497090500ce014800d003600cc01c407192ee1c3a01cc77b0e4609d43b687410eca263c21a81470cde19b4339856b0c26120c0a7814b00721424047403982c61ab43b282750e82033c007c3e3001d00ce014876d0ef6003400d87410d3e00cc21f80390e1e1d944c7843502c6022452f83810cde19b445484e90d5a17f42b583a509020b7c159804d1136178c1f1830e807300a43b68011001a006c3a0877b006612f421f89e1079e0fe41ab8047023228a40d481970eca263c03a8281086a05b40b182b706a20acc2f740298052003401c83a10e8900e601c8160809f04b438b40398f0200e43b48029001a1d141e883830ee21a9c10a80330c9627140278713080e16bc1c183b300e20c342c2404f87060f4432587df072601d432a85590ca21ec43b885af0d4e08542f0825d14521bf405d808d08fa27341dc82190d3a10240df827b126900e610a80290072013c3b0884b00ef0f4420582ed0b062284038c3830fbe01c2027c84b081601da01cc029001a170c47040298066004401487710072193c337893d0ffa1c2c289808704161bd201cc2150052003439e87710d2e004401984bd081e1d84017820d0e16144c2ad848f0c96192417082df05ba16cc3ed872f08e201f42a485450dea167402680ff02aa013c2a6402f915a2782014c029086a1da4014843b087a00e4207820d0a2619243ed86b9024100a601780390066004400680a50ed200a43938091010e01ea048c6a70c361bf42898a790c96194432a81d10fbe1ec42ac847d0fd2103410c82a90472001a043c4bd106100a601780390ed21a9c00880330052083438985130c96194432486530fbe16cc3d888370c26010430280870ab6043c16f873500fa1bf423e85490a8a013407f854f08620ccc0fb407d88d212f447d807d094a030420f836f06f60da4280805d03921262043c5130c9220dc302864b0b661f7c02086510f620854353840500fa1bf423e827b14f2073c2a68249151100a600884bd0bc2278430d83cf07f20d5c44f8029008d01ee342820d14f100be01c802f041a144c32587df0fde19243ed840f03ea244429a870909aa29e42ad8549039e01ec260402f82c200e40088033097a27841e783f906ae011c1068119005e144a03ec4bd013900e600687450b8619f2019c03900fa00343a083d107061dec20586c7001a1d041e8877b0816233c019407d807200343a0838100721dec4c787650eb626dc3b6800d00361d04034c69f02c6022452f84e90cde19b435685fd0ad61bac4de85cf09020b7c07482f880671af429c80330e4500e6286800d00d21d1432986130c2e0034034875f0ee200e403e87130ed21d1432588050d4e194c30987bb10fa12dc3248837021e181406e842880fb01a43b8800d0e8a1d7c3b486a7014a01f4043872680fb085403e403980d21dc43258805001a1d143af876910fa19542ac8649106e1a9c0528605010e01f4106867b008a12dc01c407d801a1d1432488370ed2181428c81d5041a01f2043c42f0c9220dc302864b0b7219443d8856b0fbe20140e88087034a1ef42a488590a9e1992043c2df0aba152c0a684d30bc621ea03ec64b100a1d7c3b4887d0caa156432887b10fbe1a9c022817513fe163c19c86c309fd01de1e883830a6a1af426a8799084a160c308860f0d5a01c62d78393015e2732034c781081e19243ed80690eae24443aa40698c921f6c207800d11ee01c4034876108e2194c30988370c961f7c1c0810f0dd60162034c6530c26192432587db12221a4c0fa87bb0fbe20141c0806880e31cf4166873a80d31bac038886f00b31e34214402d86ae0a1a008c7730a8200440168069099a083428a86490fb61ddc2dd88dd00b101a625985290f8e0324246848b030e0d14023404185e213c2016c7770cfa00b43bb870d001a1cfc0088479041a1454325880510061d643b184d909b6162428a80410c9500b600885410eee099401683cf11a101660348720808712cc246848b0c8a2cc44d0402d84ca0fe41ab87a30f2900463b9801110961ddc013cab30d05004610a85410eee010c0138383002229fc01683cf00f90046021802707061ddc10a854100b20f3c008807700fb0834289870d10d2192403e809080ef) (q (ReplayFast.packedGroup 6 0x9c4433878f079e0f5424a82a311f601fc029403b88d612ac4dc8455007623ec03f82c7022a195c0238081012d032643a80f1099a03aa061c5130c921f6c325802f08d60b144dc80c3018f021c04f89110121030e3f1878f092a238a04dc2450f7e10c2017c015005e1dca016c05b002602c44f2822f008e0324002805d06460c84016402f811e0054046809b0ef61c3c3ad869f02c61d94216802f0cde19b433a86250fc6156414d80c30a9209dc26d8a2f14e900be20c81f5018e1ba43c7863f0cc203f4312802e818f12842518495083211c429a82eb0a92133419c80c3057a199c1b9855908bd030e4eb81b1123a10c2001c0030315030600186b2817f000c3e140bd8006100205dc003026102d600181528163000c13740af8006218a056c0030cd5029e00185da8143000c1b3409f80062ad204ec0031629026600180ec812b000c351409180061dba047c0030a7d023600187788113000c3a1408780061d9a03ec0030ef901ee001875c80ef000c37d405f80061c92014c91111d219b40cf813e8047128c3ec40178a1e23ac00c864b075a050200ac003002a1d74407875f0e0e1a3c207850d00c60a8432e83fb0caa0fa436485591411005600a87630006005438687750eee145432487db0ca21ec4325880510061f8c4eb805e802b000c00a80170ecd005600185150c9620143f18803002a1df4389806510ce0bfc39383cf07aa004c02e83c706460c84011800b01a604040de40238006192c3be80650c561c9a00ac0030a2a19243ed86510f62192c3f18805085a0054388804d08421f4200ac5150c921f6c32887b10dc610b4369864b0b66201400a85490052297c1c480230a8d01c625083e90031017e48e87d080b70fcc25780c480af0c8417940178e121da4349840f0a26192c32487fd0fc61f6c48381b113ae07d400b85090a26192c2d987fd120e1f8c4eb81b10672220c07e81dd0ca6184c2ee81588053275400186a30aba1a2a00ac42d00ae00a4284801480af145432587e313ae19243ed86510f621f42027c5150c921f6c32887b10c9610b440287e3009a19542ac842d0da61b8c3e8804b04a22a5a026c4a30a3e05ec2234023800610b435181cf01fa008c10081dd0bbe112405a85028087143c32487db0b460ce412886d680830ce4173859b0c2900ee27e833f091500ae3ed8387082a174c3bf81f5005500e60018774806b1c3c47687408067000c3bc81630f5100be2ae87bc805309544cb87e4802b143432887b10c921f6c37186d30c961f8c4eb85b313aa15742bf87bd020608140f4401381421a2405f40118bf229540be8014801b0f141918184800f104426a88ea800b056c1e380a70015000e0068003002600143bd87410cb21c3a002c01300060034002820d0a26192c3ef874508ea1c4a002c00d0026083428986490fb6000c0088029095a11e4002840b0fc214d413884cd000e00cc02783d1005d00ce04c81d2800f048c493846b00850016106840b115611e428986490fb6225400287390e061a1c20586530c26192c2d983d707a6001c2848201086220243cc400787a60f5c28986490fb6225423c80050e721c0c343840b03ea19542ac86510f62192c39d841705da10c4124800700b5004e001800d00261d043bd83d1081600cc39188cf112900ce001800d00261d041c183d10ef6102c12e80c711bd004e1068003001a004c3a283d10706004401484ad0a22192c32487df106e0e44153803308a611a4094403380060034009874507a20e0c288864b0fbe0e4432986130b5e1924353802908f21d7c37582ab00661c9c16584070766108c1a986c48067003400980030e8a090c03a83d104ba07b410881ba805f102c1c1864b0c92194c3ef85af0fb60d74309800f07220ecc0fa841705260ffa002c3d108160e0c32487db0009004e1068003002200a42568479001a144c32487db005e0e0c009402f8c921f6c2058895005e1c5a009c40b07a20d7444a8076800b01dc1ae400380520044006800300fa0014019829d00261c8a019c07d095a11ac47d80cd08e6114c09180cb022a0ae4300832107f2027c298807b031e00b604b841e802700340088029000601f4002820d0a26194c3098649106e1f6c32585b30fbe1c9c37f840f0e3a11c438b80410e3a1a0456e829705fa003c30282df08d215242a2804d08e610c407a89f8800b12b4002801308d2197c18e8b31044e17cc02f400380520044006802d0ef61d0403e872304ea01c40168011005201f4391875b0ef600343b2842d02c600cc19582750a7219cc309866f0eca1d0434f8971070218f41e184e903a20b7c00185eb007500ce016877b002200a403e872304ea14e43398613095a2454113402d802200a403e800d00661d14393850d0c9616cc02b8033001a1d14014875f0a1a194c30986510f62004403e87270ed208340168273006a1eec01c83cf012a02242118359103500e6256822701220c7401c865701a2017201cc4ad011900d603e872704e61d7c28686530c2619443d8864b100a1da421684790a32101404883cf07f20d5c023816f0072206c1af856109fe02242e885e7006a129c437810880730d8c31d402d8e8a1d7c28686550ab2194c309864b100a1da403e8727068605d401689150ebe1a9c25684790a32089c195831d0c16295415382290791) (ReplayFast.packedGroup 6 0x19443d8851d0eee1dfc0574001802214343258805100611e409a804500ca14343258805100619443d885af0fc61f7c3248027042a0e1c1ed8a25144e00ac3fa824f0722147419d801d0d9200dc2448001087211042f285870d760d7c0264065826a0044286864b100a200c02286530c26192441b86510f621f8c3ef8083014a1d7c3b4820d015a2aec1f78523040e0ab41e684330f8a10aa022c7450e72011439d404d8622106a023c0190a3e02e41c6804d01b2111c051843701960ea42eb800105d20ac2008c0470022027c47b850d00ca19243aa875f14c21d5a023c011041a00640ab83cf046a0f54013800d813e022c06880b1001a021406a8375008e0aec152841e802f23dc3af87571596083400b40a3803214541e7864b0d320e72022c20d009d004610680c9039611e428a8649002200ae01587688023032428a86510f62192441b864b100a200c2d787e30396009c23c838d026a0854051875f070e128c250842d01c6104c2b78639008a137c0dc8023086e00442a485d705620b740d240a3826a013c1c38415014503260e5813500d61d8c3ac8777041a1a6c027406b804e032402d8013017a011c117808507ee01aa070c1b90325036e07080ca815f1d643b184a30afd00561f983f7018602bc0234011802a004206cc015051d0016418800481af100c00240d585a20012069c8070009034615a8004819f059c002405580aa0012066c11b0009032e00a81068193065400240c582260012061caf3000902fe0f58004817b096c00240b7802a159a042c085000902c60f68004815f046400240a9822e001204fc2110009026e3ed873b01e61d8202fc729077a2b8c41540538956014a021c3db07be1a1c377873900be1cec13680510085025e47b87550eae093c049c6d3021901c61a980dc80af14343258805100619243ed86510f621f8c377873900be1cec028826d00e2015c3e8408b800a042c1774083804e004c31580830015015e0f783fa8017009c009822f04e209fc1d3800b080a015a041c0050a1a192c3f18027046a096c465858d095e02061e780c480cb00140ab89c31099017e10586ee80a7122c24680d7063a0c8406c85c4804f083402f80530eee014c28786490fb6009a029c08100a61c9c056885080a7023c040805300ca0014289864b0c921f8c3ed808310ea125426684cf0c9e201c246848b01ae1714234833e8103014c0408769000a1c9c35384570dfa221c428864b0ca2192432a83eb0fc61ec42ac86dd01161dc423e809b0a920b8420684d111e1022e1f583e90d4e10fc23c802c81030194029808f0a2619243ed8875099a133c075864e80ff133c2dd40738b8619fa029c05300bf017c03e85150c921f6c04f86bc80a7014c393875f0ed214543258805085a1f8c02686dd10a2071432a85590c9220dc32887b10b5a08f43538073048e008c19c89990b0210b4139854905c21f1440c85091106024c4c5405380a61d542898ab90d1e1c6c32586490caa01fc3f187db0ab22b4436e81470cf201d619e86c880a7014c032c0750e39014e216850f0c96194432488050fc61ec43ed8803009a1b8c029806500fe1f42032cadd063e1c5a029c50f0c921f6c21686510f62192c40287e3009a200c029806480ff09d40dc4065871a143c32487db085a19443d886d30dc6192c40287e3009a200c32a85590ca620040db80650a8a1f442eb82510fca02dc3da808b041e04e409b844909f2070a03ac23d155101ce1ea87e480cb1c743408727009e1c6a00ac1d5000b00540028772802b083428980730c961f8c03a8065002a01d6002870c802b00143bb8073041a005400285130c921f6c57e8271081e1a0c15080bd079e05a2039c005007101960028a1f0e7d00ce202803280c70d6c35d4059899a19fa002c1e30009014e3f182470fa100ee2b684cd135500d6161853480671f8c2b5851d09020f3c077402f80661d02002c005005e00d4046402f800a00bc03e80ad05421c4a017c02f000a10fc289864b0c92194c3ed88370c2600ec02980870dca003e3ef809f015e043c007805880a70eac289403b8a2619542ac864b0fc61c0c0448687017e1e3c48e806307d200b639b86c8800b00bc002808d0e1e1dec3b2803b053a1c8c04780530e1e023425588e301d61cc427084e305ba0a0410b8013020200b201dc7650ef60234047803b00a71db400d86da807712ac0da803a800b00bc02980050ed201f435387130dfa093444387e50c9619441e783eb07d21f8c2d987b10f1e1254032877108fa1b8403987350c6213fa039c2c508d21b2c1d180f500ea223a032c07d0f1e1254353808f087e11e407586c911c61334129882b0e6900160478053053a00bc03f85130c9619243f187db000a031c04b80650102297c0394081858a11a404040978d261c2403187608103297c385878f092a114a002c08f01d6133427185350a6e10142058271000a016c009892280ff00bc37688870c921f6c06440738d2e1cbc16e840f0ac9019652f86f480bb0fdc0234053805e023c02987130cfe13340758a6a80a7144c32587e3005e11ac029807d00ca219c3c78727079e0f5424a82a311f601fc054805d06d2107c06980b100e5014e28986490fb6023c01780c300a600ec06340538186144c32487db0c961f8c047802f0192023c235803b0cd2))) (q (ReplayFast.packedGroup 6 0x11c403083c30ce6093c06e84fa801b001c1c383d5082a0cb400683710bf6183c33682250f1a08fa006c0070aae128c212833908ce1832004c0010eca1dec3ad800900161db400d898f00021d041c0842d00d1002e00080028013001c000800f042a1d943ad877b00121be400e826d00a2005a004c00700021dec007875b02c60fec04f80c50012002c02d805d0019002600080070aae1d9421683cf07d200343b6801b131e088c52f855f0cda1f8c2b5800900e21202006c05b017a003200bc001000e1dec4c7801b0eda1d943ad842d002e1bc400586610cc610442ff862d0a921a3424085bd065d005e003855707d60fa422184310b4215242088028801f00042ab80070e461dec13a823d0eca1d6c216800f0df209b40288963134a08242e685cb00da17fc3f181c503dd004600080070ef6006c4c78a66801f00042ab8007026a1c8c3bd8275047a1d6c2168163102e296443083fb0ce619d419e84a30862184c2ac85a70bd210a414481c10092067403782e480170004003877b0eda263c45f400780020232002c0850d220152000c0070002021c03e87810c921f6c37286530c2620dc3258089001e01f2000c001000e00e2000c00b000e083404380010122001c03f807c8003002c00380270002001403b808700fa025435f88e301761e0420a85650c91002e0138001000e01f400987810c921f6c0634007841a001c3bb8007003e1d8a003c00b000e145432587df0fde19542ac86510f621f8c00080110ed21dc43fa87c1002e11f436186fd046a035a008c5150c961f7c3f7838d0c921f8c00c809b0a2a19243ed80110c961f8c3fa86510f6210d436980168033145432587e30fea1f7c3f786550ab219243ed87610dca0e0439b81b28017002c23c80070a2a192c3ef87ef071a1f8c3fa85150caa156432587df000210fc0568abb00320cec016400b88f2001c28a864b0fbe1fbc32487db0fc61fd400583db144e0b4c01584170c1205fc37284ff06760ce2005c0010956009c055800b046a02f404088ca802f13fc2a486e1003219741f685c6800f145432487db0ca21ec40008027002e001c39d87450d0e170c39e805f0d5e106452280cf05f61bba003c007004e000400280170d4e1da437e87710a2a19443d887c108fa19542ac8027042a1efc39b827b01c1001e00b85150caa156432487db0ffa007c3b0840f000e00443df89070e6e254a00fc5150c921f6c32985570caa1564309864b0fc61ff437284190b7d0016054846b000a12fc34880850185005e28a86490fb6192c2d78001002e12ac069873b0e8a1b9420c801f011e01640294017800211e428a86490fb6009c00980170055007e01382150b760e1c20a803a802f12ac471808f01d613342e986d10e69004e009805b011e03ac066827f0cad005600a83a2802309dc4ae40018002021c000807d002202243c086530c2619243ed88370ca21ec4325807b0dc6003a008c0010072004400b8001041a01f404e85ba802f00040438011014e024403d8027042a01f404e820d0a2a23ac555864b0ca21924402856b0f621f6c37180b50da61584025836d0b3a16f42cb819f10b20392008c011000201f403d8087085a083428a86510c92194c3d887db0c261b8c36985a30bce021c008807d08161adc17480c08023009c035801c8003008c00888f7039600040138215041a005c28980190cba213432586510c920f7c1f0824f003e15ac3d887db0672009437e87690ee203e423e8040804b1f4401887608047004447b81cb0002008c10685130032055c127864b0ca2192405c88050f6220dc40180250e8a1bf43b48771014a0fb423e87c503250096011820d0a26192c40280110396006405087e7004a21f4039402580020834289864b100a200c32487db0ca21ec43fe81cb02ae093c00c88f70142015c04980988047009c00888f7039608541c6820d0a2600640ab864b0c920f3c05c88050fc61f6c401824f0046111422381c5054e10dc22183010bae011c17480f9056202dc14a402391ee072c3aa875f0eae2b2c010c03312210046008850d0c921f6c325880510061ff43f186530c2619542ac820d0eee1cdc40482570dca1d8a008c47900020084012838700461434008864b0c921a1c39c873b0dde06dc02181c6804700043a286fd0ebe1a9c3b4861b07b607dc44f8517085a0abc15580790c961944324803d100a15543d88837088e00fc20980230a910096000820d0a2a192c40288030c9220dc32887b10aaa1f8c3ef8021006e1d1437e875f0ed202b455d87f50c0a084c15580248087010c2734037810600860138001003a11e410685150c9200ac10685150c96201440186490fb616bc01383d500321f9411a81810ebe10b4033401d80b6004c05e8231045e06ac0f980be80230e0c1ed8027042a143446588430c96094412780210fc616bc28e833b006e12242f2858711260a4c0314001800223dc0e58011026a14340ab864b0ca219243fe88050fc615ac3d887db10061bc402280b907b60fb412780370bca007404b804d088a0aac426837f0286037c065401d814a00743af404d8002072c0088157026a14343258805100601143f186f107da19243ed86510f621ff404b804f0135007642680db1271000600880010e7e0f9439f850d0c961f8c3ef818d0702201440186490fb6) (q (ReplayFast.packedGroup 3 0x3c11284cd0bfa2422005c01b131e1142002c0010ef61d94008800500161db400d898f086a00043bd802f046a0032002c001000e0044004877b0eca005c009876d003610d400287311056188c3d886710041001623482c5000a0052009c0090026004600380010e4608f401780010ef61c8c13a80090eca005c46e866f0cda18943f185ad002200040038557047a10fc23c84ab11c61cc441585070b321b744cf821f016601d200bc0010ef60024266898f001f023c075400d8002001c3a083e5113a03dc33182710c5a29a2004c00100121d94000875b00021dec0038557082a0e1c19683d509d20fec006827709b6) (ReplayFast.packedGroup 1 0x180010ee5000e000800700121d04002877b0006102c00d898f006900260038001000a1dec0058001001200143b280010ef6105425588e30e62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R u32 Z1388 32),(R Z2377 u112 112),Z3733⟩,⟨Z454,(R (R Z1584 u96 96) u127 127),(R Z2721 u61 61),Z3911⟩,⟨Z858,Z1850,Z2908,Z4051⟩,⟨Z1079,(R u57 (R u43 Z2067 43) 57),Z3441,Z1079⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1453 u61 61),(R u48 Z2437 48),Z3784⟩,⟨Z616,(R u65 Z1670 65),Z2770,(R Z3934 u124 124)⟩,⟨Z898,Z1892,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4086 u56 56)⟩,⟨(R u7 Z1124 7),(R (R Z2167 u105 105) u122 122),Z3524,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1487,Z2547,Z3835⟩,⟨(R u70 Z668 70),Z1730,Z2792,(R Z3972 u56 56)⟩,⟨Z995,(R u70 Z1938 70),(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127),(R Z4120 u124 124)⟩,⟨(R Z1186 u56 56),Z2311,Z3602,(R Z1186 u56 56)⟩⟩,⟨⟨Z315,Z1517,(R (R Z2616 u52 52) u59 59),Z3876⟩,⟨(R u1 Z800 1),(R u43 Z1763 43),Z2835,(R Z4009 u124 124)⟩,⟨Z1041,(R u7 Z1977 7),Z3375,(R Z4153 u115 115)⟩,⟨(R Z1293 u58 58),Z2339,Z3663,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u12 Z1392 12) 32),(R u48 Z2384 48),Z3749⟩,⟨(R Z469 u76 76),(R (R u32 (R Z1611 u16 16) 32) u64 64),Z2742,Z3918⟩,⟨Z868,Z1864,(R u57 Z2928 57),(R Z4057 u115 115)⟩,⟨(R u70 Z1093 70),(R u57 (R u43 Z2078 43) 57),Z3458,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1462,(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3791⟩,⟨Z625,Z1698,(R Z2779 u56 56),(R Z3938 u127 127)⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1903 u69 69),(R (R Z3205 u122 122) u125 125),Z4102⟩,⟨(R u71 Z1139 71),(R (R (R (R Z2274 u76 76) u107 107) u112 112) u124 124),Z3547,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 Z297 7),(R u32 Z1492 32),(R (R Z2565 u52 52) u58 58),Z3858⟩,⟨(R u70 Z679 70),Z1741,Z2797,Z3982⟩,⟨Z1004,(R u70 Z1949 70),Z3320,(R Z4134 u115 115)⟩,⟨Z1202,(R Z2326 u125 125),Z3614,Z1202⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1529 u96 96),Z2685,Z3880⟩,⟨(R u1 Z809 1),Z1799,(R (R Z2857 u115 115) u127 127),(R Z4014 u127 127)⟩,⟨(R Z1051 u69 69),(R u71 Z1999 71),Z3382,(R (R Z4157 u115 115) u127 127)⟩,⟨(R Z1316 u89 89),(R u48 Z2343 48),Z3690,(R Z1316 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1403 91),(R u48 Z2390 48),Z3760⟩,⟨(R (R (R Z601 u5 5) u9 9) u15 15),(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),Z3926⟩,⟨Z880,(R Z1875 u5 5),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4061⟩,⟨(R u70 Z1102 70),(R (R Z2138 u44 44) u58 58),Z3495,(R u70 Z1102 70)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z1479 u89 89) u125 125),(R u57 Z2496 57),Z3811⟩,⟨(R u6 Z641 6),Z1715,Z2783,Z3948⟩,⟨(R u91 Z935 91),(R u6 Z1915 6),(R (R Z3209 u122 122) u125 125),(R Z4110 u124 124)⟩,⟨(R u71 Z1152 71),Z2294,Z3563,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1497 32),Z2586,Z3862⟩,⟨(R u71 Z727 71),Z1745,Z2818,Z3998⟩,⟨(R Z1025 u5 5),Z1958,Z3331,Z4138⟩,⟨(R u57 Z1234 57),(R u48 Z2330 48),Z3620,(R u57 Z1234 57)⟩⟩,⟨⟨(R u65 Z399 65),Z1534,(R (R Z2694 u115 115) u124 124),Z3884⟩,⟨(R u65 Z830 65),(R (R Z1824 u44 44) u52 52),Z2892,Z4041⟩,⟨(R u6 Z1060 6),Z2005,Z3388,(R Z4161 u127 127)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2354,Z3710,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1436,(R u43 Z2399 43),Z3776⟩,⟨Z609,(R u1 Z1653 1),Z2759,Z3930⟩,⟨Z889,Z1883,Z3158,Z4081⟩,⟨(R u7 Z1116 7),Z2158,Z3512,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1483 32),(R u57 Z2503 57),Z3824⟩,⟨(R u6 Z653 6),Z1722,Z2787,Z3962⟩,⟨Z963,(R u6 Z1923 6),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4116⟩,⟨Z1158,(R Z2301 u61 61),Z3591,Z1158⟩⟩,⟨⟨(R u71 Z311 71),Z1512,(R (R Z2592 u113 113) u122 122),Z3868⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),(R u43 Z1751 43),Z2823,(R Z4004 u115 115)⟩,⟨Z1034,(R u7 Z1968 7),Z3339,(R Z4149 u56 56)⟩,⟨Z1274,Z2334,Z3645,Z1274⟩⟩,⟨⟨(R u12 Z434 12),Z1549,Z2700,Z3900⟩,⟨Z849,Z1837,Z2903,(R Z4045 u124 124)⟩,⟨(R u6 Z1073 6),(R Z2034 u56 56),Z3434,(R Z4165 u124 124)⟩,⟨(R u91 (R (R Z1369 u75 75) u89 89) 91),Z2363,Z3716,(R u91 (R (R Z1369 u75 75) u89 89) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u12 Z1389 12),(R Z2381 u112 112),Z3735⟩,⟨Z457,(R u32 Z1588 32),(R Z2722 u61 61),Z3912⟩,⟨Z860,Z1851,Z2909,Z4052⟩,⟨(R u70 Z1086 70),(R u57 Z2070 57),Z3443,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1454 u61 61),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3786⟩,⟨Z618,(R u65 Z1673 65),Z2771,Z3935⟩,⟨Z902,Z1895,(R (R Z3184 u58 58) u64 64),(R Z4087 u124 124)⟩,⟨(R u7 Z1127 7),(R (R Z2168 u105 105) u122 122),Z3531,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1488,Z2548,Z3837⟩,⟨(R u70 Z670 70),Z1731,Z2793,(R Z3974 u124 124)⟩,⟨Z998,(R u70 Z1940 70),Z3317,Z4121⟩,⟨Z1190,Z2317,Z3610,Z1190⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1525,(R (R Z2618 u52 52) u59 59),Z3877⟩,⟨(R u1 Z802 1),(R Z1769 u3 3),Z2836,(R Z4010 u124 124)⟩,⟨Z1043,(R u7 Z1978 7),Z3376,(R (R Z4154 u56 56) u115 115)⟩,⟨(R Z1295 u58 58),(R u48 Z2340 48),Z3665,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1393 32),(R u48 Z2385 48),Z3756⟩,⟨(R (R (R u12 Z553 12) u16 16) u44 44),(R (R u32 (R Z1612 u16 16) 32) u64 64),(R (R Z2747 u113 113) u125 125),Z3921⟩,⟨Z873,Z1866,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4058⟩,⟨(R u70 Z1095 70),(R u57 Z2081 57),Z3477,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1468,(R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64),Z3803⟩,⟨(R Z627 u69 69),Z1701,Z2780,Z3941⟩,⟨Z925,Z1905,(R (R Z3206 u122 122) u125 125),Z4106⟩,⟨(R u71 Z1142 71),Z2276,Z3550,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R u32 Z1493 32),(R Z2566 u58 58),Z3859⟩,⟨Z682,Z1742,Z2802,Z3991⟩,⟨Z1013,(R u70 Z1950 70),Z3321,Z4135⟩,⟨(R Z1210 u96 96),(R (R Z2327 u105 105) u125 125),Z3615,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1530 u96 96),Z2686,Z3881⟩,⟨Z814,Z1800,(R (R Z2858 u115 115) u127 127),Z4032⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),Z3384,(R Z4158 u56 56)⟩,⟨(R (R Z1317 u89 89) u122 122),(R u48 Z2345 48),Z3696,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1427 u76 76) u96 96) u124 124),(R u43 Z2393 43),Z3762⟩,⟨(R (R (R Z602 u5 5) u9 9) u15 15),(R u1 Z1647 1),(R (R Z2752 u113 113) u125 125),(R Z3927 u115 115)⟩,⟨Z882,(R Z1876 u5 5),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z4062 u127 127)⟩,⟨(R u70 Z1103 70),(R (R Z2140 u44 44) u58 58),Z3500,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1480 u89 89) u125 125),(R u57 Z2497 57),Z3816⟩,⟨(R u6 Z642 6),Z1716,Z2784,Z3952⟩,⟨(R Z947 u115 115),(R u6 Z1918 6),Z3231,Z4111⟩,⟨(R u71 Z1153 71),(R Z2297 u61 61),Z3564,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z308 71),Z1499,(R (R Z2588 u113 113) u122 122),Z3863⟩,⟨(R u71 Z732 71),Z1746,Z2819,Z4001⟩,⟨(R Z1027 u5 5),(R u7 Z1962 7),Z3333,(R Z4139 u127 127)⟩,⟨(R (R Z1237 u9 9) u27 27),(R u48 Z2331 48),Z3623,(R (R Z1237 u9 9) u27 27)⟩⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),(R u32 Z1536 32),(R (R Z2695 u115 115) u124 124),Z3885⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1825 u44 44) u52 52),Z2896,(R Z4042 u115 115)⟩,⟨(R u6 Z1067 6),Z2011,Z3390,(R (R Z4162 u56 56) u124 124)⟩,⟨(R u123 (R u91 Z1355 91) 123),Z2360,Z3712,(R u123 (R u91 Z1355 91) 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1440,(R (R (R Z2429 u107 107) u112 112) u127 127),Z3778⟩,⟨Z610,(R u1 Z1655 1),Z2760,(R Z3931 u56 56)⟩,⟨Z892,Z1884,Z3178,Z4083⟩,⟨(R u7 Z1118 7),Z2161,Z3517,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1484 32),(R u57 Z2505 57),Z3825⟩,⟨(R Z656 u16 16),Z1724,Z2788,Z3966⟩,⟨(R Z973 u52 52),(R u6 Z1924 6),(R (R Z3236 u59 59) u64 64),(R Z4117 u115 115)⟩,⟨Z1163,(R Z2302 u61 61),Z3593,Z1163⟩⟩,⟨⟨(R u71 Z312 71),Z1513,(R Z2593 u122 122),Z3873⟩,⟨Z792,Z1752,Z2824,Z4005⟩,⟨Z1035,(R u7 Z1973 7),Z3341,(R Z4150 u124 124)⟩,⟨Z1277,Z2335,Z3656,Z1277⟩⟩,⟨⟨(R u12 Z437 12),(R (R Z1560 u15 15) u27 27),Z2703,Z3901⟩,⟨Z850,Z1839,Z2905,Z4046⟩,⟨(R u6 Z1074 6),Z2043,Z3436,(R (R Z4166 u124 124) u127 127)⟩,⟨Z1375,Z2365,Z3718,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1390,Z2382,Z3739⟩,⟨Z466,(R (R u32 Z1609 32) u64 64),(R Z2725 u61 61),Z3916⟩,⟨Z863,Z1852,(R u57 Z2926 57),Z4054⟩,⟨(R u70 Z1089 70),(R u57 Z2072 57),Z3445,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1456,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3787⟩,⟨Z619,(R (R Z1687 u105 105) u113 113),(R Z2776 u56 56),Z3936⟩,⟨Z905,(R Z1900 u69 69),Z3198,Z4088⟩,⟨(R u7 Z1129 7),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3545,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z279 70),Z1490,(R (R Z2562 u52 52) u58 58),Z3840⟩,⟨(R u70 Z676 70),Z1733,Z2794,Z3976⟩,⟨Z999,(R u70 Z1941 70),Z3318,(R Z4122 u127 127)⟩,⟨Z1193,(R (R Z2323 u105 105) u125 125),Z3611,Z1193⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1526,(R (R Z2619 u52 52) u59 59),Z3878⟩,⟨(R u1 Z804 1),(R (R Z1796 u107 107) u115 115),(R (R Z2853 u115 115) u127 127),Z4012⟩,⟨Z1045,(R u71 Z1988 71),Z3378,(R (R Z4155 u115 115) u124 124)⟩,⟨Z1307,(R u48 Z2341 48),Z3670,Z1307⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R u12 Z1394 12) 32),(R u48 (R u43 Z2387 43) 48),Z3758⟩,⟨Z580,(R (R u32 (R Z1613 u16 16) 32) u64 64),(R (R Z2748 u113 113) u125 125),Z3922⟩,⟨Z875,Z1869,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4059 u56 56)⟩,⟨(R u70 Z1097 70),Z2117,Z3488,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1476 u89 89) u125 125),(R u57 Z2490 57),Z3806⟩,⟨Z633,Z1707,Z2781,Z3942⟩,⟨(R u91 Z926 91),(R u6 Z1909 6),(R (R Z3207 u122 122) u125 125),(R Z4107 u115 115)⟩,⟨(R u71 Z1144 71),Z2278,Z3553,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u32 Z1494 32),(R (R Z2567 u52 52) u58 58),Z3860⟩,⟨(R u71 Z720 71),Z1743,Z2806,Z3992⟩,⟨Z1019,(R u70 Z1951 70),Z3327,(R Z4136 u56 56)⟩,⟨(R u57 Z1223 57),(R (R Z2328 u105 105) u125 125),Z3616,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1531 u96 96),Z2689,Z3882⟩,⟨(R u65 Z821 65),(R (R Z1820 u44 44) u52 52),Z2887,Z4034⟩,⟨(R Z1056 u69 69),(R u71 Z2002 71),Z3385,(R Z4159 u124 124)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2346,Z3707,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,(R u43 Z2394 43),Z3763⟩,⟨(R (R (R Z606 u5 5) u9 9) u15 15),(R u1 Z1649 1),Z2753,(R Z3928 u115 115)⟩,⟨Z884,Z1880,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4078⟩,⟨Z1105,(R (R Z2141 u44 44) u58 58),Z3501,Z1105⟩⟩,⟨⟨(R u6 Z262 6),Z1481,(R u57 Z2499 57),Z3817⟩,⟨(R u6 Z650 6),Z1720,Z2785,Z3956⟩,⟨Z951,(R u6 Z1920 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4112 u127 127)⟩,⟨(R u71 Z1155 71),(R Z2299 u61 61),Z3566,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1500,(R (R Z2589 u113 113) u122 122),Z3864⟩,⟨(R Z735 u75 75),(R u43 Z1748 43),Z2820,Z4002⟩,⟨(R Z1028 u5 5),(R u7 Z1965 7),Z3335,(R Z4147 u115 115)⟩,⟨Z1269,(R u48 Z2332 48),Z3632,Z1269⟩⟩,⟨⟨Z421,(R u32 Z1538 32),(R (R Z2697 u115 115) u124 124),Z3886⟩,⟨Z845,Z1828,Z2899,Z4043⟩,⟨(R u6 Z1069 6),(R u48 Z2016 48),Z3415,(R Z4163 u56 56)⟩,⟨(R u123 (R u91 Z1357 91) 123),Z2361,Z3713,(R u123 (R u91 Z1357 91) 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1450 u61 61),(R (R (R Z2431 u107 107) u112 112) u127 127),Z3780⟩,⟨Z612,(R u1 Z1656 1),Z2761,(R Z3932 u56 56)⟩,⟨Z894,Z1886,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4084 u115 115)⟩,⟨(R u7 Z1120 7),(R (R Z2164 u105 105) u122 122),Z3519,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1485 32),(R u57 Z2506 57),Z3830⟩,⟨(R u70 Z664 70),Z1725,Z2790,(R Z3968 u115 115)⟩,⟨Z981,(R u6 Z1925 6),(R (R Z3237 u59 59) u61 61),Z4118⟩,⟨(R u32 Z1168 32),Z2304,Z3596,(R u32 Z1168 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1514,Z2613,Z3874⟩,⟨(R u1 Z795 1),(R u43 Z1754 43),(R Z2829 u56 56),Z4006⟩,⟨Z1037,(R u7 Z1974 7),Z3372,Z4151⟩,⟨(R Z1291 u58 58),Z2336,Z3658,(R Z1291 u58 58)⟩⟩,⟨⟨Z440,(R u91 Z1571 91),Z2704,Z3906⟩,⟨Z854,Z1847,Z2906,(R Z4047 u127 127)⟩,⟨(R u6 Z1076 6),Z2049,Z3437,(R Z4167 u127 127)⟩,⟨(R u32 Z1386 32),Z2372,Z3719,(R u32 Z1386 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u12 Z1391 12),(R u48 (R u43 Z2383 43) 48),Z3746⟩,⟨(R Z468 u76 76),(R (R u32 (R Z1610 u16 16) 32) u64 64),(R Z2726 u61 61),Z3917⟩,⟨Z866,Z1860,(R u57 Z2927 57),Z4056⟩,⟨(R u70 Z1091 70),(R u57 (R u43 Z2076 43) 57),Z3446,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1457,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3789⟩,⟨Z622,Z1693,(R Z2777 u56 56),(R Z3937 u127 127)⟩,⟨Z911,(R Z1901 u69 69),Z3200,(R Z4089 u127 127)⟩,⟨(R u7 Z1130 7),(R (R (R (R Z2272 u76 76) u107 107) u112 112) u124 124),Z3546,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1491,(R (R Z2563 u52 52) u58 58),Z3854⟩,⟨(R u70 Z677 70),Z1736,Z2796,(R Z3978 u127 127)⟩,⟨Z1003,(R u70 Z1944 70),Z3319,Z4133⟩,⟨Z1196,(R (R Z2325 u105 105) u125 125),Z3613,Z1196⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1528 u96 96),(R Z2620 u59 59),Z3879⟩,⟨(R u1 Z806 1),(R (R Z1798 u107 107) u115 115),(R (R Z2854 u115 115) u127 127),(R Z4013 u127 127)⟩,⟨Z1048,(R u71 Z1993 71),Z3380,(R Z4156 u115 115)⟩,⟨Z1312,(R u48 Z2342 48),Z3689,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u12 Z1395 12),(R u48 (R u43 Z2388 43) 48),Z3759⟩,⟨Z590,Z1640,(R Z2750 u125 125),Z3925⟩,⟨Z876,(R Z1874 u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4060 u124 124)⟩,⟨(R u70 Z1100 70),Z2126,Z3491,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1477 u89 89) u125 125),(R u57 Z2493 57),Z3810⟩,⟨(R u6 Z638 6),Z1710,Z2782,Z3946⟩,⟨(R u91 Z929 91),(R u6 Z1912 6),(R Z3208 u125 125),Z4108⟩,⟨(R u71 Z1150 71),Z2285,Z3560,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1496 32),Z2583,Z3861⟩,⟨(R u71 Z726 71),Z1744,Z2817,Z3994⟩,⟨Z1022,Z1952,Z3328,(R Z4137 u124 124)⟩,⟨(R u57 Z1225 57),Z2329,Z3619,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1533 u96 96),Z2692,Z3883⟩,⟨(R u65 Z824 65),(R (R Z1823 u44 44) u52 52),Z2890,Z4037⟩,⟨Z1057,(R u71 Z2004 71),Z3386,Z4160⟩,⟨(R (R Z1319 u89 89) u122 122),Z2348,Z3708,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1434,Z2396,Z3775⟩,⟨Z607,(R u1 Z1650 1),Z2758,Z3929⟩,⟨Z886,Z1881,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4079⟩,⟨(R u7 Z1113 7),(R (R Z2143 u44 44) u58 58),Z3505,(R u7 Z1113 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1482 32),(R u57 Z2502 57),Z3823⟩,⟨(R u6 Z651 6),Z1721,Z2786,Z3958⟩,⟨Z957,(R u6 Z1921 6),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4114⟩,⟨(R u71 Z1156 71),(R Z2300 u61 61),Z3569,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1506,(R (R Z2591 u113 113) u122 122),Z3866⟩,⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z1749,Z2821,(R Z4003 u115 115)⟩,⟨Z1032,(R u7 Z1967 7),Z3337,Z4148⟩,⟨Z1271,(R u48 Z2333 48),Z3635,Z1271⟩⟩,⟨⟨(R u12 Z433 12),(R u32 Z1543 32),(R (R Z2698 u115 115) u124 124),Z3896⟩,⟨Z847,Z1836,Z2902,(R Z4044 u56 56)⟩,⟨(R u6 Z1071 6),(R u48 Z2022 48),Z3432,(R (R Z4164 u56 56) u127 127)⟩,⟨(R u123 (R u91 Z1366 91) 123),Z2362,Z3715,(R u123 (R u91 Z1366 91) 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1451 u61 61),(R (R (R Z2433 u107 107) u112 112) u127 127),Z3782⟩,⟨Z613,Z1661,Z2762,(R Z3933 u124 124)⟩,⟨Z895,Z1890,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4085⟩,⟨(R u7 Z1122 7),(R (R Z2166 u105 105) u122 122),Z3521,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z275 70),Z1486,Z2541,Z3833⟩,⟨(R u70 Z667 70),Z1727,Z2791,Z3970⟩,⟨Z984,(R u70 Z1935 70),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127),(R Z4119 u56 56)⟩,⟨(R u32 Z1174 32),Z2306,Z3598,(R u32 Z1174 32)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1516,(R (R Z2615 u52 52) u59 59),Z3875⟩,⟨(R u1 Z798 1),(R u43 Z1760 43),(R Z2830 u56 56),(R Z4008 u56 56)⟩,⟨Z1039,(R u7 Z1976 7),Z3373,(R Z4152 u127 127)⟩,⟨(R Z1292 u58 58),Z2337,Z3661,(R Z1292 u58 58)⟩⟩,⟨⟨(R Z446 u9 9),(R u91 Z1572 91),Z2710,Z3908⟩,⟨Z856,Z1848,Z2907,Z4049⟩,⟨(R u6 Z1077 6),(R Z2059 u112 112),Z3439,(R u6 Z1077 6)⟩,⟨(R u32 (R u12 Z1387 12) 32),Z2374,Z3721,(R u32 (R u12 Z1387 12) 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
