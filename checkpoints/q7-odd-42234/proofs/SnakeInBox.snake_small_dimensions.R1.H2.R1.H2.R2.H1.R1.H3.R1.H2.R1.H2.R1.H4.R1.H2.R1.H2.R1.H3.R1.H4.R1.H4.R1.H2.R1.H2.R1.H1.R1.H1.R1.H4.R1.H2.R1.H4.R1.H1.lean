import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419347121) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 10201735192) (lf 95119098552483) (lf 95119098552483)) (lf 292768064398032928) (lf 6241869853)) (node (node (lf 647199) (lf 141304358969569) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 119858981978166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 436900847076180000)) (node (node (lf 118209782210711) (lf 3227943) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (lf 14027432133) (lf 57731273269289)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 122610110881991) (lf 139104396091621))) (node (node (node (lf 172037) (lf 17249018089) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 15033573472) (lf 56628003266595) (lf 56628003266595)) (lf 1597507) (lf 1135028616763637916)) (node (node (lf 401425) (lf 9482770506747171700928) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 15704997946) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 119307280507017) (lf 3326271) (lf 119307280507017) (lf 119307280507017)) (node (lf 4026826772) (lf 17047568510) (lf 4026826772) (lf 4026826772)) (lf 14027448519) (lf 132506789404841)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 66526963769431) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 1702429936700833850) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 100065759117336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6778593349) (lf 69825364418591)) (node (node (lf 1677893651) (lf 3227913) (lf 1677893651) (lf 1677893651)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 10404368998033204142098) (lf 3342673) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 62128917192777) (lf 9150634525732254580904)) (node (node (lf 106113677910173) (lf 10201653272) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 136904298930391) (lf 131407411994799))) (node (node (node (lf 630829) (lf 8523735135) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 105564391079976) (lf 101716705222823) (lf 101716705222823)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3227927) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 130857454854342)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 8855446076609772716176) (lf 68727060930637)) (node (node (lf 23092294615075) (lf 15033491552) (lf 23092294615075) (lf 23092294615075)) (lf 34638576148527) (lf 423388948615217178) (lf 508967238281003088)))) (node (node (node (node (lf 1204357) (lf 141303419117745) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 12215001142) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 1433745) (lf 141304358772929) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 15704965174) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8486430125394151096454) (lf 123710025212121)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 131956697071716) (lf 132504104607917) (lf 132504104607917)) (lf 15906480325) (lf 66527500738633)) (node (node (lf 2214846491) (lf 12885426181) (lf 2214846491) (lf 2214846491)) (lf 4228341803) (lf 122060287959238) (lf 139104396091565))) (node (node (node (lf 1220741) (lf 16712016057) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 1450129) (lf 9482761497348356702400) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 139650460008506) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34088619008038) (lf 138555109113976) (lf 34088619008038) (lf 34088619008038)) (lf 14966972619) (lf 136905372803301)) (node (node (lf 999887088878043286) (lf 16107044869) (lf 999887088878043286) (lf 999887088878043286)) (lf 4362575901) (lf 66526426882073) (lf 13503584176538181550126))) (node (node (node (lf 79791760605864921497911300) (lf 8389369917) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 1946361877) (lf 3244301) (lf 1946361877) (lf 1946361877)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50033081278531) (lf 1062977070777794724)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 123709085573325) (lf 131407546245291)) (node (node (lf 123708011454623) (lf 12214919222) (lf 123708011454623) (lf 123708011454623)) (lf 1135012671898730652) (lf 136903762043033) (lf 140203773452463))) (node (node (node (lf 1679505) (lf 69826371108926) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 123156577386536) (lf 128104447402121) (lf 128104447402121)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 1071984270166769830)) (node (node (lf 6241394717) (lf 3309947) (lf 6241394717) (lf 6241394717)) (lf 101717107875993) (lf 6174736452) (lf 13429734148748914294828)) (node (node (lf 93469629776035) (lf 15436144742) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672799) (lf 122610245001371) (lf 508967238012370992)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 12886089792) (lf 1368103) (lf 1368103)) (lf 141300197695649) (lf 123709890977997)) (node (node (lf 1695879) (lf 141304224686305) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 139650191573046) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 48932092846103) (lf 3211569) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855301943827497320592) (lf 15705358438) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436465223) (lf 66528037642281)) (node (node (lf 2080595991) (lf 14362001413) (lf 2080595991) (lf 2080595991)) (lf 12617998490) (lf 999917878962077846) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 141303956054201) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 69825498701911)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 128106595147913) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3227975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12349530278) (lf 16040845519) (lf 128108474212521)) (node (node (lf 53330676293663) (lf 16912449541) (lf 53330676293663) (lf 53330676293663)) (lf 8389107757) (lf 8120901705) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 17249050813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2066251531580122365960) (lf 126454038577176) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 60480119693350)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 4362543129) (lf 123709085556937) (lf 130857723322538)) (node (node (lf 123708011454617) (lf 12886007872) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244527) (lf 136903761928345) (lf 9372026984762365821102))) (node (node (node (lf 1417373) (lf 17181958366) (lf 1417373) (lf 1417373)) (node (lf 101716705222793) (lf 131952670539816) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 9371950412022486253726)) (node (node (lf 100615582834835) (lf 3211553) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 136354072559706) (lf 62126769446957) (lf 62126769446957)) (lf 7315529805) (lf 66527500755045)) (node (node (lf 10805813403) (lf 1106053) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 1761367) (lf 139104396091627)) (node (node (lf 3020202019) (lf 16107233392) (lf 3020202019) (lf 3020202019)) (lf 1581121) (lf 999920078253801626) (lf 132507192107185)))) (node (node (node (node (lf 1597603) (lf 2040037) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 14362484822) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620096901280) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 141303956250817) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 119859250413626) (lf 129205167055019) (lf 129205167055019)) (lf 3246987285079943315464) (lf 123709890896033)) (node (node (lf 3246879176145877762056) (lf 3309885) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4093943829) (lf 139653412798566) (lf 4093943829) (lf 4093943829)) (lf 6375989319) (lf 128108608659657)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 5973401673) (lf 62129856897103))) (node (node (node (lf 1122439) (lf 1024059) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 55530505150531) (lf 52232909938767)) (node (node (lf 10403094675) (lf 3326211) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 131954281152576) (lf 12684992683) (lf 12684992683)) (lf 128107668971721) (lf 59380608049188)) (node (node (lf 50029725442067) (lf 3195211) (lf 50029725442067) (lf 50029725442067)) (lf 12282282134) (lf 62127843434569) (lf 136904835670185)) (node (node (lf 53330676293657) (lf 1187847) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 53332287234073) (lf 140203907735759))) (node (node (node (lf 237573) (lf 16980484285) (lf 237573) (lf 237573)) (node (lf 3837174995301750325256) (lf 138548666662936) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 1630279) (lf 122610245099727)) (node (node (lf 30238247673875) (lf 3293455) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639513) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 8265006124671624741008) (lf 14362402902) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 1117015867454455960) (lf 62129856946257))) (node (node (node (lf 253969) (lf 141304359002353) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 102266795671606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 118209782161559) (lf 3195173) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 14027432139) (lf 62129454243913)) (node (node (lf 10805813397) (lf 10200743941) (lf 10805813397) (lf 10805813397)) (lf 1116998273120780456) (lf 51682952798230) (lf 130307900350669)) (node (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 35738221944865) (lf 6510321755) (lf 132507191877809))))) (node (node (node (node (node (lf 548883) (lf 132507057660081) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 11274616849) (lf 125905424130211) (lf 125905424130211)) (lf 292766964886405152) (lf 6510321741)) (node (node (lf 647215) (lf 141304358969537) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 436900847076114464)) (node (node (lf 6715326495144419672198) (lf 3309863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607919) (lf 139653010145376) (lf 132504104607919) (lf 132504104607919)) (lf 14832771277) (lf 66528037642341)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 4228358203) (lf 122610110881943) (lf 132507057823949))) (node (node (node (lf 303109) (lf 17249018073) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 15301640209) (lf 56628540137507) (lf 56628540137507)) (lf 4765294659) (lf 1135030266232406172)) (node (node (lf 663569) (lf 9482770506747171569856) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 141302345375905)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 32989107224596) (lf 136355548954736) (lf 32989107224596) (lf 32989107224596)) (lf 14966989007) (lf 136904835915977)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 53332287348761) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 102264782405656) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6778626117) (lf 105784551419033653416149022)) (node (node (lf 1677893651) (lf 3260681) (lf 1677893651) (lf 1677893651)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 15638241477)) (node (node (lf 10404369013426501156891) (lf 3277149) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639543) (lf 101553310987325458780586000) (lf 9150666052579047833768)) (node (node (lf 123705863954589) (lf 11274616839) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 123709622509721) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 8523735103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 109962437656616) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 30238650327059) (lf 3277079) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452267) (lf 138552827412566) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 130857454854310)) (node (node (lf 6241361947) (lf 3195259) (lf 6241361947) (lf 6241361947)) (lf 106115288719529) (lf 6241853509) (lf 68727060930605)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 122610379350219) (lf 508967238281003056)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 12482723857) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 141300197728433) (lf 8389369933)) (node (node (lf 1695889) (lf 141304224751857) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489772093574) (lf 141302345490653)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607913) (lf 136354743648356) (lf 132504104607913) (lf 132504104607913)) (lf 15906611405) (lf 66527500738601)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 279256166205571098) (lf 999917878962077846) (lf 9298240007368016167116))) (node (node (node (lf 1351813) (lf 16711884985) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 1916945) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 1712273) (lf 3162371) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 109964048269376) (lf 4094042157) (lf 4094042157)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3342661) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34088619008022) (lf 139654620758136) (lf 34088619008022) (lf 34088619008022)) (lf 16040714443) (lf 132506789388489)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 8389140541) (lf 6510288969) (lf 132507192090855))) (node (node (node (lf 110512261243017) (lf 68726725247036) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 119856968712216) (lf 26940786663433) (lf 26940786663433)) (lf 125907840311491) (lf 140202833862875)) (node (node (lf 1946361877) (lf 3260685) (lf 1946361877) (lf 1946361877)) (node (lf 1433647) (lf 15705112648) (lf 1433647) (lf 1433647)) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 123709085573321) (lf 130307900137643)) (node (node (lf 106113677893785) (lf 12482723847) (lf 106113677893785) (lf 106113677893785)) (lf 1135011022429847708) (lf 136904298930377) (lf 9372026984762366017742))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 125355600674856) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 126458467762266) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 130857387475110)) (node (node (lf 4093878293) (lf 3342715) (lf 4093878293) (lf 4093878293)) (lf 136901614297257) (lf 6174736404) (lf 13429788193594314162220)) (node (node (lf 1351717) (lf 1916935) (lf 1351717) (lf 1351717)) (lf 96111964126363120197550110) (lf 122060556427466) (lf 508966138500743216)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 25841275035683) (lf 13422362641) (lf 25841275035683) (lf 25841275035683)) (lf 141300197630113) (lf 139103322218715)) (node (node (lf 1433759) (lf 141304224686273) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 48933703852103) (lf 141302345490593)) (node (node (lf 3246879176145877778452) (lf 3309873) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 8855301943827497287824) (lf 131956831289446) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6376005711) (lf 66527500509225)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 122060220711062) (lf 9298240007367613317292))) (node (node (node (lf 188423) (lf 1153058409375531192) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 4899512387) (lf 53332690001951)) (node (node (lf 1812127763) (lf 3227907) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3260743) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12349530262) (lf 8781650092566125297862) (lf 136905372803273)) (node (node (lf 35736342732825) (lf 16912523388) (lf 35736342732825) (lf 35736342732825)) (lf 8389107741) (lf 5973286937) (lf 140203907735783))) (node (node (node (lf 237585) (lf 141304224653533) (lf 237585) (lf 237585)) (node (lf 3837174995301750325284) (lf 15704719384) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1026930679425286276) (lf 123710025162911)) (node (node (lf 85771907383428) (lf 3211535) (lf 85771907383428) (lf 85771907383428)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 129206509478091) (lf 57181517430822)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 8120705081) (lf 132505178579145) (lf 1071986469458493610)) (node (node (lf 7084274890716363292816) (lf 13422362631) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 1117015867454570696) (lf 9372026984762097385646))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 136350717116456) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 1843297)) (node (node (lf 118207768879251) (lf 3244321) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 138553095848026) (lf 62126769446953) (lf 62126769446953)) (lf 6241755205) (lf 57731273498697)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 52232641372183) (lf 132507057873101)) (node (node (lf 55528357404707) (lf 16643981319) (lf 55528357404707) (lf 55528357404707)) (lf 35738356260913) (lf 120960977551514) (lf 141303419363561)))) (node (node (node (node (lf 873787397950718084) (lf 2072805) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 14630469649) (lf 56628003282983) (lf 56628003282983)) (lf 1153027620096835744) (lf 139103322218701)) (node (node (lf 1187857) (lf 141303956119745) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 123157785346106) (lf 129205167022243) (lf 129205167022243)) (lf 3837319124235667931144) (lf 141302345474209)) (node (node (lf 119307280507029) (lf 3211583) (lf 119307280507029) (lf 119307280507029)) (node (lf 4026990628) (lf 16108044400) (lf 4026990628) (lf 4026990628)) (lf 7449731143) (lf 128108608659625)) (node (node (lf 3468267126628559306774) (lf 15033475168) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4362575931) (lf 8120901719) (lf 62129856897071))) (node (node (node (lf 1237127) (lf 1040475) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 17046683665) (lf 127005875298467) (lf 127005875298467)) (lf 6778560579) (lf 69825364451415)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 57181383196708)) (node (node (lf 32437673615379) (lf 3342667) (lf 32437673615379) (lf 32437673615379)) (lf 1515577) (lf 62128917192783) (lf 9150666052579048063176)) (node (node (lf 87045020344130017658339344) (lf 1105937) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472891) (lf 66526963769369) (lf 140203907735727))) (node (node (node (lf 630789) (lf 16980353213) (lf 630789) (lf 630789)) (node (lf 3837174995301750308872) (lf 139648178307096) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 47830433718291) (lf 3326223) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 8855378520966094717072) (lf 68727060930661)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 1794139) (lf 62129856946225))) (node (node (node (lf 385041) (lf 141304359002337) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 105565330604086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 15705309280) (lf 106114751783085) (lf 106114751783085)) (lf 13758980293) (lf 62129454243881)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (lf 1116998273120780440) (lf 48384350666774) (lf 130307900350637)) (node (node (lf 6778331173) (lf 17046683655) (lf 6778331173) (lf 6778331173)) (lf 2398355985748246003744) (lf 68725987057755) (lf 141303419347177))))) (node (node (node (node (node (lf 548899) (lf 141303419314385) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 11275477032) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171377) (lf 8389402717)) (node (node (lf 9961593105864873607174) (lf 141304358904033) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 25841543503907) (lf 125356540198966) (lf 25841543503907) (lf 25841543503907)) (lf 127008023109831) (lf 436900846807679008)) (node (node (lf 7895918115861830975622) (lf 3326247) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 126459138850916) (lf 106114751766697) (lf 106114751766697)) (lf 15906513101) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124075) (lf 119311441649815) (lf 132507057823917))) (node (node (node (lf 565253) (lf 17249018041) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 15302008932) (lf 56628540203047) (lf 56628540203047)) (lf 5033730115) (lf 1826911)) (node (node (lf 1187977) (lf 9482770506746634698944) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 9445746397716005191888)) (node (node (lf 119309428007061) (lf 3178821) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 136904835915945)) (node (node (lf 14966579355) (lf 1916933) (lf 14966579355) (lf 14966579355)) (lf 8389107771) (lf 66526426882121) (lf 13503521126143398363182))) (node (node (node (lf 79790579942186610048679940) (lf 8389501021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926681079912863791333380) (lf 105785658228184424664121374)) (node (node (lf 1946329107) (lf 3178765) (lf 1946329107) (lf 1946329107)) (node (lf 15906218149) (lf 123158724870216) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443753096) (lf 15638241445)) (node (node (lf 87421711769747) (lf 3342685) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 101553901283135817486237712) (lf 9150666052578913616040)) (node (node (lf 106113677910169) (lf 11275395112) (lf 106113677910169) (lf 106113677910169)) (lf 864795044787617948) (lf 136903762043081) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 8523604031) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 117659019165736) (lf 128104984289447) (lf 128104984289447)) (lf 47834057990211) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 3326231) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 106115288719513) (lf 5973254165) (lf 68726792429645)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 122610379350171) (lf 4169459615997977296944)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 12483436602) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 141300197728417) (lf 8389369885)) (node (node (lf 1302663) (lf 141304224751841) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 136351656640566) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489704943750) (lf 141302345490649)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084346957107568115856) (lf 138553766936676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8707854109071898132676) (lf 57731139051561)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 122060287959190) (lf 9298240007368016167084))) (node (node (node (lf 1613957) (lf 141303956185305) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 1917073) (lf 100616656707747) (lf 100616656707747)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 117660629778496) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3162439) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 30790016876566) (lf 139654889193596) (lf 30790016876566) (lf 30790016876566)) (lf 14966972615) (lf 132506789388457)) (node (node (lf 35736342749209) (lf 16643981317) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311917) (lf 8120967257) (lf 140203907735787))) (node (node (node (lf 6198790635083801870468) (lf 17249050861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 123155503644696) (lf 57727649128487) (lf 57727649128487)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 204821) (lf 3293453) (lf 204821) (lf 204821)) (node (lf 3288719403) (lf 131954818023496) (lf 3288719403) (lf 3288719403)) (lf 1486237360290627659) (lf 61029808136231)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 132505178595529) (lf 131407411765419)) (node (node (lf 123705863938201) (lf 12483354682) (lf 123705863938201) (lf 123705863938201)) (lf 1135012671898615964) (lf 123709622395033) (lf 9372026984762366017710))) (node (node (node (lf 1417349) (lf 140754603065566) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 126455112319016) (lf 101716168319113) (lf 101716168319113)) (lf 98530627489893313900199942) (lf 9371954918371161129118)) (node (node (lf 84023517438318590189256710) (lf 3277083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 15705260122) (lf 62126769446959) (lf 62126769446959)) (lf 5436448837) (lf 1908841)) (node (node (lf 6241361941) (lf 1105925) (lf 6241361941) (lf 6241361941)) (lf 136901614297241) (lf 5906137108) (lf 13429788191944442740780)) (node (node (lf 2751766563) (lf 1917063) (lf 2751766563) (lf 2751766563)) (lf 96114251527134608856825886) (lf 999920078253801626) (lf 132507192107241)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 13422960712) (lf 30239321546787) (lf 30239321546787)) (lf 869298094524989600) (lf 123709890977949)) (node (node (lf 1695903) (lf 141304224555201) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 44535120437257) (lf 141302345474265)) (node (node (lf 3246879172297385738248) (lf 3326257) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 8855301943827363070096) (lf 136354877866086) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7449747535) (lf 132506789404901)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 1777753) (lf 1957999))) (node (node (node (lf 319495) (lf 1040509) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 16644186232) (lf 127005875314855) (lf 127005875314855)) (lf 55530236715075) (lf 69825498701903)) (node (node (lf 14295127719955) (lf 3252619) (lf 14295127719955) (lf 14295127719955)) (node (lf 11879686315) (lf 126456722931776) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 1712209) (lf 136905372803241)) (node (node (lf 53328528777241) (lf 17046683653) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899919622172) (lf 8120901657) (lf 132507192058063))) (node (node (node (lf 368657) (lf 141304224522429) (lf 368657) (lf 368657)) (node (lf 3837138962656239321096) (lf 131951596797976) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1026932878448541828) (lf 140202833862863)) (node (node (lf 85772108734596) (lf 3244303) (lf 85772108734596) (lf 85772108734596)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 495453140528185382)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 132506252353741) (lf 129758144315562)) (node (node (lf 8264866511433774596240) (lf 13422878792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956091) (lf 1117015867454570648) (lf 9372022478413690945710))) (node (node (node (lf 1679533) (lf 17114710238) (lf 1679533) (lf 1679533)) (node (lf 128104984289417) (lf 138549740404776) (lf 128104984289417) (lf 128104984289417)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 91880723694654925561987088) (lf 139652607492186) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497029) (lf 57731273498665)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 51682952798278) (lf 132507057873069)) (node (node (lf 6778298403) (lf 16644104312) (lf 6778298403) (lf 6778298403)) (lf 35738356260897) (lf 122060489179290) (lf 132507192074449)))) (node (node (node (node (lf 1089541) (lf 16913465572) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 14630920282) (lf 56628540153895) (lf 56628540153895)) (lf 1153027619828400288) (lf 139103322218653)) (node (node (lf 139273) (lf 141303419248833) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 3837319128084159971336) (lf 141302345441489)) (node (node (lf 101715631349911) (lf 3277119) (lf 101715631349911) (lf 101715631349911)) (node (lf 4026990612) (lf 16644915320) (lf 4026990612) (lf 4026990612)) (lf 7449862223) (lf 136905372803303)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 5973401625) (lf 69826572574799))) (node (node (node (lf 1368199) (lf 1040443) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 17046839422) (lf 127005875364007) (lf 127005875364007)) (lf 5167980613) (lf 52232909938719)) (node (node (lf 84672462880915) (lf 3178761) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 7969930299079227113608) (lf 486445941139210276)) (node (node (lf 50029859659795) (lf 3178833) (lf 50029859659795) (lf 50029859659795)) (lf 4362543159) (lf 53331750395977) (lf 9150666052579048063144)) (node (node (lf 87046200935750735069642768) (lf 1187975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 66526426767385) (lf 140203773485287))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 30238650343447) (lf 3162391) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 15705227350) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 128108608413863)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 8855446076609906966672) (lf 62129722662989)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 6376104027) (lf 62129856716849))) (node (node (node (lf 647185) (lf 141304359002305) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 109963377180726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023060679) (lf 436900847076180048)) (node (node (lf 118208171532435) (lf 3162407) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 131956428636256) (lf 132503030849709) (lf 132503030849709)) (lf 14832738507) (lf 66527500755017)) (node (node (lf 14832378013) (lf 11274616837) (lf 14832378013) (lf 14832378013)) (lf 1116994424628641944) (lf 423386749323493398) (lf 139104127639757)) (node (node (lf 6778363941) (lf 17046757502) (lf 6778363941) (lf 6778363941)) (lf 292768064666533936) (lf 6241869901) (lf 132507057856721))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 12214255633) (lf 125905692598437) (lf 125905692598437)) (lf 141300197728441) (lf 6510321693)) (node (node (lf 1302673) (lf 141304358904001) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 126456051843126) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 7896134315035445444742) (lf 436899747296051232)) (node (node (lf 7896026205551422750854) (lf 3162411) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833321) (lf 15705342052) (lf 132503030833321) (lf 132503030833321)) (lf 14832738501) (lf 62129454227497)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 4094124059) (lf 122609976533143) (lf 139104396091597))) (node (node (node (lf 1122437) (lf 16712016089) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 40686628405315) (lf 53332690034775)) (node (node (lf 1319057) (lf 9482770504547611443392) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 101715631349897) (lf 3195205) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 139654083887216) (lf 34638307581975) (lf 34638307581975)) (lf 13893198023) (lf 128108608430249)) (node (node (lf 14966579351) (lf 1917061) (lf 14966579351) (lf 14966579351)) (lf 4362575917) (lf 48934106505241) (lf 13503584177088541343790))) (node (node (node (lf 79791760533807327459983364) (lf 8389500989) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (lf 112713432342723) (lf 123710025195735)) (node (node (lf 172051) (lf 3195149) (lf 172051) (lf 172051)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 15369543845)) (node (node (lf 102815008792731) (lf 3162463) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 123705863954585) (lf 12214255623) (lf 123705863954585) (lf 123705863954585)) (lf 1135012671898730668) (lf 119311441666201) (lf 140203773452495))) (node (node (node (lf 1417361) (lf 69826438225983) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 119858042454056) (lf 128105521160359) (lf 128105521160359)) (lf 56630151012419) (lf 9371954918371161194702)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 1071953480082866342) (lf 123159932829786) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1679437) (lf 127558852591782)) (node (node (lf 4093911069) (lf 3277179) (lf 4093911069) (lf 4093911069)) (lf 136902151184567) (lf 6241689621) (lf 68726792429613)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 69823216672815) (lf 121510733373595) (lf 508967238280806448)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102788) (lf 12885426193) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 141300197695665) (lf 105181121531399715726917660)) (node (node (lf 1433735) (lf 141304224751809) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 138550679928886) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 141302345490641)) (node (node (lf 48930482233367) (lf 3178801) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855234388183685070992) (lf 139653278580836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1695823) (lf 66528037642313)) (node (node (lf 6375612447) (lf 13422862408) (lf 6375612447) (lf 6375612447)) (lf 12617998506) (lf 118761685827734) (lf 8855504637150434525356))) (node (node (node (lf 1105927) (lf 141303956185273) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 111063963566275) (lf 53332690001999)) (node (node (lf 1543675923) (lf 3195139) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 128107668906183) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3211591) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 16040714439) (lf 136904835899593)) (node (node (lf 53328528793625) (lf 16644087928) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 6510288921) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 17249050845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 125354526933016) (lf 26940786647049) (lf 26940786647049)) (lf 918844288368394372) (lf 123710025162959)) (node (node (lf 237589) (lf 3326221) (lf 237589) (lf 237589)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 113813212455107) (lf 60480119693382)) (node (node (lf 120409073885339) (lf 3195245) (lf 120409073885339) (lf 120409073885339)) (lf 4362543145) (lf 132506252353743) (lf 130857723322570)) (node (node (lf 123708011454621) (lf 12885426183) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 136904298930329) (lf 8855513644349823500462))) (node (node (node (lf 1679493) (lf 17181958382) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 15704850472) (lf 128105521160357) (lf 128105521160357)) (lf 98531217785703672605851654) (lf 9371954918370892693662)) (node (node (lf 87421443301523) (lf 3178785) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 131956025983066) (lf 35737416605737) (lf 35737416605737)) (lf 6241787981) (lf 62129454243941)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 50583441014804) (lf 132507057873125)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 96114251522628260181950494) (lf 122060556427418) (lf 132507192107217)))) (node (node (node (node (lf 1597587) (lf 2072825) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 14362001425) (lf 56627600613411) (lf 56627600613411)) (lf 1153027620096901296) (lf 139103053766861)) (node (node (lf 1695919) (lf 141303956250849) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 117660227125306) (lf 129204361715875) (lf 129204361715875)) (lf 3837319128084159971396) (lf 141302345474257)) (node (node (lf 3246879176145877778440) (lf 3277117) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3825508373) (lf 138553901154406) (lf 3825508373) (lf 3825508373)) (lf 5302214727) (lf 136904835916005)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 12550750362) (lf 6510288983) (lf 69826572574823))) (node (node (node (lf 581639) (lf 1024091) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 16912449553) (lf 100617059360931) (lf 100617059360931)) (lf 5167947843) (lf 69825498701855)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15705047104) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 59380608049220)) (node (node (lf 32437539397651) (lf 3162443) (lf 32437539397651) (lf 32437539397651)) (lf 101167352037526) (lf 53331750412361) (lf 132506789159081)) (node (node (lf 53330676293661) (lf 17046741118) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 66526963769417) (lf 132507192058031))) (node (node (node (lf 630801) (lf 16980484317) (lf 630801) (lf 630801)) (node (lf 3837174991453258285064) (lf 136349643374616) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1026932878649892996) (lf 140202833862815)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 60480052314150)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 8120639529) (lf 132506252353737) (lf 130857655943338)) (node (node (lf 8265006124671624773776) (lf 14362001415) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 1117012018962432152) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 141304359002361) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 118208171548823) (lf 3178789) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 125359358771296) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315628109) (lf 66528037642343)) (node (node (lf 14832345243) (lf 1187973) (lf 14832345243) (lf 14832345243)) (lf 864792845495894168) (lf 423386749323493398) (lf 139104127639781)) (node (node (lf 3020234789) (lf 16912449543) (lf 3020234789) (lf 3020234789)) (lf 35738356162593) (lf 1810525) (lf 141303419363537)))) (node (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 30239724199971) (lf 15033171985) (lf 30239724199971) (lf 30239724199971)) (lf 9445602263833815416992) (lf 1008927827197264028)) (node (node (lf 270353) (lf 9482770506747171700960) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 126456320278586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3837319128084159954952) (lf 123709622460577)) (node (node (lf 119307817394327) (lf 3309887) (lf 119307817394327) (lf 119307817394327)) (node (lf 3758391316) (lf 16913350780) (lf 3758391316) (lf 3758391316)) (lf 14027448523) (lf 132506789404873)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 53332287348809) (lf 69826572574767))) (node (node (node (lf 1630343) (lf 745531) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 92369177608216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 139650862661696) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 15906709733)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 62128917192781) (lf 8855486620552901755048)) (node (node (lf 88521357631641) (lf 10200743943) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 123709622509769) (lf 131407411994831))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 102265856147496) (lf 128104447402149) (lf 128104447402149)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3211543) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 131407143297191)) (node (node (lf 2214830107) (lf 3162491) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 8855446076609906933904) (lf 62129722662957)) (node (node (lf 2885984291) (lf 15033171975) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 6241869851) (lf 62129722499121))) (node (node (node (lf 385055) (lf 141304358969585) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 117659958689846) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151171) (lf 3579091739248066953248)) (node (node (lf 118209782145171) (lf 3211559) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (lf 15906480331) (lf 66527500754985)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 51682885550102) (lf 139104127639725)) (node (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 292768064666533920) (lf 8389369947) (lf 132507057856689))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b82620c59b176530fe22c86ea987b08441944c3584221b8a5e1c9ad17820cec5e18c35004a008441985950ad92f0e06b89ad17820cec5e18989067a0ccc4c04c3b84220cd261ac817136220644ce86ed004a008c61a4b9b8f5a2e6a61cc5570f56202a61acc350d7a1d6c4d44c37804600841914c358dda1ca45e64c33810a0fac618c8d712ae2472617c2110da930b629a86aa9857118c3674c298c262172613c7b310d9251e4b08946984b0bfc20a48db929622ee04288bb11b5308e4348c2188021f743424c1f8a821a125f1c02500422f8a088c111176530762a08c1b8c4a1a1260cc157072d305e3c18076982b0b8c1c7411182222f02609c3ab07fd304631a8868981f11f42c74c0d8f0e2052605c78310292fde3c38bf698131e5c3674c07846a1b8a602c7c710d9300e23e86e098030cec1994bff84220ce25fec4590d9d2fee2df858c97f3191c2c64bf78f1201da5fac2e3072d2fce328887097e311f42c84bef87320e42473c96111cd2fb632d85ee91d325944744beb8666101c1c84be9861610725f3c65909be17d25f2c3bb07212f8e302856e97c31ecc4374bdf846a0ce25eec9a117b708d419a4bd98c4a16325ebc363066d2f5632e859297a70dac19a4bd189c217d25e7c3c100ed2f365e3899c9797150424f4bc39106223c5e14bc988b2164a5e3c02500461aea5e2c65b0b252f0e4da8835136124064ae89009783008c010831e977f11ac2ba851d0d9d2ef623e86e69777008c00f825a977323545dbc95d12612ed631c846b0ae92ece01280210ad92ec63d98812975f0e9418d4bad867e0c7a5d5c4410d752ea63e4852f01312e9e14d8756974708bc39286e6973b1eac3ab4b9b90fe21b2458c8b115f52e6627f85f2972f08743684b8b85160e4a5c1c459086210ba5bac87910d92dce07480e716952dae05f856a91632e2c5808b7516062dac5b98b8315ae22c440d8af697071d3414c8a2113c22de404c852910e92de6332887496eb2dcc5b5829b13c2266c41d8b75173522c651089e116d60a645b9829313362e2c5808b97077e01dc2698099030e13f4273829b16f2006c05683bb15620e642b8874d143e277c4cc8b9910ea21dc31281a716622e0c2bc8575063a0c6c06780cd03ea07f403188c5118e22b445888ab11a22374478800701d606f423283ff07ae02125cbcb8b16022dac5b9874b174621745ce8879172d2e9605f831e97472dac5b982931442266c27e8077174305dc1c84b8b96e62dac14d8293144227844cd883715ce138426c801b00ee2e2c0ab818307212e2e5b98b6b05320a6c51089e1133620d441b8b0315ce13845c5801b173f055c2f74b9d96d62dcc14d89e1133621f4581883b17372b9c270801b02ae0e425cccb6b16e61d343a5829917322c0442e8b7510de2c0a5ccca2113c220d441b8b0315ce2e2c4364b9796d62dcc3a68299144227841c88b97102e229c43a81a50a5202625cbcb01114a20dc43a85e915cd2e5621d86b6972703841954b81888216642b44b7f843a0ca25b9cb6b05320a4c51089e113362dfc5b98b03106a20ec5808ae702aa053c04c8b5b00ee1d3c30b85310bd52dce5bf8b6b05320a4c51089e113362e04580883715ce05540a78b8b16e601dc2f58b918a161d3a5c0cb91170221ba5c8cb6b16fe0a6c1498a2113c2266c3ca8b730f5a1ef40a38151034a068c57c881b102e01dc00d8b370d9e11642178593088e2b5c2318ac4971f213c4364b8d8b2a16245984b81909a1d3a5bfc39116d60a6451089e1071a2dfc5818b81160220dc57385f51717198432f809897032dfc5818399144227844cd83bb16f62ac45c38afd102e2144438874f15fe18943ca8b730f7a0d4c0c38665034e2be45c08b89818e0c725c3c879170b1eb44374b8386760cf41998a8297032b5c50f89df13321bdc1a98b330aea1b4418d846b08d208440ee8007067222bc54188b1044a2d1a5b0c00703fa2d825bfcb6b071a0a4c510899b106a20ec5808ae7077e01dc30b85f296fb185c03b4b6b96d60e5a5bdc3bf16b52de6510899b09c2135c573883716020efc1de807696eb20d458083bf16e92dae51089e113360e3c0ba8b6b02aa2ddc5b98b03106a2dd45808b5b0ea92dde3a88757058e13fc03b4b6b871e05d4510899b15ce2ddc41b8b6a96ef2b9c41b8b0110762c0c3aa8a2113c2266c1cc817507760ef4558807709ae134c5bb8151034a006c3a887950f5a1ef457e8af916f22bfc43b887096f30d4c37b86d1063608440f581e896ef2b9c41d8b031442278404c87c50ea12dd6510899b106a20ec5808ae7077a136403b4b738f8a1f0c04c4b7180c606f4463896511e1234e4698b6f80c62db645888c696d72d6c5804b69915a031c5b3c8ab000d2d96270875496c7001c5b0c063115625844624b5f8e061ae25aec8d112c224f25adc77f0efa01da5acc4df16af197c2f54b5588fa16225a9c44115892d462398b4f89b610ba5a6c84f10e12d2e11182251693001c04288af12ca234a5a3c8d301092d16215874e968708c404c80a5014e28045a0c36902612cfe07c858e967b08d43734b3b96762b5c2db8ac0967716842d28ac496730d0c1a98a7a966f2cd45858b150dde2c8a59acb35160a1bdc5844b358de21c0c5894b3196622cce2d6859b15ad2cc6570859715fd2cbe0ac800900ed) (q (ReplayFast.packedGroup 6 0x1a2405580a700ca01a450e8d3d0c3e18846a7883b147933fe36784590b11309e43c8c2699f302ac0548089011633e467f881499ef02ac0548cf6996302a40538cb09ab31bbc6044d038b3e340a6abc0ab01521d6469d880e9a1702ac05286ed0dee342c2614d5588c6354e2a084969aa316c42b44d4f90f61ab26a6c8910d59352e21885689a931ddc5164d4786562dcc1944c978676325a46ac8d501093516231857a89d713ac2654d3f81ae04a269ecd3d0b2a17dc69f856b0ad233c42e68a151a8711046a0c81b144934fe50e8837147134f603280690c3d33de3ca8cf7102134ee3d58a2c99db02ac05486ed19d934e668f886c9a6f1ef45164c7786c231dc5024d3590fa21c264ac0a9014e0f3c64a4cb9802e055c65c4d33897a2852698c0d7065534be3ad86b69a5b1d342724d2b83f62812694c8830152029c1b3841c9a4f02a405384149a4b347c4374d2383ce0a7a690c7591022347e3d68a2c9a3b1f4c3a74d1b8732105268cc0a9014e21f420e4d178a8216dc33e4d1588b2330a689c0d70b1d344643c868a99b316ec66c48ad83f61ae2344c06900ca1a2445686510cb6187a687c1fb0d7533e605580a91026214c4074ce38e3a204a456ca3d115a33e403480650c3e179442d883d19c534363ac86b69a1711f45144bb997720212684c0ab014a11f439185c50985341e066831e9a0b16ac681c5410cf934060fd831a99f333e451e4cff8ee21f5267ec0f906ca04c267dc5b518d533e634486471076287267bc771145933a607c8130915b1a2403480650c46191c31046898116021c45686890cdd338e1c88a0c915b01a403288ad0c46192c31048b582ca1a02456c08701161a2433485e50bc6176c50c8a2119d218942fb80a9014a02240338a2d102e206c427885710b6333c2e985d50e9e1d5408487bd0722283414e801903b607940f38ce30e7a09dc1b48a090b2e26e44b980ab014a026c2bc85750ad215ac05780e908b2108c21880cf000e12fc45588b3115a22d447788eb1216050467b83f103761a0267bca3514120d0c5088379079e0e6c39b872706520ff41c58a3114520894178828699eb11642ba4ce38156029404589bd00d225dc2468455097d1a2e6678a2c8d1328642fb80a7014a1a243458ce3146a166c2b58cf3817e04ac678c0cd140133be05380a506760d7c0988a0099db204c40a87b30f0228a43788a2499d328646718a350b361a2c2fb8ce919d731ac5004ce98b36029c0528b6b0255338e50c80a50d16029c671813114021674673c5f718d5338e3458a190bee029c052833b19b62804095837506e602fc5028ce3142133960fd831e99c7205c40c8a39144a0eac0fd832299c30bcc12c4cd983721a02345c6250d1633645104cdf902e28d266cca190b2e3342345c0d7143218943458cd714691a2e2fb868b1432336466eca0119b716746354cd9814e0294032897719b203c41b680d30265336606b80a7014a021c4de8a09020e005405b80bb02660cec1ba8373140a28440448067065a0cac10e83db079e28a451e8a0d10de0e5c3de829e99af166c2bc4cd581c215e2669c4c31429334606b8578999f02ac05487ad0ee22042666c2f30fc5332e2ca80ab014e22042e586ab142a17dc664c4410ad1331e1cc831a998b192c3554cc38f2a1b3a660c0a9014a0dac62e4cbf88b212fa63bc0a9014a0cec1a68c76997b08ec3754cbb84761b9a65cc4e50be932de05480a50dda1c2c1408a04996b13942f94bcb88822f2a659c5410fd532c61f2841b07762832657c7950da132b611d81e8995710d422d849a99530f3c1954ca7843a1b4a127c24f0231329619d832c819306cc06481129947065c5a44ca1800e23fc457c965115d327e05580a50e4e11f425f48d391a6021264ec2af0552100a64dc5410fc132660d883d90801325e05480a706a6325620e8a109927032418e4c91819a15b2647c39b07fd32364dc89730136036406e8b4a991708443684c8986a60e6c18d4c8796e62822642c57914312ec605580a910f22ec2641c7270dc13206462806298d302ac05486ed0e0631a263fc6250d5531f6376871f0e4228545028c7b83f62eaa63cc0a9014e0cec20a4c7784fe08d45044c75846a3162639c70918c531c621884be96cf22b45b34c6f88c615d2636c2af16c531ae066856a98d320545184c678e0628c2632c0cd0639318e22086b698c303340fd8355063d24de4b08936879310ac27d8454878f0f2403883c6981715546054c5f86c6317611a827e979f0f0c5e74c5b8f6e08e43714c5986c60cc262bc1cf0c3a1aa2621c48518853156283845498a71edc4094c4f814e02ac50c8a210b821ab2625c06700d202ac3c8881494c7298c564870d14d9298e37986f514c5311e2c684a90b2531160cf841a96fb18645be4bc386de07440984999978626644be835717812f762e686ac968711ec3704999989e26642ca8bb293332f0c08880d712da26646258bc1068626042c7858d0a5a194c5a1499997862664622898d0b6e312c06b858f08b22f041a18c4717b931461858416988b3114627c99118822f0a622c11112f2012c5e180d712da171c62581310b1e163423c81a1188a31361a18bc09897008c010833b063d311e37e8c4697bb2f744c04c498dda1b9a623c025003e126a622c98116872d0c19b4c438f6a) (ReplayFast.packedGroup 6 0x37ae02581289bd306ac20a489f8776227a6f3c1e7071d379622c86e09bc70d041964de1809617440984ddf809613126eec6310af1376e11186d09bb31d643644dd78f321e6c0428c3107d9375639c85c51065374e2a28b5d96ba02126e8c29b071d373e0f5831a9b9b068c1c84dcb8cb621d26e4c19d02e207526e3c171072137163f181eb05d209da6e1c89b1b831ce44194dbf8ede1dc440e4dbd89ba10ba6ddc459085d36e644e85571025305e1cb838f02ea2dda3c6c81b11511e163c28c168f171e2c03a878c925b25844964db78f2e1b426dac235066136ce3838ccc9b6308ec19c4daf88c615f26d6c0e10af936ae24385210a5e203a6d4c61b0c3a01da6d3c5f90c563362136c26f04da13126d2c62f0d0a368e28885749b43101c1984d9f80e601d41e24d9d8b2e15a26cdc6f10da5366607a83329b2f14142ac4d95879e0ca26c9c7bb10dd364618087bb1025363e2d58cc89b1b19944384d8b93ea0262468c96111a1360621584e49963189c2ba4c098f6628c24aaca29118e28f434489319ada28b2463c28519ed22ae4b08954850b28941428689181234f43098a211452313c2b88b31015602942fb8569115610c422085d5142a12f426284590db215d43188875147922ae5148c4f1a7a15c46048613166228842fb85690862110c220843b0ad6231c31888ab1479231e05f8a15021228a44dc80ab014e029404d89730aea15e433e868108b2035c288818b02ca12fc094846f0e4e0cec4978931140a25944ae88c711e6018c0dd8b8f83ee23161d3831a91571a2451687bd171d0a166278d3d0ae230243098b31144228d451289b9013625cc2fb86f11b02175408482850ad210ec2b586cf177e1b4c2bd857505ae2dcc05786330d17021407588d712ae238a142cc4f08b234f460485710c2617dc51a8a21166236042e985d5144a02ac052868b142215a42188443097e15ac1428a3d1a2217dc6278c091a7a184c510857116621a2451a8d810baa174c22c868b142228943788569088602940558431097e15ac1428a3d08d211ac36589b90152026c4b98a310e7a22ac2bc86331ad21b4410880cf1b1609dc0f586b90ebe018c462896111a2021417687e90cf232c26c5c9b9013625cc1b48a09018e2d2a658c2110de226e405480a5013625cc13b81eb0d721d7c3ef8063118a2584468808505aa321e1a98400915702fc6048d3d0c262884627846908d615c459886891372029c052809b12e617dc06b8573015e04a43408369036228245a586d10f2a2e3a142c0bf146a2894234846b0de21b2c4dc80a7014a026c4b986310af219f434080d7015e06c40db8129050a28c439e879706d2321c3684285891e26e404d89730fae1cdc2a28a05127a24fc4b08965115623444638007010a018c10b81f5050a0782345cd3d1812313c2b886130bee28d45108b311b02174c2ea86cb0156029c052868b147a18c42b485790862035c25f856b017e04a41b2836f141232c439e468b8d9602ac05480a7014a21f43458569086212fc39e8d8986de1072345c87d0d15361e43e8c969b03289437889b9013625cc2b484310876334c5df86d30af6084406b8b731a670ce45044d0b90ee21b2675c2f30fd5334e05580a508b2118c6994ccb8dde1ada604cc4f1a1628a434480ab014a019403485f7102e20643118a25199628f467586951042225c51886ef181211642318cd299d702ac05386ad0b2a173c6754ccb9032289405580a71102332c3564d0b80ca01a468588170c45342e3448a2d1a7a342c51e8d718c2633da685c8811ae5313e6858a35102e28e46858a350d1235c43398c4f1a8722046b74d398dea343a685ca191a1634e467cca3d19ef20d451c4cb1947a34f43098a210b5a28a44dc809b12e617dc4498cb119f233dc6c186ed10d218dc31a86cf0da215ac2b48423015e2d2a685ca191b0234e451e8a090d12342c2c4859301ae350c6c1c3430655342e69c8d0b146211646c18d869b0328646858a310d1236042c98d89109e02ac0548857145a1eac4084d8988b234e46858a311b0f28a44278cf719f2361637686ce9b0702ac054884f10ae204436c881498e331c42b44d818bee34f450c8613144216b407c8cea9a73342c5188d111a7135fe06b85929a7335c46858a310d12221469c4d7180ca01a43114d65940203e45044d43941202a405383e507b6283450883bb082a048c6b14d0b9a8628246b886890152029c685859301ae213c42d8343065621c420d8a3d07b6284264ac3e5192a0f3c51e887d1421342e69e8d710c262884685859508b235fc23e8a150e1e35926bfc4591ae228a437b8689109e302451e8cc310d935f6066856e9af31f742004d439a7a35c43098a211a1616543448d790b8e03e450a85930e1e150422c8d429af7110424b4d79940235de2fb8cfa9ae3342c03280690c46170c6b88a009aeb005c24181030b2535ce3de886c9ae3342c2ca8ce69abf1d6c6314d0b9abe28e43448d0b145228b46b68d6f906a28f26b6c7bd10e9342e6af8a391a161a242c48835147a35ae5fe8d698f2a21d26b3c36f0829357e6af8a3d0d1234f43098a210b5a342c2c48459181228a423e8a151acb15046a1cd43092d358e04389bd0206358605d83909abf1a245a64d5d8372353a6adc1b906be353e06681129a171c3c6858a149a7b))) (q (q (ReplayFast.packedGroup 6 0x3ade1ab834314b927e61cd89f89d6b20f441d8a989d633ac47598ae70c762b5a759c62b0c622b52758cb0315ca189c57a4eaf851a1d4a756c6630cca004a755c5230a5a130a1cfc3cf073e0ff2754c29b182d3a9e29f853b11a53a967528a5d06c22902752c34d069628fa751c1a502b53a86587870b14ed3a7e17182e503d13a7611c86ea9d37389c3a74e998e3e1b8274bc83915413a562968529085d3a4e01f803b0b1d3a46291855e9d1f14b42464e8d906e2bb2745c1030b1d3a261ea83e514f53a1e0d281589cdb39b458d4e85812619b2741ca771632329c5484e818a621f4c335c0930cdd199e33580950ccd39fe048808d0cdd39f63f987fb0e9d39ee41c8e79906a2aa273bc1a7020939d673a8e770b6e16f45264e77958a16ec5234e7595fe295c2dc8ace9ce7069c0834e718e0e1c445854051814a0142737ce6f14ba0d1c51f4e6f86b60d145204e6d8eb62c1a735c9af146a01da734ca4b01c22a02733c0ff0665399641b8e6390722a62730c30f0582397e15a87509cbb26f42d089c89ca701cc0ac4ded807e00f43754baf8e9e27c43c949ed83ca27b24fec1fb175d27e61a78d0093eb138421749f18e9e0aec3ab49ed856e08224f4c3cf13cb0d145bf49e1868a087412c804713bb168c66a49d983f21ae24e8c59918dd27363788bc6803726ac00d49c9932627424e2c98b139927064c189c8936726cc4e249bd933627024ddc9af1379265e4db89ba92db269c4b6496b931e25aa4b4c97b12d1259e4d1896692cb267c4b2496392fe258a4b0c98712c125764cb895c813325dc04c495792ee255a4a4c975129100e60138038805f25bc0174923803a248a4eac02b1bd925c616d8e5280a3009c028404d804e0132027c027009d011e04e8046808b02740224049813a0122023c031008d01160188044809300c4024409992e20262009c013013100460088098801f003c04c401b93e2006a4e8c9d9003527364e8801a9393272400d49c593f2006a4e0c9e1003526f64fa801a937727f400d496d93da006a4b5c9d5003525a64e0801a92cf27a400d496593ca006a4b1c9c5003525864e6801a92bb277400d4957937a006a4a4c9bb0035023e047801a811b023400d403f807e006a01ec03d003500e601c801a805f00bc00d492392da006a048c091003500ee01d801a80c7248c03140079246001a490c92312412456491891491cb248c472490592462412042c9490109232e4ab88ca9173255c45c48b792ae22da499c9571265230e4ab88c29167257445948fb92ba23ea470c95d11c123064ae88c092bf25944af494f92ca253a49cc965127124264b2890891f3259447c48d992c22362483c961120d23f64b088fc91bb258446e484192ce21024afc963108123664af884091af25ac42048cf92d22102042c8d90109232e46b808480c7233c03148c99192018a45cc8cb00c5001e45c8006916f22dc00348b39166001a6ebc7971bad36be2d28dae98c71bcc6314b7380662dca5a5c035169536ae01f8daa9abf1be46af4d75802635d2064c3510191312e0548c4a9be30dd46f84db78dde36da6f0c3751bc1396e1b28d989cb31bd44564ced90f233b262bc89518ad2ea601f8ba881db00cc07642f781420bda0ddc09f037506f604f81bc85eb028417a41ff804607fa075c03301d508a601a8228844f00d4113446d806e11b2238c03708e111be01b846e888b009422245438146150a023c01f008d011600f80448a8b028c2a24049803e01226f6c2b71bd9394e0548e529b2f02ac6cb4ccf90f2333a660c725198131560168c548abf02ac2af448d807e1232243c03f090d122e01f848a891300fc2444453805a114a028c03900a1158605585608ab302ac2ac455d815615722adc0ab0ab5034e01480d2861f02a4187430d81520c32189c0a906250c56054831483a7029c0e941d9814e0762026c0390099013e01c804e83ab029c0ea41038076040a082c03b0209090e01e8242847f00f411f41078076041a227c02d089d035601480d4862302a4188420f8056083a0ebc0a703ad091601e8244848300f41204455805a1152228c02d08a1115e0168456841b00ac106420b8056082a104c02b041137260538dc89bdf00a46f74d8189f636021e4c02d0791395e2e085889cab16a466a4e53856a0c42728c1b906a20ffa727c1830c46393603a83cc9c97012c0984e4989be1d52723c4850dd5391635586a503a2175a721c4df0e9d39060e5841e9c7f14c429188129c7b203429288149c7730f43714e3989be17aa71bc4df0f7e1d3a71ac5bf0b1138ce02581329c631d2c2f94e2f82aa0e42716c171083138ae0ce83909c5306941c84e278ee61dd403b4e2585260e3a468c8d10109388e269874e9c430aec14f4e1f8c9621c270ec5350d09386e36683289c3306ac3434e1785620c6a70ac2d905ae0ca2466c06312922332709c5d90b191a7e34f88149c23203428288129c1f068420e4de381c2378a706c2111c17035c1964e098eb61f826bfcd7f0659381e0e7841a9c0b11f46414c3198620212457c8af000d380e22c859096db0bd40318b6d122124a64ae89289c0308cc3734dff85a20b3c1944dfd83d637626fdc399071d37e61cc8df7817e0c726fac93f124f25944934df38f2a1f8a6f8c7390ba220ca6f7c0b902e6034a6f6c1e50419) (ReplayFast.packedGroup 6 0x41de221907588762d8a839c1a30bdd41c60148027038a03d4094506f8f7a269a836c1a103ad41ae3bd877900ed41a603980710f21419e39984c4a0cb11a42358b48a0c718942ba50618b3a324282fc55709854176214848ca0b7155c357505981c2296a82bc1fb14ed41561c882b9072d414e17987110fd14146195903507b22342827c1a103a54136458883f1535412e41c904991622a6a823ca210022003c4de50458bde17d40c184fd00ed2d860fa8b60a08700dc5b79038a083198c81fc7c710e940f64448bf2a077068c08150398a3240de0cc8b46a06b0cac16a832ca067116c2bd5031846a0dac13e502f81820c72816c73100961302815c011002600ea814c1d10265409e1ab8d00a04b1eac37145bd8b7a169c570502383f611047c750218146027424f8a12a03f1554357501d861220427f7c6471fdd406e3818a6aa027028c0509013202b1c1c80a5019819a045280bc0c7116540563ad87eaa02720645114fbb919a3eea808c59b0ae9403e38882589e070d94781500d85da0ff2805c35118c9402628f855aa00f1294214845091b7236c32150058d521abc291855aa00724f42a150018ca6193c7934fff817e15b27fec7db04a5095e018803513c607ec12b4ffb814602843f44ff9814e02ac62786aa9fef3d0c0fd8a229feb17dc7f9c75910b93fb67f680a701561a243574ff183a2170c67e4fef98ae184c7f485ef0392056405d8bf89fdb029c05586ac9fd700dc019857a9fd3184c32386a89fcf150c7f2c06312813f8e7738f2d063e2da65b48c809fc3110c3ae8f1e9fbf10f47eec5fd0ad13f6e2e18ef89fb30d5c1a78aba9faf27e45744fd5819a33927e9c5bf16a91e964ad87a49fa30d6c0dc84009f9f1d7c3f14fcd83de3da27e4c2170da13e6e21584fb08a1084e41c883d165a205c1094f4d8eba1d7c77bc8c11191084e41e8b2d14ee28ec4fd89b516063d3459583570b5a3c347cd8fc9161e3a840fd8d0113f20c7c1c28abf019a031c5d586b90d76224c27a843b0ace2c9c46488b9118222cc47a804703c2096c10987df1dee3f2e33e818f0d0d3f2641e881b16593f1e29f84f50fc13f160db816d0d013f0e22d85749f833ea40de4fbf86aa31927dec0a31d4d3eee4a887689f731d3c7dbc8530bd53b7e1cd8ede9f6b14842ae4fb38a4e13927d6cfad0bd53ec629f867c9d831a0433e818b037614fc7604faf8b3e150468181690d093eb60d285f29f5706ec7d4c8cb11e93e9e34284ef0d013e9611e86ea9f4708dc1984fa1806e00c476989d299271c6460143a38746324a7cfc84f0bdd3e76051809f0d0d3e6e1ab8f2c9def3a9c77b47678ece27627ccc4f90ab13e5e21e849e9f2b3bd43684f938b422b920c8ca4f150a2b645638f49160902ce0c880b302813e460cc862f168d3e3e37a86ba9f1b00444b14f8b802226ea626cc4d13010a9e0ef82a7050d3e2646e80ea9f0f1d6c35c4f85815e15e27c1c30910290446010801f022204527c0c0f9025d3dfe18d8ee71efb07b45b14f7b816615e27a6cf4d070239ea7bcc2111b6d3dde39988329eeb146c2ba4f6791a23d9c5a34f7388823dc622c84969edf16b44688b471e1e15ac2b484430876320406288ae9edb110424d4f6b8e3e300a7b4c5ad11a22d1c787856b0196030c7b3cc81086e22ba7b2c47d0b253d8e23e86ea9e9b3d347b0c83d16053d367a68f5f907a2cb27aecf0f1e013d6e4688b4711aa22cc6408f0f086d3d460f3829c97b3035c5ec4f4d907a29dc7a68a5b06aa033418f81fb1e293d3641e8f511e993d6606780c7190223245b38f5791823d5610b8f53808e095a7a8c83d14ee3d4455f89f91e293d4641e8a7706ae16b47738f2d021228ec4fd89b510362c3c75081fb1a021ae45d586bb063e0e641c284430ace10ec0638c8100c623245b38953118207843b58047042a096c54882e90fbe0d9434381ab083d3d3e1cd8e509e9b205c5954f4b957e0f3c5484f4981f2303e2e38c0e9e8f08ec2428f269e8b11042b64f43813a028412d4f4185a60b5c1294f3b8b5a3cea79fc81b14453cf64688b4719023c3c221856e9e77234446a8b4719023c3c21b88b31e73031c2b54437886e15a279bc4410d793cd63cb8ab485d71f8c3f082eb1d4d3cce14887509e630e6c797c1b107fd3cb61d18f2b819e0c72794c1a108353c9e009800f00793c9602182589e471d74790c53f0fc13c7e0fd86bc9e3b14a46c04f1b88fa1c7c78cc7ab0dc13c5e218856c9e2b206c5874f1389da1a1a788c81b15d13c3e303860316dd3c361ab8ee69e17206c5794f0988b23562783c81715e13c162fc8f009ddf180c7774f0381f204b2780c5af18d53bfe3ac8cb29dfb1dac03189529df7289c4f388d29df303e42c64ef783761a1a77ac21b042e2d22779c5350cf93bc646889249ddf14f433e4eed85e60ff2775c3651dd303e41994ee7874207dc18d4ee5925a2492771c5970b322b12770c34506513b7e179834f07f93b761f2832a9db733545454ed98e2e1b8276bc4e909953b5606b83329da7150424e4ed18146027c3424ecf95ee2b643138ae89d9b2874009800f00222572003c445000e24aa765c7bd15d9057e0c580b302be04fa764c43b08dd3b1e40b8b2c9d8b20f441f8af49d8706ec760c8b911e93afe40b8af29d7b180c75dc4430ad13ae61a9835714c1)) (q (ReplayFast.packedGroup 6 0x44c43d80e117e6272283ac81b133e260c0668c1d13160cf4006800b001244bc4dd824b133644fc18f81fb12fe07d42da8c6507520e9c084837b12ea25bc013801d00560cac19480d701c2036410889c904fa09dc37682e9080204348a0895d0bfa41d42b651418c8e2fe42c985bf08b23db44c7513f8012002c006912f19f626ea696c8371365092e006800b001244bc4dd8983183a04241bd898b067a009c01585bb037234b4194840104220ba413b8963049644e606681189a5b3c04004800b001a260c60e898b079e25841ed89b707b20f5c19e897512de007403785f7227231942fc86030c0e27241cc83a712ba2dbc32d838f168e17ac43a850f1a5944f63138e54a27730744c5898300d600340058009079e0f6c4b089b710ee21bc438865b0cc619947518bf5013144e64c180e10b4630744c581b9067a353a821c3a7208544de08981ab0d5144d61d58c64a25f30744c580090016003440b89b30756260c19e8c64a2471d6c4254c1d801a002c0048c1d135e448c889510f8b9e443a7bbc8991eed440e39a90a4975b03340fd8baca10308fc3714c1da206260c84089b7001a002c0048c1d225e44ce41a89b2a26307dc5b7512f801a002c00489631dfe0e0441a81fb0e160d0c18f831b216244b60b583f112ea007415983b51232233427a86baa2570e3c170829ea2530fa406e832a887f10fc2778496a24f0dbc8145125805a009c2ab85bf0989307660e9123a102447e41a89b6983b260c881800d001600244d98c1d223e25a224ac119092a151288fc38107e20d0c0668c65063e0abc88ec0cd0b6a25d400e8cfb0ada05bc2799119876a22e448b51178e063bfe40d899e983b0034005800906de447400d9081136e445c4cd91030776260c40f897500da01ac0148027003a00ac88c8129025e06ac0e28595183a0ba417f8391071e0a7c04c881b02b6143c26f899f0e06447c13e8eff12ce1cec3cb8db70d9e171c4c9863108d244865b985789dff1c9c3df898f1dfe1d3a88fc2e9005a009c006800b0012099412287bf0e9e1d643f585350a8225ac23d84be983b00340058009223a006c4cd9103077601b4035802700de00ac13b828107220e3c0ad82e1053e026412284df0e4e1efc36e898f0ac23074299511da206446e1dd8c519126314288cc36f222e266c88183bb13060d0c036806b005a009c006800b001200ac06b832d04220e441c7827703460b6c185810702b60a7c04c801b0cb2137c2f585f70b5a44640d5811f0d0e14d42a0896b08f212f288cc3bb109e106288bd1030776225488ac1d10831440e8409103130d444e40b89b2a21f0dcc814510988824182881c83d136d40a6014802720514206004800b001a443c88490812226198432f8099220625b414c83970bd21d5a881c0090016003488151138012002c00690f71365444614c8098a21f4204885510d976e11ba885c87d10dd44268408874a20f03a42bc5105871e1d441cc87591095440e4c39087907226ca840c00d00160024840908713921994438887d1366269c87b800d0016002441c89612203055487a85f4a10f260c8439080a1ff19842f550fd801a01bc3a384e4a1f305542f745f182aa17c487ac74d072d43ce0248114a10f00340058009210e26ec1a1806b0052009c03790f312f6071487a88710cae19840d3812906de258c87c89b31036267c30f870b03f61ae418d875921f70e6442e50f98012003400590f6a1eb07142b8885f001a002c004888910fa21ac4cd8e5d136643d42bc80d7035220e44b0815521ef20dc4ae50f5838a0d0c0c383f1001a002c00486270c5e257487a80d70352055441c8986a1eb25d44b7903521ea0caa879c00d0016002484389bb0686061c42f83f112ea25bc2d480e1206a0cac8798871111221f44cd89b319aa18bc87ac8cb123a20e41f650f38c4a3952843c00d0016002444188710c4a195c33281a70342266c4c9908713ba25a2843c029004e0dcc0945081a10e4202860c02d004e003400580090dda1be486050f187760e3a877c2df061d43b631288749e630f4c79850a381ae03e485150eb86b23192874c5f70ad530463ce8c10a1cf1e7431f8868a1cb166c2b550e38802059c1fe50e190f621b286fc2ed1c2a1fa286ec4ed09de15a286dd0d907fe05a40b2856aa1b305bc0b5856aa1af171c2c650d5842201b4013802b05960864112831112fe268c393827aa1a71fa41fb8686a1a30bb470a87e2a013074435486ab0b9a4022867c6271a0543363e48098a19708c419b50c9879e261a863c1fd1189431614c8750821f06ac06b8029004e1654087812b12f5430e1ed8328a18312fc4b550bf83f642f62b3831ea1770c7c35a856ea173074420e50b78ede269a852c0270056429285ac557098942ce23e89a2a1631c2c45650af8cae0262856d06d10e142ae84889c8a153035c0d58128a14f06ac1ff50a586160a02851ccd7132542863dd87b90131427e2f7895ca13b01b4013802b04fa0a0416e8310a137189484ccd35136d425e4b38d3912c542561798252a1271e5c3f150918052009c7c0508f8b3a3352846c133025e067c0eb508b8ee21d3a7dac02d004e01bc2608fb5098942262cb8c6aa10f1f144d350858e46121a841c7ad134d420604c87c3134d41fe4418870a0fb1d6c00d507b9e7207f40fa9079819e) (ReplayFast.packedGroup 6 0x260c8978c1d02c601ac0eb899b13160cf44b7800d0016007400488f907ae0f6489d887110ea26ec43c8795219a006c4b391170636376c77f8ea70fc61fa41588fbc9d4f16b44ba896f003a0fdc1788ea71e761a1428c86ce91f315c40b1899b0496260c60e898b067a25d400e832b06360c741ff83fd021e0aa405781b11e1e237c076410f82c6266c60e898b13060cf41ff81b107fa15c4125897b0052009c06b810f025604a42e485c706f2263c1238f3901da237c18d832911f20aa40ee8cc903fd44be60e816300d6075c2b8899b049625ec4c1898b067a25d4036800d0016007400489b3079a0eac655912f0b2a171c4c786051e72212c18d8eff06560ffc15881b10ad203b421e8b6f11bd44be60e898b049625ec4c1833d0052009c698cd3102553cae19e832a82c701b40358c1d225e0f348a089b700120034005816313921944125897b228e32ac79550cd8f8e4332655cc1d1316260c036800d001600241e78961071e32ac43a51478b8600a401381c701ee04aa795c983183a262c19e80090016003489789b3049625ec0b189c91a620eac2e18029004e3caa8a0cc1d13160024005800d225e26cc1d5824b12f6058c4e485c313060cf4014802707b60cac06b8f2aa25f44bc4db8009001a002c0b189c92282191c41d895ca28330744c58983225e26dc1ed833d1a6245028a2c817135d450e1708750a283092c4bd8009001a002c0b189c90b86163289fc2990ead44c62978588a25f0024006800b02c62724864c65108b721ec438416382c6205c22d50a785320e5a22dc16308b626dc440800d001600244d988371c3e257222dc00d00160024125897b02c6173c60e806d00d6116c4d983cd049625ec4c18c1d13160f6c1d58f97867a00a40138b811e57429c095445b902e058a21fc3d704320ca20b1c9830ae219cc125897b183a262c19e800d001600244dd81630b9a263c21f89b71f2e3bfc7be8f2b07ae37fc20081bd11e223cc460845a9efb0cf41ec80e906553cae60e898b13060cf4006800b001226ec2cd8571049625ec0b185cd087e26dc7cb8eff131e25d44b78f2b117e2d1c22f85750af6144c0738497093a110421e8433008a267c7be831b075640ce40d89b29efb25d44b7801d03ef07dc7be4f2b983a262c4c1833d001a002c00489bb0b3615c4125897b02c6173421f89b71f2e3bfc4c7897512de007422d88bd1182234422f85750af6144c0738497087a10cc46488af074e07c418d4eff87523caa22dc59b12ea0034005801d0012116c1d583a713662dbc21e856d06321aec77f4f97931e003437686fd0e1e268c4d587b30dc2121c32a888510d9116e2cd831d0636031c4ba896f003a116c45781ed03e201147cb445b92ea0074219845b0ad2125c24d84ef226201127d4c96f003a0c9c0ee9032849b0ba4108802700561bb4126827b12fd10fe125897b02c617344c7800d001600244dd859b130619cc60e898b067a25d44b783db0656436c0749075087e0ffc1fe81bd1bfe3ea221fc9830b3630744c5833d20ea0024005800d07b6436c19580e9106a26cc4ba896f003a0e9c21f8b4716de10f42b683191036267c85ac709175541d631f845f0ae910fe60e898b074e0024005800d13060cf42cd83db21b60cac07488351366039c194824b12ea25bc00e8dff1c2a087c2008869037a15cc47788f110362d9c5b7899f086e1c2421f4f9796de43747cb4e39835604aa647c33d079e323a655c2e301321f0c14f4b81930615c460e898b067a0034005800901ae041c0d1832b079e1a6e1c8896082c700340058009130615c4125897b183a262c19e806d00d600a40138163133e206c4d983cd07561a6c09580d7020e068c195839121911a6e125897b183a262c4c1833d00da01ac006800b001206ac0e383ff079e0f6c4b089b707220e3c0ad864b10ea21c4171869b053e38e404c4163983a092c4bd857120ea0de4006800b001226ec358881d10862e044c18c1d13160cf44ba896f003a058c18d831f19120e9c1d480c70d76110c21d88cd119224344598cab0882263a655c983183a262c19e806d004e003400580090056328c00d8cab0a6a437c14481e10422088c4d187270dc609ec16f8310995700b4013800d0016002425e84c508b21c9c4b382231b352e06006800b0012445c38489ab194625aa0b1c59b03ea07f41238673049625d44b7801d02c626ac651898f08822e04639856d09ee033c06388c9118222cc0228caa994700b401387372169058e4c18c1d13160cf42cd81f503fa25d44b7800d001600740048ca312ce2efc89786b721a2110c21d8d4707b223545a388b316de031c79c80e702c602d2897c1f503fa25d44b7801d0d6a1d742b4856d019e031c45c88c9128622cc30784690bba15d2651c59b03ea07f4123824b12ea25bc006800b003a002465186b50eba25b42b4856d019e031c45c88c912862304459860f008a20ec2ee8cab136e15d44b587bd08b2320a651cc1d1316260c19e859b12ea25bc0168027001a002c00e800918e61adc868896b08761c9c26284c10a6a11643f0857b0aea14740738ca2a0eb00a40138009025e04cc0cf81068497260c60e898b067a00340058009049644d44d95033a06622ba125cc1d1316260c19e800d0016002489789bb0496266c63280cd0b6a41d41ed83f5136e)))) (q (q (q (ReplayFast.packedGroup 6 0x30744c5898307b6092c4bd833d004e00340058009005617441bc827b0e4e259c43483290d9a15d2124c5410fd1050e60e816300120034005824912c2050c21f824b12f600a401384eb025620ac09444eb828600240878993183a01b40358e73170244ec438443f80da01ac0eb819d228242b20a1c009001a002c1248c1d1316058c4cd89bb1306043c4c985a1067a10fc71c84eb12ea25bc00e8eff0dae0cb42bc857b02863e444998ea7018e15a47d4843d20860c6a36bc10f13260024006800b0492258460e898b02c6266c4dd89830b420cf421f8e3909d63df4125897b12ea25bc0358029004e007406b832702561b5c0d581d7033a36943408391168e0e646988f0e9c73260c0b1824b12f630744c5833d00d600a4013832b01ae1a6c09544eb9306092c4bd8c1d13160cf4014802707ae37fc81a840101ae38e221fc983021e264c0b1899b001a002c00489bb183a262c19e824b12f613ac12383791f2e10fc60e898b13060cf4087899302c6266c2d08b8f1dfe3df4004800d001609244b0897512de00745a38f3b1e1e2dbc10a90dd065a1b5c33e4f978b4200a4013862f1b4a42a466b44eb821e058c2e989831326266c006800b001226ec2d08c1d13160cf44bf84eb07ae37fc19483fd044a43541d589a313663e5c3128c2689d725fc60e898b13060cf4087899302c6266c006800b001226ec2d08eff0ba63df41248961004e00ac275832b0652039c108894f210e0774111831b13460e641d58727136609ec7cb8625184e25c41c74f978aea11647cb50878b4225d44b7801d1e7618bc2ba9065194311946508228929f0e9c18d876985520ff2275c10f02c6174c2478c1d1316260c19e89931336003400580091376168477f8f7d049225844ba896f003a050c07383270dae15d422c8f9712ce41942358b47117623a449c894f027e13ac3b4886e8fdf0c6c0f083a705111da6016802700561e546ed86ed0dee1bc425f89ab133e1fbc36444eb933600340058009137616844c5857508d211ac27589b311520eac30287d70636212c2b481f503e213d43b444eb8b42217c42188d70bf2178427585689f2f266c0168027001a002c03780090e4e12fc29a867d0c0a17e44d9895d1f2e198432f90cd01321ba611986e89f2f21d461387c70ab91b5e036800d0016002431286270ae6257436b89a310ea43343e487bd02aa0a7c1cb46d79ad21b5a0a1cc1d1316260c19e810f1326058c4cd85a11dfe3df44ba896f003a0cb42bc857b0c4e3e4431788e911aa050c5db88f91d4e15a42118b4b08dd3a9e4ba801d0cee3c3c1d38d31993a0c6a499c5a112ea007418e89330ad523e606380b48d3706ac0eb819d0d3509361d481b707fd09261248c1d00da01ac1c083c513160e6c4c183cf021e264c1258f9712f50926006800b0012092440b9086849330744c58983067a0e6c18d810f13260f3c19481dd04223df477f81631336165c4ba896f004e0034005801d001200ac4dd85d307fa0ba41548dff04923cec4bf862f04f615d4393846b12cd043e60e898b1306043c4c383cf0736323c0d588f8821f260c006800b0012092c4bd8d310b92165460e898b02c6266c12685c7131e024c036806b1d4e06940ce815512ba17e42b48441133e043c1ed89b710e221d4860885107994306036800b071e0a7c40d84998f5a22a2087c24b12f634c42e48c1d02c6093407b85951306262c19e899b1e7200a4013812906f2091c77f85c7131e061c2b8832b0652043c1d384989d4f09340498c1d1316260c036806b00160e5c1c8829f07320f3486083db136e19947538870a18330741258163049a262c4c1833d13360c74063831b030e15c44ba801d0d360cac1fe81ab01da0aa40878f0f11bd3a9e60e824b12f6058c12680f71316260c19e800d0016002469885c91376266c77f809500de171c2ac898f030e199443a887903521e543de801b0356259c24490c10a821a6c2018ddb21be3a9a698cc1d049625ec0b1824d01ee01ac01480271a611a6e60e898b13060cf4006800b00120ffc64783990d3534c6095906d0b19093660e898b130609344db83db02c6266c03581d70ae2092c4bd833d0052009c006800b001234c44dd85ad1dfe0cac19480d7025604a42e38379131e091c41a89b31036267c2208709175615b418c81fd018e0ffc0d884989a6330744c58983049a26dc1ed816300d6075c125897b067a00a401385c91a6134b639086e292670e9c787424d849a0024006800b0cb6257449989af102e34b2499cc1d02c6266c004800d0016093432d895d0c4a01ac0eb824b12f617e42d6867d0a6a445c4c78d17135624cc6965141872244ee43b83cca25f0cf46545117805a00a401385c7025632ae2c384bc926721e4850886e849b44bc60e816300d6075c88b83991956451460e898b07520e9c125897b02c6266c4c1833d12ea00a4013801d103e16b4499832b0652035c126812b0252171c1bc898f048e164c22c881b133e110424b849b0a7a3bdc0224933903e15c40b1899b049625ec4c18c1d13160cf44ba8029004e00742d6832b0652100406b81b1025604a42e38379131e091c24c8001018e3ce42b6831f0c061104471c8c9118723ec0ff449992ea25bc00e80ed11be238c7878b6f118624cc29e8eef087a10dc02288af0932088c28c8470a22f) (ReplayFast.packedGroup 6 0x26ec2f8899f021e009c01587090882447c4bf827d046a259c2b680cd210e25ea61dc00b0012003401590a9211a26ec2f8899f021e009c866898f0e12447c4bf827d046a259c2318c3aa19b4234854810f219a452e22c8ed50af54336006800b001226ec2b8810f005a00a401384bf0982155c2a685d5219a266c09480d701ea428c6ee80990c4a26dc8a4c7bb10e930ee2f8899f021e15ec6cd80d71875451e31d8578a28b37744c95141821e0034005800901ae03e46ae8968a27706e40895127908a15a2854c24b001a002c00486ed0be2267c4c5896f003a42a44d5912712fe1cdc390898f12ce110435b8bab056207d42b680c7019a033c89d84f109ee10dc24f8b67117a011289dc97512de00745b78c81117e2d9c022845d0935449e37685f1133e0034005800903f6447c4b5871f12ce3e3c2218f59887617c44cf81fb12ea25bc00e831f171e03347ac511f8be231ec4cf50a98496003400580090dda17c44cf898b021e42a44b181fb05e6094c882c211066142a6006800b001242344dd86ed021e44144b390a90662445e2f8899f021e002410882310da236dc3ca89b710ea18940d390a30132198c73b51059b6a043a846c00d00160024889908d1336058e88f8881021e21bc198887105ca058a846c00b001200342f8899f0ce644144bd90af211a17444c9898f0882205c4d991118c0a3672882c10f1316092c06681b90666035c08950fd9cee21c2846c06b0052009c84650f790f221c286fc6270af14336087811f0665223e006800b0012223c441911f136542be08785c92121421e087833301ae03e46a289928497002c004800d0676092c4d7810f215e26dc84389c511060ccc866896906aa25fc86f81a710e14336087833b001600340049087138a0cc4441907121be21bc72ec00b219a3972850c10f20e20ccc441806d1066047c437841d214243ba86fc10f0676002c0068009210e27141988883046221c443790d58a620262843c00b0012003419d85f1133e0d3c1a8897f12f6421c71c88331be2205c2e7898f1366266c860c441216f18142b450af849626bc0058009001a205c899509989be1ebc3a74e3990fe38e2843c5f1133e0034004800b2062259c39a87390036263c837cd5f222540c6087802700561c94818424ba10e41bc4cd835912f60cec125810f20e200340058009213226cc41b8839106a25b44ae8961136e0e3c856cea72221426608790a901f2428c4c986250c624262854c333021d092e1ac897b067600340058009049626cc1dd8987021e20f44db8d3506661894851424b873217c44cf8605109620d43ad89b71356221c125509f81f2170c2c7506f8676043c006800b001241bc4d18db506ae258a837d06f210f0d4c4c5506f903e0cec006800b001231fc1ac896898ff043c0138ff12052173463f4b2f8b9a40a22f8c00d0016002440c89bb021e009c2f885b50b5a166c4bd899b13923fc4597898a8be300340058009103626cc2f8911e9f5317ac4bbc5310e9d17c6005800d0012206c4d98b2f138a25dc08785f1107225b44b08fa920de026472d8c6b12d141be004800d0016206c4d9896d1d4e43da7d4c7c505c24412597c977001a002c004881b136601b403583f1079a2cbc4db883912da258441b8391071e25740aa82e101323a9e3e1865f10e917c64bb80090016003440d89b3021e00b4037802b0bee18142ff899b12ba192c43a85f10bde17ac172852b0346139487e83330f7a1b241338240965f206c006800b001244ca4bbc0090016003440d89b3223e043c198833b067200340058009103226ec40d89b31d4e03e44b480cd0b6a050c4ae865b10e23ea44449135131517c643a897700da01ac006806f0bde17ac597852b0be213927d4c875001a002c004881b136601ac0378623107225842f8896c9d4f00340058009103226ec753801b021e0cc47d489670672035c01680271326166c2bd857908b2118c312896b10ea1e54837810506ca048c1b4898b097a258c29a9052a0df00340058009103226ec2cd881b1366043c07a81a312d2033463581430bee427a7d4c10f0672035c006800b001220644dd8fa91326166c2bd845920de1baa7d4c10f0672040486686eb0b0e21d2753cfa9132600340058009103226ec2cd8ea712ce00ac01690b70d921cac4c78c6f0c4a206c4d98835136e420e43a87f310e1410e07c85c317f13ea6004800b001a206c4d98837106a25744b689b70cb63e5e3d688749d4f00b40158715216e1b22739c33906ca041272ec2e5048138e6441909c9a7f207c108810f06620ce407c837e9a63221c4374c7f931e00a401389930bae174c23181d11a7e15ea60ec595001a002c00489931cba16a4893897a970323fc113493385aa24ca4c1c1dd063524ce16783fc8daf06e466c869b8d0e144c2a245f18f861f142f8809889d71f7c201443f835631fa125d08310dd058e32a90ae828717fc2b5410f821e260c60e898b028626dc1ed8e38821f043c60e898b1306050c4db83db02c6092c4bd833d00d600a4013832b01ae1a6c094410f8b2a043c4c981631336050c4db8631183a262c4c183db067a1b5c415837910d20ca43ca857509d61164366843f134609cc37246d7828626dc60e898b13060f6c19e8c3c89d7043c0b185d2887f1654087899302c6266c0a189b70c62)) (q (ReplayFast.packedGroup 6 0x744e2836319ca258a00ec0cd0be2267c1258f59019a17c44cf824b19ca007234ec795186900760d989a3049625fc06685f1133e25d40168027001a002c00e8009063e3bfc0fa856d0886110421d8b6f12d63ed445f87271392012423e8119098206e42df899a83670024006800b021e00ac63f869d13160da44b485f1133e092c12380cd1eb23bfc89a81b3139215ac2b68009001600344d985f1133e25d400e844308822dbc45c88bf1286012408c81b91336183c41d90c9136d06ce2f8899f04961a744c5800b00120034087802b18fe0dac4dd836912d203347ac86f1048e25d44b7801d177e15b4221844108760c7c0fa8fb50752436c06481b3205e100c06f88af05a22d1a7dac97512de00746408b6f16ce22fc06d90f29eb30e9c0fe83229cbb12242c94e3981ae0ce270ece1d097930c661883ee9a37037c31e857885df0bbc0fc825298ff043c006800b0012258c015824b18fe26bc4c3c36d130d31fe2f8899f001a002c004896303f61bd434e898b049642c47c7911f09ea3d624c3c969019a1b6e2f88ce5133d1a762f8899f0056092c087800d001600241f8836706ca0d8c4dd896912c61bc40fd90b10db627244c3869d136d30ee0808338930f17c44cf800d001600244c3865b1875261e2f8899f03f63e3c27a800d001600244c389b30eb626ac4b6898f910e2e124c3c5f1133e07ec7c7897512de01ac00e80091a6a442c751879517ca1b3c7e4898708463f8a36dc5f1133e003400580090056043c1b389bb04960d8c4b190b103f61bc41b285710db626dc4c7895d107e0c6c41b912d063d263e2f8899f001a002c004898f0cc230ee69a88711366221c83e498f821e0034005800912c6041419c82111cba1b44129886f0fb6221c4d546db8be2267c006800b001200ac087836713760fc41b2896906c6258c0fd90b10d3b092c41a883d06360acc88e402b8d3a043c006800b0012263c01589b706660cc461d8c7f13761b6c68d886f10e2069c72e4d1b842217c44cf802d004e0034005806f0012221c4448d1b12ce09046cd809708b238e268dcfb51336043c016802700de08f468d88750dbe1f1c71cc55d097d346e06b800d001600240d385831c72026236dc69d021e00ac4db800d001600244c78c3b18fe0ccc06b83310be2346c44388890e7a266c11e86db10ea069c04c90411c73197c4c990df12b9346e34e810f005626dc005898f187631fc1988e3913561c7c68d4e39821e0cc42f887d70e7a1b6c4374c7f8016043c198888318fe1c8c68dc24105ca21ba63fc883021e0ccc00490a11066171487e4c3b821e00ac4db8333131e002461d89af0e7238e46f88dd521f930ee006800900161a740878db512ce263c63f801b066230ec1994c7f8e6e429261dc5f1133e1bc488b402b906a00aa597d10f048100ae34e824b0be2267c006800b001226cc63f89b718762cbc4b4802b1faa258a015c5f1133e043c013800d00160024015827d214a08d4108801b1b6e259a61dc69d04962cbc61d899b20e201ac0ea8c7f001a00240058969021e0cc484d8d1b130d426e03683bb071e106420a82e1112609941874d1b842631941328d1aa0e31a7463f89b7021e0ccc06b8101228931fe0878d3518fe40c60d3833298771a7444a824b165e17c44cf800b001200340878c3b03920cc420c841d073209946808962987700244c7810f187616fc082833298771a7444a800d0012002c4b4898f0496043c61d833301ae033487491369877043c016802700120ccc19881050b0e193c25e80990d220b7420e4b2f931e1a74087907118fe2cbc61d4c7f821e34d443e833110de0b9486a4c3b9336043c4db833301ae03e48a2498f8d3a17c44cf810f0052009c006800b0012263c81889bb088245044c985691876266c2e991030c0a25ec4d9812f01ae428c6ee909a987740c461d869d215231fc4d1898f0dda17c44cf844100160024006810f1b6a343c4b150a98be2267c4c78441001a002c00490a8a2870a743a84f719ee216228a0c98f001a002c004810f066603e48818968a21f0b948a151038be2267c859c441192141be2ff8568a06330ec4c7869d00160024006903112c617c44cf86ed18f530ee4c7869d0be2267c006800b001230ec4d7844120de266c88790a9992225a2837c5f1133e1104004800b001a205c85b89b2a06317c44cf800d00160024818910312ce41bc00d4c3b931e1a742f8899f021e009c006800b001200ac3848c3b12fe09f41188235214a08444b3801b1b6e366c4db84630da20ccc4e48795020202643318874987730ec4c7508d8a6a0ba44075087886a1aea61dc5f1133e1c2488f469d8d3a421c4c7469d931600340058009211a26ec8548c3b213a258c08790b3136e45044c9914b001a002c004801b005a009c03784bf098214d48298795229a157434e886ea28300340058009003600b4013806f228212fc26085350b7e414c2ae8795229b148c43a51418be2267c087800d0016002422c847d12ce0cc41088d9aa167262c006800b001242344dd90a91876006c84e89630be2267c8a684592282356485989c8a29b00b401384bf0a6a414c3ca87970dc2268a8a0d14b021d449629a84bea19b0ba41fe4c3ba1520034005800918762724843896b224a266c4c5824b021e45041995087a15200340058009211a) (ReplayFast.packedGroup 6 0x44ce1e18b5aa25b0cb407380e10652065436884631c2a419446881ef117a3d4a88fc5b119913eee30285691e72033c7dd884aa23b0a6c3aa51179176256a887c747182d440e3e28874a1fb0a641c750f38b4e31ba86ac65d02a617ba857c50b030601da856c17102b542ae39090a984661b8a852c87d21471f2443750a194120044007801313814276449830b1029424655e8aa71b2a2a3a83dc7210f2541ae01280230d79418e23b803ea08b0d4c1d581b31e720c6c8938eff1f770ac40b184f51f7540de2cb8ceca05728040088013001e25a2814c33d0651400629f8603087d33b60db86070d01331643d8cc498cf33b46334fb585e2234a7c0c1fd1f693d1e21185748fdf165419d8247091e34fc50085c706d228643f78a089b871ac405480a51b863d1c51486f11b36084413d86cf03d627543ca86b90eb21d445164f478b2a28b43de8c031432418c43a4dc388b2370c5148a2d0f7a1b826e1c0a50156116425f843101521bc435d81eb04f6084436887951b85002600490449e4f00248004f17801240aa754c00920d53a8e0048f469d3700247934e9380123aa2047c009011d39fe0048e7e9cd7002474d408d8012023201dc009007502460048090807b002401e4e2780123a4a01fc009007d37b60048dec8f0b00243c24da9801236a260bc009182d2fde0048e26979f00245fb4b7d80122f3a5bdc00916f901de004807696ef00245bb4b5b80122d6a484c00916f51fbe7be85951372026c4b986ed0e4e1cdc5148a31177e39ac2348d4707ae0f3c5a3890912be17e486f85691e720c9c4d387ef20c939ae5df8f7d1372026c4b986cf0af6366c3cd83270446253c7b74dc38b2a0cec40d8a25048e123c421885f1372026c0438973011621bc43d887d1442284469f8a010b8e0da450c8a09177e11a47be8d4707ae0f3c43a8085119e176c3344d3f813625cc693c0cd03723d6408c8f5d117e01225b0c1f116dd00ae7f6859b192e02ac05380a50112021c04585cd14020334635856d0bee10c466286ab00563b3431280db0aea2d8465f4a1d88b2166c05580a5194615b450a8431084612f42cd8c97143a33142b8881f0baa15b451086050c06181c42f809b12e60c7c18e82af07322334031892b088a339450288cf073628441b78d26994715ac2b685f7088228946518a1d198a28843028c1c998b02ac0538cc49947050c60ec81b14711a26034806700ca39ac4d7808b010e022476686890c4a16542b880ab014a175c50080cd0af2036c5b08f17097d2d860668c971372026c4b986ed19f618042b6831d0732217440d8759144a26de0b186b8935f18942ca8cf49357060c0bb8392934f41ec2b549a38e4e1b9a4cfc4fb09c5266e15f8310932705d40ac498b8f2a1baa4c3c2b7053917c600485f092ff05e420d497b82fa0752447c34306351b6e28990368be31e543cb8ded12cd177e32083df10d110fe318867c83670eac4254163888610ec5b0410f801200f401f86ed0de2259c04cc7ab0dc901be5df8469099a109a036c57b0a3215e2035c21b1e821b42016c0df0af2063c089402b8af210fc089402983f207bc5b140279eb2320200ec35918ca21241ac80cd001a15b421d844318ca0c7c86c81fd117223244a188b30c1e036c2ef80b4801b07d418f400b8e6a20ca004c01d0b2a0034005800900560cec01389af005225ec035806d12d6266c814898b069e25fc6518739213900a6014859d132500a601389af06761654006800b001242bc4b4806b00da0d541a8896b133625fc6e189c4804f0cec2ca810f0052009c006800b00120d4c1ab8359138a25fc4bd8f81183900ae00e8595021e00b40148027001a002c004802b137616c42da85ad0b3625ac4bd899b139203e4095806f134611f42c88691097901be2f8899f001a002c004802b137600742da897b021e16542cd89c921220da44b181fb0db615947c7402b803a1654087800d00160024036899b005625fc1b5806b12d6328c39c909d111e20ca036c10f001a002c00485af0b2e25ec4e4836d215d00ae006800b001200ac40b8163136501ae2ca810f001a002c00485b30b3242ac4bd402b821e00340058009130d00764d38009001a002c2f8899f021e00ac00e897b06d2258c0fd836513160db44dd8c8912c206cc4d1806b00da1d6471b824b00de0262125c7c1218901be087801d12f60034004800b049600ac1b2898b06da26ec2f8899f06d2258c0fd8c8912c20554663839080db17c4858899e80d70024006800b0be2267c087802b003a25ec1b4896303f60d944c5836d1376092c3858c8912c206cc4d1806d136e01ac0378d3f0722056c04a80f509c60ce4108825305e626ac3d5874f0ee244ca69fc009001a002c087802b003a25ec12585f1133e0da44b181fb198d01b6004800d001617c44cf810f005600744bd836912c607ec1b2898b06da26ec64489610366268c036806b1a7e26ac3d98be110ea21e41e6838f07223a8c0d290ad134d34fe004800d001617c44cf810f005600744bd836912c607ec1b2898b06da26ec125870b0366268c179825312da084469f87bd0dd60ce44c9887508b2035c312857ca1371ef4437507190f221ba7f1c87b10dd3ed61d8831a98ff1dc461ac7ab0e9d25d60d1810492df1c84603401d8be2267c015824b021e00340058009019a))) (q (q (ReplayFast.packedGroup 6 0x333e66e8c69943231a46678a349a671d643a74ccf803a28e46a18ff8998b007467b4c699402007451c8c69198a20d451e8889226a2842662c01d147238ec6b74c6986b22802446c5130a3a1f8200ecd41003a22444468a3510f6029c69e80ab22f218943538c691432170c50086b1109a42cc651c39921d531a600e80a71a7a02ac4468a3510f622448bc86250d4e165451e881b146218fc3208895142219cc63490b307320d4c651810910ca45fa651c01d111a28d443d881b18d242cc1cc917a98d3213400e49af87b62e4a015c4e10bd5007640b8a3500561d647f689af144a007450c85bf18e628525b1c0490231007640b8a3500561d647f685950ce626e404d8973103628b4512877114621c0c63986b70d7228544d385cd003a280259ec71b167926be6a4802a8d130bcc201402b99be2d8c40f80ab014e34f435586251fda16540528cc51c76206c5168ccf00561a244d78a150af231bc65180d7145202fc3de918502512d8e40d8a3d1a7a21741cc80ab014e1aac31280a9144a31a48c18647143228b466b80d716c620443ca87ab10d228a43688211064e34ca5b1cfed0156029c69e86ab0c4a28945b18441142a17348bd4b63946216545128cd701ae26e405380a5013625cc2b4856d21d605b405f80c7140204a42e6833b142a3f0c18d8c7303fa07d43ae8b62a30b1bac37082670e89460e7f68d3d10ba0e6405580a70d56021c04586710b8645ee8758a00a16734f45128089010e022c8bd8ecd2166189442e889122f142ce69e8a3d0156029c35386ab0b2a22448bc863b216628628bdcd3d147a45ec42e868d145a17bc2f584e1107a28348c0c1571ba2255a8bfc9b901360ff41ff90db05da3f028bcca3d22f235028bdc0ab014e45ec3534d3d8c2634f28becc07140945ee32388c7143145e644a8a1114621c0c8bc85950d1a45ec504834907b635c4434879d0656430c06b917d1402038450c85bf142a164c2208c7308b21f6424b517d8b2a26e404d89730b86173450c8a1501d2039c7e190b5168e0774457517b94621c0c8bc85950d62225450889b901360c948bd8a1922fa0f741ef917f0212173450a907519ae110446a856d11c23e14075517f9432335c06b88630e06207c19c833304221b44514823506fd45f62ca881f146221a43ca87970aea15e451484590dc21bac1088235140a1d141ae82f30b9a100412c810d140145ee8bc85952167170c2df8a01216628528bcc6b1050a02ac0538089010e022c35388c71432191c6b2c83b1d9933be1a48cef06be3592275c4eb0d0945de1588efca2eb03740d78116a2e70ab41fe51718672099c199516f842209ea8b6c157072945ae3ad8a30a2d30a240f0516782ca45967f28544a2c724fc2a251618112021c04586050bfe28843258ecca2bf1694637514d8c4a189c8a6515982ae17ca690c0ab015234828a8c0a9014e106a7fcc5c11fd938ee50c86511ff13836083812a8d67207c2b8832522ba1acc1f88378976316842b880a7014a0224043808b0c0a15ac05f812b01ae041c2bc90df017618948a846b38ae20c948ae833b118e28f41b78a111c1a0eac51c86b3144221ec7f646b3918e28f42b8832522ba0dbc508833b0d6638341d58a39176228c41d483a71efa206c8ac87591c75456605580a5011628b43de86e10e9e0f2421684c5090d38ee4dc897321a23ef43f087eb0f2a0fcc71d4e0d8152029c052888f063a07ac05f827b1c1a04aa359c571064a45741b78a110676029c052915901ae04ac05f86b299e70eac18e46b38b3633cc18e831f0d660eac60e8a24a2bb029c0528087229d45664638a3d015602948ac8a310e1e2854261845922b7166c2bd5159815602a43d98813110a28842d0857b145a455e22c8f18918f166c8aa88c69ae30f9c3cf8868918f35c44638a15144a035c2208cf2a2ab206c67b4cf3814e0294679856ca29f04cc09880b7020d35c60448087011615e48a38ddd229e3b346b88a20a28b0d5c67248c7918e45144aa914f0af2231c8a2915501ae25548a780ab014e02948ab8a0102563ffc2188cf50979455e514871f14621c9c50286ed12aa453c51289b90156029404d897300d2036c67a84bd086211542b4856d084205b435b86bb0eba00a28aad14522a702ac0528069098613142148454a29f02ac05386250c621a9c5105145918e28a405580a50e32130c2628459086202ac05385750c4a18c451086a71f2b17dc2b448c78ae226e405580a5013625cc8a9914f0b36231c6378a1519ae15d422c846908d6334c26184310e621cac2b68a0514623e143cb8869032a3e52463c8c72289454e36580ab014a022c37686fd20ba28528a7c6311442021c044808b0c763b340538625015635c43535145944a45145108631144a451451085a10ae2217c0458087229d45168a28feca29f19bc8a751518bde3b328a7c089010e022c2ba8cd308620f242b485f9229b17ac7665145903e1bc48a2505d89864174262514b891a10b43a75145a296284435880ab014e029441a8a39050a22443538a310c4a1e5c6ac886908b2118c66983db142a10c426186bb03ea45128a5c89519ed451636586b1137202ac053809b050a22443538a310e7a18943cb8db71ab2091c43485df08d60f740428903044d45063bc844b0e9e14bc21751378616203283dc71b20f5) (ReplayFast.packedGroup 6 0x45f450c8a351f9a11c44458795226a33bc6ae858f08fa28547a2917f19e13f4615582f69f9b45f450c8a3508e2222c3ca91350b2a3f3450a8fd1140203e48bfc4410ada110423880a7014a02fc09483691a1e28127a0c1fb1e813f4651a917d14323f3400e81090bb13f3600e8a2108e2222c3ca91351372026c4b9847d18063dac2e386eb0e4e28c45008211140a1e743cf835f05e63f44177825307be3f328bec01d144228d4238888b0f2a1ac42b88631118e45f4518917f230604242ea5183942a007451085a10c6211c44458795226a026c4b98ced200215d422c86e10dd61c9c1088a0506ba0bcc177825916de22fc023517f803a288451a85a1091e15d422c86e10dd608d43a2517d946a231c00e857111161e541f8885f22fa1c7c2e9517da10e28b289ac6ed0e1645f2445c4711116438e37690b3146a1c2c3788703140a28a45188d3b180d38168bd820c911711c400e8a2110be1ac44dc809b0112021c4b9808b11160f541ef83dd141a42cc51a8e050ae218c42d08579106a19bc41d80d714723b341428575145a17bc2f5815709c2255c8b081db1b620e3c514839920ca0d4c057831c9c0b00745108471216628d41f88a190b5a0d4c6ae8339066608443688a29046a28141bf81fb1e9242d450a4d5d803a288406b80f91aba28026adc4e122c132b61a891349117222c8598a34993f17e4340488b911628a4238801d14421b3c43484590c4a18c450c85930b12035c07c85951ab62802445c471003a28843588089010e022c3658955111628146608235146a21a441e8a2d107618943188a0d1d9a28642f785eb02ae13841e4916112ae327c0f48a1503d642d2445c4710d62091c4454bd98b2e3772445c6cb12aa02240438067011621a441e8a2d107618945068ecd0bde17ac0ab84e1041e255c8b08cac88e3007451089b9013625cc50483db08e228141a2888b216628d43858bd910d2279451886350c6e08641798db31e4623448718df98ebe320263ec6f5172d222e4458a2919ee1e5440b8a09003a33dc358828508e228141a283db07e2217c51a8c7d1462229c17983fd073221743ac90b098fb11c450280ab015242c43ac8c7d101d27961ed9028911728242388a0507b62792238c0ab015211c45188e050f2a37e451a87351026222c67b517b8152029414081e304fd45e6140827f03c608326fcca0908e228c47028795069228b467b80870112022c504883b1d9a0f6c3b8874f0ea213848b0883d0656283406b829b12ae02f46fc8390a2c3021c0329161002a0a6c0ac51618112019c4ab8157053945762168488a10f007405580a91026203c3b888a29c0b11c451890b3146a2f6650483db0112021c358808b106a21a441e883b147218945168a0d1d9a0a143b885eb0bde13840ab895705361d441c787ab073228a4378888f03d622f664581e888e31f5c1238a0907b6007451083f110be1ac44dc809b216628d445383490e06304423885bb037222f41ff840107320bb446a890117b21e5c3ed90c30452308e0ee86b897b328241ed8089010e022c41a8869107a20ec51c8625145a2834766828510ba0e3c3a585ea88e328d41a483db146a007451085ad08e2286431888c70aea21a42e984590f2a1e5c6418a2888e32804123857108e228542e38c2306562f644344c238f2a1e5c7028a28917b0f6c31b81b1184511c600e8a210b5a3044381809b12e61504220849f092e011445e88bf125a421c23887970fc23c8c88f875f0c0e2dba843c441003a28842d6809b12e6421c639856905623c3a859c8351ff3205c51c4fed82d20ffa7e1c63b18dd3ed66b081048d67010c670401d803a28e43598d6e9eeb182c21e85689c77029c0528065026604c405b80d29a9326e404d8973187f0bb47da46b3987e28a400e8a390d6645844984ce39a6e1baa634c76305e21f8a61fcce31eea007451c8c691c76220451a88851462029c35985f70156458435385cd142a1c3c2ff885f0ce6118c637857b032e1b3c4dc809b1a7a1e6c4a546b399c631a471d8f75110228d44448a111f8610c46a486b319a628a2359c6b31412029c052856b017e04ac0998d3701ae0cbc61f857a8d6715c405380a50112021c19286b322ba15ac05f812b145a035c08387bd0af6005422c86eb04ce08fa6a4cfc319c61a345168d491ada28a271dca190b8638ea7e1c5691eeb338c4408a350b2a166c71d4d4999c6220451a8c69086235246698e3b8156029c50c8c4f0ca21a9a669c0a7014a166c669856b0af602fc06b812a9a93338c4408a35110a28c437b8c691372029c052809b12e616542e185cd1432285423184330aea15ec2b580d7032e02bc05f8129177e1b4c77a8b4b140a0da45044ce398d23fb471d85950b9a28545168ce3145231bc312887099cf18944364ce3803a28e4044808701161ef4436864b199f20dc7664cc5815602a43d98ce298d3333c6348a010b3a02ac0538cc519ce1aaa662ccc5147a2804634859d003a28e48b08c6a935f079c1cb4347868e26ba4a5c8bb129619126a1c0df0c8215e269ec51d1ee9333e04380890116007451c8ccf0bfe3b34305860d0bee31a4500859d0ae219cc05580a7013625cc41a8845147a28b4442864b1112220451886a7142228d42eb848f10ea1e543de8a290dee2efc3f187e105e23f9a66ec35f2269)) (q (ReplayFast.packedGroup 6 0x26c4b98e590d7207f47ae8f69117e06bc5b140dd811628548ae8d3318e5036622c801d14420224043808b143212342ba842d2299010e06c8a150086037451a8d09143231845028cc11bc62822086c0e1065903761278a3d145a1ef406c8a1502121ac440f835901ba1c9c7ea8a0481bb007405580a500d21b8460184770baa115426240d980861ac43658955049e28f40338069091e037406c8a31021a28d44988a1106b62814392849b0f2628b4359c08900ce022c03487bd0ea21d3c37186e1085a08bc7a8848712ae138c0ab8bec86b70d6c3594931821a28d44988a05049e28f46948bad141124c635880a9014a019c392837122f60834140410d821a126e24d893114212d263ca886e9263093c51e887d213628b224dc24f147a007451080d9146215042dc81b90d0a1894498410d803a288406c8a31103e150406e85b9049e28f451c875b021a284445481b90fc21a143ca8ce6821b1ac440f848f01b2126c3a28a3114721d6c00e8a210a82037463a8a090fc21fac16980d914621d6c00e8a210a8203742dc80430d96093c1a08b49021a0cb25a4c01d144216e424e851b22ea338a24dc0d9146228e43ad86b100ce01a43c9801d1442150406e848f0d9625541278a3d01161f843ca86e11a6e28b206cc49b049e28f406c8a3510f228e400e8a211117181488f449b849e28f406c8a350f6602ac05488110eb231ca06ec24f147a1c243828a351462036643f8cc48087093c51e82111116285402186ed0e0a30243714043849e28f463b8a0906820074510888b142a16e410880ab0152329437586e308b233c43908a05042a0864021849d093614dc29e843501b2045c0dc8d3b14221d64443881081b326e404d897301ba03645a44d3b803a28844dc809b12e606bc0da8b4713b22dba69bc74f0ea210b42438cf789c6196c8b085ee99e3222c50a801d144216e45188541042232947b986ea99c726e404d8cb6821b007451089b9013603740868685111a32de88b87a8994b093c69b8a3c98ef093c51e8d371116285463b8a3519822814021870d003a28842dc82110dd61b8c22c871d1da628c263bcca518ee3f52652ca050422329462c8a10994b31dc4458a15003a28842dc821103720ce406b8d4e98ef0cec1b08db51409222e108888b141200745108c77146a16ec65b8e39194932de1278ce31479329622c847d0af62862445c211111531de1278c771479222e1278a3d111628d463bc7231a6e1b8a445c24f147a007451085bb145a1ef443a86eb0c4a116423e8dad1431093e8598a35049e1bb4378888b1452280463b8d07049e222c50090e3141242cc51a870314621c2450a86f114521c2c50286ed015202940f58cb704f6084465280e1143234ec6014c7996ce181c640424fa16628d41278c791409093e41e8a0d19ee091c6788a01049e284405480a707763574504841b112628c40668e049e2714ec3ce87e09c0b42cc51a8cf114020d6418f81fd001a44a400e8a210b76093c4dc809b12e63d744888e051ed20bd429d879d0fd138166b8879f1bfe1f8c3f486752175357605480a706c61052678c24f142202a40538835107a28e450683bb19e2359c5024cf1a16628d463cc83d141a093c508883514720eec63c809b12e607ec858831b19df0c7c35d82b3019e13d488c488ba16628d41278a110d62019c376870b140a0dbc7028cb68daf1d6435c44958372307a127ccf7102e093a238c6310ae9093e00e8a21146a16b400e8a21049e28643188a3519e228a4378888b0f421e8c3cb8a3110be0fc43ca8a2d210e11c436b86850d02026c4b9857518de1b3450a85450e6e24fc50284951e1d1b5e378801d144226e404d8973036e06c44688c810aea1b342318a150e6e281424ac35d05dd11c600e8ebd1441093e00e8a21146a33c451486f119de28040dc8d5d0d6e093c2798f12849f00745108a3519e228a43788cef14020d7c0dc8d5d0d72327444587a30f421e5c4dc809b12e611c431b8867010a234420083ff1226320417b816b049d11c600e8a21146a33c451486f119de28041af81b91aba1ae464e847111161e843cb809b12e61a1424a8b6f127e151424785d8892b33c4514801d144228d43788d5d0d6e33bc500835f11161e8c3d087971372026c36b8b5d0929356e00e8a210112021c04586250c563b346ad85ee892b06e43428fc509291b5e00e86d71441357600e8a21146a33c45148cef140206e41af888b0f2e28c43d187a10f2a0fc442f89b9015602a404d87591f9a20444518843226a1dac6ae894d11a21b5e31b8cec88e300745108a3519e228a46778a0103720d7c445879714621e8c3d0879507e2217c05580a908e2035c08986d70eb2204445188431f9a3f9489ac2ad0566100a7f2c01d144226e404d876b1aba25347e2863711a13f3627b84f10d0d357604d89731df91b5e1af801d144206e4378809b12e61ae435b8c9d0882159c06584431fca1b5a238ca3519e228a46778471111628b43cb8a310f2a0fc442f858f08b2366c1088d5d0ee233da6aed08701161d3c8ae873706fe0cd2677c88b19e228a43cb8a3508e203e47e68cef1ab93f3623880f9146a33c451486f10b8e45fc50a4d5d814e029404d8973025604c405f83691eb228140fd90b11f1e0c8c27a83a907563bf2678ca3519e200742d68a2099e3) (ReplayFast.packedGroup 6 0x3c486f8cd71d9a18942f785eb02b213848c045858b42437a08dc24f147a03741ad887d14222e941e78a0d10f228c44db8a0505e628d41a483250fde046c0218a01014e029404381fb04a6223c18f8a2d042208741cc80bf145204a409987bd0dd635842c28106974b26dc502824f147a03741ad887d142228d41a487ef0086280405380a503f62e924dbc24f147a03741ad887d14222f2c10889b7146a0d243f788430086280405380a5065a035c09480bf18112f2e4db8a0d0fde28d435880a9014a09dc0f589d51bf6223a5d2c32b01ae2e9409449b7849e28f406e835b10fa284451a83490fde02a40528c950652084413b81eb19111fbe1278a3d01ba0d6c43e8a110086280400e8a21014e029419d89b7141a2f2c50483cf0656035c6628a050736323c18e81b7017e04ac3f78ca51429331612383789797010c500836913f228124dbc33b146a046c1278a3d01ba0d6c43e8a1110f228c40218a01003a28844dc809b12e626dc5048369140a07ec1798253145a084419c80d701f228642d08cd719ca15ec3128633018e21d43de8a2900d6085c83249b7864a0e0419d8a350236093c51e80dd06b621f450888430d620de41238eff1796329450a91530e4e28a466289b71811337e5fe84bc998b093c51e80dd06b621f45088a3502363bfc43c8a311086010c50089b9014e029404d89730eba1d7c60488c9190202fc063812b01ae0cb482882230f3222cc660c4670d9d329651a801d144216b406e824f147a0d6c43c8a310236010c04d89730882150424f8c731e9a01125e5c24f147a03741ad887d142228d408d833b1dfe007451085ad064a0de412388791462210c021809b12e630244db875d0ebe2dbc45f80450fde2f2c50a47ef849e28f406e835b10fa28444218a35003a28843f78dc286b7037451a80431402007451c835b0fae1d6c4548ca506de42c45024ca581ba00741ad87d7115228e43ad8a210152029c20a8c97873227821adc0dd146228e41ad87f3049e28f451687fb0ea239f44438089010e019c032808b079a20dc41c8ecd141a13848b08390991b0a6c3a8435b86b6093c51e80ab01521d6468f880e98cf455c2bd435b803a28841ad89e18c0a212a1adc24f147a037444383ab1421046e06e8a35049e28f400e8a210dda1bc43818c67145228c451c8d57110e278206eca35049e28f408d86ed0e06319c06e411b82360d6a63bc235189703e419a435b803a288451c895506b62786508860503650d6e51c8043140227841b7835b1409278605480a708390d6e4aa88ac823728d4358828513c2285408d8a0503f60d6c6258a09111e0e6436b885c9897010c500824f147a0d9468c435b86b628c41278a3d192e07ec0218a011422312c1798a0904a6084419c887101ae03e43128c6d99ae286208dc0431402046c1b783691412312e1278c97003a28841ad8a3114221ac414288431372026c033806512e616b477f8c4b10ba0e641e2888f063a0e040fe80c7136e058c3ae8c810ad217e446c4c4b9dfe1d644db831d073630224dbc01d144216b44dc809b12e6031c62589b70ad1312e2b386b698133bfc00e8a210b5a093c04d89731eb215ac30185f916c72334467411b992e1ac41428b630236302250ec22d0661046e1278a3d017e010c500801d144238ec2d685c70236286419a856b042208d42fc8a29143a366a604c0bf011202a40528065063e07ac14082770e4e09145f6c01501a52d8e0218a01014e02946f5813301ae16542e38a190af2189412788711479278651a801d144216dc1ad8a310a82010c04d89730882127c639875f175607ec02288bf1e1e15a206ec0dd146125561278a3d0eb6348451849318bd20e42065c3ff08060b4417b4043808628c41278a3d1a22032a1adc24f1a2228f2065c0cb147103761278a3d0d6202ac05488130f5a312a065c01d1442030e3028f008087037451c804314521bbc7c381eb0eb602a40528c63142a030c065882b12620a0472c8a048197037451c804314521d6c631835b1469030e00e8a2101ba28e40218a290dde1d6c6318a150c0a1adc21d84430b5e10c47c389b90156029404d8973097a11642b5884b0da6030c0658c2318d924c639c8d2a86b7037451c83590eb624c406e8a390eb6010c51486ef06b21e6c3cc835a8937089c36940dd99be093c51e80dd06be361c50840dd81ba1e544988759093524c60218a290dde007451086d118e61f843f1853b059e0d6a24dc01d1442010c51485bb019a1bbc3ca86cf08b21b44108824f147a1ac4142809b12e61d7c7ae88bf11fe43ac1cc885d10d621f450881b90226046406b849b0ad6164c19c85410fbe19d450c8a0913c2012224dc01d144216ec0668043145206e4089800d0dde1b3c36887e9059e414c3428d3f044e146422e8c8c81bb007451085bb019a03747a28a1481bb00745108043145216ec06680dd103e093c51e86ef021202ac0528089010e022c247849b1cb21adc69f8431142212f443e85d510da196c76685f90ad5126e247801d1442010c2dd881f049e28f435887d7015602943ac8a2d0e9e0f2425f873d048e34fc8858a1081bb00745108043145216ec1278a3d0d620a14377808b00d2116436986cf05ae1e6451680d901ba123c23a835b0eb21d4467b874e86b7010c514801d144216ec066800d1372))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc81c47ef8f7a1baa359c36321950df61708f5086b7149c8ae41e583ca261a142c0bb2075082626085210989036600e8011001e004c4b340ab869e27f2054c01d0022003c00989c4814f2d0c04540a5817625d204dc3910672068c7da408b803a003c00980111bd9022654788171519021e0088e9a80cf011c12d40658b5a42da021cb2d17b22b8a00ec973013626e400e8a21008628943598a1500ca206c40c8a39146a0a141d5860506a616b43ac8839106a32940f582b10ad6033c7dd85690ec210c45b788c90d92246c49486ed0e621c642228a051452108c1798ca70da6100c1fe821b03620fba032c043144a30245088043144a019c5028c1d003a28842d68043144a1acc50a87310152029c05282850c0a1d64032808714120224500836f050209fc0f58211063e02fc7058dea8113010c51280cd1a0e15bc0f584310d91021e0218a250d66285439880a9014a0d8c6ae828100d30e646e74065803a2884302806900ca210c31185ad008628943598a150e6202ac05480a506760d0c1ac827f1412280411a8e3b0b8e03646384067803a28841ab808712aa28e42d6801d14420a143ac8605048e010c51280671a961b22033c2850eb21acc50a8043144a02ac0528067011607ac363820913da12fc00c8a2d0ea2341c50087ef17621232043c043144a2e9444f8043144a1acc50a83570e3228a400e8a21048e207c50889b90152029c052809b12e6021c504837d043a0cb419480d7032a022451c887d06b6106c50683991dce0f84447831d03da02fc057812b0b2a171c50c80cf1e7641944abc62f0ae902260218a250d6628543958a3106ae1c645148a11113e021c504821d065a0ca40ca86ed1372026c41c8a3c810f010c51286b3142a02240438719048e01941b28a0112aa28e441c8a2d141a26dc2038391071e0a6c12083391ac204144ab815b08ea11244fa49b79946454244fc043144a1acc50a8719048e02244db8241113e0cc4504489f9422227c0218a250d6628543958a3106ae1c6451486ed137202a4053809b00ce019410e832d0652065420a841d10fa0f2c1c08a3d9bae2e5a44fc043144a1acc50a872b003a091c40f8213141a007405480a7082a227c20e49b7808628943598a150e321bb44db8a01003a28844aa8a390c0a33ea4dbc0151452021c3598a15003a288405380a500ca034c71d89b70252171c06b810714322f6451e8331042232bc87649b78d66285405380a500ca034c71d81290b8e035c63648c787ca0ca245ec33d06351ace0218a25103226dc51a8285003a28842db86b30862449a060c0c1063d1ace45e8043144a206c51c82850eb21b240f58819146a02ac0548ca514221acc5188815110e35ba359c043144a206c51c8819146a00745108605117a0a143ac86c903d632945088839141a231c6278a19091e1f5c68b8a2d0c4a1acc6428871198a0e3c5e589ec998b010c51282850eb21b240f58399080e43ac4478a011dd22822652c35307560c6a642c089011628f43e987511ab61d3a359c043144a206c51c8285145a1d644638c4f117a123c64286b31add32160218a25103628e41428a2d117a1d6436489ed0ea22ec63de8d6e918f00742b888bd091e010c512881b103228e42e982850eb21b240218a25103628e400e8a210c0a206451a806900ca188c0338cfb140238ec41c8bb106ca28341b483cd13da0e3a45ec043144a302445e8043144a321438a8a31003a288450c881f091e010c512881b1472174c30288c7145a340c51e8c958f7a43b2642c8bd14320074510859f091e28a440f8a190086289400e8a21103628e42e9860518d6334c50048bd8086289445e8a310e521cb451a8a0506ae22f45188043144a1ca451a801d144216dc4dc809b12e63214504881b147218148228a111dd63c045004c8594623214508895519f2221c6924c85808628945188729146a1c54514872d140a08748618a3d1a3e21bc3fd801d144228c44dc80ab0152026c4b9881110f228e43029044917b010c51288bd1813206451a48bd8086289445e8ba5a2aa28f245ec043144a206c00e8a210a8216dc5d28c091422207c3eb848f147222a43b08a2d117a181468b48bd8ae2313c3768043144a0224043808b0c4a21b46b9879514521fa46428ecd0bd617bc270874d22ba2f1405d86c5117a255a642c01d144217ec314862d0d0e06dc6a44c0992aa28e4516801d14421f5c2478043144a1b143028d05107218945068d6f103e1bb405480a510ea21c43ca87bd14521d0c5e58407191609da5e5c01d0152029c6ae841506de358c7094ba5850a26de51c8955808635023f7c0ab014a171c262435b90fa0eec8a842858086289400e8a2101360224043806512e6022c03488430c46181440c8a350b5a20d451e81b3107220dc4258a11141a3b341cc83b1076645442b58a2d07220e3c44380cd22c228c427085eb0c4a196c7608c84849f03341a0831c8237125c33a8c6e81bb0abc15582528087093c51c80dd050a046c0218a01003a288471d860506e606cc508428581ba010c500801d144216542e890c11429093e40b80dc8237037408d89551ff1046e06e824f147a21dc43f916b147103760218a010fde046c504833301f2286406e835b146a010c5008a2d003a28842d688510236282435882850112021c032808b01ae) (ReplayFast.packedGroup 6 0x40be1a8902e9f1700740098f8a9b17007432f86611b15461e4db8b6ea30721bc5168338a3032c9c1ed8ab8a2cb19f47e29164a2ff007439184bf09761744026517d803a2d6c3a8517b8b12164c2e38102a2eb007403b8b7b09aa17aa7c6c01d00263e328b5c52b22c317d45e285eb0a6f05dc6a0446188c214dc24e515d802e005422a80750419455e1ed8868a2ab454c596883715e9454e41a883b15e545465928835164d4536578883b165545063aa874f05c60a727e7c2f11f9d44ee00e8011001e004c4b05135879e44c61a48d4680170dc444c800aa21f149c21684e2a21718542f750f38032137414f50e3803a136403b8615029217ba860c7250dc504de5b788af018a04dc05a4bbd8e4e2ef2859c0ff067142ae1018e9ea10f1f2443a50678d521aac2df855a9a83068c6a050658e2a1b8a6bdc5b10e1235ea81dc7190dc540e6448880a9ffb053c1ca4ff9803a215c5bd8fed85261d427f2c64f190928c639b8a309fc32efc6a34fcd8a761f827ddc3ad05e20ff27dac3af1fda212a7d5cc8121a223427ccc1d10d593dce02585d49ee31ee44364f698e6e20527a8ccd106713d36184841e9df7007442b901d1b513bd600e880d10160c242aa8da916fa2172777c0fd01193b4e1ba8e329d83147c7cc4e9b81de023273bc367206138ee15a830c9c27007434881cf17ee2042705c23118b138162e2835a9bc708f43714dcf803a443a6e1c23903d136b600e87330aae172c7bb86a506e60dc40268d87a0ce130c2148c549adf1ccc2e584ba9ac713f42724d618b2e189c33e4d5d95462a7452f8a21153d354e54e81fb14bd35262fa85eb02ee056260ecc1d10e934a60388622983b205c2c4858d10e234a460e842d0a4e220c4158d490126068c3e785ef0e9a17dc1cb8d531032356e41c8d5795461d6c54e4d539072353e0d98a929a9334cc3e282e309ca01cc03a84fd079a17bc1c78d4181760562694c82b194620644418d291a821d6c41b8ae89a8320dc5774d3f8e0a11042d58d529a771bcc3778acc9a6f03345214d33803a003c78b4d29906e347e0d98aae9a232ad46568a50994718142ff8ae6895b03cc0698132894f129c256850c983b00742c68821110620ac40c88171a3234942fa85eb034602ec0bb85f71c9e188c0ac850b19463074262847908ea34cc78b4c1d803a220c4158819183a2c1c3a7911d220614bc0098964983b30745898c631599328e00e8e6d174a4474881852f0026389a60ec75b183a06cc55a4c1d8eb6357c0d98aaa9057206440b8b0d162e3074580882b10fe208c59286ef1946344456885ab0882150468f8f7115c5344640b8c1d105621fc58b8ca3160220844118883164a34445798d251032346458684bb098a34a4293842d091a163469b85ef034602ec60480391a7601cc03a8159079a34aa69dc1a31812440c2724d379046163440b8883157a2c0440f84fd0c46139443a87c50e9a26ac6048aa7020203dc1cd808914b20f3c7284d29957a2c042fa85eb0bee393c0bb86230a1634a4297874f163d34a6694858d08ea068c05d8c0902b234ce01c8d2b852a0e3a694cb1715c6165c02086ef146e27dc780856b1b3a3ce452c80cf02c6012c53a82f3069e096a692cd210bea17ac0bb85030c45348628f84f90ab9347e2cb8d1b8dde118c2208d529a330f242fa85eb02ee141c3114d119032205c58685f91a221624571862713a22b442cb8d9d08623bcc25d4d118dde35aa684c0f70b19328e40b887f1106208c412882110d6328c331865b0cca3024579883f154e33c458f4ca38c4a205c5808ae30b2e33446514cf984620cc267bc0cd06a244ea651c81719462c7a0ecc1d703b205e4673c04b025d328e40c881716022af4312881f066602246578ad11946339c6048cf1154e0f3c7a789e914b229d46f0804b03ae05e40974cf1803a0a6460b4ce7803a18940d08661034a2bcc847883f14b22a9c0968c1707220a4c662c17f0799328e29685230a5212ec5d785090e9d20ae40b882b10de1eb458f4b43907e2bca415c819102e2c346518b17183a2c045928cc5151e2d0c377886f10e21e543e18c8b1055331640b8819161a33145718b4399a62d0a671c6630f8621b25a1c81710e22d0c3328c0899a71f144374cc590e2165c312857508d611a43128caf15a2165c3778a37136233542bc8a5916e637c43688a75067e07ec7fe8e58995f165c6374ca3902e2c7a642c4790b1131c619e8b9298db118c37986ce989f27e453a4c1d902e220443788710caa195c60487c5163d302600e80110026003c4d9482b803a189440b8ae3162e2064198833906d620ac414836d009a296473b90f3002e2b442468bcb8982130c2808454976322045f94ba58eb21d3c7364b8f910221b25a1c66310e221d44119130947b012c1404a398c0a28d63ad81b29463012c13f4a2d85ca021a514c1010b19021e00e8086944b00743328ead0022003c850803d00760ce250ac319142928863ad8e5894330d045c947cd803a05cc03b47cb8f96025c3e64a1580423eea508ced11d8128363828c9a8053008c01441638046058a504c6ff172d281601b9064940300d477a44cf899e45024ecc09f1f5527164d08efa9373167468d49b7869e2e3a4c3c7071fc125d62d58eee92e71bd44ec47678dea1d9a4aac7b721551b6e05186da913f)) (q (ReplayFast.packedGroup 6 0x29227ccc8891f3139261488e4900214c2e75c8e6f15754c265478b1716fe29d2983c83915394c163188adca6072a9c5478abd162e27a453a530180264ade00892b6a5ff2c042d08ae2a5fb2cc42b452fb95c62ca497cc59b0ad149c69388b26a5ef1ccc39187d2a5eb2cac979c83516514b5e5cf92d70bd54bc6007852922b14bbe8ac896ca5db2c443cb8b1aa5d7164c2c485c905094ba62cd91d4a5cf1f4404552e5954a4b8e41e8b2aa5c33d7c55352df907a2a5a4bccad30b322b92088c11112f14b7654b8e5514854b6e1098aa8a5b30e6c87552d79b0210ac04852d586862a42969c34315114b4632c92cf8026003c71352cd894a10a424352cb81760412964c8b115962c446578adca58f29bc58392c59faa294a961ce271cfd4b06007801aa57716ac56b499990864a9c21886ed0fae224433792bb01ae26642c78595096a115c2739283a0424a0c5838ab70d6e07f495fceff1df94af659c8a8d067a2aea95dc32b15114ae62f98e538026003c7298454a56f003c4b652b591262042959c1751a814ac65909295907a2a8205cc0b925294abe74b8b1ea55b16c45654c4f989e2af2955c45308ae005c72952a98966140422b52a7894a10a422952a585e62aca951c29503d14a867368b1ea53f39ec94ec83d154d4a6e5529299a1d6290a94bc89d10214a560b98158a527084c553529196762b3c570859f15fd4a3e2cd8adc82f304bc098817901a5482657c8a9f24122ad2946caa315722bf47a78a54a517084c5505289896a12942c4528783f629ba942c835163d4a0e35d8b06a5031aec586527f8d762c3a93ecb0724f7343c537527994ee343c5875277861a228c4084d39961a2c5c69c8a74a4eb2cb457186311601498e9318ad8a4e72be43188adaa4e329dc5878a21163149be5938adf0c622bf2936cb030b2e2b9292dd25b163d49ae5729111160549a6570863115fd499e9328b1e9f272c0c7c98b2aa4cb20d459052638c622bda930cb1f166242de85b8afaa4bf3244529525da4ba165c2ce8a4ca4bb2b5c2d78a48a4b739b435b8b06a4b30f242f552578d86115292ac3bf00ed113e280844ea4a70cec1a18335214149465a58328a49f01dc26c8e6aa49b068c1cb524b834602ec0835249962e17fc575524780e601d41e552458de21b42921c5ad0b362c0c3238ae4a4830f841f18b46a47f194c32791eb802247aa80fc89d203d48f617f841ca4770c2c390827ea25b2dec1e086190c262f940aa841708360d940ea4bb9843a1b4428d912d065a0ca470a846d032a2ee291cc7af0f6234ca91bc447097e13e42174bdd8aae2f7291ac6270b4215d2919c6e10dd61c6c11f523181fa164a917c7bd180548b62c4858d090a48ae07b8d32a45322fc0225227923e0fba912c16513b1488e170884d0ea1488640d8a8ea43f1c6c3714eed86ba3bb28e7c47d239d48761e484bea43719943318086a43303c41bf521780c6254c3b651fb90362b628f8c65710e947a60d283971c520ae414f4eada3d2198c756886b144a476e11e833923e2161c74e4eada3d2198c3328ead01fe460a756c86f23d219943e487bd1d5a476c4b651e9a3f647a443a86df216547ee43a91fb1b6247f42c9521582aa0362909c88710e148461b28336a0e31eec838520186d24802907c65521c148361188338a41717e457552099e9e2942903c7270dc5481607d8338a40708d45de520181ea0cda696c7b31a5947fe270874ea3fb120c01f51fb8202472a8fcc01312d947c661d83392166472c8f8803aa3ef16d42d88a46a3eb28b437351f38e361b9a8f8c4830dd547be1b18bdaa3db2df442e51eb801e004c4cb51e981fe164a8f3cd33066947963e087bf1a65478e3da87b71a6547862709140a3bf1ef44b651dd89061214007803ea3b708ec00887c71c8d47660bd81d2a3af17e466c51d58026003c00889c8a3a722a443842bd84fe09f415e8310a3a31f0c43a51cf8e4e1b928e6c23d0661472e3e387c91a6547267568592a1c7193487151c785ba0c3a8e2c3650665470e6c9886f0f7234ca8e0c5ef0bd6053c8dfc4d900ed46f61b6836b009946ee1de8e2486bf0d7c522834914810d7e1af834d14f546e6529835f156d413e357904f0d4935862fc8d60a36f1f1456e51b5809a12f28d9c2970021201640286a8a3630ee41db8076a35f1c6405351ad877e0ef403b5173856645ca3b4c2af0ed146ae1a28215218546a6147838ea34f21bc43882e30a62003a8d2c7af0f62003a8d1c5db1cc944ce8998a6b0dfe2c12899c6f10e1629b200ec01d226542be00e90ae801300740044f27803a3c9a78bc01d1e2d3aa600e8ea89d4700747514e93803a3a4a735c01d1cd5004600e8010801f00740074013803a004a756c01d1d591e1600e87849b5300746d44c17803a305a5fbc01d17ed2f3e00e8bce96fb00745be4b7b803a2dea5d4c01d1751013600e804c809f00740274077803a01da5bbc01d16ed2d6e00e8b5a9213007448451a1a33e2c3440b8b0aa33f206c40c8b28a33b00741c783910526053c03b519b803a21f4437885d071e0e4443882e30a6238a42f2800f02b5466618d831f0d7605ac27a88c8a32f1bc40fe86b9232b0acc18d5193803a021c0078013002200fc37251918de21ada674c36919d1463e3138c6ea31b16946a2518b858608328c4c3691dd1) (ReplayFast.packedGroup 6 0xec01e833b06860cdc4e04d0f83de498471b824b1a1e0a6c00893d182aa0e5a687c6c303de1bb4687872708a5343e21893d112c6343c4b253d38bd613ec92b53d1879245629e7cb1d160e29bc54481fb111d4f3629685310dd5498636181ef0862115422983c9254e01cc03a84b5096e1c9c8ac8fad0bd6034c107896d27961964324853124c21bac65e8de707320eec0eb837902664dc458e53cba54608e400853c9851e07a29e3c87110de197c74f87cea78b097c17353c38da22c429e0c1fb14e94efe0478091011a4b9a8c0d18115151a2658d8ab70d1229ba9dec29b072d4eee54483db156d4ee64d989bd222227229dbc011046e4a8a9a8c9bb011e02440469350a5474a8c00853b5956e2a241ed83fea767447404893b18e9e4d843e952478d860f220f7c1ef102e491a9d6d38b020919ae04b866aa643023c048808d26a94a765108a76a48f07bc36184530e461ce4399924708621bb4990929d107a357268ed3611f5234724f4caa9163229dc55f89e91521491e9d69246a75f1c5c3918452a75b205c0f753ab960a29b44fc8ab4a7530c4c16453a7956a0f3c543524783de4e9421886c308aa114c953807300ea12d4399873926364e9c441887110de491c33090ef082e106c1b981d4a74f4e949d392bba5762a6c6ce8a96a5774aec41c8d9d15c54e9e9d2939125761814627cc4f16194aee5808af714d202ac5584ee39dc64aec56053a59102387a0f7c6c303dd4e8e97c8a96a7434be4556539fa636372c29784889aab2c5c5718b2516023554568539d90722a5454f8c2b152d4e6e41c8a5f153e282453c411b8b5a2b9497c846302354e6632385eaa72f06545a34a49900e10722deca490b7a16a4560539582d2100a8f3c08723cd4e4e05d803a9e973d2c5545391954e181454d538b834e4e2a9c7c3db15254e369348b2aa717068c2f64fa989be3ea29c4c2fb05914e1e8d9930ea70b00ec01e8bd692ef137c4bb5383953618c454b538186a62afa79acf3515714dfe41e91eaa6fb19d43f452b38c8e17bc9598590a69702549a5865d0bdd4dee9bc864d269617ba9bcc4df0c9217aa987c751145a4c3c3e94d818bde17cc32f8d80a6ef11745a55375809e0dec13b537395b633545285259a4b22b729b8d0eb14a54dbe5348afd0d122ac29b6c7e9055a1f829b5cc9114994c369868ae10b3a295a9b4c839152d4d9e3d688729c5b05d4716536584ca10529b1ca7d18de2a1a85bd0b7163d25fe0bf897ea61701c40a6808f05394b767688a1ea59b105c20d836f1b914b1655c83cf15154a962b6816d0ad1497e9528a6aa4b33354529515d81163a746f641ef98aa07bc04a8fad1b02136492b4c7d95c24b3454642a1854220f45728a911caa296a150d2dd14f107be15081ee816f02dc01d42a198aa0f2463e85ea83df315492c81ef0c964ac20f7c81d18aa49640f782a10e761cf425a84b708aa0f2403985f301724ac46a081590862197c32d928122ba2cc4962887d05fe21bc172827706de497a966d08f14ad4b1659881d7062b04ac92f42a18542114c393928a8543207462a925903de197c32d8d810be602e4966843108aa114c729807300ea12d425b8727214a1f246a0831503ae3a7409582a105ce08f49858b31258a324452752c5a58a29ba9b0c74f05c61d529afc34306b229029aec83d15394d6e9ab879726b320f45515357907a2a7a9aacc0926a720d48f54c7d98aa11541e4807300ea31f2757c7c51d5d4d460078c0901b200444b2801b0eb646429a7cc9114b14d3610081e8a697024c3e993369ab7356c425534990722a8a9a3c7c5051a1d429a2c153011934be5858b291a5e2c8a9a1cf17259708c4198833906d24b2a9a0c7c904661baa99fc8750bd64cf62958d80a6771cdc229533995260f6c53c53339cf62cb261ad1b30ea107be62a81ee88a30a443aa41ef83de30d498f873700e601d427d845118fb17cc7438015228130d60f78c350e3e31f41e48faca4ef3eb426c8093266e17bc0d3864d017a4ccc93b53378292054c9998076a66b068c0a9833903ce023263ed3350f2a1ec48d287af145a48e40088f8d01b2259419c8c7d2141486619c8331243200ea05cc5eb017217ca61acf9b186a1d0299ac3c90e9d4cce799808ca6632b8c58b8c6f15a107be0f792b08173069405c52b988d215d2524ca490b4a291a87fc23d06713c5e0078f17010e0ce263ccaff0b5e295a228cf9b08a2141c2f541ef83de315484190710792198432f92b883df114c25a84b321fe07bc39b8c79110e420c98487bb265f0c0c40853098cbe19849805281801e056287fc64b110a31543524c79a65e31e4218933098f32a9c5948a75151e2af41a583cf261107be84186610cbe07bc83892b683df4cbc37684530e6e12d4252931b0862315422a83c921fe17ac2f9807309ce192c0ac8d41015a0ce41089331161a26c44fb8a3716022c5c5948a7515c64a046cd92f903f207bc2348c78a6632c740328afaa65f1c7c229532d902e499a995c6490a654ca60d98ab6a64f2b7497c8b1ca64b0d0c542532385261d52990cb0f164e34bc596531f8e5a1cdc228531d850a1642968c01125a14c6e32d8588a6331b0c62a5317a5ca4be496f8ae4a62b178c3a785310fa52dfe1a58b7ea6272c0c7808a5aa623185403b530f83d2023a986c5b50b36))) (q (q (ReplayFast.packedGroup 6 0x1b0c22b528ba3620e4a6c0c273102e4a2c13993a5250609a42f285070bee10c4311807102fa060c36184570e7236041c892baa51709cc40b928304e609a428386c3255619ac22a84570c46006439c872300e24c5414f89ab25154aae36182690bc6315418a936124cd4a0e13982690a0e43be394873308ad3c765808e8790722a6a139ce8721de196c13485e51e3a2dec1398c7d17164ac292dc65f0cc2428c00950ef84d23a1c84bc5f708624c9a5c5c3bd17153c767438f1d0cb6499a78ecf1d1d0e2cc421890b69e3b3a1c13485f70862191c9934e8784e609a42f19361062a31f473ac5f708624bf2139d31904d309a440b82729ca70db49d64d819106106c877886e98fb196432e8012932714c43e843158c921934009427384e610ac18a845308621bb4361925a90d7208485148059042105a25bc60515f512ce1c782db082d1296181841a862b09a439482730856114c39a8d8084d309cc21582690bd50bf640286a684d309cc214842b002e10c43128269094a17cc7d6845301723a1c4c9817110ba1b0c95584b5096e0bf4958865f0cb6192c43e886b1ca60c54375823d18fa2a841cd8ab6862b2cc439e934324960c5217ec6ed05f91296139842b04d2114c957426984e610ac2f9814f1e3a005c06986c308a63eb43128429003209a432f865b0c96004c83884a50f9242949a086eb20da1d1410582e105ba08f425a84b7088e31f499f8076894b41c439d873d088e01dc1de82f910ba21ac84b426984e610ac2f98f1d0d86114c7d684290032129403a844709661cec941839907764d440a7906d0c4a1d1439d801701a609a432c801304661bac3ca92d71cea43fa96bcb2125ae2a22134c7450e76189433785d3279a08d41348c7ca6a33c741398019085210ac22984a500ea17cc361844709661cec94183bb0c4a1d147d686490c8e004c1198b2125961bac544879525af455c55b5283871e44ae14f899985c20b8c37544b384e6129403a842b1e3a1b0c95484531f5a10a400c89990e4244ac25987b70dd60b74428881089670eec42884b2a25721743f9912b0dd51296139842b0be6053c78e86c308a63eb4312842908420064218807708ae0a8c1de848f10ba0e3c14580130a1e14c432c864916624a0c99388a716422c7425286cb0e4e1bac11f8add25ba310466b80d70aea4714237936b1e1e24ba252c73d0dda12945448add22e24b2606b8cd6a5071c7c4ccc7d704e610ac78e86c31086114c7d684310dda4d4427384470e8226641dd92c900264b5c3378b1d250639d49065283a57a26949569282a5af189496b52c98c4a196432492c8933309cc9a8844700ea10ac2298f1d0d863eb400c885d071e0a7c04b88910cde224c3a0899922e239d68c480d71cea4e2655b8afb19ee294a4ccc893257a224c5908ab715120f6c4cc535184e610ac361845308621bb417e8456a67f0e64164532f876e0a2c9c4531f84620b9a977c5b115894b5e3239257963a491e5658b1115ba4ab4637509785164f1416444b380260c342594f1d8d862072687c2b5071d24c6145838e8967148c298881088a73eb47d49361002509ce13992470bd509ce139881703de24c42598f1d1f5a09cc9778d0f0cbe00447cd86c3275e20849e382c308a61ce41074f9b90fe364a687c4b324cd24c6259827303de205c49892d723524f5a498cf1d22b23eb4933865f12da34ac00844b3896607bc9239308896709cc0f7881709664cfc2f544b383de3744139843109664e9432d9097277112ce0f78dd112624cba139c2731a1e07bc9e986c309663e6c218930909f646b493b927d212e4d427cdcd0f0d8612cc0f7827327a649dc2188fa91f3645649d8874f10d621749a84f9b83de24c49e944b383de09cc92b84b3263e13ec98444b3a4ae07bc13993d324ee1b0c687874109663e6a93bd11d0bd24ef27cdc431261213ec8d69277212e3e6a93bd3090bd20e5c14982990e9a01dc1dc817f1f3649dc978525784e607bc6e893d304e607bc9e1885d24ae13ec73e53c3a7861eb4498874ea7874cbc99fc4fb233949f698485e9277a0e5c149829900ee05fc990927d25e14cee49893b0a65f456499053098be60e343aa527d834e02f284bc66102ae429c9784f9ba12e2592139c2730d864cec3618d818dda10c493e42fd8e6e49f2139cd0f0d861cf417e81ef27aa1bb46c086251e3a3eb4933827310ba0e3c6f389d5254619643248b311642229c62c8a89094b4bb456e88690af20c9c9e1427383de343c36193d505fa360478e85f3029e005439d8fad24ce034c1dd838d0732189425284b7096a1f2c39e827303ae3e6c63e86590b1e0044142822b1c6609bc9514f9b845a0cc413781e884e7005406986250c92191c00893430456492c173827302f2074c63e4d81a7ae0a3c1c783bd24cd0bf69ea86c303de36040aa93d905fa1cdc7cd8b5700221eec14a822b06020b9a17ed3d903de36040aa93d50d86343c3a084b3267e197c17e907100210bf66c0814f26121eec14a838f07324cbc1e682fd05ce08dc9e7532f8f76221c99753d983de36040a7815527aa00543618d0f0dda1cf439d84b5096e129498d933f0c4a197c3258011052a0e3c1cc93d921e2075c069934318fb492c095937118f94f66218925aa7af17ac2f784fb029e01da9eac1ef25ae4bbe78e92eea4c3) (ReplayFast.packedGroup 6 0x7e637694170dda507ca0c8625281e123c10b82a303f23e3c21d8fed0c6218d431b88d5176e11b443086ce9fdb084ca088a9a842f1bb4a0c8bc70c4a503c3b8848f042e084c54d901728221e547f65049907a4122a10d1bb16f525364a6941b906a2c5a697c77303de506a4a6c94d12e720d453a494d9a5e505410287410dda507ca0c848f0fae20d451b8b010c6a18dc10b8061129a25ca10bd41f28322f1c31886350c6e3dbc10b88d49a5f08143a094151a5e502aa0fc21b0f461b42a0ec4f70d6d4ee62ab889d27721dd480e53b980ee073c9dc541b8ee61364308850c9a5f1bb4a0c8bc70c4a1f5ca0b883527820d5c80b92bf216201ac35d87950f422af427a8d2f129a19045715419806e00d4369541786ae3fdaa0ac625040a502c3a0881d281e504c1098a9ca8271dc4a088293077a2d948b68dd112c950465bd91c0a81f1dc430988910aae21749d186a502f617342f785eb033a13645be81d2a7fb13642864217976e085a697c89d0aae16fc9fe86a50eea4bf2686c6ed086234346974f6f8c6e3dba10bc005042e11b4369476588861d9435b540d9e1e06dc343540b840a1f5c3769267108628ac4f589a5160e2c4453790b103f61d6435d84f5257e2adc449940705463c345bd8aa128130eec42e540786ae1dac4a888cd019e0c7a80bc1fb06ae1aec21d90b11f92465c80b52bf83f60d5c35d90b109ea01aca0387a1129a0f7c8b992be929b0d5c468894d232e1daaa03c1fb06ae1aec21d90b11f9226dc80bd199202e0c7aa02c5cd28070674a00c17103a54ffe2ab85bf0d494ff644e85570b7e191c80e92fd0d494fee5358b9715094fe62d88a94840b206c10253f78c9a17ba9fac62519ad162e32385bf0b154fce2fa81771d514fc641e8aa4a7df03c401d44af8b2612bc2c653ed85ea1fa29f4c34314f9081610293e926654fae41c8aa8a7d3081494f53e783ce2cba9f2ca5f069629e2360c6c11a5d081635f8204a7c746c41c853e18e960e529efd151106a2c5c5478abd0f2e455a15dc3b705760e3a9eec60516054f6e2729158a7b317a4217808ea5e34bc45cf5007a00e2d5a7b8c65f1ee14cee1c885e5210549f6568846315c5081640d820494030e5c1738155002108160f78a0124ce081499d93d7132e49f49e34205a23a4f5426c820500ee053c9de533ba4ce28049ec927d92ee4ec427085e309b249f499d53d9a4ce28040f786ed22a220d458b87970da208449eb93c7276626cc26c829b03d208148e089ab00ed4f5e270842f0e9e14bc9d853d5a23a0a6c0f484df0ea20b943e953d388ea10ba9e4c5ef0bd6053c26a8076a78f055c5cf9055072217d497e818309fa188a9e2c155278741549d653b9a5fa4e8a9d7c3b71bce4f229d6c00907214e8e35584b90d514c5e5a8809094031cac933909921de28048f58b1915a64c5c312864d0cba2c0c6578ae4a62f426487791eb02aa44042f7839120aa060c9274a019402499c3958625262e193432e9291106a4cc298bd09925e743bc941c8351811280650092f29f17003c7c54a01a4ce43bc84c872b0e5a1bb49418a0116764dac0aa85ef25fa0a4c3a88795262d4dae0088013001e47542d2896a94034dac0c381550bde17d42fb84e1106a26c451b8b1714ea2b4457192fb08c615ac8ad8f39086602fc998907501ae280405e92750daa26cc87187951e654dae06c80110026003c8ea896b18de18c482393170f2a1d441499351a5fa470299ec33913814c5e41a92d6a62312242c452fd8c224c42941c72b25fa426494152fda13243bc72e81550bea0d6c2c492ef8b2603dc2ec52a986b6164a941d0ef1cba0554880910b20aa493a877c7b119e139760098d331cb9425e0f6821703c1401e26d80909ceb136c0094d2980ea34a2147c5ad25dd09ce16183cc84d317d40ab828f051600fc23f86c283df09a42838d2f250609cc13481ef10e2213c697827303de35b443a933d0f8e1b6484382690bee39d48b0843126d539d62fa815526011b0e00981550be907be13490970c261b0c0f784290c3209cc21585f51a82005c0ac8bd51ce91b0e134909716f609cc28385f708621b0c80383c908ae4c8c25a8589264d425e13982690a0e17dc3619007274607bc00b842b0bea05dc6a0815917aa10c498b4d758b12170c6ba4d2fa12e205c69750978d8609a428382731a5e184c22b84b5200e17dc218858925f934be36182731a5e425c9d28d18a12f425c13485070d8634bc8778455002e0f241398d190bea18540ac809527624ac284bc2690a0e1b0c1e482731a32185403b932324cd34be36182690a0e115400b8457096a4aa41e4900704e617dc21886ed1a3217d430a93ad267e425c0ac819d0d5a221497d93511a5d425e13485070d8609cc68c9007275a4cfc30a80770792425a9d6c2690a0e1b0c22a82731a3218541e485f5002e115c25a92a9200e17dc21893a302b2162404a819d0d5a4dac73e93b0a74709a428386c327460f241398d190c2a01dc84bd323212d4e8e13485070d8609cc22b84b5200e1622744ce891e954dae97d8b1d26a320e49d1533f97e61a5498d53198d32106a96bcae315a230ac58b52bb807e00ec2c852aba3620a4c6e8820b061246c416452838e2e1c8c22b4d8185721d52139c27304d2178c9418d810cb61964955872327624cb2955c2690a0e)) (q (ReplayFast.packedGroup 6 0x11462f3815708a2265a87ccb2d07322c84595945721f21d64163884b26a24f7287ccb2100562e7c4cb90f92885515e1cc85f728ab4e0488f831b15a607ec39b8a76a88f511ca29c11f2665511e08f9447164251465cf802b1ba2265aa23cb2d157e2cac5908839155217dc59689fb136a28ec3eb940f160616b4822542f85260e52a07c61525fa2fdca0782930f5e1ec48f581550729503e14994311e6645b44cb4d2f8c2646b442c855503de14342f4839705c60b6c40847f58fea34ba3fec61310ba1ff4a078bcea84b053c1c8540f8c26511a96ec77121324b7442e85f31f5a4c249b083c325014b763b884d923d94ab63c483c110b934be697877100ee21740ba85ee8feb1e2442e83bd00e217bc6a082b90056503c84c875109121fd43d885930d561a9494081c70bad0bf6009904683f346c420d411f85fa2c7410282fd282a07e408f8b070e6e1bb43eb86251596210c5e38a2b255a491c85a8c730c8e0ac457d897525b9047e17e8205160e0bf408f92b0a5bb1dac66489510c0e233208fd415040a07e439b82fd284a1cdc3eb86ed1596047c5e3884314562bec85a8c7305624b7430386031df9047e44892ab179e17bc42e815507320eec8d685550d561a940d581d3023e45c495e93b4a84b17dc58392dda23e2b2a8ffc8bf28790bf6a0a82fd25ba4fc43b881ef284a469426c93fd22b21fd48ff52dd83f20bf4a0a93f128a6504217ed41503f2081417e92dd26ba1dc40f79425234a01cc03a93fd0fea493aa12cb7b0bc64c8a96ec8430e6e1f5c96e883d130a282c9fc945115294b7696e8771284a1fcca14c85d261213648d25177a23e31cc5d5860722ed50968d291bb285d504e8d6885ca5bb1dc42fb8b7b0bc64c8ca1242fd85fa50540fc820528261bb439b88430fae4dac1478bc725ba20f48249429152a110463990b512ea5152a14c7372851509641e911f15290bf6a0a862505fa515c9348613005650949f8545785fa5054312877103f21cdca2b802b0bde17ac26c835b28b21fcc99b9443137602ec2c954598bde00ac3b8885d02ea164ca128d40a8af18945bd93f128a70c1c3b89431077a512a17ec205282a07e417e86252827504c9ae531187360d4c1fe42fd8c4a1cdc376931105fa1bb439b93110c4a514c9b59272a8a71bb431288430e6e1f5c5e3936b28a6513c8248441216a31cc75e9455a54a45daa29cac10c622b129b5c7710e6e184c4488d2f10ba4264a1485ef02ea01dc15c8b770fea1ec4355819d25010bf62ca85bd2522184c4488d2f05fa1a940e681c70fea153c03b936b051a45f2988c6252622210c3eb8bc7285220f454a8a0b28a3110485a911f18e64a9427b9176a8531dc4a189411077a0c1c1499428a6231654147861326f200ac988544f8146027450b84630939513628d85151af534be2aa8d2ea8970a4c8b6943f137551264c18226a88f1aac0b885eea88b1e546155443a132510c00851e180324782a21c7b118695106270842f1a2a39aaa1fc20105220b22a1ec045093d50ee1b781d1083d50e627089f0a86f20e454f543589b24472a19c605137950c6270909921de1b0aa17c073249d50b60a785f4a85743bc0085429859245b40f58201216a25aa955c14f0bdd07e60fc820525561d645858a731cb22c52955c1f925562c7295fcb7b061244b2955c2050e8250540f792bf03f250a44498b7d10ba2dec41e92aaa85307e41028a7316162aeca1489f9154950a6a0a82050e8207bca13d2bf23494aae9558aa4a84b50441de829322da37444dd51ff9d2647fc4dd541b82ae4f1c5f383970cba0a640075415840a2072a05d11d1ba213648d853d38f4211ac36753b989c24f4a4bed1b12339085e04f80a1080107e6a0582050fae07e451389a114da2c14a0d8843042e2be42d68ebd03f60d5c858831b0566501a10bc7710c26224442e8399204d07e60fc820528161d0410b877103de4afc4be9255907a469454e50178b5a17dc2b4867d09da50549dc497d8ee207bc95f86ed202e495453485ad107a3af452f897d14c2508e5be919c9f1b003c7c6497d8b5a280c4e1897d10861f5c6768353232e23344a8876b23221ae40b180c7063a0e648ce5255a02e1dc40f792bf091e1bb492a541fa1620d7418d89b71f1e0ea427a8efca4ab41243b887d70b5a2f1c75e894d24aa17dc9dc867d282b1e849e0c5110d9d495642187d724aa2f1c75c919703f6501c85853b98bee2dec2b586810cfa0a8c8b352bf8ee213642a986170a19495644991eca34b46748dd9254a02f1dc437686131122155ca07885d1a5e19343248b7d202e1e543d891a5145a1b4418a80111f1a087490c89c0a02f20443a882db057e0c3210bc205042e20d4586421792e607e410b894d042e20d482485ad1d7a0d5c3eb9016a42b2ee4653501793624f0472c9197280d253696e85ad143d085ea0582050e82155c69786ed129a19343248fed042e4a7c41a8abd181222748d88e138f620c0c709841a9fdb20d451b494d840a502c3a08fed129a1bb4a0c8bc70aae34bc41a8abd27721e5480b4fed8dda505a4a6c6ed042f50645e387d7106a4afa0fcc20528161d043129415129a503c0fc821704262a7a10bc77128220a4c1de909921fa48541ca41f98c4a503c0fc82170426297a10bc77128220a4c1de916d213243f41ca81551f19) (ReplayFast.packedGroup 6 0x2a6c53c8a970c62455a17cc0b7282a2164102811b0e7617347fe80b71ede1cf402594150dda07bca1791ad26ae4acc1e281cd02fe04cc095836901ae20f454982f914f14ace3cb82bf05862f1c7fd8db71ab2084422c827725660da441e8a93152e29e49e9846907b62dcc6c14ffd816e3dbca0a811b10b234749ac84d9235902de7b79415023602dc453885d0eb22d6c0ae825f26b24d5c718c20502361cec247873d048e1bb436bc7970d72008c8c88ffb0fc61f84a0c8db71ab20aa416784ed184614442118c8116de23f44968b6711a22444113846d01ca0bd417cc3db1b05097e0a78e311ff902de7b79415040a046c39d873d2882097c17c80b70eb21b5c9ab9199840a046c39d85cd0e7a012c885c7970dda1f8429a82978dda1e5c6868cde816f0be40e680730b9a012c37681ef10ba4f5c9bc937b0dae02dc19d836926ae1e5c367883d08b22a4c53c84bd07b6455c347832b1c6a15cc54b40b7826204cc69980d1016e0a5c98746d780e6467217ccb5b03de4f5c9bc8d1d09b201dc9bd82f905920a4c146883d2275097e102811b0e7a50547b794410e76173402586ed03d6275412f826f233201c410686d72215511e1cd831ca2170734099817300e21d443aa910b0a561f4c87186471f46453a8ccc1eb16b62d9468e8fa922fa13643ca87d300ee43f415182010662023c95e80ad17823fec41e89cb153e29e435c91990d7610ec6ed88b2a883210c3768b1315723434a20944700e651443ac86b9232207f49ac81cd00e205744d48a2f0ce6176c0a791c1030a191c05f8adf0b36110c896856aa8a34f5c7d4883d26f62a8c9ea90fd2581511e5ad8d1d107a1364551807705260be416454418dda07ac4ea826b19121ae4551875922da2d9400d8ffd287e50d403b4f6fa82a081408d873b0e7a1bb45bd861305465104a2383bd057e4d64a28833b06d22f049ad8f6ea8a3012ca288276a8a70d4c55a5451a6b23de49ab5447a882046ca0a861316f61dfc1518619040a1cec39e804b0dda50849ac944705f250fc164945104ee0cec1b48bc11edf3fec41e89cb153e2a6c5498a790da20f6c6ed9157044a3dbaa28c11b282a2dec3bf81ef27ae081439e803d05c20914078917085f31dfc4b882f922fa1d5429587d2a88f1e5c9ab5441823650543098b7b0efe0a8c30c82050e7a1bb44ea825f04de0b0c8be87550f2a14ac2f387d3072a0b2c19892bd17824d6441e8ffb13962a7c54d8a9314f20f6c6ed91571edf30447b7542f8aa24ff2a13c57b08d22d2c196540f8eb618142d68f870ad60c6442553ed99022dbc468893f0f36150c3f053dda1d6212467d536b8ace0c723fec7fd0d4d4b360428fbd12264fb294bcaf90b422b6a93ccdc9072145de7338a1d264145d63238e34a25b018c85fc9450c1d3b9e4ea82769a5f0a6c0f4488b858643f23fec4ab0b111fd641e8a4288a318442a886a4823f20d4571411b840a1bb408f8b2b161e046c31284510fea1cdc445830b24861ff432386590cba47ac5818ad3108626d451d87d718e61d648bb84e70ab22c843d892b497730eec4bad2cd07211ff656987fd1631222e102811f161e2c643fa873715a62cac08d845111162c0c63987d7108618944ba90b5056226d451d8abf248633b477e488ba486189432387fd98de2b923fac205023e2cac08d84510e821fd496d811f040a11443a08b0f1a1a509c59047f5891e29dc3128b0f16321bb432386490c9a155c57291eb06ae490c3fa8e59157e1d641819297145a3d445dc47f58c9219348f588910c2639644fc8759155234bc42e4451840a047c5878b2b165a114439b8ad30fea222c58147f5823e114439b8ad3023618945958b190c8e457c5724451823e29dc59684511606081408f8b2b0c0a0d5c3fe445188a2047c102874102361924326855723d61fd4741ca77161e396458c47f586061d6459087b1252d1146102811f02362afc5968b2b0fae1bb49218b0f14ee2cac1ae89fb136a28ec93c90bf2089046e102811f161e2cac08d845111261fd4741873715a6110477392dd16413e56449885d083e072c5e74ee7960616b47ca4e83823e2cac228811b1126210c1028b0f163226d451d87d70dda1d0453b848f03f60d5c72c86bb0eb2110c5dc8e8315523b9ca034e83877621741c78b7b056a44b25dccb0f14ee07ec58c86bb087627ec4da8a3b15222ee474147f5823e114408d88930c261fd459050f980de2d9a228c11f2666047c08d845116422e7ca28802b2362265c3b9943488a317dc08f8b2d023608145878b2b08a20edc97e8b030ffa0d5c53b8737223e2b4a228c5f7023e2cb41028b0f16322cac37684511606343459087fd072237440bb8157288249823fecb0f165616b46648ad30e6e29dc85881fb108e0c6a228d40f1641046e08f8205161e43e408d845107322cac8138a770dda1cdc5698843136a28ec3eb8b2126d62c0c9ee860322ed114608d90f9023e46b43c383bf077a45d45bd8b9f132e50d4590411ba1f2047c1028b0f16562c6437687fd16061144a1785ef0bd64b6c59087370ee200ac84c84d915a60d6c42e844102361fcc2c98751266e35048d9930aa85f047c1028b0f165617dc9eecaa9157e0e6ca2a4451a1f2047c2288b208ffb22443fe44518ee25144a188b7b08a250ba87cc11f040a2c3ca2390f928a5)))) (q (q (q (ReplayFast.packedGroup 6 0x1ceca0a8173016e1ff4453885d0732347426c8caba35a20f494c47fd83de4ee4a1786470b7e4dec2f794010ff928067808a429393033c2b549bd86b2290a14bc29322d905cea0a86130bee02dca1087f5107a3c0454d40b782e602dc58e426b85c2079c12240b782e6505405b826b052e1df45ad883d154a259e0a793e2852f081408d873d0e76505417c804b03de0a5c25c883d154a0eec50083bb16f60c149eb944a852f2b849348297166215d422c84bd1a424fc4351d159223a4f5c4dd429795c249a457f85f7166215d422c84bd0a6a10fa135c20502361cf439d9415016e0be41b7804b0b8e1a8c08d82050e7a1ceca0a80b705f205cc58a81ef04d6171c7848b2284d74ee430b8b7b16fa0c14a2593f082e7081408d873d0e76505405b826b16220be457c8b1306de0fc408482970b2a12e425a85c724e62b6c2bc896701ae26f43be8b5b039637ac0b9883d27c62a7a4ded3fd16fa46749ab429785f22be41b7804b052e49cc56d92971a1a15e406b8575026211640d58e1c92cf26842fb8b7b05463ff214bc2f906de012c14b86a38efa2d6c30c81cb026604c40b98caa852f0be457c836f009607bc9dc82970d4602e61dd8b7d078613642f980b91a8204ba351cd1d1f5213649a580d921fa4d5a14bc36f0bee185c5bd8b7d060a16b4a1f896701e62dac097426b84d61a8c3cb820502361cf439d9415016e0be43768297178e3fec6db8d5904222bec56e8bd927a611a406b8b7317ae2a2214bc2f90096171c57d879707e2091c37685ad22161d7c5e38ffb1b6e356414b84590a6a16243f48625059e0bd433e8f0f122109ae351820502361cf439d9415016e0be41b7804b0dda38c42ca84b9096a171c6db821113921d641358b7d0c2e4ff2135c6ed1b6e08445e389bd04d527263cb8dc50d7109ae9fe93d71f521bb46db82111ab250643cb8ffb178e0dbc1f882472092272403b815d0396405c13589d5236609dc0c3814905d217bc3f487e30c4a14ec3af886905aa4b32135c1e904d6105280bc20d04ee0bfc3e991a5228527263cb836f07e204241518305287e09dc4ea875113921f4c2358ffd0c622f641658f0f272e21a24dec36f07e204242fb8b7b05461dfc182943f04ee27545b289c91ffa26f24e4c9c922da4b7a7fec63117b243943408165142126f64de916d1e6720f454d4e318d46081408d873d0e76012c7188759221532ae5f3855d0be617bc1e48caa9c6338c4351820502361cf439d9415016e0be4784c04b03de34746908f09097938c6351820502361cf439d9415016e0be41b7804b0c2e2dec3bf83051b6e0a5c1088d210aba09dc29289d50ea5374e0ab80908d47081408d873d0e76505405b8b1b0d462df400e861709b207bc66fc50d1787151c9d846a3935228bc17c86ed0d462f0c2ca85c724de2b7c2bc86cf08d211ac06b86d104222dcc9088a8a97871a8c17c8afd06de012c3768bc30efa2d6c0e58133026205cc06b8d0d0d9e2f6422c8adf097a2f9c2ae4bc38dda07bc5e18d1d1a42337a5e1c61716f60c1436886cf0422116413b84bd13aa34842ae85250ea51a8e17c8afd13de26a4517848f0dda1e843d186a30b2a12e425a85c724de2b7c80b8ebd17b220f45518a010eb22d6c35c919102ba07f40b18b6f01ca2d1a500d3fd23391a8e3d187a10f2a0be457e836f00961a8c5008b5b039604c406b8bd915be33a44318d831515280637681ef27ae34743a88fa91a4213644ea84bd08b2452c369934b042246cc13b801b05fe003a351c9ef145e123c2fb8b7b0efe3ccc2d681ef0d46035c5ec8adf277203cc00d46a3825e04c405f81ab0ade1a0434384430c6e374a17cc36f0096184c44a81d10b9a2f0c9d186490c9a48f469940b7816e2c7405b8b1105f2505442c811b1c620be4102873d0e7602dca0a92ed16364914108883d0d464bb40258afb154228042e38add0c622f6443480d722e24eea500d1ad1ab211640f792ed0f961bb414b85351a42151c3f491590be617ac21782e9071a280496146a38c2e1a8a718c0b71622081408d873b0b9a0be439e80b71636012ca0a8297107a1544351d1ad15410be605b8b11016e2adc102811b0e7a1bb439d80b71636505417c88a70d461d64976804b0fc60ba435c81eb1b6e084413b8369067638c402e8ffd075205a49da4ffda21649145af85950b8e00d40118ffc8d4721742fb861716f60a8c5888b1b00962adc97686ed248a00d45e386a30b2a171c7fecafb15ba18c421f85df19da21a41ee8fbc8d470a5c29a855d0a462bec64285ad087e2b7217cc0b705f22c443ac811b016e466458d42f9a82a184c05b885d1622046c102873d0e7602dc58d85cd282a184c0258d59052e1164351868f0bde16246f7813302560da492540b7a82a081408d873b016e0be49f88909095707bc8d6861709b250d49fe9159095610bc4dd42f9823602dca0a82f9114e0f145ad86191edf097c9f843c5a82a2174a1093f085f3505430982f916b61dfc9f8814f238219243268f8b05320e5217cd4150c26046c102873b03de50bc9eb937926f63e2c87e93f0816f505405b885902360be47fe80b71ede081439d873d009650547d48d1d1a4213648d6935725663de498783c502f605d40bf80091c6637ac0d385c70cdd4c3e16182bf04ed4ace3cb804b06d20a5c41e85c71526) (ReplayFast.packedGroup 6 0x91c37685ad016e296c066835901721b5c554831d07460e846838f5d03d622fc9eb8fa91a3a012426c81150ffa0f1405680db132e2b949a59386817335dc52d40b780be016410280271656505408d873b0e7a02dc36b80b90542217205cc0b701724b547d48e5b1c1647aa05ccaa9016e0dbc0258b030dda16b40f78b0f163227ec4da8a3b1e5a02e435c9191078a07ac21d806f015a0c741c1838711f2035c9eb8fa902f2265c9c385c71cb62b947f08a9081732c0c3768aa9161e02dc1b7804b0b5a07bc593875d0ffa02fc05c82f916fa10349fe84ab897204ca17ccae5017e0dbc0258b27163234747d484d905f201dc0e58129030a492c07a934285f3031c5818b0f232e28ec4da8f2d190224dc2d689fb0bb60c14a1f84ab05f2159c0fa90f881730dbc02593b90b8e02e4099812f0396104c0798d41132e17cca1f91be8ffb0c7c3fac6b50ad902de5938b190c2e2dec5be82a3060a50fc12f8aa916061bb42d685f71e7204240f783f1161e27ec4da8a3b09564b542b4856b087602fc06780b715ca2efc3518ebd078a2dbc6408633098e2d9c5a3822184421b42351ca110af1131e3cd87d91f962d1a05bd3b9016e265a255cb030b5a3ce458789fb136a28ec79683c50eba320417c86b50ad10be61b7804b161e27ec4da927f063610ec1c28b6703c208441118277152227545b2899701e20cda12fc293052e2d944cb405f804e0164102811b1656505439d873d114e2c8455f8b0f16322c9c4fd8a3b0dda4e04686805f0eb22d6c0648b5f23220574554839b063a01be063816280bf2c0c58789b51476123c123805f14b616ec693405f80962c9c58c8b03161e27ec4da8a3b0bb616b402f885d073234742638d2109b246b4554831d1e5a3224063919702c60f140fa875d190224dc5b3806f084e2b9422c85c70979017e4fd8a3b0bee508479c8aa91e5a32240b1856880b308140138b0f02362c9c59589fb136a28eca0a873b0e7a016417c8a5b164219cc42186ed0bb6097c3ac8b5b02ba017a02cc0271642009c55f8205161e2c6408d8b27165627ec4da8a3b282a210c39d86ed0bb601643ac8b5b02ba4e045af81fd23220f1422180c700c60c741cd88d680b32afc9c084ab14b601640669447155112ae5938abf16324e043398b0f13f626d451d88430dda176c084805915520e6c6448f2d232e0c7406383c502c61d745b7806311e2251430792f915ca410c5488c8f225e05ce0c581bc804f08140138b07004e081408d873b282a05cc25586a30efa2d6c4b3935c8d47081408d9415004e1cec0b98af70d4612ac3fa8a4f0bee3c02351c027040a5054351877d24a91a8e102811b0e7a1ceca0a802716122c2c0b98af709561a8c25587f5907a2a7436bc3bb1c3a4672351c3f1021226742fb861716f62df4151877f060a50fc2d681ef1ffa2b649dc8965052e4d72255c8a7107a2a740649421285105ce0b98b0684bf225430981ef285e47b20b9c83d153a032402cc61303de50bc8d24027804e2c74013941500b24fc4064cb5b0c32097a02cc05903de009c08d941502e603249f843c58d72058c35b42a19c3a2df2064c6a309b2508a02cc0590236009ca0a82050e76229c1e284ab27e102de07f84af0bca02f202cc027016e505402c877f01922b845ad815d0eb2184c3398a57146626b442186ed0bb60a8455d83c31edd0a8635b844306a2033466d8f5922590326323941127e10166a0a8613004e046c102873b03de50bc8d293f0804f01645888059016e505401380c916b620f412f8a9e80bf16d402ecb5f0d6e07f43fa40598dda081408d873d0e76123c05b80270eb21ff458d92ed048e1b5c02c860700590166150805d00a6016402f86b923221f8c3f094191ab236dc0fa82cf0a22150c211893d128223f449688d1122a089c23682f506920f646a347fd8dda081408d873d0e76123ca0a80270eb2091c5ad815d0dae046ca0a80b7004e03245ad935904bf242412f42a18f2e2f1c35c91911ff61f846ac81fd09da0a823fac44302c6018c85f8f38854314447f340c98bee2dec3bf802c804f02dca0a820502361cec376802701922c441508b1b0fea0fc442192ed1ff62f1c5298afb06b23c8c0168607107a43ac8cb91188feb229c87d937085430a841cc93708543217444a848f163619cc55b8a53145627ac4d291b91ab216d406684591eb245d456e93d31922350c2218d071dfe1ad49f640c9804e02dc2fb802d99f6294a013c1ef016e5054102811b0e76009c01680c9234a4d5a016cd7714a1009e0f7820502361cec0b980c90dda081408d873b282a02dc0f781730ffa009c5be885d261a22545e3942326b21e5c6ac8db71ff6412441e8a43152e26f4066863117b200b4006886901b60b545024027804e032626c8bc327f9009e01388a701922172013d30d004e03261cc8caa804f50645e393d71f524dec8ce87f526b21e5c6ac8db71ff608441ac8027054220f47a88a96804f20f428c8a93152e44ec2ef8cdb192215cc06682cb11a213cc06480268ffb05cc05b9415040a046c39d873d0ffa371470ec4d91a3937160f78dc527721bb49a58fa928464d6441e8797130a272c5058a43153626f489d85b5019a4914165821118b215ac2b68d07232e29e430386b522523c4c79e4dc5912a50bc2df885d235a3fba3fec2050236)) (q (ReplayFast.packedGroup 6 0x2acc55a89cf141e29ec5588aad0152243c8cb832b177e0b2c787890a850f0e6c9888287059a0e2a487cab3156a273c507896714f50a1e5e082871911242e0748b46850f1da410b931107360ffc18e838b02ca077c143890d1216241c46688fb121e07fc17b875d16e3110c35b4967955a4e845df8d46922b0e6c55c4765953a261454f8a0b15362a4c42085ad06a63af48cb8eff1171090e12192ae8d8b14bc295842f01211afe6448ab68627025404987ce84df170c0814243848619cc1378059004e1bb44b38e430d7e1b1485b87950f8a0c4c59289b1146e2a9c53a8c09030e1d94839835705462af4179905307363bfc3f1840309e243ac5b843c791e206f2189c7c50f2a24543b2907306260f1c164874d27ce17d40d18339273541ce44488709ddb0eac7764e438f86137c6b5c2f925fa17aa4b3c26f0486009c37687310d7e27c485b87950f8a259c58b8ad1181235ac6158ae292cf42dc013826f0d7e1bb4121873113e21f1448a89671ad72fcc6b5835b0bea17ac0d1869517f135ae2c9933f20e5343605f90e493e31f0c7214765a5fa438c2f5424384864aba360c52f22d5090e85b879504de1b0402c80270f861f143b287310d8a349412189f1091a343485f8b17181229d46b58a09151d42fe3e287c30f2a24549cd8d6b9cb6474a686c5d52369090e9dc84af1a66068c07e8101007617d4121874d03d127c6015849b9a52126a3b2d0b7004e1f143e1879504de1bb43b292d704de42dc01387c30f8a1d9437689678f2a4e723b2c7651cba34a42f585ef0346259a3b2c0271cba126c24492ef273d126e270802b27e6478217cc4df13e10a4609b8b4684df09bc438802684df09bc58b802705f2016424d873d0e761bb41488ae31e262efc58b8889157a2a9c51b89f7136221d43ca86cf0da211a41089135151e4abc3e28c0924024b6452c4291962e1bb42df8d6b263509bea1b92af004e0be4444849b00b21cec39e90b70f2a19cc24786ed217e1d9498387c50f2a1bb43688d0d0d9e084422c89f5122a0cc48b8920504de00ec0f4874d05224bf49c550bf8dda16fc5fe931a8ecb20e4a0c8a9d130a2a8c5058a931aae2a5c53c80b90eca46442cd8bbf069210ec89883d9117625042a187eb05e20fcc7d5860d1ab50be695780591152126c39d873d004e1bb485b87950f8a42fc59289b113ee28dc58b8b0d154e2c0460486d11e46061c367821118b22a3c17c8ddb044a442c571846b08d22d1c5b98137826e1d7c35c82a90fc50be61088459160216b455385f705f22b8c97d846b042228dc4fb89b118b2351c54742f98bee2c042d68a3713ee26c41f8848f048e217c2ed91610b26316426c80f7151e188c52c815d069a0be406690baa17f016485f510b8bde068c257507d801e004483e8964a17f1bb441c8a9d1546503c54d4d478876269c1a1831b0706351a5c8c4d9172142de43a8026840308040f48265287d420e1d18fbca08f0c1420a5045833e0cca24dd2af00b2009c3e184df09362ebc7e5c50b0bd5126e26f80270f861d3a102ccdb15c5016601382051f9601641028b15004e126c395865b0c964a44570862518de2b3a24dc205004e35dc3f6820580b21cac013849b040a189432f86610cb6192c923872b21de50ac00991d5208e003c06c8caf12d52cee9e3808c8937016440d8027040a0164395864b0cb62cec312849aa02f06740b892809ffb065c4a54fef89fa17d27f0c01123f1350e2f2905480b3350c02c80271f9708146c590ef1639350e02c80271a8635dc7b7d0711b1535de58e8cab90f24d9a3f9cbf721311fb6552876790722ca21c3c5f70be501661c38b07004e01643b3864b24251d9e0138059110e3dbc3b383bb267621bc3f6885c8ecf01640138887195635dc1c386ed110e1f5c5888a2b134a2b7458f8afb096e42dc3f987650ad6110439b8bbf14de1d9c43886250d02459c33e4f6f804e01644438cab1aee0e1c6a188430fae28ac4d28afb0fe62a8439b8ebd14de42c40fd8f0d280d3d763ca8b969e27166c5714e1d944e513c5094059804e01641c387d7040a18943258cab1c3a1cdc7894f518022004c4b24f13929a2c1c58889a5156e29bc78981fb1086507a3f9cb0716222bec5658add248e118c2208d7b0cea4c9a02cc3870fae009c3768879110a1fcc312865b1662491c2478737160e2c4458f8ab715f629bc56e84b70eca01642b54dc59b8a2b1a789cb1f13d6269455b84b720891fce01387f310e912de25b8b1e9e13411455b4e3183f6322270ec027070e35dc1028625248d37165828c6f15b135de32d90829a870e1c9574cab9662196c4384bc38ace1aea4b3c4af255125160e786aa922b20e489d48d79c9e0e4236bce93011d126e9988839152a2a7c54d8caf152d114e2708452870f009c5c3881c840b420c013411b909620e49c840b7a6d22b8a02fc0f30075016676889cd0ece2efc8b24027804e2c8402f83f1004e01645818205161e2c6408d8b27165627ec4da8a3b282a210c39d848f0e7a091c37685db016e1d645ad815d05f31ae40fa81fd23220f14221843b16de018c47f8911125e235c05c82f50fc61fac3cc8fbd027623e407280e308da126a150c04b06de171c0bc40b98f361b4416787e2816f07bc013805f00b22c0c08d8205161e2cac4fd89b51476505439d848f0e7a) (ReplayFast.packedGroup 6 0x4af45398a1d02b226ee078833282b326ec01584e10c322dec2fa853716b6034c0ac9347202e37aa9d0c633273f06c434042218f3608825c4c5db103601be591839b15c22c5451989f3135a2cdc5858b8900dd4e763cd89330da101be1cd831d063607f40fa806f273a1d741e2539d990224dc5b3846921f14e5e3cc8b46a1f3109c2ba862f099937f65cd80ab21f22a945539391152e2a4c1d592f90862356c08d8dfd194943e65cd88a9253e20e44388b2c9f2f031c75e919703ea01bc0318c81127643e27b0cb9b16621f5c7cb939719563d8454f8aa515362a5c5498aa90c620d4c5ec857519da11ac3d189cb14162614421939b10362a729cdd369232e00040728f3a8f470f743d188689ec32e6c7cb939719561f5c59892e3273a4e6c7b0539d907a2afa9cdc84307360d4c5e0831d1e5a031c40d883d163227ec51d9369161d4e5e5508f9715f62adc9c38b9b16620e6c1a9831d1dfe031c56e8bc110861f5c7f58b1114564da49c5c81b160d4e1e5cd8b1c9f2f1f5c5cd9387255e3e5c94fc85f253d4e1e5988a0b154a2a9c4e58a9b27222a4c2b5937b942a32929b9d04b16014dc63b790989f2f20e47cb8b2ca6d31bc475e91971dfa0f129abc83915794d2e656839b21d62ca25cdc81717354a369468aa29c0b16347028592a24b1164892534581c22f6276dd25d15be29549378edaa6874dcc5434d1b9a362c9a946cab907aa4a3299dca5b1e9e2afa68dcb0f15ca2c645818d1b15a549ee93d8b0ea667205471e8558973720645cd530f945a09fa769c5d11da54c1e2e792e186ea20ca73cc39b2015361e3cd89d883cb4d840f287549aaf29141e78a4082fb225c2ab817d10652e6e5cd92e1173620aa5eec89b0b9e0dcc4194b9b973620e49d28e7882fb2f7435686a502fa067c0e94bdd912e155c5ee86a5024e361a34fc30b04fe0a040f1918b041a107c162869e98e30f3c6384d4f867a0d045224b9ba5f641fc5cd882b25f52e6e5cd88391aae353a5cdd2fb17364aba981cb01106a2c0a692c5d10096346469284c4a5f739ec97052efa53e2aa2844cae32112296296fccdb14854b668dc8b0ea5af4b5c96c8622a5af142c96b52d9830605f420f52d78a062052966cdef02511c063808a6aa58349d49984201819a294a055c201102e02aa93dca7718c2296a939cad314b611046be51b999922b4a8a5cad3141a2c0a7d1cadd17b22bea055c0ab1abb2a7c5c7c839162d1ca619f8355148112be699800f02f102ae10088190e5208048a580ab095e46e439c887111062e3c98144af8156452c3948201095e1ce46ae8a75151e0cfc10e907f212135761008739171f20e46ae44afa296080439486ed171e2c345688ae3095e35525c7c72924f512be6158795171d02ae8a582010e5241fc25793a5015512be10091b9095e171407f81010b1211e423a88711a664aec4178fa2815749cc39c80ab189f313c55340aba60e1ce4055875b1072353e9c88d4e81572a8c53880ab157149ce376927324f74c1c9a4875b1072318c54a514b84024b0439c87290dda49ec8a58e7b252d49ee10092c10e721ca4376927b104e42da960c72925394ace2f785eb06b64baa94ed2b325c239e441e929d161d4ace9ac8b26a5532c943cb8b2ca533226c20b5297964a2b445968ae325231e5c6155281840a296293fc50b0f2549ee73d92739aaa2c32934ca7116122a2c5d68a54a4ab2b948fcccdb14b547b6187841ca37346e410051bf80224b028dcd0b7105a21c28dac44115a5357e41a8d5f15a546ce26c86110bd535565808ae30b2e2b442208d549ea3003c7a85199a7562a7a394c2010e522e6c99982010e522e6c94f4a49912e0dcc0e885cf14921ab28bac1e3007942de85b858ca2d72c8456e8afb0c6227428a5c5c117f242de2c4835b0a6d1ca610087290e6a1ccc3768b0715962d36220927a8a6f17ac29b85f48487081c16442018402206c12142018402009c69a8242840308045a68b1ca01b00ac9a285ee969b080455d90b7004e1f143e18f8b0486452c58a805916461cf45708aa515760e6c3e287c31f16061c3ca8a33135a1bb45a6802b0bde054c0d189bb03b645c454692bd079e44a48069167940a1b3a8a5c0590e7608045528027095e03dc864810114ae2bfc5469143879e3d3a897c0cf00dd44a6073832aa2170a9c1c54e4397222eba121c7ed0403009c121845b10360802485ca9b152633dc52142cd859a2a82143cadd1726294a100c243004e34d402c82010e7a091c376890b1c8617bc09a82869217016410090b706261cf439d80271c8617bc2f5852b0f9e4b2c2f585ef095e03e406b8d4100e6139423a890b263542fe57e8ab919ee2952485c59527111d9655b834915110a1e95e8aa1156e2a241e78286859b0f3c5444159812a005c26d81590be9080612180590402206c39e42018486206c1218059004e1cec100887b0c264e8c87087c30f8a405c2f742018486009c69a8027216e1f143e180590e76091c12188430dda390c2f7802b0bd604d426c87470e9a42fc95e876522162cc4166820110a221c2100c14902a601dc100808c859b242c166510b895e442c699476590be176c3b250bfa17e28b46998338a17f068c8b84e4384862d340134d478a76146433e496795063c04520490f89e65072485c0a9079e4282166cbc1050e))) (q (q (ReplayFast.packedGroup 6 0x10e1b3833301ae010aa45c4df0be5522652989dd15113a06740874ea90f087437d86d09677520c59d91d4a90b4bb443454838dae3f3c0085481972201da5ccc79324fe2e6298ac4e11a3a4f5c9b093151a31265e8ac899684931be4124547f8dae3a9c7e780d8a8fb3d1c2375117810e34cc19c90a08a2b3b4433e8515222e1e9aa3dc3ab0f362e240d987db0fb21d8c3b083fd0cfa2dbc7f58f90a8f30e9c7de547787522dbaa3ad055053d51ce1798a76a8e30f5c1768400a8df11a4367546d94aa3e6c43f8f71205651ae330887093e320644f84f218ec23c82a34c607036a1a02a06c7e905da519431b8635168e503461f5465a8ca1a12a33c1b10d09519643483f70fd1516637787e10cea3c024f8c81713e14ca617687e2a1133f3c7a886d78dae055c8534fcf82aa4ef459dc0930cc22cec736c4e10d851b5e3e282990dae13843ab49f1a112207c4f88ae316022c5c55e89b113ee28dc41591a125522c945969275206e28e62cb86ef0aea11ac80087a30bbe23447e78c8093e342244f8883526062afc5878a39164d27c6844945913e239b4825860526515166844881f00de412ca2c946728ca2c1ca308f50a8cf2adca3080a8a8cb516430283ab2246212c58d946120f927c65ac89f128c734a493f54618f8a33c2a2cc66128b5508e7149055198a02f2989c94f19014a16897831aa113205ca11945928c2148c2969313023e205ca11946128b2148c29693130a52207c03792850fe642640a787590be617dc41a8b01162e46848448c6328c62b42989c62516322b945818b2d0c0a27449898ad328c7174439984bb08623672a30c8172846516440f806f24ce50b626f942d0fe55166a118817103e01bca30866f0cd638a40d281a71c9e0e5c82a85f3079a01cc0bf80bd28b1518640f806f102e516ca119461250643bc9335461a846207c037945da8ba47aaa2fc1d702f65092a2ed0ef1641516e04981550bde17d427e8e4f1a520e549e39459a8b2139400c829ea8b3138414d808ca847205c7cd887f1ee2515c3128661001e0364009801123aa00e4a118e8f13a225ac39985d11795515e43f8870a8ab20d454752e38b9e453a8b2c28104fa0b741224eaf8bc62dec4298eae82b314448b2406f82b2356c552806f0c964b8a037cd5b154a056403792e31b161d9c43e8cd3163901be6ad8aa51072467c0374f6f9efa40a42ba822314093d7e1b490ca80df356c57f8ae1154a2aec0ac85db25c620e45948f6f0c4a40dc6c58b3100de0cec1a792bd19f229ca6e0c3711b81356e0ac8d5b0c9650dc40b8f5ea8a32744565505b8b96416a7afc1591ab6192c7af544f809a41724bfc89b17ba07441b985cf27ce1cd4028914f026604c40788d3301a60c0c4bf469f86e21a7c005544b9566402c5274d77860235da707c89906e20c2c71f8e0f0cdd51065508cd32275365e4098d97101950be0078013002220644b25423815240ac6568c089ab705646ad9423285e50de40b92eea85f508c40b8f5ea847198432f94232276220c43787c5154146de8db91d4a84720e441553e786e617447bb4f5f90723d7a6f0c5d100961ce4755866f034e06846f0496b801e004c008896aa36f46dc4374d5b82b2356c9f38817154d4f9e0ac8d5b27ce205c7af53e782b220ac6adc84327ce20e49c88a93075620646ad54159e720f129f8c5050ab94f9e421883925de197c330887f1b2644ea6bbc7351019081e1828207147905660ac8b9b27ce2a920acd423108646840ac94230c262e6c5528abb07362b8458a8d7716462c749f88b2b27da21ec3ca87c50f8650547c58acf285e402c52b542f8b9a071c3545429889a01daa11cb9b0fd94ed65b388ef124a4ed42768541088905665cd8aa527ce0562606c55318194f9e41c93e71651507e75e938716de3c3c4e453878ebe07f435c415997362a9441c8b9b162a2b845528159159e118c57f8b29270e2c8c69f91a0a70f2e6c55292e319564e1a8b2c02122c950762cd89a6a4a71bf46154d7d8b6235f22dccd3324a512562dc8494a4a30cac07480e724a13eae8358faa9a4f0d4469346a38b2e1a8a8b2ced122c950563828c2a85d73fec17549a7804a269a34fc89d0d3d046e421811a97730bfc5dc5253810e494a05cc6ef017150065248bdc9aeb120c6ba52cb81264b2a8edc7c923b547a604991e89df71d2c6e74dad913a3bea60ec8991b592ec65d88c1c944b198c51250018b2e400283ec01320f94aae30c92aa9f0f1c0c7c34cf78b5e33da8b0c65b22c13bd644e8ef4a3370eec8cd52dd91264b7236bc7c50dad4fce32b9072a617053c985518f86c648f22cfc59f231d35be2ab8d6e9d4708f47514e8987023a22956c89325594fb632590e08b7b207c2de523f8ca248fa879c09721e542b60ce90ac933f10ac4cf50af858e42ba9f3c83d1a6a2caa9f1cb6f19022d1c1108b669aef20f46bb8b2a947b0dbc51e53b59e0219f4343863303754ae66408f3b16ce18cc95c53ab9f8e11129d1c7e90cf210029a3c2a90562327433c87ea9e5f0f4c79751fb99120d4c79886f707360c7406780c713ae285c4c8939d1ec347ec660c6f7232e0f140fa875d1e7632043cc8cc116cd37f6067860721c92e2604f80a1080505667b08dfd17362cc457f8abb25c639e452b938702b22e2480bc0cf0c0e15aa0acc33b1fb2) (ReplayFast.packedGroup 6 0x4d5414c8cf112fa28b403a84d9041e1d54951850927724b0a15dc5c50b12163423c847518c60a6c926881926aa378467882bb041e3a7a079c8170e7212c4021881901e6136c32c865d18fa506ca158969a58617244b1896513822eb44b444db80864acc694941b09b60064a16848925d64eb226dc04309b613643b98e5d286200fa079c8171032010c506881701e5136e02184db25651ce640b9267008627c432e86590112205c1b884b1227e171439c8dd51eee4c0c9aa82ff053233c41c7897d072e28b41cc840d09b237bc13c8ed3276207ac3ac89e122d544fe02189f11032022440b8371141a002c185873518fa1724027827f0502506c8ba4a0d8cba19649819355227e33c4506927693e3205c94989f124cd4a4e40c80430112205c1b884b10b8a1ce47bb858d1a4a381614293c293e3010c044881706e212c49598e0501e7206404489f101e6502a8b5ca8f14b2452e1a08d06a27f4c0c9aa829928364c842708b650eae28363ac8795141a20d4593914b161d28365868b25141a2b42702c89906161cd496b4c85812a024c0aa808d0d860a7c27e928a93e3010c68c84b12566518c9eb89f089b7188c0a785f51c0a138401d44b18112205c02183670666040419884b10cb2479c5168cf124cd12c62588089102e0d9c198926712fa01d426c91c10a16447459744b1808602241b383330202399c19884b119f22874043938509b611fc2fa85eb029e205c31185030a0e142c29989f50f962264185873510290226044881725f52296180823104fd022640b8089114a010c2e2926721de45ac6424c7d89c231f43d8913ea51b517441a8d38a4e7205440582df061949c653d8a4514c22eb45594d39961a2b442208d38990b43bc642858d28b634ca688c1011a65318ea0d92ba914b022440b8d1110322c3c58c8ad318c61d645908043114a43bc84c865d23d5397697585f49a23022440b9267102e010c45286590cba4bca452d0ef114927a61b5833289630dac67c84b122d52296a16945b1cb9160e4a0854489630dac67c8582892b16ac2d78a46811312c424a80891a2227a2258c49501122e6c31284b1114a357c9384edd86563b749c7527195523d2c99d8b02a3f32a6c5588e79149946e647b81fe9abf4d6c41e933910d122966f88817114912c640b88190962344640b80891736189424a93de89632c645938b2d1abe2c3a24ac0890086205c45291f9092a4a4c2588d1110324a72258c5c501f20db48dc858f096220ca24ac04324e217248fc80891736189424a5271a3f201440448b9b0c4a010c8dc8495903212528fcc817008602245cd865d0cb20dac67c9354a37303e41b68e6702f146de04382bc892b49ec946821315362a4c54a84951485358e2fa8d630bdd0226044932c97a70dac6ea45838cb219742c1808717a545de4d08a2715f22ad45288d278b5e349a8b5c6590cba4b4277dca7b150633dc5204de1a7aa43f43c9c2c3041d03cea318efb0bd5022640c80f304560222136c58906b617aa115c83524e103ce0448843114a206402180f30b8a37c46ea836b22d6506c713829b1bc2196432e801104564d340f492770f261414284826c9bc31634642945b020503ce044881910864c0c302804301e645ac4f88de10b2a20d49398b0e9d170b7c13f4de1802a010c6f0946322ee4acc32c865d09123a2a8bbc36b22ed45ae42184e1262a518c01585f318fa053c14c8f71871e394616383cc958b0b1c5cc40f38112210c40c80430b920dd456280f31bc21d6441a8b19161e318c5694de1a23a0d6c93b8588958b138498a9463005617cc7d68def28be04b42c389f50a12115a079c0f32641022640c8089102e2c3458b8a751cb21d64021931513e20a6c9ea911d0ea2083c26f888b0fa527c6a0d932081132064021881f158a205c98188a5161a2af458b89b1165a28dc4fb8b2514b21bbc95483510b5e06e44f88ad11baa0dac79193df011218dc31a83db28e22d1ca2c8e5122e651da691c855235a13648ac4d1b807600f419a4ac586ea205c4528b0d157a2c5c4d88b2d146e27dc5928dd50dde4aa456893030b5627c62a08a0d0eba1d7ca0640f381e6055c2c78be70911010e4f88043158a220c438946b0cbe46da64bc41d082e05ec0ea4ac580862b9440b811e808727c402188990fae2b147cd8f7110e251ac06c8625222e0bf44e889dd12d64f9ca364ac5992e2c4464b89f10086205c5628afb1a362c8431889d123f24f9ca444ac5903e01bc4f88043192e348c6f0916b1589348e1b3833306624f9c05293c3072e41543358d229bc327c41b3833301ae325c5ec8b20992f207c03788b113e2010c40c8817192e165c68d86051bc220d48dc8f0127ce296a8fcc83515a537862cb8a85161e18c44ee8a4f27ce371268dc59724ea37849f392c0992f27c440f806f06ce0cc4199897d00e601d43b99435249e2cbc91c87351c1e4402021c81913e2207c0378d1b0086220c438886f0cbe1f3c171881715f64a844158c97071d3786547908f14b1346e4f8881f00de205c021888310e23a9c36b946b28fe1894a41801305fa34cc88b800f13a2277401c896b20560dcc2e881788087205c40c93030b2e010c30288351a3649c46f091f88087206498189f1162e2cb493a8b25255232bc568804328aa423c52c948714ea378639c8de11a49)) (q (ReplayFast.packedGroup 6 0x393c69592e68e5334a49df91fd085e13f4311912b13551a7e9e389f104961146009801101e509ce5cf85eb0bde09cc242869f0a564bac65e80f284e72e7c2f78817029e055422892e705160e3c13993cb23fa162441385c088a317bc0a781550bd62e7c01584d901e6467413993ca852b0a5404b80951032010c394872308f6029c2928451102e4f1c39a8019174631548bf47359a324c5a228c2950086025c04a87290e46029c3df811f042211ec5cf869f012211445908a89156e4eec8144729852a025c04a88190086205c9e1814f1bde075c39487011a52393c1c7829f03ce047c392882710520144099833104551ca614a80952786053c0eb8def102e4f1c40c804306ee1a7c2f580910a4e049c5d18451104e08ac0288e0c8e0338dca1094628d3f025c04a8e750bd5114611d8cbd1b620cc42958e5286ef2e7c3df802b1d26024214ac8190086205c9e3945b08a21c8c1bb94631c9e09d41c792e70b820a5483143778086114439193c3029e205ca2d93c706ee4b9c2e0828b08ee00fc1c782731b85114640b945b2786053c0eb881900861144a318e4f0d3e0e3c97382e105c6430438086e288a3205ca2d93c3029e075c9e3881900860ddc2f592e705160e3c13993cb277e10b42e084510e03209c4148051239a453c1154275a78e27c41258013002200fc13a469fa78e010c4f8824b0c23004c13845c18dce1b8417287d088a31c947004377a78e010c4f8802b04e21c8c13a803f068f3a4c3e0801084eb47d48ae4271890e45743e0935484db2c6c5658d3f160d08e6371823903ce4f448c942698dd645740f393d0845749c473792c682fb1b9c51686e081131c942438ba30111049e29585270dc1047e371852f0dcd0226243803d0dcd010e02193a50086207c0448d5b0c8e2e6a044c819102e010c04486470b82395c08f889b04e2191c136835b0c224bf48d88269071d047e02180890c8e17042c68819023e318c399817c823f010c04486471cae0d6c2fa81550b8209b497e82690c2a163440b8c632472499a044c8170086022444d812704561894324864d04ea172c5d893550e7e4a7441484b32362184435781d1023d09d640c881704ea1a7c4bf927721de0d1a13ac979141908ae04480431136206440b822b0b9609c660e845123624f0c9e38275071e05540a787cb0f163812115c089024e2064021827100a208ac94b8275068f29bc39492c684eb4b044be422b9032205c138822b1a7109c60218089102e206434f8a0d06e24f0c0a78271236201dc182929884e34b0493241278086226c1b38333066209c409386490c9a479a093c3670086226c680812703a2173422891b1083109c617082dd072e10740e880a4824f0d9c021889b10324f0c6808def17ba07442e78a4904ea04ca044c819102e010c6318897011219243268701068e172c3998557106641741388377024e416c6a192fc84e34acc138434780860224326864918c6206440b928d0e02010c044864d0c92318c44b92d1009e0d1c87783010e6a206440b8e5d0f2241a46bb4701808602243248c63112e1c042e587330aae20cc8de905c8e03010c04486490c9a27a4631929321de2064565870106760db496347018666035c38049e999f227a2044c8170112499a3c8c3011cba20347088e6d0f211c063808b4d15b22c142cc8d449a034f0c052833293d334cc4f4408998c6206440b8043285a02249a882930eea4c8c5b290ef079212346b7915925a234e441a8d00a5a3225c39a9306a2b350b44f883468113206402190ef011234cc04389e9066a0db493b4c63902e010c631915924cd33e61b58cf8a2b3193440b864926aa0a641c78397029e17942f48e5122b1318e40b9267102e010c96093c3278e053c8ce8c631ca209cc9ea9320a58301d430891c0a5770dd40bc4979906a25e291cd23917ee1d4a94ec89b0b9637045ee944e8e7f154434891b10e7e509403b4e0593aa01dc9d7932f26424a749aa411f9c0a047c847883514b109c63998df104e20d1c409881505c63dc68348f70a5671ccc6f88271068e1ec44095159a2b2114c9d952a18df6333294ec54b08e639d49954a638c9a27c2380ca630e022b1a94bd4010c9a378234fc8970e6a1a7c983804e9eeb3dd446947018e022c12680cabf161e2a4453b83ab067a3402949c6250c9219348ea896b13a2036293bd02b1f1a31847a8524d861a0ad415f838ea27f0b141064f77926201da769d2fd279139b672889309cbb024c04b82e3145a0e5c1c7827b029e09ca702cae51522423c52d428b973e0a5414593c9011d0d1e05491d523d642841a3902a8e7f0bec0fc42758e7e09d420e4de186e607449714dd585263aa43aa497996322b944bc8c6f15a5325e56e9451162131f61b981d10b9e04b2631c4e100564bf48579322941b2c5c5868d3b14192ec6a2a8a90941b4a5c58b49f18e7205549e393bd01191ce604980951cd902260aa905525fa4fda021c0430112196ca2b865b1762208c438400b91320dc4005830b0e6a17246cb804f261d022640b808925f5136e1818c96896326944f58a2b11a50aee4ce89e31446234a044c8170112499a079c03f0076164a044c8170962022402180f30b8a0aec9f384db0cb2197463e941b2856389a26dce050b190aee02180f30b8a205c39c80890576196432e941b1032) (ReplayFast.packedGroup 6 0x2c326804304d21c74069865d1c1e05540498e77265a1eac9de9080868f024c44d400b80860224134871d0b82002c62d80108017034c02182690e3a226404485c102fa0d1c337858110660d9c40c847d0016120c33587cb12d10d1e2e0834700221cfa1a3c7b70606314c708869103f109a6044834702aa010c06981a1012609a43929055104220a48f64269903202241a3865d102e193404a86250f2209a422c8487085a3eb42fb880484d302241a3864d0cba1e44771815504d24ef402181a70dc2115c0468c19017a1d3405f90e91f59115e270842f08ae3eb23c8c089068e1974069815504d24ef440b864d034e1e4404680bd12fa02fc26c8fad0bee235c41a926d0ad5235e34f856a900b201441a8b25161a2b4469f8b00900b2b945818b271a062b4a22bc50708ad1e4613484e1068e010c0698fad08ee10bc283897c84d302241a381550cba024c021889b012602543e8801904d2421411c46d9856a0a7a1a3c0d3265a205c0448043068e1b6438b89e90f220a54008479180860224069932d102e0d1c36c871713d24d5440b871713d21c949e685290a6238dc17c823f0eae39845cc8367071a201236cc5c102fa19bc24185812836389c40c89e900210d1e02188170c8e19241a387250e2e1c8c4f48051010e34cc93b92111bc10d1e324817d068e19243c8873e81a7022402180d30e3a205c2e086d90032316c008864d02aa38a49de8e4f0d8a32d236cc0430112034c38e85c1102e1b643d58f1904ea493c0a789790c9a235a4cccabd07b62a3a4bfc57514fd25e63c891928db3010c04480d323d21c742e088170db211c444bc00f0f970ddc60c46d98e3a170400b80130f961edc1bb86c3112e20647b8880c8b8314b429886e081a7205c06940d58aea2b7a069c0d501a605549de926681a7010c04480d301aa206400889e924cd035602180d30112170437687250e2e26ac06a89e912fe05544bc808d09c23eb4a31874f03de1b644fa497f801e004c4cc40d59356010c2e0871701121e2c0f791e900861c8c392805101a6022433792e712fe16048fe858702ae02f4414945f072205fc09880d492ff25fc02149ab8086170438b87250dda034c0449267135627a612587c105321d5c2f48ac5072126ae3268315001e2666054808b18123e3400d879520fa33324bfc089133230649ec83968f9719bc8fe817c8b831f2c0698089008617044bf866f02fa506c8fe497f8b821f2c021808902aa235e4bc847109c2235c7d64979834e508a335c66f23ba05f22e0c7cb01a6022402185c112f219ac1bb8c1923f925e602180d325ce055444dd475072d1f2e02180d3011219340be873f24ce1e463e082990eae3064270803e8e7f193418a8735801e11c2361c2df05ba1b8a1bbc2e105c61b8a069c8170086034c14a926681a7010c044852d0a623b6437085290c92025c04a882701a638dc5d794630a124bc414592c281a719643248097012a1e2c0f7828b1cfe4bc46948e4f053e45b2044c089102e010c069926709be1efc6b540d38112010c069871d0e6a0ddc00c8c5b002205546b143778112010c069871d0e6a09cc2388ed306ee24c4361842d06ee010c069871d1c5e05f21bbc04301a61c74044873504e60ddc2388ed3112e0afc857880d0f6e4f1400947358f564d4413ac2930eea1d42134c019002a024c3e8826881a74cb402180d3102e27c41a340d3808609d438b87250dda022440b92c126a201c439a87cb01a61cfc3c887c123ca31f493b47cb973e0a5c00790af04951e4639f87950f82302405480131f1a41f4666801a8e7f37b42708bae8e6b205c53142758112205c02192c126a2298c9e3827508e21dec27080130f822eba139c15704e62e7a394c6df101d1c062328b668d8b01cc726469f9602165c57146119a52188c14f818322d90a5626f87bf174d09ce7f78cb88113010c044871d052a310c13942958112205c9e380430e3a0a5404a80970f6a047c09380a70dc212042908091045e079c6f38397029e184444c91b11f96202a308c71d249a39446d5429580861c74139c2730c22226440b93c700861c7414a847106ee34a4642817d002611dc18187b71b2d09ce021871d04e6184662d93c5002109ce40b93c700861c7414a847106ee09cc21686c30bea1edc0a786e30c460b742858503101d11c601e803f0dcd0dde2f585ef02aa05f4216803e852b4f1c13a87ab17ee37b40a78bd084e7205c69480430e3a1b9c37087b7145a0a7c0aa82719c9e0e4a044c04304e6205c9e3808904e2025424285890b261724081836706622064413823b1a321b143704271902e022440c827124cd09b61368afa84e34f1c021869f28c617ac01587471d2603ca044c043102e022413888190e02499a145c481169d09c69968089008609cc40b93c713e209c4a31827504961c8c3084271902e1c5c13a877912f90226021881701120ddc933408984e6205c5cf80430bd617bc0aa827125ce0a2c9df84e5279601d440c820f0e4a02245d18d2508b249745908afb08e22b72145c28b27920edc1c742718bde05541398817173e010c01591c1076e374401e803f1bda023c37392f704e109ce0218819052a09cc40b93c728c6346439a8095090a38dc2c485930e521724081882719751cd60218295102e4f1c40c8d1904e6518c34f872928b6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x428a044cb1d0cb62b7432d80891662034c312882120e21eec443830300b2204c29a8afb096e19f245acb1716022a3c235867d0d0a3354074860713b1208632d80891662034c1658625104220b61f889eb15f62c4425b856b19ae15d4340810b08d6062c91248219636034c04486250596196c598881b166e335c06b8821129a15d47f58bb315f62c445838a89177e3af40f98607116a15aa410c87d0cc2197c8c140898cb62b7404480d3214a4aba044cb1d01a642943e488990cb62cc4312857508b23a74083882d10420224372482d8c4a15d422c86e919ae2ecc1f8871916362c7c57d8605160e29bc6fe83571f0233ec5084107963612dc41640d3820e3e6c58e865b15ba189408387d70cb62cc4069848f059615d466b8feb129a2bec4f48605222219f43408c630a2215140c58b5c93d3041c8388b1e9063292456487091609034e58e86250cb6491c32d8b31020e198432f862513d21c5462d817d20e21164418882101a62f72418c65f0cb6198408389e90e2a05f43dd907108b22cc4312883117bb15d405b4b8b95c238c453249fd966215d454b40d3802e055c83880d3072127a608390711039041e0838819020e075c0218b0715422adc4fe89e914dd27f61a789fd163e21dc8514b639536165c54b49e98e4a225a0f9c46901d2039c9f18a050ebe07cc35c48cf8a82117c65989e90d09041e58e810716351f2e7878b6f0f1b437433e4107820e1e3437b8b108f1b189432d8b310bb6041c2f482cb15f62b7455b8b111bfa0d4c40d8afb13d6269425b8b1f0cfa4e84a3d8c691f791c0646c88cf010a4e840ca8603262517a65988b3709a225344d289eb15f62b7455b8b0716222a8435f8dfd06a60e6c7cb831c89a32c6c1c0894d10be269457d8add160e503c6fe822ba70e3af45b14107963a041c32d822b0f1a428a115c6251662253457d82cb134a27ac56e8ab7160e2a8435f8dfd0aea0d4c1cd81f503fa3af46408b6f1e620c745a380c70e01041e3e4886f1152206c58e81070cc2197c26886ed04561f2c41044d18c4a196c59887c9020e134456e8ab7160e15d422c85e914de1ba639386e88bd30d4c0fd8bc319c913463e4886f1152196c59893270862189457d867d0a6a2e2c42685e8820f196c3128bdd020e491c0374379959a05e66398b08820f2f749578c1d1036196c44b80510cc21f242e986e309a208f400b810706f205e260ec81b0f921d1411986eb08b209b25eec65b0c4a2f743e4925697bb196c312886f11522e2c5ee925697172dec2f28b8a97bb2f7443788a906ee21441c74bdd97ba21bc7488d2b03de17a660e850d0bd234e64288390983b46b460e4d2b909a21ba692c83914f1342e08b89fe92f725ec20d4cb5996a17d2680c04b04f508de11b8338914b0da402588a499f33fdc5014cbd86024c7a65dc70b14e132e63678b16821b0d64086437b812a137c6a4427986f609e265ac527085a358a642c36f1c9531f64478a8e835f06bc7de4bfd97fa10ba631c4f309da19f262ac477085d1cf639e804d097d3076a128f7697bb22a44374ba39f9e3e2a5cdc02b0bd617bc26c814917ee4cda0a9c1530be92e6601585ef0912068c5e24b4f8dee1bf45664b4d960a2b1c9298ad8958b322c19c4a498de21bf45634a0d9b420e3a4f4c1b1187d26ae58690b114e91fee3de89ab09c2121c3f782e121361fec3a849ab9cfa426a4bcc70f158d25b63828b0a92d32c943818b0c84bb0c1420a825d0591235e5928a75199a2af244cc8872145225e3e490a890d720e4549428b8516004a419c1c51acd20c61bb86c3072e0e3c0a78e510d8a1564407482f8466487a416cb1d15f6345c56548298a6e13946b180731a81134632f866109a1208e0dc8a4e857b08d415e4805814a0ce239fc65f0cc2004a335d1b7145a3a2a308c7c121511346243817c88af1f043ab434786522a2a0ebc00b03ae09c633093c484d305541a341d78016010c138826903ae0c943088457002e055c2688c190722197c8d3911710ee1b5c06946119b6208ec8e583310dc620bc4374457801609c40eb83250086115c308865f222e473441790a288af09c40eb83250016010c22b865f222e1f246f142718016010c441907f2146496c84d865f256d075e00580430cd6196c32f81d70e461cfc138886b001d1cfe00c8011090e1f2474e4271801619ac32d81070086075c391872500a21c5c32f88050dae428c416882f02f108e63f7896c83af002c335865f008608ac44b81d6845700443e4823883af2064005866b0cbe010c0eb88772146208a0ebc269001619ac32d8829020e197c02188230f921b5c04786e110de10b437183770466014413881d7045509c613885f283af053c6f781d720da1cfa414c00b0cd6197c02188211047004c23848218f92023c23b86e08cd709a40058043210e1344335861100222084602461180861c5c13484d10086002c8438611100b004c3c8d1df0115184600580430f8e02441458d0b1a311346021800b210e00540ab8b9f001e17d43e384df09a2342c308466b9032115c008804300161f1c3708485020e047c11780a7052a19ac602473f906204a20ebc14f1bde075c095466b80a2208c412817982f208aa22bc00b008611c422b90870025115e3e384810dc109a69d2800a81a71b1472793da81130b8460c400b8112) (ReplayFast.packedGroup 6 0x1a7e421865f0cc2196c8ea859700221cfc0078949124600bc31290a10d3e0d0c80b8cd701ce206c9b48f508d3f197c330865b23aa165c008873f001e2524491802f0c4a335c2ba881b1ea2405c1c2458390363d421c2c0e708d611a40748b4b0dee165c75e81f30f361b4206ec08901b908de043811b8fde4c0206ec73f0cc2197c069c00f00221e42044c65b01121b5c0698043213621dc06e8b6310721a7a06ec0dd0c4a196c32f866101121b5c06980431f36426c43b883902350816019868a82372a6c54b939119ea2a8c0be87231a062a5206ec08901a6010c84d88770cb618945718cf50086426c43b80d511061f1436b8ed9189d0356392861081a7022436b865b01a6035405b80d30112046c19286d70cb603740378b31059618942c182050c0a20e42b5857519ae3fac4a68681153e3e14235818b02161a2a102c6250112196c59880d301aa037436b806f0236160c3e28d3107e20b2c5928a37162e26c44fb8aa70aea335c22c846b08d2035c11b86b316c229d480b83571e1a08143018f7f25720e1484b420593620814508458381aa1b5c78e411b81121b5c32d80d301aa02dc04486d70cb6037403780d301aa0fc459887c50596189408d8583110e0c0c02c88130a6a15d466b8feb0cfa181445a458387e20b2c1c186051072272c54f8a790ad615d466b8cd50d0211ac074922487072c9451b8b17136227dc5538a8f0dee15d466b8bbf08d22dcc07380e9116a2814468853f151e26c451b8343202e0ca4640838303e231f208dc08901a603549b940dd8112034c06a86d70fda034c04480d50cb61b5c05b80890cb62cc43e2862501ba33d47d240dd8112034c44c80d507e2196c59887c50dae0b2c330865f0c4a2ecc2ba8cd71fd611643f7817d2682084417086ed0ea21d6406e8f1d1072335c5928a8f14ea33540748feb202e3c347de82eb0d0a34f44ec40dd97662a6c5518aa7272229e49f28a5f023619f407490d901ba3ef206ac87d19a5034e04486d701aa1fec32d80d501121b5c05b86250cb60b2c04486d71662034c03780d5122a160c1928d5d0e022f7401b845908d6335c06b8237129a2d844e780d7064a0b2c650934b1e621a2a4e7c83916011c0654d939119b2282c4e58bdd08d615ac66b93a118b5160e05b87fb0fae0b2c2c18d5d17ba00dc23584691766253438045839536272c5058a9f154e4e445ee846b08c644449d0867d1176318c2c149159152334a3fdd35715251c0689a838990722a3a06ad07101a6035440d8b3681ab022436b865b01a601bc59882cb0c4a25341c483250e0203545588aad139e262455a857519ae11ac22c80d7046e32845b087fb168e1a2c5028cfb1a0e07c478747fb99ae035c6fe857508d627444c489cf0596062c06f8fa7148a3d7c5308f0d16de4ae445f81ed1ea9035604483890c4a1b5c32d806f129a0b2c06a8037122a2b6c4c88ad70ff62b7a48ac459006e0c944a686d705962ecc66b80d7046e27a44fe846b16c2328460e89151e6243ac3454ca18676432c75c4c1d99da0c941658f31168e1a2c66c81b90c063c3c61f839d08052d860568f85011e15b421889f493fb335c06b8037064a0b2c5899453073639e4798831d14a23e147af868b14da14ec28d905293d3335c06b8037064a25341658af908d60d4c1cd91f9063a43ac7af8f8526de062c34540d5929a03542ba8adb1322275c56b87fb99da0d4c1cd8c891e620c740638f608e03022432d8b3101a6189436b806f129a210c165885f0bb62a6c4c289cb15262a7c54b89fd0af233b423583530e010e2631280890dae196c037894d10860b2c42f85db0ff627a401b8c1d15622ab44c48a7b156a335c66a80e701d211ac2348a0516e62d1c53d8989167249446fe838913b207847d38b60983b27a42ed885f0c4a196c16580890dae01bc421894d0ff630744d48adf16262a2c962846b08d20d249284c1d8bb6217c312865b0596022436b806f108625343fd8c1d15b647ec56b4c1d806e176c42f86250cb60b2c04486d700de210c4a687fb17662d7460e846b08d244d466b8b39073643ac18e8f3118b73e143454c1d8c4a33b466b8bb305962a1c1a483cf0652039c0748b8b806e0e6c4a78edf1306328479d4b5d806e2be4541846b08d244d24f4c5db10be189432d82cb01121b5c0378843129a1fec06a857512fe2b6c4c889d715ae2ab41a483cf065233b411183cf06923cc44a78f3b0f321b3a3fdc9cb153e2a5c53c85750af211ac074834792be2d1a026c5d5009a2f2a069c65b1662034c044834708b241c436b865b0c4a2f721a3c7c50cbe196c78c8e990ff5034e04480d31152426a069c3470cb62c8c04486d7154a2aec59887c50cbe27a4669823d0dd63abc0698b0b16ba27e45394b5d811208f43e286eb08b22d7457f49e98cb61b5c552862513d12d763088233243e1c9c5858a499a7e2b3a4f4cae1151a15d41e784590fde4d041088ee114e50d1e044865b16621f1436b862513d22ae455180d508b21fbc7d28211258a2a2c1a4834693d3022432d8b310f8a1b5c32f909b1d5e27a456b8aad152e2d7453f823d14921baa5aec65b0cbe0d241e7832904221fbc524c6e301a6116456c8d3f15821c9c5c549e981121f14312857508b2488c3f7482194be354c84a40d38eee40ec22984868113034c04480431106)) (q (ReplayFast.packedGroup 6 0x4abc11588e304da0164438888710ea0c4c00193c717c62c4402c887504221e5458d86f70da12f8e739833092db28f40f1824491c72b7402c822b11c6484c58d48e39662000c115826d163e0fc457d860517c643945888b7512ae3e7454480cf018e1bdc1c2834313d2509c2b986cf0da61e6c1118f5b0ec60ec4425426d84da25b474b48b5868629fa380c34315150b364648c8111660b3407390348cbf0c7418f83a111c512de6fe8f39276a15a2115c22b16390a1e1a98ab684db000c58f422b9662000c1158b63176628ac25b8f09163d08ae00187d711520164438400380b234d458e8059050e2b7455b826d000608ac588832500b2037432f850f15f62a845158b3117661bdc5b1835307361c0440d87d7273a22d232fc7d70f9e21d2115cadd166209b402c887515f62c443ca86f71ff60e04421885f0bb6206c6fe89a50dee08ac5834003963a01640018287a1ee2c6a001c26d166226944f58a2b15f62b7455b8a890eca2c4437b89e912ae309c55083cf0f220ca489a8e1521b60a1c001865e92af11ac4ab4c2787022c4455b8afb1086217c2ed8c27186b08941eb8328984f27a451589eb068d307661f83fc97bb3fec5d987e30fc2437461f4ba9844a1b42136c0591a6a2adc40d826c97172cf411a839d24022ea21cec235243d09b6136896d01ba0e749808aa1160e27e473c8a6f14a608d49004b75806e00cc2bd89d68d7f03ac036439d80b240fa166c8d116ce039c036426d903601646138b1b163a25b402c8c2704d90a1e1e78e151a7a0e72136c059207e03741368aa1156e0e6c9e78727156e2ce41668aa115120a1c35f93110652012c0f582e922dd2d8e01b803316c3456c4eb426d956e2a24980818704da0f3c550426d966219ac57d8ab716723e8410b8add154209b45838acb2622117c75e82ed07392d7642785ea96a728345918cbb16112836738901b14e525b602c88750f8e09cc06e93c50f8e3f82414c66b16462c243848acc8cd719ac4b68ace8cc32b3c2208b0a89a32d4c57b40dd81ba198402140dd81ba134457088290f8a372a414c0dd16391f2e00b8b5c820716b454d40dd80b2440c08192af00b21f2c88180dc8247213461a41218792348439f8f730975037658d809700b2040c09180dd10521984438887d16221bdc58888750f2a1b3c22c8bc501ae048206ec10302460164330887110fa024c04b8afb15422adc3b28a89079e0cac06b8bc50b1a037424485c71e9e294a06ec01701b925e654d8a83079e2ac2414c595051e4c6c2c6847510511eee4148bc508b211f440d826c8cd71c0c4bc412389a22b72081c4d10dae040c3dd8dcb15b9040e08186d709a2024c04b805915ba372c4388a2d05c622a450686d716362d8c081805909a21b5c5b08add1b96024c3ca93c70dee16b4083cffb15121bdc25b805906863ce44d286cf0da211645e2917b01ae041c565832b0a3206649bb410380b21b5c2688093012e34d40818875145a0ce406b8afb0b5a2b74090c0f92711040e5b080590f9634d45ba881b1b961e5404b80590dae09cc8438093166e1b3c22c8bc50b1245ec0818a890e7604840918b970cd629ba5bac4d10dae2b725b1c6d715f52d8602c90870dae2c425aec47522f513462b8866109a201bc36b8b1c816702cc152482da2b61b3419644d180b220b42689103255d20b602c9149105927f65d990d919020acc15786b8905b1b5c330882d16221bdc58d482d89a2198436b89fd0ae22cc45888b5d15f62c6c55b86d714563fac5d986b100b20b2c5df88750f2a51bc615891510592d76268805907e2474a4fecb3715f62c7c58d940f160d27a6319910689a301643e584d1220627a24e7c6330ae6039c36989cf169527a602c8d35156d134640d80592206134211cc62f079e44d40018238939f10ec87c439d97660e745a3492b9fd62ecc57c8a1f15362d742ba915b177e3ff22f4c3f11672289c57c8a9f150e0f3c6ca8f7d1e5a44a411c8b8b0ae91346330857109a201bc1f885db162215c45988b37177e3fac5d982cb116a17a2268c6d709a22c7248ac63311762d1c49593ab25f219d49b68f0e89a3206c36b85710cc22cc416585db166e2ecc7f584d116222efc45aca2b15f62c6c5838633283e2d1a44cc05910e913462b884d08f971eec5ba4791a8de44d239fcd2124391a7e234846b2241198602c9086873b436c32d42398c5e18cc1a48bb31fd6436c10b88cb168e2344476814104720ca4152865f19010a961ce83fd054a0e2a32fc0610c063d9c0ee8c888cb7085c61f8b6f073a0ff211ccaa3153a1c0c75e8b6f268e1d7c35c40dd885a3522044c2f300cd016632f866101121cfc043800f002200fc02c823900850166330865f0112004439f800f05fa196c8ea86251b16037434f8c092866445c06c8011001e00fc4a48923005e00e43c88385003601642cb89d10ad225ac2188ef3097d0e162cb86f71a2e15a47a38c630ad6335c2ba8cd51f0a1a04074846b02ca27641c28221000d1e4606c85970022003c01f8949124600bc01c856b2222335c4e885751f0a33b433e93a108623d1c631896b08d614d425f86ed00b2006c1c28007088a0884778469f8112197c33080dd01b2362c17e8d33010e0ce434f47018b2e40dc1a9839b1e5e43ac18e8cd70aea031c235868b01d60f4446f894f0f95) (ReplayFast.packedGroup 6 0x15ba139c00300b20374134804d04723f3c13682a504e60d1c6e5879505f211642468451171e126637b86ce891b2a6c9c88a0085f33f3c07b8383178a2e6424d8488854b09b411c804d00b20374001826904e60d1c15282f906bf16d42d68a4c85f3000c026823900b203741348fcf04da09cc1a382a51b961e5459b81871aba0be401b845922c22f5426c80d7034617bc2fb862302ba0d7c22888391ff626c45808a8f161a45ac1a190351e723302228d34916490d7e54d8aa3153a503c55342f98d9e3572175c5d9216d0a967e780f707062f145cc84891a5249fc8f04273809a016409b82399036000c6e5879500b2013469a826d195603741348b37047204045e2845904e6123c1c1833306720dfc10882470daa45dc582423984da013402c8cab166e000c6e58871054a1e5469a80dd047209a40c38451246245845ea858909c234841e480d701ee068c01d85950bb20d7c2f7873d16f62154151943f178247e485f890b05d21fa417c82eb1df600dc195832d044a420c6ab445184da013402c8cab166e000c6e587951a6a037411c826908b209cc175838381ee435a175c2eb0d9e0be69d3920885d71b3c54f427384da09cc02642a58e8e3eda139c00300b221c406e8269109e2e62136c0591ada013602692af01ba000c6e5805921ee1f3c02687bb01ba000c6e5805921ee1f3c438826909062f540d18f9e84d3003c2284239a8221dfc14983bd22da2d946e880f2809b000c06e805904e611440aa82690032358a001c00304da01640268d6d00dd054e42191a0816f4a142b440b389be2e7417c8e7d06fa1b8a026c0031d4e054c136800301ba016402680b31ada08e41a388750f2a02dc59880ab1aba0a947438605107244ec72d92de854b2c045538c09164a1bdc1528fc90da229d41088c58854b405c37b818713ee26c451b86b1054a180c72d8a59269e0d6406690eb1a0e10c432f83a103d6376417542a59cb64a02148c0bf1bd502ce0a9826d016e2cc4001826d02a6013411c80b300b235b46ae904b10720d1c1f88a79154635a430286f7139626143588ddb28de12da059c0591ada0fc41a380591aba2c0459289570dee2a3c4d88a370d6221d43ca946f01660d0c92840b3964a1bdca378b0112ae2a3c55389f7136228dc1f09253122a0e0a026c15304da000c06e8059016635b411c834710ea1e546ae80ab054a20e45988b3718122c3465c8d550da21164108829118b2396c02642a5854a2a6a11cc0590006054c09bc875093221c2059c26d02a602dc11c815300b2000c2ed885f04da02cc1a38d5d07e24dcc1528839166209b40a98b371aba4dcc152895717662d8c02c85db146e2c945478b0d13d23af41c4838311762d1c49d89cf22b611a46b48ddb026d0e263cd8ba8854b0a945534347910e4d9a152ca9d0de2503c55140b3966202dc6ae82a50ff60d1c0598349071102ce5d9838916ea255c4f483cf1b2a085c86d832b044a088c5a380e711d202cc7ad42a595062bdc37882a4868f2a6c4e58a0b154e4e4454e86f10ad6503c9bd4239800601646b641e983ce08fa0a9c00302a61f0c02c84df1f7221b20a9c15300b2000c1368ad719562b7c6b68adb152e34d48fd8aac82a7206c0018059195603740a98d6d166e09b444c80ab10e217a411c848d11c607a454e834709b21d343a38d35156621c4655884f10a217bc1cd8c8903460524a2581eb066601dc1b493a883d31e5469a8cab166231b43688211240a0ce404680d701ea175448585371a421d341e481e9097607ac6448aaa91c7037478b45e980b203746b680d910e234d42f48a9f156a466450e8e7906d229422f4c84f20190d1e2fa8149266a2d6c3aa4239909e00aa0a9c81b00b234d40018059195622643de8b3701ba2cc41368b6301561e5442f85db047229ec5418a8714f24284542895718da1b4453e86cf08b2054c1e882cf2621054e02c8b3100060a445418a851d7a061c5458a0717662d8c5a388d511a224044fe815306ba0d1a0a9ca5d044e04840ed815301190d1e1798db308061d7c0db8b6e852300ac4fa85f71a9508e65d98843054a27a41a38239141e2ae455a8ab312ae376ca3786d1044a2dcc75e82908473210c5d982a5068e27a41a483cf042e08e42f48dff262117a62f48b12868f27a45058a9f1526255ca37834722610a961528af8916f087412c47918cf21fa211cc34912ae2ecc1a383290f22089436682390ae90d1e1e783d7068d0a96558897912560d241128328852f0cac07388b7059a23b40a082a484db000c06e805904da08ac4718ba2845708ac7c5910110e909b600180dd00b209b442982971676238e3e184df16ae17d4694814f2901214e1928ea713e2445a39ccb910c450a5e1368059278e000c4f880dd1ada2cc4a3f8ea710ea21c460490a10026004417e87950f5a248c017801b286622a437b83f128de376c14b86b1096d0a5e37b8c09281e4222136c00301ba016414b826d0e7108ae3e1822b10d91ce675388752202475214bc3251d4e46ec8d2911716f613640aa85ec84db206c00188990f861e5402c8cab1ada2cc459b8b6300b2210c06e8d6d0702217c2ed8871052e09b417e90a1001e004c008895713d225243688225068d0a5e06c826d8e7205549de808d2822348c14b422b89be2d5ca08885305261d4a001cb1d0006))) (q (q (ReplayFast.packedGroup 6 0x126631384988937328c2fc8af281df03bc0e28dea81830d6406044998b36367491a867d08624492246c5250a621ab222dc58d01ee09a2228c1630ad9104611488ff120622bc042862f08ca15d21bdd1a31cf6000c54c43478bfe336a17cd0d906390bae2d68afa854b27a45724297831a062c19541079bfa058a082c59b1559037685a8aca80b346d4587400380064e9402c80dd020e041455280030f864fb43b34107820e0374001887b0fda037402c86d7174509ce3ba8e5f1019037606e81068473152c6ef40dd80b23a9c06e410589be1f0c001864b174e4d442fa94391ba50376001887b110a016406e810504721142138c013237d08e602c80dd04e2000c43d8105111208e43fd42718006192c8818d6d04e2040413442398006192c02c80dd10f6041411c88390006192c43d81050472440c6b68b1715c63c4c604800310f61bdc4fb8a3704e60f44176931084e7000c8f88795030e19cc42f85db177e1b444a582111c72335a09ad0dd026a1f8211cd1031ada0c945538a97153e44ec11c91f10f2a0d4c37b859b2276061c50589cb130a436c5df8bdd0ec2211c60e42398b361bdc50589cb10be21d43ca87c52276061c5df86d105aa30c2082c0030c961b5c42940dd800621ec444888500b20374082845100062214444887b01ba08e46928a8e8473000c442888910f603743fd85db0006192c442888910f6037411c827101ae0d246548003110a222443d80dd0bb6192c11c8271153e0d24001864b0a6e138406b832d042208746e58a5f0f8a1d3489d90e301fa4d3407942718006192c5fc8bc50b7e1a540158488847319cc42f82391a4a21ac41c83490ce6217c4c289cb14162a5c54f859b0dee2efc13883290656494411280e908d2252c2ba4271953e1bdc54b859b1416272c5df867310be0f641eb894b19ae0c9c137cd690da108e65478b1715c63c4c55e8a37136227dc55386f7079e0d2486d90910656089411180e901ce28142ba894b1a7a2234a378297026b13d427b92f8820b0164001864b1ad90376001864b0dae35b4a418fcf1812004c699800f01b202a48508949124600bc00d803f0dee0d245e291d50b362efc082875b0ec2449c423939d026a0f6406e8b470f2a249c61582a4826b49441fe87db28dd041637b859b177e0d24001867321a204141ec80dd11a21e5449e87e1185643742a141059f6a0ca47dd832b044603a40738b471ece182c5b7405980b22c72055c24f14850166083813500b2041474b80030156192c0aa82690006192c11c4105826a210c08292ae845722346d187e0820b000c444813500b209bc1388b11156e0d4c56e859b0006221458d86f711122adc51589a50a1e192c339885f0bb604143ad87630ec2449c11588c9190224a44a3887504e61e54152d46f088908ae77f8ab6820b2b7437b80951086000c325822b151221d49e387950da24a841088a6f06620ce41b481048457166c37b8a2b13d62694287809521a20bac2fb860d0c1621249789007054a08ac0ed8fbb105a0f640738327140a1b4a175d0d11456269442583af075a0a9486e84370fd60fcc92842a5945627ac4d28c81096203a4828427393a246340cb864484e309bc3e380dc84df01641389300847321d4295852f267e4e6202eceff00b9086617982191f821002115c6f728de376c634859b0fc2212c86e860d177e44c41ec82cc826b2c7c001864b08b5016602c81079c3e000a02cc059163902ae001864b0bde32d434a858880b3000c43d805901562c7c82193dd14a502ae001887b255e0164001887b110a024c3259087278e372c3ca80ab08b22c6c24c8b108157000c3258bc504de162202cc00310f64abc001864b015621d417282e30f2a01644448885071e0cc419c839707320cec06b813525962c7456e82cb0b3615ec6208b110af223e45158b1b0d1229bc37b818f1f922812055cb1d15ba2a2400188851112016406e87951672310416580ab162228ac58d8ab70dee3df46798ddb018e459a06ec0030c9621d2055c00310f62c7a02cc0030c96421a026c343232e37f475e895713d2234a016c1c51b11000e0018059008635b400181d7255e205c001c02d009a2a943b3802d009a2bfc0018059108602ac6558b2301ba137c8b0845908f229248d040dd815601340168aff0006037402c8f8b020e35b440d8dcb0f2a04045e28459162a32ac59b8c2f1875041e7c58aa5151a041c5e280f714ae34d48a18aba820f206c22c8d6d162a32ac59b8cc31b950136026802d01ba02ac7538ba2815700b458e404d805a037402c822b163900b602c804d000600b436080ab020e2f9c5ac837b029a1ce2083c02d01564aba016c0ab009a000c02c810710ea14ac29785eb178a17dc07c805901ba214c0164107809a01648e8804d0006372c3dc8b1b0472000c026809500b202ac9e3917b1b961ee482085890b2a2c445a78795020d09b638a86e084730134001852f1b9502ae02c804d10ea21c42958b5c809b000c06e805904d2013411c8fcf04da02ac139810110e204dc5e2858d103a0be417584a306660ce41b18411048206a40f181491d521b22139c26d0472013402c80dd000609a415282f906be0164001804d01ba09a411c8fcf04da0a9417c8dcb015609cc8b08bd50e8e068c2f785f71e3a280441c8a5922d607ac06686c90862) (ReplayFast.packedGroup 6 0x42841a382fd00163e2c1b98949124600bc2e58965096e0a8439b91d5009a0e2400d45cfa142000c76682fd00163e2c1b980110026003c01f913d23aa45ec3128c9e8b97000c766834705fa1cc425b859f9e0a40aa25bc6cb1a66021c5eb90a100063b341a382fd07e2002c7c580130022003c4a48923005e1754150830b23aa006c2fc84b681a7000c766834705fa002c7c583730b3e47542fc856908823d4413486251a2e09c4185872d01a516760088013001e00fc04387210dcd0d1e1a391d500260044007859d247e03ca2cec0130022003c41a883b107a26cc4ae930112c222541dd80c91851162e0088013001e00fc69985bf0b161644766883b247d0dae2ab873709850d1e1a3836b23d515f60058f8b0022004c007803f010e1bb437b86e701b10dae0018ecd1112004c008800f107e20dc4b089b326020eec43790f123761d246d4885c868f002c7c58373002600440078039010e0d1c4b5859d01b20dac37e84630616172c13f836306de428481580e11b061b3c433857c8b970d1c4b5800b0b3a03641b9850f1f863b322cec34712d6217c2b8800b06e60044009800f007e021c373808b0dda1c8438d87950fa2006c4b2883d12c220d44d983bb088215a42fb889510ba1d643f085350192215c3388e44868f0044009800f007e00e4043834713460daa1a3c30b113a155c39b827b097e2054363834686d7217c0098011001e1f4c9808835107620f44d9895d12c222547fc83bb019221721b3c30b0e6e36e21a3c50908a90266390809881a7004c008800f0072021c13f827b06760dbc0f58d072055002e2ce800b05fa000c76680d30b9e0d1c815411b82360362069c0130022003c06989630026004400780391a660d9c95d902a86cf000c766834786d6475440b83471811034e88b8011001e004c1b3801b01a6036437d800b05fa22047ae886e8b3b205c9aa400b8016167406980d88b3b1b2c0058003199e20aa005c00f0022004c005896b0b96167406c45cb8e4611c22ced1eb0d96004c008800f1076010c4ae40d38026034a005c011001e004c1b3801b0a820dac8ea8d6112ba000c00591eb0a2b20f44b0436b86d6209c39a80431d9a205c257c83718110dae00892ce86cf0dac1b390a123aa0044009800f007e00e4257896b0a2a0bf41b985cb0ba240ac9a291eb0006167476645cb8022004c007803f007212bc4b5873316e90dae257896b0e660044009800f007e00e41b5459d8c4e3352257c0110026003c257871d00863b3440c8965222611041b9906e895f0044009800f103225942208373095e3b3440b906f181112be0088013001e00fc04386e700850dae2e28b7486cf004c008800f06d60d9c68d436ba3ce0dac257902b019a02a41a88f8d19ca50ba28ac5cb171d12be0098011001e0db468d43738b2a0044009800f00722d948ea859d205612bc008800f002600e401f859516ba2d948ea859705fa16644b58b8f00361674815851506760dcc1b68375015242847c682f317321cbc391896501b207ec10e825297332d740088013001e2d948ea8039007e16542cc8b7512d52e3e399905e96cb004c2ca800f0022389a5aec011001e004c2ca8e2725d23e2a28ac5950022004c007803f00721bb45ae80d916ca3e2c37e86f70a292d965b2896b0b2a0044009800f007e00e43768b7590322f2a5b2cb5d01b21bcca1747358022004c39a4b5d801e021c0088013007e312228ac27112d6130c2ab85ad05f9057e33e86810a2a2d1c29f88e91272057c265c4cb0bc12d66038829322f92d5e07991d4821f003c00880131366205c0098011001e259400191eb015242841ed86251f1621a42f8800323d618941a49301218616b475e83db10d2385467680110026003c4a48923005e09c4087894f19022dbc77e88fd12221adc35c8c23216208a417b912f0f42326479e4b4f800647ac0098011001e20d48194b3d8776103c42e4b3b993251c4a3c840296730f6c195886901ae189470186ce9493118c6ac4a018b7e2fc24fecb730da5273e4ea897104ed265e3028b2c92f31fb42b4496d8b0e069c0be493b8b8a11f4391892b8b1217040be81a70b1d24563158d04873b303c7b580f723c5047e59e8483046a1c6c08f839d216611c46d890ab1a2110ae85781830a0e10ac6c080769217114c4cb48e380062abc577898f15d9226650d8003147521ae318862710ab2a440018a8090a720ec54848519e321eac887874e908f14a42f447fb9e963a2499c47f79cd22b523f6cad108822c323ddc55524e51e1654083db155d1d9e2ff8abc8e7b3a2419446c38d86314a39ccbd9152d1ca605f8abd16520d4ca238aa68daf415466283908d832afc6798b2c8d5b2a8c54e8d59153d1a568c08ab91e562a2a344c83b15d919be4fa8d15287119a63ae8df88cbf1f84367853b0a82192e211846c8c8b328c57985f91601139609384e48bd3069c2b7444d840e50a212ec27f04fa0c1410640ef80960dbc25d830b247628f404381c501de0b1415b82c304b903be025830b06de48ec51e822f089a317c25d8077041a03bc8ba8477089212fc01687f7246503be1b780d101dd113603980750aa6083422687850e5212fa2eac36f009625b413f456f8cd2000c3374525839638ca287c003004d126e24d856a897708cc17f827e896f189c1c244a38bf2)) (q (ReplayFast.packedGroup 6 0x3be407c8ce903420762079c033006a0cb44e340d986de2fa2054c5a10d0102665578fd714cd00be2208a46804f21a441d879715dd006e69d86d0802315046b0400f801647ac0088013001e00fc017823701b1002e94180130022003c28a800f0026004400d80271f1a206c4b281fb00163e2c3858357108625244918381010d022e18f831b02d60acc88c4087863633bc35c401b8b064c0400780870022004c699802f01b203cc0058f8b004e3e341ae83f106e62524491870b011625ac04c811b10761894134895d05fa28048ea90db0c7e02a43d5801b199a414c09a91731fcd02a608d826903de0bf204cc0110026003c01780d9007e1e548ae408b80163e2c0138f8d0e164c041f88843005e03641b980130022003c4a489230882022c3ca87ab0236006c41d911f04d233343ae875f254a44b2045c02f01160362017c0130022003c6998087267a002c7c580271f1a0264054835d005e47ac10e90c28133003c0088013005e47ac41d895d260202644d9815f12c21b2c25b897c82bf00bc9bf4099a6a600be0098011001e02644b2800b1f16009c7c686ff1292248c017835703f63e3c5d5843b242a445a04cc0130022003c04c9032821f1e6c0af403985820c42013c00b1f160dcc06980a9222e0d2401391eb00063b3401c85f905fa18042fe810f048e004c008800f1292248c01790291b06253c46488fb036a0c7c2b681dd03fe058c22080e712d6162c8ea41b5804e47ac0018ecd007218040098011001e248c4a485fd021e034c054800b1f16445c1a4894f16de24444788d830bfe26cc2fc82fd10f617dc12380cd0ace05cc1ff840107320c646ff885d05ee206c3ac857d0d7a259201cd11701a602a40058f8b0072009c8f580031d9a043c1b980110026003c01f89491246021c41b89b326021fbc06c8f390ad233ec8159029044a3dbc8ea80130022003c40d8e2712ca171c220896a8073445c0da800b1f160dcc06980a90692043c1fe82e907fe063c01391eb0ad605940088013001e00fc4a48039124600bc0438329065637fc98080af0fde0364111894f06363d9c0f585190a3a361413d41b580163e2c1b980d301520d2401391eb00063b342b580110026003c087803f1292248c017808702d606d4194832b2602065c05787ef01b208941118f670c72146428e862923aa1b3c17e86fd0b1625aa0dac0d3074e02a2087c02723d6000c76684af01a602a40058f8b004e47ac88b8349021e475486483730006004c008800f05fa3b34491802f1dfe17e40da83f507e61a043438625167643dc13841b5804e47ac0018ecd01a602a40058f8b222e0d2408791d521920dcc17e85f90ad6004c008800f129200bc05b8582821f009c8f580110026003c08789b300063b342b880d30152002c7c58373007e25244918087222e0f6498087ef01b22e1c00d857d036a21ec17e856f246a189c34f826e836b009c8f58011001e004c5c3801b0afa034c054800b1f160d4c1b9803f010e1fbc06c91171292248c017881b10de25943ca8eff026a4e1ca378ddb0599043e01391eb0133000c6674027a506445c04c82fd00163e2c06980a910be0d241ed81b501b24c0412e82710ee2043c3ca8d651122184c013885d101a0e64866410f80260044007810e84bb02a41ed800b1f160d240098011001e252401787970dee046c195883b032e1b3c36885190ae6089446d41b581a6026417e859d036a022a0f7c0130022003c41e811b12c218945ac9350836b217c0098011001e1e543e8810f907a046c4b08625107625748dd9350813306d443180d30152002c7c581ef06920ca41929301001e0044009883b12ba09a4941884306e600fc04385f104e2026406c8b4f0d9a043c2ba8b5683df4c040078011002620ec4ae81b510c6002c42f80d3015209a4941879506e600fc04389c10dd60364013879704e21dc468d833b06d240ac0dc8401211a1a120dac0d304d2046e0548d3300260044043800f10d203ce1ed933c81a7002c7c580130022003c069834304ba2702069c25d214207bc0698399049d034e009800f00220d1c17e80d323d6046c1b9825d214207bc41e896112ba00fc04382a12602167c04c80f323aa03846ee40f38022003c009801b04ba42841a382fd01a647ac1f8824706e625244918087177a03cc238896b0c4a1bb438d8c1f0a8235c44b281b526da1fa47918b6c8b3f034c8f580130022003c41a89b3233a12de26c877d0c2e4b7468e42698c4a18c413491d485434c0406991eb0026003c008811b107a25844ae87950026004400788351366167c7fc92dc83df003c0088013007234cc043902b03de0dbc1cc831b063a07ac05f8277081204a212ec0130022003c9c241ef8022004c00784b7136640ac1b7811b12ba0d1c00580d323d600e40438c51107a25841c7839126160a845bd829f00ee206c5ad825d0a1e1c9c0f7855f27f9167e2f8801a896f034c9a942a1860a0adc13b411b81a620ec8f540d3868e0bf40088013001e00e404380031d9a034c376857d04e20c2c13f836f0b3d034e04380110026003c01f811b0542034c4b580031d9a0d1c17e859f1a66000c766834705fa002c7c580130022003c01c8c8506de04a42e380bf23aa17e487242a181a625ac699808717ae0d1c0d585cf2056004c008800f01a625ac699808717ae) (ReplayFast.packedGroup 6 0xeec4b94749901e102c40545499d7203c4001821314be3adc12e85490e9229d22a4c893257d09760788359147e3ae475b833b04ba000c1098a5f0a9229d41dd8be5029e055c53791bb16f62d6c310cdd108a649822a4c0f106763adc75c8359147e214412ecee914ce20dc53a85330426297c1dd825c8a6721f469a8e5b09031a84437425d97ca19544dd90ac81e33ae419d8eb706b2188444e888914ee20f452f8a3f03a219541db91b10772396c8e2833101e209740ad8a6f25fa4de4198800f145a33c212ec39703ce0b84120889b24c2003c8f2848109a6152412e85330a123a5232ac4151a1e1952310ca3f03a2188420e8419057e19568e383308c4328fc0e886550f6e29d4413807500e21884428c0030e91209e3db8a7525fa20dc53347b7904e36a23a4c83514ed19560e887490f6e1954404ce5b001d19560e8854f0d56192432a91548f6f07443a487b7001e153c35585290a6209e43c38808904f0f047a648098e9e29ba3dbc1d104f2186c2aa90310d551d26181841c8e6b0c5c2b646c190e24fcc360473383a21cbe2e686ae835f1a040d7867c8d8f225442e46c18caa003a250cce319a63634007444f8942113a34bc6550d2d1a86298856e8d2f195c007468f8a5a17c60d3800e8ba31ebc3d8800e8b9f438c7d645cb8dea23247ab907682df0d3c67240c18b6a03343af856d019a0d6400686b501820c8c0b790768b83067c19c45bd8dde1e642d9d3c10fc1169e457843916dd167e3df8e4689ff1d443ab84ff09c516762ba857b0c4e39a22c5c3630665160e179870704a515f62fc8af48a3f1bbc9c345158cca003a257c77115d911c60158b9f007d0e5614d8394873f22744a2438789060dce2c4864f06d7163c4b6858886bf16f45708a570b4e2b3a160c35f18f1098e007823f279909768f2874f0496134c007417d8b8205f20e1d1f714ae16cc567408d811a2ba2093c1a7229d04363df80b38f82003a048c0770c3e0c14a1d408f8b26163423e85d8811b1c0c5774069912a072420c403f811a0244047800e807b02cc3b88b2d1cf602cc01f803d165601a439087ab0616204c29a877323621dc45968bf7160620dc57a814f27c22cb441b8af5070e2cb441b8af50bea1894921867c80d302cc5fb8771165a1d6401e87ab05fa2a445958abf069220dc57a814f007e1c840e18813024e3b040868233072201a40f74127965a20dc57a814f024e2afa0e1c0b317ee1dc45968759007a2afc41b8af5029e1c84180810d024f0eac1c3884a821b1eac3b88b2d17ee1dcc3ac874b021a137c270814f001e06cc2fb85ef1d26306432e8e7e821b443c78c40b38f561c8401f80b3165a0bf45488b2b226e2afc1a4880b007a2c0c3eb8a3b13f61d3c7608f6b1f264dec36040b38f561c8401f880d06020c1c40587510e9e13e428f8077001e4094370837d221e46b471492aa807f1c843d580b30ee21d443a78955204a1b84093822f085a00fc007810d00ea0df40a88d38821b1c8405987710f561d443a790250dc208bc4aa8127001e043410882fd15222cac4498abf069201dc5ac8d9515510436216803f00e601c40a2910f06fa348c1c840b3965a00f445181c30ede1c8417e87ab1656255481286e1045e043441b8af504c60974a1680b284c72c3c569883715ea003c13191fd21aa17dc88f426380b249aa086c7210f56409410882fd15222cac138810c83871c8418580fd007a0bf454887ab1656203c16082110dc214842ac810d81de3dac52d810d15c903f63d58773101e13e43a7403d8e421eac5958373007a03f43b98555101d03f65958373112200f4390895501fa1dd428a88910e4200f44aa80fd0eea2fdc3d586e10386003c9bc915483870dac8aa8143829217ca07ec7ab101e1a5c347854f001e2e6c428403d85fa2a4444e88910e4220244008307060200f434986a101fa01dc0e181cd001e296c6218ae50b52038463340fd86021c843d590250dc2098c3a784fb09ae049c262800f090e067c2c6403d86020c1c3d5847100ee00f4711800e807b1eac39086e3012a0c1c3d58471249e2bd403b830105d20bf45488abf06922cb4390822f04c60e7c3a78aa909fa13ec26b803d02a21b8407e85950d4e1314793848681fb00f404a84af01fa02f405f8142895f11645728487098a173482c857a88e30c1c39087ab00e612bc238874e895f0c040078e3700e61c84428437385fa2a4439087ab16560dcc174830b060e0c0455f8349096e01dc257800f0a9e202c3b88b2d073e2aa428a857d0b821aaa2bec1cd23b2500c1c844af8f561c8425786e28a2b4bf48aa44b78ee6155440544af85fa0dcc1858301060e1c843d5822f04c2098c25787711b521d443a7880b10ba0df427c91ac895f2cac5488abf0692084459684af0eb22fdc40181c3096e06cc57285f71e4e1aaa25bca910d820cb405f80d701c204a452d44af8f561d3c40584f908e10dce1b98b2a88e30dac78c43738e421eac409880d0eb2155c3b78b0f18e62b4a1b5d0e3221d0d1e0e885cd19090bf611a82c18e424092159c5ff15e90a863db87b5001d09e644a8b7d083109c623d8e9884df13bc67542698af215d4075808108dd097604b93cd0b821c8411f42379112428a0f7cd0104f1076615a830e836b1734025836a82bf20f441f8135957e000c557411b8096)))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc2d9410f8eee06048aa87770ede2c9459486f70b2a2af40c08af3146e27dc4d88ea902ba1d6408785bf0b8e2c0432288a914b22e8c66c86870c4a18b4314853f10da30fc6f9410f8eee1dbc5928b290dee165455e818115e628dc4fb89b11d5205743ac8ad11fbe043c43a86250ca22c043228d04821f1e543e287c30fc21f8c0078539030e30fa06dc76f0eee2064594804707e215c45928b1703022bcc51b89f71d5205743ac80db160219142d69155021e0b446b486250d02063449342d18b5a1bdc2b483f1146e27dc3f087e30a760b441c28681031a33ec4ec43858fc60b443f0853b0c5a23545db865e821f1ddc0c086451d52043c0e589a2821f1ddc0c08af316522c043b78ea919f616b42b580bf07e22c9437b89f702ba1d6452c810f15a2345c2a08c9b0a3a18b46c38686821f171c7818a8f1b06035c5bf8c8514e9036e3bb80470302036a06fc5fd09da15a206dd03d22a9011e087877715c62064594804714b216a40c08af30ede2c9458b86f71d521d6441d8b2d176a036c547834d1caa0384312863d0af6037c55e8889070a1e544394385839e1bdc3ac87e10a6a1aac2fb928081bf296407089f702ba0cb43668bdc81b71ddc3b78b25162e0604579881916522b8c754804710762cb40878a590b521bdc4fb815d0eb22ed406d85790c4a18f4839882d1579036e3bb8ae3008e296406d80df01ae206459485a903022bcc58b8bb5021e19cc3b78b250dee28dc4fb8ea902ba1d6441d8b2d09361f843f184e918561b3c2b9838489d30b2c176869720e62af21c2cb47117623a44a0838489372c5c5da8673146e27dc3ca879b1ad221bc5a388bb0c4a1a5c44488e9128231bc55e83850df6483453a43858a8613a427785e1107e04fa087c77703022c040238a591e0a2bca023c77715c61dbc592881916522c5c0c0804717d2126c08783f1160228dc4fb89b10c8a0e12087c49b0eee2064594804725fe06045f48b010ede2bcc5718b25162e1bdc51b89f713623aa40ae8759157a20ec6588bb521be27a42349135021d24961ca803e821f2c045798cb108d22ed451b89f70c8a043c5ee449b8eee2064594804725fe06045f48b010ede04245798ae3164a1ac454789fd157a19142b48d1718c63d1c222849b21be3e149d08f89124927f63bb88191652011c0c089fc9813025c049856f220527f61b292ff16022b8c5798ed521bd011e3bb818115e62064594876f1d52011c41d8b2d0d1722243454927907e375a345ccd30d81011e0e6815d0eb22af4339810915c62c9458b86f7146e27dc4d886b11e262ed441d8b2d008e2a3c4fe8cd713a24cc42ba80d70b9a11a45a08a7511ae1bec3cd90dd0a861a2c49f81950316249a5a0c04b1681249e5b782f1190d1a2e66b8b470d16249c7c2856d0ad617f422249fd976a1bdc4fb86250c7a20b66b48bdc808f2b8c7898b170dee2ed43398109146e27dc4d8834917e22f743cd88d511a2230447781bd008e20b45da80e70ae627f400286d3064e17741ff840105563d9a023c349162e1bdc789810915c628dc4d88cd713a24cc42ba80d7008e173422c869f19c229d4025902d025610c47ff4bf18c7a2fbe0748cd697d32bcc580862715c52f8e5578cad14952f2e41e8a98978b073c802499993322cb2173c29905cd2ea605f80d7025d2e8e5808abd037229625cfd34326c615e463780e1148d22064408b9d90e221bc3e286968df71bec6754b9b8f2e2e5a4cbc9971605173e3088b8e89134bf42e7418180061ddc00492fa829b053401f40bd8b1a164c2df8488801320640048ea9029e1dec05e92fd0c9a192400782991b9e17ca05ec0bd00061ddc75487590286053c5f74143906a212c4cb88b0817b1ddc3b780091d522c945808b290c4a053c9de814317ce522c57185f70302335c97c8d1701ae10c456880bd262d050e0a790a7001e38a40c183970e96050a004cea9029e1dec5cd800907292e6e754814f17a21ddc9e3803e973317d40bb815700ee133c01f4b8f801e1efc0534b758b5a15aa05dd0f117ca0eec2598417083238b40ec82b500ee0ccc50e80bb007e0a7c856877d2842114a1b6c5710ce6189c1b6926e87cf0f9c70a886896cb24b42374b57964a20dc8a8836d80062bba188c36d0b923be459f8e6723fa161c6d84039850209f44b882dd062200e403a8755221e1cfa5a7c1b70d092cee6a78a4106a229ea435ca8310d629fa4fcc4830dc127064e080032659270640b87cf9d1a2c7a189c87110de14c418987cf23060b8c1c78397077e02ec0ad49bb8d122c8224ac79f26d900be24a8f010ad200bc52749b386120ae479449a394b23c04580497395623c04522496d8f861f14007496b94a22bac7828af892cb08bc5de49638c362df24b0c303256925766cc800e9293069c8e1494580ea01c430f92ac92472afc451c9f914ed226e184933287cb0f945c94867812a024c3ea4851955e0f5454c4827817a00fa07dd0710d2e43da055c0ab14f100ee07d803a8c432a8441f8aec8a930b9416e880c86d714c41b544db910621ba20fc1d1113a107a12ec09309b503c60788a691d6e3ae419d8359147e3ba453285a104ba299c8e280d721bd09761ac8a3f1d6e0cec4dd80f10006084c52f825d0a92209c1c8814f10a21884537485197ee29ba413c0f1000629dc75c821314be) (ReplayFast.packedGroup 6 0x5a654d929f1d6a184c42f92b1103e0fc41ed88690f2a05a4448877110ba114c1cc8d9f0ea24a6c15c8077091205d40bf9443104e017c485416987b621a43ca83f1253e0d0c41d8835064a2a8c6af881b153a430c10887670dc6297c3938a95124e447a090c6b11d6a16840018aa9153a27a43818985141615d40908da50a2234f433e8f2326da05a45b788f11345048619280030b422a745548d7113d24bbc42189cd091e15d422c857901ce07cc94a8703130a282c4e58b4711aa2edc4fe842308d21aec54f8e37024244ec6a987c10dd127f623788af0f2e376a4e6c5db152a249c68b41f38eb2000c55485a1153a4a546b88703130a282c4e592ef139a2d6c084815d03e62a542a08d1720ea14e43f589d9121e30fa0f9c15d0b42000c5548d710e06261450589cb091e404466b900103e608ae69e822a83e71c0c46a8bb70d6e07cca3e49cd99aa290a090ca790b4235c44c289cb030e04842fb8b7b087e1a0415190e502ca3ef2090cfad14f2210c2b88673103e1f5c3b38a5f202211643938120934715e48ab80e10375249e553892712af205c5524927952a16c454e870508824a9435b8a9d0eba1d7c54a8a0b130a44b42d5854116de22fc54e87050882127c5d581fb01b60112492c30b0aae1cdc40a8e07179d242e9648a9691af194c07b8a008e731d7c0fe8b5e8933205c553943706f7000c73242bd8cba44ea069c37b153629e4553881b102e2a7455285ad057a034c52f8d531d7a405c1ab870b0d72261450591951df90d1600192b081a72a8c5538a9b102e2a942d6881b153a0d14554800310f22a642fc80d30ad603345218d8f152a1ce439b804b09322a5a069cd931a620d8c43887b90666069c0694345954e2a6c40b8aa5068a26f41a98a9311ae462454b4345954e2a6c551834506c6224c18588d7152e46241998417083a04041e181d491af0d8c76a8bd8868b2a9c54d824710362a744c28a0b1526235c54b834506d2290c8848d26868b2a9c40b8aa50b5a2f6406b863110362a7480b8a0b13962f6c54f86f1177e1e8c1a248d7902e2a9440d8a9d0e72110406d918914851ce65498247153626145058a951a4e290c308c3690b97171c08d42bd954e2a6c53c85cb057a2a6c2e58a5f102e2a9453c89bd06a62a4c3088aa91c1621f44388a250a65184640b8aa506a62a4c4de833b10362a7430880d701f21ce2308d1ef066a3de454f42bd954e206c54e8817154a16b480b8ebd14be1f5c4c28a0b139618440fe88b9122e242c0638f39063a1ff42fc83b518e62a641f88d27152a000c52192b115520af446b8a9f152e1e5c3188a389217282c553881b153a205c55287030b5a405c4c28ebd0c2207f464081f513962d9c83b856901b617e452188d906d2242c6da8a9e92171e5c6db946f0422312c54b4611954e206c54e8817154a1c0c4c28a0b13962d7c35d86690876241c4168b67001a184469b482d818e0c7a308caa710362a7440b8aa5216a2a541b48b5f0ebe2a8438187d7130a282c04383f1057a2a7c1108289220a078215ec04b06d21c9c30882bc8b97206c54e8817154a16b453c89851416272c0fd8357105a2aa480b88e912162a5c6728631018e09a64c3835703f61c0c85890b50d761d7c334843b0b962374496826892172a740fd87030fae23a452188d717562a52474c3571fa9235e07c85c71e92163c436c4590d5920b61ab8aa1130e29e44c28a0b1396000c54c87cd1536040c2fc90171e0a33242b48f3910422a5c2c88a9f0a3e172a410d0df0c4e02a40c58b5f01d6237433447cd90f62e723bdc69710e11de6a2087c3241d1d9e5538817154a091c40d8d53153a2d7c55382471036354c40b8aa506ae0c7c0638a0d0ece05ac54e8987130a282c4e5808b0ebe208410a90770d751d9e40d8d53111d169e35c86b703ea169a39eca850e062a2a249c5bf06e5051601d8145104d124624884930ad11ca643b886e8df72c042a08b24868b27349cd4219868a0862377d41927c501362cd804c8d9b1bbca0f431380060c4a32fc571173d17f6001890a8b671c0ca07425f8006097a2d7c3250e7916461928eac8ae716c47ef45398b6e307a276c59712ad13a62d7946887131eac73542d18dde0e220adc0032485052e0d393c4807f052c01f4145828a00fa0a8c151007d03fe07f803e81a3034401f415782ae00fa056c0ad007d005e00b815a802b00540ad410f949620dc52c40df8ece2aba06dc5b51921011e40c81810ef63aa43bc87770ede1d645928b29162e1bdc02380db021e037c2d685b50b622c0452c8ad105a213a446b42d185a2455424d87c50f862d72168c1cd0096194c07b8591025611d4068817f0f9a249439440df8eee206459480db162e011c0c08af30ede2c9437b875905a2037c3f084e9a5521e5427642d18eee206458b80db008e043c0c0915505a213a2276cd6910de194445444e98eee1dbc592881916522c5c37b875901b61f8c3ca80470ede1ddc25088a90937194443a42d18ede1ddc754815d03022af45929155146e27dc4d882d10f3230fc24d86251ad1126e3bb8abd03022bcc1c28b010ca235a2168c777136228dc754815d157a1dbc59282f100c625043ac818116521bdc8aa8af313ee1f841688c3f0d9e116424d8385160219442c4449b8c5a17742a184910ad10e162fc939e85a3)) (q (ReplayFast.packedGroup 6 0x19a40fe86bc81a7126455280d3152a16c402e881b153a11042b485a709122aa40018a990bf20d122d3c0d3152a1264552805d10362a740fe90b48913272c505898501a62a5424c8aa50b62122402e881b153a1c24220856901b615b406384ef108631cc41d89271df913be03084f709de169c78f91fe8b731c6c28744898d1a12640698a950882033c55285b10ad9107e1b2841e86d71eac812827306f90d36390830b226e203c44e8ec081a7034c1a68a9f0e3e2a8c3938a5f0e32126440e88430ece12221a6c49901a61b2c2878a9900ba00ac1a642bd90b22492090c8891c161b02069c2bd152e048454f8499154a261450589cb00ba00ac40d834d1536034c54e8a990b7201340018aa90c620f9a15ec121153e126455289851416272c0158a9b01a616e415e83f10c422a74378805d1086040c8cb8693010e405c46681eb1aa624641da929b063a171c51e836f009602fc06380b702660f142fb841308123fca15ec62102422a7c1b5802b01a60c943fd8a931536123c54e82bd0b8e290c24c8aa5130a282c5bf8d26857b12645528121153e0dac554802b01a62a4c54e86f1154220ec54c83250ff616e459c87950f2e2a8c02e87710ea242648148d8316fe275410880d714be07bc2c682db057917760e8889d01b1124e40e8dbf20710dae1b5865110e221ec5538003106e2a621b5c003153201741a6c0d31536126455289851416272c421881b153a040c1a186f10bf215a42b58f390886033c89783c5232e233483b8efd121a088c1109168824304841b5834d155248bc550436b980611f41b58b54869b048424980d3180611f437382e50422126455285c714860d340a68eb5065a2e3c06b8bd4892711f424945b989320d0c5524121805604820b4d0e50ad23ce483c412182d22aa42448a9709322a9454d85a10c62188454e8121154615d422c8f19029904865548a9b09322a9454b8631024105a624485dd152e05a454d85b9154105a6444823702d11a3654e8621903601722eeca97064a12645528a93069205340158a9b0b722aa43fd90c30c621a7443445b989322a9400187bd15321b842b1c4592469122601580d288d3084486144558c6e519a1bdc7050a8216ac31890750aea519434288cf0f3e06c44688668868b00ac54d42b99d6a2aa20f9c1d106ca10720b4c697180a4fcc89d402b80ba00ac0a6c3450c410176553837b25f500ae485805d1d6a205c552802b10360ae454e81f3236500ae02e8eb50c26205c552814d152620ec4218a0b1396217440d8399153a0d4c436831d08aa2a5c323802b016d053602e8895029a2aa475a861326f221745be83c109b212249b0913a829b2254234405d90861dc43bf8b5b0efa36a402e8895039e205c552814d14f20d0c0b48aa908d34fcc3bc41699d6a20ec9bc886d152e191c833414d80ba205c552877f1b5222545ad81cf0eee2a743ac87cd15523ad49bc8489216244ec8c78a5e80bb255c549805d0f9a2aa475a8777153a11541a9814d19f62a5c8218a4280bb29e440b8aa506861ddc54e87710ce61d645ad815d0d1a05a443d805c82d32a8c54986b716be29e450589cb15521fec0b48edd0ed2065c446846880bb1d643bb8a9d102e2a943468a7906861dc45518a930d6e2d7c5ad815d1086282c4e581fd00ba2aa484d8bf3153e2a5c2de8f7d08d3110c7d5405d9546261450589cb0ce620ec0b486250056017222ac9a308d216e454b856308aa3ad42ee44558006191c22a8aa893471a3448745b98d1a210c4c28a0b0ce611a454b85b90b6242d495286b7056244b441d85dda1922aa22dcc469152e17dc54a80db148616e444a887b15262aa40f9802b08a916e62df90c915523ad43238fe917f217bc0e68d4088d31a3442189851416272c339859b0b724a942b686bb0d6e0ac48968c811076177455485751f0a21ec0fa8b6708d2426c54f45b98bee110454a89a306ae0d0c1a989bd14be29e454985cd03a222541a386a90d5e463c0d3854b0b71268e421886d1076242e3e68aa890db2a9c2cd82f9130a282c3398a9900064ac440d8a9d0d1a1a4c0a6912d03fa42f435d414d8b36000c958861310362a743468aa905f2282c4e590e51e7215a405b816307321ae43ac885d03e646cc0a64693921e3aea346c6ed0e061bc43848aa3153e2a54448877118710be606782f888ab20f494f881b153a11542df85c3152a290c22080da88ab217c9588eb523664a7c30985ef08aa35040b886a9109a053222acbf91d6900ae1f88eb510be4ac494f86130056207c41e85950b6a4fe42cd8a43152e3f4c82191b3153e143c53c87fb10362dfc22a8a5f00961314260855710d90ae641e8eb5253e205c552889511222a4c551835310362a7438181f3029a16542da93f90b36290c54b8fd320862a7c53c82698f2e2ce20a6d29f1d6a184c41e8817154a217c958889515260d4c40d8a9d03e617bc4488aa31dfe1ce4381937908a619cc4c28a0b139620ec41a805d0eba1ff4334912d018e033488f856920ee290c54a81db0b9a053480693930b1a01dc89d8a97051a0b2c3a887950f82177c54f93d311a107ce41e929f112a2a4c1a9889115463bfc39c87030ce6261450589cb10763ad441a86250d26191c3468169152e29e42cd8cd700ba035c3ae87fd225a3e14066911f148609a454a8b4114bd) (ReplayFast.packedGroup 6 0x110481047178dda1c743918817145e284c51b875b08823c7a38ac7951ff50fee050809f079e0fea34dc10123c9188e3118715145e1c5c51986ed014202741ab82590422262c7fd46238e32284c38b86ed08b228cc2d885fd813a028c24e45cb97461c0c593425f8d361a020c0c8431cf649948aa862313e206042e5911d0bfa097c97e4181983a210c8aa9265030220724f8cc4922a9097e1db825e932f1384229932325f9188e421915524ca39ec60e8b2b1606050c4cb85ad1896313c2b484310ad602fc60e8143165645546298b0f1746172c88e83890bfa2c643118b910f2a1744367815513e2069c62cc45913ea209a2e5c4d9236201dc2e58e2f1c92097a629c5af0b7217f2627c84324ca39ec8aa807312f9312e60e8b2b136a27ec51d875903022c3c5d186b913c20abc0fa86089893053c1dc839098730c1403b45fda23a17f2618d191163107ce185889d03e52f564428bd498531cb489b4bd5a7e617445ccccd30d392d463909136934f1dbc25849778686281a446cc75144d208600189da8c2b1114772846e8c1316b479c8569202e41da2d7c8191036000c5958b2d0bee16bc0a18e7b24ca43bc9b891eb02aa27c49de86250bc61ddc0ad85e915ca49ac2b59011086202fc22c842f104d16be001881b25f6000c590861525fa37542f390548767307453b83571655066e9b890ef001e38a44f841678a7618a433e413b96562c9c3818b0316be1adc09d8607147627ec4d3413b964e2cac38186b708862cac59387030d6e10c45af8143108603241f88b03147626d44fd81fb03ea07f453b8b9f190223245b785350a8214ec49688c115a6012421d912f02c615ac2fc86750cf6059c572846d02762c64393847d097e012c52d8359023104ee47e80b90da6234446c822702764904071819a82cf15d42bc80e508de02e479e414396562c9c5818b2d0b66050a0a5c3b30c12212a0a1c14b02862c8459380c916062cac4cb8b0f104216bc59687630ec22c0c5958997136a28ec4108a5b02ce16b41f8856b017e1a8c3408a1115ca06ac76185c71e0606346c18a90904316b463545af8c4a2cb43ac8a5b27d616bc8aa85cb001e137c7d49323223a2e622e5d3610b7313644be45af8c4a0e0c4f88eb082cf16b480b414b82862c9c0648b2d0ec61d844cb8b0316562b4c2a085b71a2e1a1c0c783f1147626d42b58165117223d406681ba82872c3c59680c916562c9c5818a3b136a27ec0a189970b5a052c569870f0a82345c4f087eb05562f54446868705a6063c0b38f7482972cb441b884b15ea39ec9328399030243f47808a5b0296003c4bb84df16a217d488e81568297052c0e28155086738a40d44143932e10c45958b030b5a15a2064c0c90866050a2bec5ad160510ce21980c9164e2cb43ad8b0f0eb22b4c55f8b2b160645542be85b90d9210c4032457d8e32143a219c0c9165a2afc593857d161e16bc3ac876116562cb421985b983d63292219cb2b160616dc596915506a628ec4da89fb132e01946528eff1e7210c421986c903ee16e453b45af8192050e5968abf10722aa41d581428afb2cac0648b27091e2cb435880590eb61c3c35b43858c5a0e12064c0c916562c0c96d938115522afc1cd8b2b21d6296c18e80c71e2a2afc5548b2b1e623cb464485ad048e0e6c5938a3b136a27ec381873903ea058c2b486031e1e320447f8b670b962c642d783690af9172e9ce8a3d0d9e119c79d45af848e2afc3658db50afb2a442d789330451032642188a716562c0c064881b0b5a15a45818b2b157e4e0477f8b0f0b5a3ce451d89fb02c60c6c1cc8b2b27022c0c5938b0f0e7216b479c8703070228ec4da89fb223e1a4c2b48cfb0ad6405c05b8ad3225e296c5538c8120ee29dc46c85db0afa0c941b485cb104115f6548838f050627544b881e10422088c6808727163103262fb857d185221740648b20985346b46148b20954f07ec3888357154e022646688c91232230404483b490433ce457a8a3b136a20845724c2989b21df430b9308984f03e419c823d183e003a4aed1cd12b9307e2e1865289c70064271428d8f621d44146924e983b3b1c421852a97b72ddc1ca452b97b639ea271c7510eaa14ac2714c199d3e1f4a607c817180b2f6c97d4bf9812e024c3384bdb83ae45525eacb2719362c0a412c86f1bc6029c412903110e9242e0eb890a976f1eac3a84ba38d62207c75086f1007a2c625cfc7e10fd60aa41698b6c826b189c3188134973b1c9c6034295a77a3a4c14a815501651be637c8c2a96bb118c5554b5586ee38ec4074b398b76189c86f810b01512a9e3af8b5e9537303c2e3847d19261c6407b85890a6247d24fec87b13f9297e2ff8aec947b1e6c9cb4a298bfe2a02440c881138128360668a4a93fb21c48518696939b1c9460346538ca628a2452c6d305ae1b3a331c5c70096229467e81c51df23aac00745158cc614524dec89d0616268e2ab8f6892af270458e4927910a364c34e49258e12127a3fcc1c9113a1fe42aa81f88a9b1534007490b90721262436c64f0ca6003a3bcc721046a1b92138c7b504e11dde32e8659001d1d9e4068e3d0fa91c161b48c768d83163c2c480f702f91af67678dc48d3b1a5c439468d910e2f8200bc0170346005200bd3930346005a310c4850b11169e0e4841a89130c1c7b443459902))) (q (q (ReplayFast.packedGroup 6 0x206c51b90110c7620e450d8a63141528c64f8819b14061c64513872714561f045c749f18336280c38c9207144d27b602a807d00ae01ec02980790336280c38c8a270e4e223681284b08b4f071c35743678e6e155c6c8869706ce26f418587b9001e07242d390af0d551c664468a0f0e32287c38ac2171132027c05185ad0e29085e08b8a0707b6085a38cca0f0e32253608b8a07069e028404f840107b6252651d8749910a364c3bd4719941e0d3c51787190e920b1451b47498dee045c50380a10146085c1ed8a3b10f61d2238cca2f0dee283c08b8a070142028c10b83db14761fa43ca871910e92236050809f0146223451786f70fd21e543cb8a3b113221bc43a887d111217ee3128a37143e17ec34148b793fe16d489c488d8336280c31189ff0b6a27fc1a7809d013e44e2311c30b0c451c66312894c857b0af44de4217869e085a311c36f1461096605080a30dfa188a107c03f00ed046e08b8a07069e027404f820e822f0d3c12c81170336280c04e809f06620ce41b48662822f045c38c8a2e822f01e403d805500fa014c02b819b140608d44e28211022e283c1a78259058a28dc08d881f10360aec922879514561c5c249c7370aae124a38cc07900f6015403e805300ae066c5018235138a045c507834f04b20b1451b811b0dee22dc38c46ff81f2307c7ed864f1ebe003a08dc1170336280c50f86ff0b2a16ec2db85a113fe284c50b836902351bfe1a7819b1406027404f8ed1111a285c8c489488cc7035c6854117822e096633f819b1406462437f411784b228ec08b8a1f069e27b43318a2e93db066c501809d013e07cc4a4d13913fd096608b8a1f0336048450141178b5a0d3c04e809f0146252406b811713fe03e450b90df04b222624a4c19b0b16280a492ced1111b189c3188898901b0274051844112491bfe2da89fe869f1bfc1a78949146d198e44688b6869f198c517834f143e0d0c503888d0b5a203445b889892930d3c50f819b14060d641a189ff140e27b476885a12312285a45bc8b71ff5198e1a78a1f06b227fc1a18a07129228dc33189ed80fa01ec03c805700a6028c02a86251a6a28ec3188a1701f23be440d85930b8e0aec22c8d7b142525264a48977906a28ea331ced10336280c2db86630e6e284a331c19b140616842db8a170cc6284a4a4c85f124320dc44c480d8bf63e721a7c977069e0d644ff434f869e066c5018353141e07444068a2f111a3fec3ca88b7147622248c7869c916f1e540cd8a03013a028c3cb8a27046a1bac60384590e4e1274509488d8336280c37b888c901b0d4c507819b0bba280a3f2c19b14061bb438d8e1c8e3328ec3e68a2a8e2f284c3848718869f0d3c37fc353141d19fe2cd8a16869f0d3c2d88a12869f25dc2cd8a170336280c2da89ff00963fc212cc6310d09066e1a78a3306ae066a105c8391415066e0cd8fed069e1f94519419b80f201ec02a807d00a6015c0cd89c5069e28cc37f8259146e082c507835d10360aec0fd8f428417096451b8a3b1132082c50f85f9069e28cc2d6809f014619fc227c6251a69082e12c8a37041628bc07d8a3a84b3082c5178a3b00f201ec02a807d00a6015c0cd89c5069e28cc37f80a1013a0d5c2278259140e084419c82c5141e221c4a48870841728ec03c807b00aa01f40298057033627141a78a330dfe02840518717146e082c41c8211043a282c5158a070fd21fac19c87950eb21d443a78875053214a42f847e580f201ec02a807d00a6015c0cd89c50dfe3d0c0fd8f3e8e2f28ec03c807b00aa01f40298057033627141a78a330dfe02840518717141e21f43a4cb490fd11c5e421834f14660d7403c807b00aa01f402980570336271437f80a1013e028c7a181fb19d6113c5c4840107361db41f7892112a51c562fc8686869f0d3c383c817146d188e3cb87e8869f0d3c8098a2e869f01e403d805500fa014c02b819b138a091c1a78a0f10320aec37a862314264f9c4ff835519f1188e03c807b00aa01f402980570336408c4e2444f80f201ec02a807d00a6015c0cd89c50142027419f88b6869f0d3c162c3ab1711066e03e807b00f2015c0298055033612c212ac5f710b909462d686051f39083e070811683371c5c51b80a100fa01ec03c805700a6028c02a819b145e083c80a82ba841f066c5178623103228cc388820b04221c54371420b814202741ab900e8337082c38b8623048e1eac12a8251041e288c3b786c920ca3c641bb874f168a079c27d844f221e203c5aa819b06120a72128c2550416188c123807d00f601e402b805300aa09443d5876f0d923c645a2844f0e922d5212ac05500ae01e403d807d00a627c4128c2bb041f083c10881fb014202741288255069e0d5c1aa870d141e28cc4ff93e71425083e31190248417091c03e807b00f2015c029805513da203415d820b041e078c1628707176e28ba383c717146e188c05080a30eb61c1c37187950fc9203612389ed101a28bc4f8c76f176d20360f5880d103228ca406c3570e223d0a38bcf3f0e2e1c7640b8a328e2f1c5c51787070d62505a38bc623048e205c519870b04e6224c507835d0c46028404e825904224092139c7ab0ee21d443a7880d101609cc16d84f9061a2df403b885d02ee0e441b5462380fa01ec03c805700a60154376862305761c5ca0b8a328e33) (ReplayFast.packedGroup 6 0x4534449877100a2066c087885d16f618643f9828d022e178c184800f188a38bc623806e80a3224c3b880a10f561d3c028885d09fa054c71b8b7b0c26156480e41538ee21eac3a7889300a2217427e881701420d34539875102a6443c3758c6103ce0b8452b823f1cb63e2c26e93ef2389014605087ab0ee21d3c1a68051102e29cc3a8815311260eec5be83c107860df426b84d309f220443758303080a10246308487053a003c52b8bed01ee04a20cdc81711261dc4087885d0236143c30b8b7b0c26226a08dc817131e453208bc893102e143c7c18b7a81431eac050410f902e2df41dd8aa5021e20fc783410f8c2e4b7206ac737226d0286449871f0ee244dc139409f9b2e1484409409d8072303a03ec86b12fd00e606a8725000622043de84db0dc21b8c22c822f00fa1ca404e8375013e028440c810f0072275489f8750821f000c4408e651dc62b8c07ecbe90ae9028604e87250f7a0dd404f872901aa136c03e88810006206405080fd15a22b8c5808af30df6358207ecee3000603f441b8ad481fb1ef437080a388b232542ba40a18072275460b409f90fe21ba04ec8810e4a1ef44e686e108b2035403e87290006043c04e8ae316022fa44ee8a8e813b20dc8258ad51496168c2ce407d8f7a01ee28a887480f314549164039809600e2024c60b1d75007e029801f1dee012202bc053003e00c446940558bf2363a029c0551fda014c38e405580a628cc490870680a7028c50f805500ae01e403d807d00a6046c15d80a10de2289c3848a13069e027404f8925142e11f42d68ed10c4a16242c985c70cc5028e02a805700f201ec03e805302360aec0508703145e1c24509819b1406028c51b80fd141e22741b3897681fb015402b807900f601f4029811b05760284381894d145d028e02a805700f201ec03e805302360aec050870914261c0c517855704b2066c50186f1144e08bc11986ed11220af450780fd10161dc43c38e2101460e3c02a805700f201ec03e805302360aec0508703145e22440cd8a030e12284c15e8a0f04b2084408b8a07069e365450540a3822e281c1a78399235a028a07ec05500ae01e403d807d00a6046c15d80a10e0628bc3788a270f5612c2051c3fb1415028602a805700f201ec03e805309620284517834f00aa015c03c807b00fa014c08d82bb04b2084408b8a0701462714922879501fa283c0e08a0b118e34c451d41c180aa015c03c807b00fa014c08d82bb04b2084405189c5248a1e5408b8e9319e2091207ec34f04b20844051811704d6281c6ca8b891bf6282a051c0a1145e027c05187ab01fa283c10b8a3b11321d2412885fb10e903f612c8211022e281c1a780fd1416231c3468a3a81fb066c5018721061603f478c87ab04b208bc1198275236201dc0fc8a1f124a285c4fc91dd007e0704777843283f322740e781f88143015402b807900f601f4029811b057602840518a630fd61e543ac875b145628dc1058a2704a228ec431834f022e281c61e825884a309640cd8a0304660964437887510f6486c4f88a1e8417015402b807900f601f4029811b0576298c3ca8259022e1b2c162411b84b2045c03e807b00f2015c0298055041628bc08d8251138a1bdc5158ffb0f2a0b16135875084a309641088117140e0d3c0cd8a03046608bc1288a13065a035c16285950b6e169450f8a171e4e1632162c20b145e0944509870f0336280c7fd87950e3637942fe4251869e027404f88b7022e281c0cd8a0304b208441a78a9b142e249450f832d01ae0d1c50782c513d9046e1058a2f04b2084408b8a07069e066c50180a101461d641288a27046615243878a130cfe1f9c196879501ae324c50b89250236287c4ff8347141e085c1628a3b146e1a5c870467f841628bc2a4870f1426094451385b513fe2a6c33f45498eb2082c51780a101461faa128c759041628bc05080a30dee1faa105c20b0336280c39682590422045c503834f013a027c4a68a0f061622746058251118e282c8d8943b116d094644c881b106e28da105ca1f04161c54507420b943e082c4498251146d082e03e807b00f2015c0298055134e287c0cd8a030616206c51b86df124a285c39682591c7a44dc2a48815266628b4105921b12ed082e6238c452362082a36fc925142e066c501872d04b2084408b8a07069e1e0c7088549102a154c2808a130d9216dc1018ed1048a189436f8d7e8dcf153c71f86a484b3096438c8a130336280c04e807d00f601e402b8053014601542d8880d14461c6c8f98459093a1c3c44642598e32284c2d8807900f6015403e805300ae271450d8a1f04b228bc4a488350e2e3cfc51b449b9c3621a212cc71914261bf43738a171436287c7fd82590f2a126c51d46e78e32284c2d285710336280c04e807d00f601e402b8053014601543f282bb0e12387424e84590dce1c84517898b14c51f9638c8a130b4a15c404e807d00f601e402b8053014601543f28a31093a1bf43878a27111b22345174a318336280c22c846323e6289a50dc719142616dc38b8a230146027c343860513db206c51b47178e2e1c664f68a1f0e32289c0cd8a03177a27c650b89258b4224924f6c07d00f601e402b805300aa12c44f68a2f13e21e545318a231462066c5018719144e1c9c3de8a3b177a1b9c50b84591435298e3818ffa9437)) (q (ReplayFast.packedGroup 6 0xdc4533881915d2136c3de8a2115d520361d288811086191455787f315de206451a8ae88fe72bb41d2887f170914ae3ce82c486e3205c1b8852b0c891f9e84d8aec86e31fcc573881915d20dc452587e71be2363c56147e7901a2bbc43f83a5983a1f9c1d2480d8fce2bcc40c8ae90eb620d460e88831a3d1fce40b852b9102207a1d2c83515e50dc6084881715e61fcc4068399074a12641b888810a550dc61b8881f110649e420c481f8a562bca406c81715e61fcc1b88c6506822a0440b89c122aa220444184db20fe128481886a08fe704245f147e7903e3c1a3f2c097012615ba3d9c29d1202089a095c1c71d3604aa363cb7d0d8d1e0e34b887486db0db456f403980722c7a197c32f104d1cb670a86bc84db2b4458085b70bb62b8c5f49331246a1ecc22c826c823f047c58f4729851a400a392c36318491c769698b1c8e332cac587924516311c5e3858a6e8e2b1e6c99442c382ae17ca15bc2b705860e3a389caff15c24e34313800315e10cfe75b8a73067e2a32386cddb07f61b3a383caeb18de2b0a37ac2db042d1826146821680a72e5c58840318062014c30446f380a63b0a377c053154d0226029808889df00c402984ee8dbf014c5cf434580a60d120b4c053006205a236dc03100a628f21bdc05300620dea366c03100a630ca060c03100a60302334c0530cd11b060188053282906be01881ae83ef014c01881f6810f014c04346bd80a600c465b469f8062014c83b44118062014c208445180a600c4228408b80a6022a33fc0530d3d0b3601880530599196e018865a8ce300c4029894a8433014c0188218816f014c01880b68cc7014c01888ce809b00c4029804c820f00c402981068bfb00c45ee45fb80a64942102c0530409178e02986cc8b9f014c37740078062001a2e4c05316d9171602980312819168e0298efc8b3b014c90b457f8062014c51c45778062014c61f455980a600c489744c78062014c263454980a644b21e2c05300620f1229bc0531a4d1486029940689bb014c01888da8953014c0188faa894f014c8c344878062014c50a40298062014c01441638062014c0b1443380a600c4a0e442980621b6a202c053113d0fee0298a0486eb014c78743678062014c79d4355806227621a7c0311f790d3601880531f210c4601888ae860700c445942db80622d9a162c03100a62d1a14ec03100a62352146c05300622342139c03100a622ea12cc03100a6232a042c03100a6021212bc0531171094602988cc80c7014c031423380a62322117c05316dd085e0298c80841700c40298dd683f3014c5b941d980a62d2a0e0c5d11cd504d65588135155904ee2988670823f1eb45cc411b82762c3a079c7270b9d02ce2cf80b280bb046c02e409da3961baa03cc2db03b1010e2cd8ade806f17e45ba40359112194435440338e1e326a018c04313e6094401a89e70066270c10581d713a600c44f1811f00f100c602189f30b6200c401b809c80f3271c0798043068627ca019c033137e07e40e0403380f2010c4f9871313a61c444f7803513ce00cc01b839d16c1082e0218b6313e507e6021835713e501e602189f306ae01e44fd822f04ad070602189f3006200cc2da901880f301e44e181c113ae010c4f9803513ce0d5c2c880f280f301e44ef800313b617e402189f30382275c01a89e719f626fc38289c7068603ca03cc1c113ae010c4f9803513ce00c401b86511fa6274c2d880790dda1c6c7b689e280f307044eb803513ce19447e989d3008627cc03c89bf06b207e203cc5c3112e01e20fcc04313e616c40fc41d78e4e11f42e386c08383010c105409d8e123db2021c033006e010c4eb81c113be165c04e41c18086275c44089fb006600dc2bf863b13b6075c41e89ca813b15dc5ec8217104227ea021c03513ce010c04e89c08087270c01a89e71276274c40c89e30e1a010c4df835504ad010e01a89e7038224ec4e9881913c60c442e489c70086270c19f870d04ad010e39292e0806b08cc01a804313ae506412c89e30de61bd44e989c317a637c42e28dc1167603ca12cc819046727cc02189d7046627ec01a84a113d509464df85b506b207e60188033203100d612889fb0006276c0e089f3006a00dc6cd89e3103607e2128c1c113e608cea0c86f113c608be40d8232838308bc0e089fa846720d44fb422f800621dc4ed81f9906e27da021c04313b600cc01b81f913e615fc10bc63b0c4e307444089de8087010c105c9f303f300cc01b915a80871b2c02141c1906a205c4fb419b8b3629fa0a9c5f915ad046e7328b42822f166c2d88ac0821f20dc3678aea81430e3c1498391028e01dc0378e2910e202844278dd102a2051c5ad874f10e221ec43b87ad0f2a06740d18d6d0006024c04a881b166a37bc087850d085e157c22c84a7095204ac367896a821f2cd42738421000610c4214844723922e3435e856d0ad24a94087920b15f1043e029802116c6464400d86bb056207745b440a187220e3c0378dd102a2051c5ad874f1c5221c443d88770f5a0a4c03b81a30006024c04a8b2315e22bfc42780a10852111c8e48acf00222b82050caff0a1a10bc2af8c4708b22b845988cb080df0a6c1498151028e135c03b405191261dc4028819b021e2174050874f0eaa174408d8b7b022e38bc4d9806f0a6e311a050c817131e) (ReplayFast.packedGroup 6 0x2df413c8417039e30e2048c8950c3a36a430d83c10121234e44a885d0d56073c5ad48d196b62bb2465c61b0a0a2172464c88910dd0ad657482e906e22bc4577808d0fd61d643ad8aed15e621743a882b51b511f1e6d684af10b91e0e28e8af2846f222411b93f310de1f1c00742d38a821d6c7048cb305a60bd22f8c37115e20d64525834315020cec77485f08edb21b47ed45f195da0dc45788ad506b2292c1a18a8106ae299c1a98aaf0676210c8aa8e0b0666396c06b800f27ea474221cc0e707f50fde1ec82c487a31a5c45443cf98460ca2134c6f704d10e8e1b885ad15e10e2e1a687e90d9e14441624303a8de1b4436781dd07f60c447be8b8081630c945338a0d06d246246da8ad515d61e5c36893d301610a9e17182e5214e0e3c43f833883bf14c411a87c10be20ce20c4c87b0f9a21bc18988710f921a5a058c1dd0f6502661c083f10162214457a83cf150220e457983d107a60dc45788c8906a60e6c18e88c90fae26540a687cd15ce062404c8403193a0bcc533881b15d207d40ef86250a720c0c1538ac283bf35b40ef8aea86073f143c142a795ce0dc45788b330b76184452541df94ce2a041b88af1132a21d488191d10f2a003c36882110f66089c90085bd11fa0e8c334418986e22bc40a0c81b0119026605883f706e22bc41a9839b063a059441c8af307020fc44288af5029a1f3457383d107a6322446481411586062440d8098831320e4579838107e202c44288af5079e2a040a687cd15ce06e452581ab06e22bc41a9839b063a02fc1b487f30c2237ac2ca8ad501ae077c2bc414186e22bc44ca8cb30a820ac43f4879510ea189468b84f7042e094414689510a3635ec3b640b186e22bc4644883915e60d4c1cd831d1192253c1ff83fd05da3c440b2839b06e22bc44ca81f50e06232c153838b031202c40a088eb11da239c18182570cd210e435b48cb86e22bc43818995121a241c128866916e123264648aee8c5f20e4579434d8fd21f8c15884f1045d077e2b8862515320e6c1b88af106a62b9c5998eb11e5e18bc4658aef03be0f3c1e88a81069a21d43ca88d1080606e433b86791496434c82986f7011a299c5c58aea91a32a641e8837115e20d4c1cd8ae711962bbc797857116660bc41fb8dfd15de26541a788cf86ea1a1a0efc37115e20d4c1cd831d191209344a783fd05da021448681df0162442a0efc25911da0dc4578899502820d9c0ef838a919b075c57548cb9532232641c8af3107a2bd43dcc87910de1eb457645ff8f721a842f481a50bfd231e1b88af10e161bc453382fd15d509be421915484bf182c97c84f50365037e7e98ac280930fd412f402986e22bc43ad870315aa166c46380491086037c1378db30ad615a435c879522aa10ec01488750c4a3e1206fc37115e21d6c3818ad507560dc4578859b10961ae41a980de918f183486c91229187000c45dc68b15d922de58c800315d521265748003161d2106074832b0333066466b44cb89962102417c299001d1f7604292268f070d3c3424481890221c22ffd1e9135e0ce227fca67000629da26dc5ff132a182c11742b387b20a5c1ff42a98fb6063436d40df94ce183430588430c8a0dc457888451d1a4554159851d141a2d5c26d888901be212415486f709fe0232154c8430c1618344228e8d22aa191428e8b5706e22bc41598a0d09b6222406f88490ace43ac53386b715d20aa427fd249105e1e0a154c60d0c1618144ca8715116e1e643ee82a9193a063427f47dd932a182c30688b70f322ba40f58a67045e08cc45f892f058a23ec02281ff000a260c369818d05d21f7424f8ac308da1cc40258f7d05020da4514418d87fa063420148b798d21b4411981dd118521261b88af1132a1e543de87c50f86492400786f70d9e061c3f087e30a2215da26dc8430c8a14745ab91551d1a21142fb84db0f2a1ef43e287c324921a5c00786f7038e30b43f0451d9086455474688850f5a136a1d7c37127ba2bc2159c849063909be776835d05e60acc388826f108a3332159c3af272909be388835d04de0bcc5dd82b3031a0eac201426f8ec209ba159c2d906ba0bcc38886050bfe0acc042825904e60a3448f88f5128220e410b8763075a33ac41a84030a861af41f781bd043a22da159c8430c8a14743cc879d0a364924159901114be35b43288ad4878f08bc1e348b9837a100a01ac5c303a200d245bc3611e4922ce5288611159122be3e28514913f189c054489b86de390244cc6f122e61da435c44e38536374436284e2815f02bc19547bb80ea1eea44bc7511c762042446c1c701ea04c2096c1ab025922066c9851510e120ae8ed8514904b21c4818848082c302c40b0813e90333e3c2b2816e8e4705441c8422d845a34ba27fc4ff037900e601c8c0489ff096447a447b8a86018c4a04039905600e440c8723163e1ef441281e980061ef437186e108f611dc27f82e103d11c8e40c8723105520665688881160216ac0018645103225e2441c67908050db61b68afc90ff05d400b4877921620dc1b846f5818e033c37a409f86161c8404f86e0904335ec3ec8c72903f2ae41a48a8a8747292c54c835907451b3616a81950d990ae676282b888ff11fc6de452586de1492406c25112251fce1b48e3289b721bc8aa43a58db6414a1b8cebf15da0e9440687f315de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c0a0816502162bcc1b88af101222abc07d8ad50b361f5c33989950f0a0f741ef8851103646b4574808d09ce02c412a829d054e02dc8724255a54a033c35a831e81630dc45788091155e03ec56a859b132a02c20a0c10b15e60dc45788091155e03ec56a859b0fae002c4ca814110ba21c43ac8af50f0a0f741ef881b15d20234058c22b051a1ae40fd80b104a905060858af3001605020b2c10b15e6002c0b281419b5221c40488af5028221420b2cad506e22bc40488aaf01f6059497c83f30732042c579859b0fae002c339885d0eb221c457a83dd07be206c574808d0882110c11587290fd505960058165083f21c457a41658732042c57985f710ba1d640488aaf07e60dc45788ad501f6166c86c87d70ce626541ee83df10362ba4046822b0fd60a3486e82a70689042e421800b10e2455207dc16501220dc4577810b1502002c557867315e2265457980fb15ea0b7c344881b15d23bfc46383c115aa3f6c5258a0d0b6a33ec7ac86930a910f0677f859b0d260a7415390e5086602dc35c83a70b450a9e2b38f590a910a762b486bb03fa152212ac59b21ca3d642b684f31dfe085a10cc1010b25042e1b88af101222abc1a48aef0ce6265404c8a9902ca2bcc448881b15d21d2457a83db04322b0c2d884af0882253c08582550ad108660488aaf01322a643a48af507b6206c574889106e22bc41a48325001626542ab82191e56253c06b8bfb15aa1fdc2e686a50bee36a442b8169091246ac53342198aae2244005837115e216542cd85b51a9a1a9456a8a4b039a216c2c680170721059628e8aee82173cac1cc91ad07fe0c7415984e7021605941e3413b9d9621d2005c13b0a3a002a044c2730f49002e0488aaf06e22bc41a9841f07822a045798091155e0dc4578829d15ea04ec3eb82a715aa002c312899510362ba48088cd708b2035c04483390422124c56187070882086497c92a50ada41845338f8503f60bbc78f84ef0a41124e09d837101220a7440d8891054e2fe4005855715da1dc42498896883f0dc457882a70b362b521e0c37115e20a9c56a859b053a2bd40488aaf07b60dc45788349054e2b5400586250aea0ca422c849b04221bac575429d853a2bcc28e813b82762bd434b800b078221ec579883903bd0f0657a8cd315d90b8e22c9010853b002c7f1413b95de18940488aaf02762bac3cb915715020c941b88af102762bac1538ad50c4a2bbc3cb86f90dee024455786730b361b3c2bc846b0da21e8c2ef827305be250414e80011f0a1ecc2b5856d20a613cc2a1429d88d60c944ca820507f60774683421986e22bc48088cd708b2035c37086eb22e208444f28a8082770244557813b106a2bcc57786cb06e22bc40488aaf054e2b5400586250ce6166c8088cd708b20b8c54087851ae2455c5c980e921ce436c14e82592186240447a8211043206f43728a670452100438d81dd0fb62d7c57442e38dd6206c108823515d2299c0fd8582854f002c436865115ea20f40ef41f3871e21fc1cb41df953233c4576408986e22bc438586f114ce1de4575400b801607cc57a400b8f2a002c533915303be2bbc788837115e21c444218091155e0d7442f89951d8a1ce48298ccd228a07ec27880cd019e2eac044831a83bf299c8a98091155e0dc457887950c4a26540ef881b15d21a243d587b10ba221a4575886d030e45141ee8fc90d9e2b5406383fa83bf299c1b88af10e163c42005ceb501221e54312800b0f0a21a2005d15306e22bc4298879515da206c15381df15d2002c5759245034e2ffa16fc091056b2abc09dc37106a62bc2048c8bb15ea024444a9152812322ec15a809105be04ec0d282b917ca455216fc2e31176024415a886d05be106c15c83bb22a90b8e45d82b5012214c40e4800f05c60ae4878915483e71a5c3e28aec812302444618af4812302448a941cf86ca2572048c89501222f2c1dd885d1b5205068dd8aec812320d45798091039e2342048c759106a2bcc44a809115de0dc457882b50f2a07cc355853502821f820f9c61d11a1024615a80910f061fc444e8787179e2df470340918f06024456189bd14ce155c44e81f310ba1ccc1cc8fbf149507ce0488ac3137a299c2ab889d0bee36a41e08309102a1bb438f8aeb06e22bc415a879519f62e5c525841f150102461b88af10d222ba4384809118f6299a048c6910a3a2bcc0f98ae9113a024442e83990bba283418e409186e22bc42fb8091149611046be41f386e22bc41a1835706b22a0453381f314951a4657682b510361eb48aa44d3871e3744269874e8c37083c3a7439f913a21cc709869c856b0ad457787831e220ad4577839f113a186c3e388070d22200c20d47c78c360ad4577889d0f8d186e15a8aef113a0dc4578839916fa15543c388110616409c533439f913a0e7c5be861b0aaa1e1c355840910210e7e44e839f100e2f3c4018e06900f155444e8ef50d8e201c98c439f913a36b442e839f179d0ad657688cb15e622544378af517960dc457888cb15e6225415a87d7077633c45ac83911b5221744698b5b0c4a21b40e78e2d15aa106c66b8e6106c60dbc3fb48cb908622ec8aa44d38722083e14c829300de003c26990f3041d0ad615a8af3119209ba15ac8950a6a1f5c4378af517960eec40d88cb056a106c57681cf11ab46ec03b4279912a) (ReplayFast.packedGroup 6 0x37441c8838f02a20a647664027987a167a00bcaed00162b9c1b88af1002e2bbc37b803f15e601bc2d6806b07020fc44ca813b15ea1e5c06180270da2405c16a881b15d2147c791825112320ed48758a4b1dd62a041f48b97111e17241c540c395ea2bbc78886250f2e002c573837115e21bdc2d689950136356456184590b12164c2e380d7149628341ac81130cee19e485d87e0802f01bc01f8af300d6224c1dd837115e22bb43b8881b1ba221745748391071e05dc378820f002e1d3c3ca85d10d9e38a45e4406f807e2bcc03580c3077601bc1c8838f15da37442e8820f211501be01f8af300d60eec1c8806f001600fc579806b018607cc4a28893077606740a3841b08322f3c03b8b3d09fa1d3c4dd406f86e22bc40058ae7007e2bcc03580c303e63ac44498ad50b5a0eec36588670ee2374442e8391071e17dc037815125f22e0c2ba41f391260eec0f990f68187002c577806b007e2bcc06181f715ea3ac401341f7877621f443881f390de38a435040c386e22bc456a800b15ce13b437b85ad007e2bcc035838107e226540b2820b10362ba436885e305aa0b1204dc4410b6e1bc42a090b5232207ec0fe8569093e03041ba922880d701ac574837115e21bc401f8af300162b9c4ca85ad01362b5475a8af510fa030c2f18bbf01f62a0469a848110de061c0d38795058a1b4410d821117ae299a07dc2d10099030e75a8af507e2238a04dcaed007e2bcc09d82b880d73c2c01fc03f1cc501963e5805e807f00fc42183f111c6455201fc3710016210c57883f115ce1bdc32285ad202e00fc29f8f210cfa1a1c3cc879b031e030c1aa403f86e22bc40058ae70dee07cc2f888430c8a2bb42d6901707021b2c4ca803f04a2299c4868065073215ac2b48dd1063201ac14490970dea108c0878ca7013501964ca837115e2002c57386f703e616b42f89017045e3ce4365806513c20c6c07d81f70846043a0f9c3b10ec6278201fc37115e217c40058ae715da16cc57488430c8a16b42b4856b0186091c80b86f70d960fc44ca8233118223ec02281f30dea07fc21084230636043c1cc8391071e1e546e8820f007e3aa43a741f3846624a41178005044211142e484610492131c65940fb8f32131a04dca810d96002c3ca879715ea21d443780fb0136289414c81f28137302412083311b420d9404d40fb90de21d41998339080e090407d87e4839f221c90981999b26145209dc87d094103ee1c788750532145206fcdd1277a06940ba801481533a4c5764029801600a4322837115e2037c54c80fb0d1a2bbc005813b105600a457987e515aa189457380a91a2e06ac5768ac30f7a066466d8a4a833331d41b28e5b0caa073c8d783990a522e9442540fb864a04ec312882b15aa0dc4578800b166600a4557837100162bcc5788ae7132a19146fe8cad04be335c79c81b3194a4e8407582b111ba085a06fc62f005300a4557809d90fa1f9a014c13b001620ac3f280290672069c347809c805308d4533821106e22bc4014809115de1c44179825303f63c42048c87917c100a609d882b00160cec0148a67046a0ad443e8337034e1202014c00b06e22bc41ae8361155e14cc525400b81be00a400580911496170c57688751a1225b2048c37115e2024455780df005233748648af281bf03ec06f8aea81f70664014800b1fa5037e01481990b7e2bd406f80fb00161e5c67f419995ea20d40488aaf06e22bc40cc826f86a63bfa0cccaf3132a0dc4578867301f6037c5618f1102831ce42d8844101b615b46a880c709de152206fc02901f6002c1b88af10dee1c3c06f8aea82171ae4639876908f502c65ac8da8805302c45798f110282042c5408091155e0dc45788353005203ec56a859b21b602640588673132a1ce410b854925f2439466d8433088202fc506831b15861bbc46c85cd14ce439c1b487f3009604bc0d580d70802335c320857682830dc457880fb15aa166c3eb814115d20234349414181623c2a085c37115e2024455780fb15aa0d4c2cd810b00523cac07390db01622bcc3eb881b15d202343ae83c482170dc45788091155e03ec56a83530052253c79580e714323df42cd90db01622bcc3eb800b0ce6265411788f1037a1004a38857721ce34f457a887b10360234576870d1ae62baa058c26f15da03ec01485f101222abc1b88af115aa166c7dd90db001619cc4ca887512da061c12f83af078e304a014c0fb01222abc0588af3021600a4574410b821603ec3eb8371012202c44508af10016050437b813b15d50506358837115e22b540488aaf01f6042c0b287d701622284579859b001619cc0a0808305da0b6416a87e90fc621d486e8aed108a1ef497c8aeb28de1b5424884451bea150a0b2c1950331050608580fb0fae0dc404880b111422bcc5788aaf15aa166c0058995028243945768d6d10ea2bac3ca825f194a3ce4067946f03ee0c0a0a0c0b115e603ec08587d706e20244450883910be2bc45578ad505be166c3398995108a182c11582c5051a19c43ee88ef1caa18342bb84db075a22e2058c81b01222abc085887b15ea0f7c1ee83db10860dc457880fb15aa0b7c2cd8673132a2ba405887390eba0954117854911be0b1466d8f390d7d02c6048810b10f62bd455783df07ba1e141b88af101f60b7c3eb8ae9011a02c2085c2df0016)) (q (ReplayFast.packedGroup 6 0x2abc04e8af302b22b0c573809915320d4c4ca831b063e2d7c1cc87590eba21742fb8a0d019a00c43778a6700960e3c141897113aa078410889cf04f60da43938a8104462baa065c37115e2005c557815900162b9c75e80ca82b30d4c86340cb8fae04dc561800b15ce005c557837115e20d4c04e802915ea052c4ca85a3042e0944858891314ce032c29b8a4b02b205ac1ef878507ea0a343088da515a905ae0058ae7002e2abc1b88af106a600a457a814b132a085c3eb8ac302b205ac0878455051905ae0148af500162b9c31a88691a7a1e844668ad482b300a44dd8af50016005c557815915020bf43088aeb1d621e8a0acc02915ea0dc45788017155e0d4c00583e7186a233475840cb94ce1cdc3eb837115e2005c557835300162b9c18d80cb03d606e4525804b02b20ff417482f7050237fc1b48a8082b3005c557800b15ce06e452581b1005226ec57a878507ba0bf44638611051a2bac9e98ad482970ea4126831d10ca3f1209bc09d06e22bc40058ae7132a02a2092c307059102a638490171d7a31cc22090b5223e0ac406d81fb06ea168c45f8541287900a604e8af300521ee45774029824a2ba41b88af10e06217c04e8017155e0d4c0058ae70132265446c895f00522bac0548669075209340db831d273a100c154816d0fbe1b3c2028682815300a4575899506e22bc40058ae7002e2abc1a9809d024a2ba442f809911b2257c5768739017202a41628187036225b487685ad1f4e1a0410b816d07520c72014c99506e22bc400b8aaf06a602740928ae910be026446c80a30052299a051c1fb2162451418d816b0cd100a60148a8110be005c557837115e2002c5738099013a257c46c8aed024a2ba43818739132a04dc0518ac30b6e325433e8b4f121e085a051c7bd06e22bc40058727245e1b8456a8b33014504de1b88af1002e2abc1a9800b15ce265429d85410a7e2b0c10b80f3049a061c1eb82c4824b0274785411385e61bdc9ce8403031a06dc1a783a4821f08bc8b1409d80162b9c302809c81bf518400740a98dee1e647e6409d9086455405490ed022602a400b8aaf06e22bc40058ae70be2027456183ab06360c7468b8486818721d48aa40a9802e2abc1d585f106e22bc40058ae702260c6c0d982b1108645547468839106a26543ca87bd0f5a25b45758aef030e1d6c37b8761273a043c36889831a8e0a3412c88f7042e24740ff824d043a0fba04ec017155e0dc400581b30eb2027442191551d1a02a456a8515026d02a67468017155e0dc40058ae70be2044c0d9848f07560c6c158831d1086455409b886f0c4a22a433e85750fae13c40ac409d9d1a431473240938de20d4c00681f51846465c7e286bb09ea168a037c0f91df2164c2418ee9067236c4092832f02a23a8a035c479001d00fe2d68ced078900ce4b6874e802f2bb400b8aeb007e00cc6b69154807f2bb400b8aeb00d601bc0198af306e22bc401f8af50cca20e454c8ad5005206940498625277a1ef4171923280d700cc8aa8ae900662bcc1b8806b03f6005c5758af10d1a3e1c577406b80662bcc1b8800b00d62ba401f81870c4a17c400b8aeb15e22b9c4ca8a6718ea2a040378af50cca1a3456a8b3315de3e043ad814b16be1adc0fa8c631e8e0b32037c03322a501ae57483710016005c5758af1011a1c24561868d0cce3c6c576403f806645540198af31072005c575803f0a2a1f240ef403f86e2002c0198af30be2005c5758af107e22b9c4ca86670fca1a842b780290a5a14a441c8a990d1a2bbc0358ae9011a00fc7c0875b048e052c57680f3175e2b0c273880d05a501ae296801715d648cc06f8aec807f005c5758029015208fc0374033802e2bac005806b013a2b541058033012e3a12019c81b15da00cc5778893002e2bac035809d15aa082c00587ab0ee23c6c04f821315320eec2694033802e2bac035809d15aa082c57a800b0fae00cc5e583bb15da0a9c33685310a5239843a78b5b17ca05c4426841a8067005c575806b013a2b541058af5018600cc3ca8aed107a2a641dd8dd102fa02540d08267007d05f600b8aeb0fae002c573837115e219b48ee80f302fa4f34561918504ca37a429c4033802e2bac035809d15aa082c5768033054f027456a801715d601ac10582b9077638a2144c5f70061099e24186eb13f2099c9b2403380162b9c1b88af10cda03cc298852915861d3c3ac80328417429428a409d802e2bac005806b0ae20274333406f8fde2bb2035c37115e201ac03783570416299a037c37115e2005c575806b1a6a2bd442183f1132a01bc5778eb5070231d4533871110362ba412fc1fb010d01ae540806f15de030c1b88af102260d0c69a8af507ce01ac56a800b15ce27a442183f1132a40048478dfd033a3c441a1883d0e0607f4043419d869e1bcc342406f802e2bac69a8af5107a2a641dd90f107221a246e8820f18fd01ae69a8af500de2a0441e806b153101be1b88af1041601ba061c00b0c4a34d457a819d1502082c1098a9901862bb2105c01718ea2baa0cec6251a6a2bd475a800b0c4a34d4758806b80d62bb2089c00b07462b9a061c01715d6002c5738eb30c4a0dc4578806b150231d4037ceeb14ce206c506914515d101ae1dd801715d60dc4578806b090a120c01f406b8686164c06b832d04221bac6e680b2807f) (ReplayFast.packedGroup 6 0x455409b87491162050c53a8d2d20f6255478c84590072002400588371652455491a8ae3243635b20a1c0390012002c41b9155161a1d6459482470e161adc3f6871f03d104de01c8009001620dc54787d7161a2ca48a98b17026e050c1a5821d1b36491428d82d90f4e256419681950109050e01c8009001620dc5948bf70fae01748aa915314ea050c55e83d707b206046cd92450a361e9c139895a8303002402e91550e9222c4005883704220c9c0c081a780722ca45718b3321bd04de01c8009001620dc5948b170de22a3c5fb875900ba45545bf8a75026e050c55e834900761adc195800900ba45543a4815b0303220443a880105ce14520adc039001620dc5948ae317d22ccc7a38039165226c45718b33177e07e20a1c88707720c2c1cf8974826f00e4004800b106e2a3c59491550422263c55e803b86920ca2009c0091d260172004c00325f600ec00981570536305c00192fb0076004c0ab829b0012179c0ad8754801300e400192fb007605542e88b57034e176c0098157106a002409b814303024de40078e9f03d63e1a004c155029e16bc00441a78076000c97d801302ae05540a782650382002600481a6838300ec132800325f605542e88b570302004c0ab814f0bb604dc0d387590e8e17ac2988295183207ac5af41a7a86a3ea403b800f11163a7a0c0c03925e9056e00192fb0076004c0ab90af1ba1004e01c800325f600ec0aa814f0bb6138414481370026017c59685cb030217ac0d387950ba22d5c0a189970eb6056c35b88b708621f0414541a7a87252020c0c0390006004c02f85db25f600ec14481370b9613840a785e508a62fdc0a183150532115c3ab8b190f2a056e3ac84e1056a01dc36785091b75004e01c85db00064bec01d8289026e138400c8155029e20d4594826508e2114c3ac8bf716ae25a435b8431085e3a5422c80131ab20a6422b8b16826f2c3441a88488077000c01d81c1106a017c27085f317a2189497d839707220a64215815b0eee10bc67a8ae48077000c97d83910592000c97d8267007620d40c086c5026e522c23881ff00ee05fc41381a7214e003a0ffc293058e1d4209bc003007620d497d818120aa04da0c0c003030100ee01d826700064bec1db91b109b22e9c16182a703fd00ee00192fb05724ef401d86d7104d00ee01c800325f6099c9de90a716524fbc01d80ff14b2003c571948b0b5208fa15ccabd00064bec4cc8a8f0dae0ae4164c003277a4bea15cc82701ae3caa133c00325f643d413342a99bee209a133c5f50072000c97d82670a624ef416185f725fa0e5c14c877725ea2ccc2f48b6b104d070600192fb09c217cc0e08267054f00e459492fd0b5a2c02133c293054e4c8a132c00325f6053c2f382a902ae0a241328e6b1c85099600192fb0552055c2f3815504ce004c1329360856b1adc218866e84cf00e400192fb0552055c1448b2902aa17444b48b0d0bce053c29782668553179c00192fb05361d54132c50b215e467211fc1c100064bec11f81570bce2e9a11fc00325f608fc0398183233908fe00192fb047e0a6c5ed423f838217dc11f84df17ce17d4571862504ca3344413423f80064bec007829916ee0e420e0c00325f61384154814f02aa070401c800325f60aa414485e5047e13842fb8b2912d20ad497e856908621fb43378c55162d0ad60018ae324ea15d422c8d1913e90aa611f8ae309c2000c97d8bd10c4a0e442158cf5085d0a9e1638392847f138400192fb047e2f443bb829926c242bc1c9423f89c2000c97d814f02aa0a240e0823e851305540a784e1001237549b08077099e003a11fc039164a000c27092fb165a2ca45868969047e099e4fa84310a0e1adc03b8759264508fe22c84831ab22c5a0ffc00325f607fc11f85b90be508fe01c800325f6035c594839712fa0a6427e85f50c4a1ddc66b8ae283ff08fc0ff80bf21d107fe413800325f62f440ff839705321dda0ffc23f15c6000c97d882717a20e4421581fe84cb00e45948d0d15c508fe01c800325f62ca42f984d909c2209c1c880bf073246c455e820b86a60c720ffc62518b215d208fc299197900a601c8b2914b22af40018029023e2c045f491d6823f221408f41df8bf234120d9c20b1a690686412887110de0cc4172851482fb26dc1a74039902e21dc01c4175800600a20b8c823156505ae2fc891482a717e45584125a77a37440ba8124826f060c1e641259ca2138a065cadf15ae054c6828ac0813b06c41ef83fe813315dc19e840328e20e9c304408d89322a9202fcc1d1655005e1de82930249002e1b88af100162b9c2d6809d15e63c440058ae7002e2abc1b88af106a60274579802915ea052c4dd8099153226543588137158605640658aef114e02340b5805f02e207d41a98ebd006217dc42e8399077e2ddc9b587950d6e171433a867b09d505c600b8029137602745798aaf01322a64484838e80bf07d41b88af10d62023400b802915de2abc0ac89bb15ea026454c829b02e2017c3ac874b0d6e10c40b180ad085e315422c8d5915d5017e01489bb002e2abc1b88af100162b9c04c8a990536229c57a809d15e60d4c4ca885d073246b41c6831d09ce1bd405f8a0d0842209c06b805f17b22b520b8c37115e2005c557815900162b9c4ca828882d70dc457886b1002e00a400588a715de))) (q (q (ReplayFast.packedGroup 6 0x36bc6158faf0a721e6c3cc818b06a90b4e75c826306a60d64522861105a60b7a171c05d156d0b7e600826285a72ccc06b81350af22ab2164ceb904c608c407c859324361ddc9c0883b00150b0e2fa800a858303e41b48334807300e438e42b980720cfa15ac03916a50aa601c8718854f00e438940c980720322047c039011d046e01c811a807b00e401e4295807220a2145c03906bd070e01c81c2851300e4160426d80721982133c0390cd5099601c850e84c700e495e424580724c3211fc0392535087601c921883ff00e497241f980723f620f7c0390ba507ae01c837e83d300e453941d980722bfa0dfc039135906a601c8aba834f00e4453418180722a320bdc0391645056e01c8b2882a300e4567414580722b820a1c0390bad04e601c85d8826f00e452b412580722c5208fc0390e75041e01c8b0a81fb00e43a240c580721d02056c039166d01ee01c82c10c220a3a02ecb870005011e40d800280331c9c1bb401380722cc2004c0cd006d000e00487cf0006499a004c0390012002c8aa88371652004c3ca87bd0f5a2c5c5ab86f7018a2b1401c8009001620dc8aa805d002625b43de807b161a02b40628b29162e035c0d1810107222b8c00c918d08922b4200cc0390012002c41b915500ba004c4b687bd00f62c3402380ad018a006458b87ad020e1b2408f8b2f0e860ce419880fd01ea46c41bf411f80722ca48b8873101ae0404568918d15c5041e01c83990012002c41b915500261ef458b8b290f5a2d5c37b879503d6322c062833106760c6a062c039018a00240058837015a455400987bd00ba25b403d8b0d008e2ca43e181070862267c224844b26462b4403b80db0b62051c52c81bf0ad215b42fb80bf0309041e01c80c50012002c41b8b29015a455400987bd00ba2c5c3d68b570dee1e541c7874d17f9031601c800900ba002c41b8a8f0732455400987c5015a00643de824500f62c3458b8b290f5a1e5408380c501fa46c44cd8a09111e29d40f5873103dd03f601c80ad0012004c8aa896d001620dc59484d70d8a10bc9f9845908ea2b8c97f80fc818b00e4004800b106e041c02e80ad002645543de8b1716521eb45ab86f70f2a047c06291b0823f00e4004800b106e0e648aa80130f8a02b400c87bd048a2a3c58b8b290f5a2d5c37b896d0f2a266c504888f0d9e29d40f5845924fa4dd407b91c8820f00e40568009001620dc8aa80130f7a01744b6807b161a011c58b8b290f5a2d5c37b87c30f2a10c44cf8449089610ac9918ad100ee156c06d817b14b23544367864524fa195c2e186a6818b135c5fe40ad8012002c41b915500261ef402e896d0f8a03149de8391020e047c54780ad115e21c40d48827081a1b5a08fd05507220ce4199824106c60f3436b8144815b00e4004800b106e2b8c02e9155002625b406293bd015a1ef458b8b290f5a2d5c37b81870f2a26c436886cf1bb608941fd41078072002402e9155002625b4062839107324ef4005883716523a6c8758a58818b002402e9155002625b40d281a302a200248aa8871007200248aa805d002625b46e8800b106e1ef458b8b290f5a2d5c37b81870f2a26c409293f3080e22c432283330b5a15a454786cf08463ce4368816703b1030e1128223018610e42358273051a25042a187e10cd204e406280b481870b44386407b80721ac440e4013802600e440e40298c361d42009c00922aa21d4004915500ba00a43a882990a2a1a5c3a78529133e01ec009820f07220e6401c800b106e2ca455e915506a60c6c0f586c9026e1cac136407b80120174014875105324554061851500f5030e00480c280f700e4004800b106e2ca402e915500521d44009874f041e0a6403d8a8f06861a5c294856f0bd238a41cc91b109ae0aa203dc32510ea21bc3458beb144a211a014c0390012002c41b8b2900ba45540148ea90ede011c5ab807b077208dc6b688b10c4a041c4158c091c5246bc08f8ad0820f00248aa800b106e00a4023805d00f635b411b88b100265184083411f8c8a345a083c03916521454919856315c501ee004805d00521dbc678814280531d64004805d22aa00a403d8875020e33c409b4107807200248aa805d001620dc594868b116226ac705858b0a2a060203dc0390012002c41b8b29005225a45ab8b0d0eb22a3c03d81e903f2003c0d3834300721adc004800b106e2ca45af818715c601748aa811f162e08dc4588b3321be039c083411f80720fc4005883715c62ca44d8883f22a602e42de8259123a0fb4194832b17262dfc08f80d702b6296453a834715a1069e0fc8009034d07e6004805d28c245520f4c00900ba45545bc81c199e2003a03dc00922aa025c03d80390eb200a4004800b106e2ca44b48b0d0d6e00e43ac80290012002c41b8b2916ae2c345af80970eb200a40049155038207a4444869c83d300e41f88009001620dc5718097012a2a3c594896916ae2c3400989b100ba45544588be9166648d44f490df18c611640f48b171ada1b8413182470e4e2b4437d8faf0dbd07a65718a8f13620b440fa84388383002404b81a78052050e8aa8137807221bc1e88874823f464421a85fa8053002400588370eb201748aa8137064a21d469889271162050c08f8a2500520da4199818181ae069a0a1c03913562ca209bc7750ee60024005883700ba) (ReplayFast.packedGroup 6 0x37ac2e380d70b0a0c1a094c2b900960604131833b03a217340da81330aa209e41738a91111204a420c830502fe46c41e542e790be0ae41318181036a0cec2a88279176106d69af82b904c6173419d81b505ce0b4a0dad35f04c606d434b8f9885cf17340e882e7060a51541abc8951b521aba173c41d112a5152170c0f3150d07be0a7800a834b400431885a10e1e15047d7853904ca41d42bc818b0de612541aa412d85724d7c33985351a4204b404a855d0abe140c02581ef034a0d5a0f7d35f0b4215c4225924b089104b63398d210a6a1c049af833b0ae211141708523089a07bc17b85610a0635840ba82e705a637bc318812d0a71113617085230a6a19cc690844505724d7c2d0804b08970cec6b0817505a618c421f86850bee06ac96682e685c314d43398d21088a0ae49af8017067615c42ae855f001e15bc03a850300960bfc1709179097204bc6f784499ac20b9a170c673002e0ae400782ff26be157c02593f11a420cec398827f05ca0b843a98038888b16842b8867301ae0d0c435857886af358400540f186ae03c221cd1ad07210cc61c682c8861b4734688833285bb055c1de42bf8aae204440582bf0e6e0c3208ec8910aae0b744d1881105ca047216ec30105ba04762ab889106720cc40f5811d0e5d068e0d18338886b003c1508fa4812f025c2a787b51022202c15f8721061910be0aa83a3077910b644a83bb10ba36a41848ef5102a38f43fc8699094a003a215c5951a12070a1a0c341026d10862168fb2883f0b0c1de84fd09c90fbe11883bc87070ec41f740659df216341c18064881b13c427b843e880f21e487b85ff10dd10162a2867c87f70e3c19884b3082e379c36c43ef875601da1f6c89306162ee43b343d192aa08f40f58330879b05541c84371819a0d443fa8d06862f224ca0442e3811e035c67b427382721622118c3a506fe003a116c89316a106de0db81b10c11080e288846f125e24d449c88e501d63dec76b85e0839b11b4497893506220884139419990f2066487b41b58572222417f8129867642e49af40458fc613c43f44001802e098c75c8359148a080c00b82631d72011455a8359148a04a42b8800115561cdc02585cd0aae417452281b50a4e14bc2b88105148a1734116857b156e035c5a081cd1cd5000600b8359148a04a4131834303f2011455a8eb9045a0b8c55f85a50dfa31bc8c69075032e1b4c45287b300020812116c459213e06d45ae8aac82530d645228eb904c6005c09482038dfe2ab2094c01704c60d640228ab502522aac1018ab90dee2adc8af862522064a4455f420395721bdc522876d155a30ac3ca8797157e3f8c001412986b2291475c8263008a005c19d8203025208b43b68aac845b1734025888d001e15c41168431020a456c5d4856c845b15c42a584bd098a14bc2398e8f0e6208b443a8abe845b2ad45598d591571080e55c8263002e0d6452285cd06763ae40258045156a1bdc22c909f020a08c4001815f1526062455f8ab71e6a1b441088371086215b405f8317025e1aec9f78ab3040608b21b8c5cd009612f48168551139e0d868d6838e8463005c1318eb9008a2ad41ac8a451572173422c909f0dee08c455981050ce62624001815f0d26210c5498189157e2adc41d8379085e10c4952829c80b7016c1b841f38c620d82014cc8d0051073e0e781f2878f176c30f40158bb60052005c5f300150ef62f7800a82af055c00543b18c32002a1d7c5e7001505260a4800a829f053c005415582aa002a1d6c4d500150eae30b800a874b197400543a38c9a002a1cfc64900150e4e323800a871b184c005438b89be002a1bfc65900150de6270800a86ef1364005437189e613ba1b0c7970afd02de05b831c869b008c1a6435f80e62f120c1c18317410d2e1bc817a868f2d34083407b80f6004a010c0210de90cfe44a87b6866f1cc422640ef8e4e03ba012c0250d3d08e62e68238800f009400341f38e9207ca0c4c74903110af644a82bc840f1cc4103429b8b7e3f92107c29b041d0cd662681be865f207c0bd419b83360602193c5cb00bd0c5639e8180807b017401e4307916a0512082c1050351040e081808c8607514c09242fd8eca255a17bd3e902a10b7e992810685a74b5402f42c1a702017a15bcea100bd03c607881e884cb31040df4231889240b2094c2631d7208c419d8330808b098c75c833b1b69005e75c826306760d4c00b8db51569005e1a98017008a2ab41a98359148a0b0475c404582520d4c55882d3195e2aaa00bc35305a61b2c1ac8a451d72098c1ad80170a5a46242454017808a0d4c75c81bb157a43dc9c0801702be2a4a00bcab70ee2447441d800b08e22dec15b80168377210c001412980060b4c365862506a604d41318359148a03e475c859306b6011455890f7270218ac55b800b0ee209942f58b7b0c2e0c1c4279332808b0d4c55882d3155616dc37e86cb06b2291475c824704c62ae42a082df01f204a4312859308b20d6c24e8045118223cc17b8687031e405c0dd42f78bee054c164c5eb001504a6131835306b229141698aab15720b7c07c8ab10a8216dc37e86cb1d720cec29c8d17035617dc164845906b612740208ce9025216046f7815305cf17b400542c986a60b4c5558ab91d720d6416f8a450583098c16482c085bf2ac437e8aad026a)) (q (ReplayFast.packedGroup 6 0x3b9a140c5c700960b9213bc81b04ee098c0f2887d026201d403982b9008e007401a824300960cec8bc840b08260a040a280130aea07fc22c89570722374491b815684ef098c0f2887d04ed09f642781e583ca0eac039827d0262082213ec263003a466c13bc83b05a50796131801d10ba0eec03a80730572011c01a804b06760bfc27d8315007207943aa914104d62fb413e8277096a1024719431582620ae4023801d00960cec39382df12ad0bfe00e82ff0a1a04c4131885d0776023401c883f06ed0bfe13182b9008e007401a82431a42151c17f81c5001e4d8401c42ff806a098c15c8047003a090c690807506760bfc01c885d077601d4039804b03ca1d548a0826b17da12ac13e42ff84c60ae4023801d006a090c690885d0776012c19d872700720b7e0f2875506fa09f2121c89505ce258c399855116f900d60988003006a090c0ec82d30262098c15c8047003a0cdc1734243806a0b4c098817b02a205ac121429385264c8c1d7928a848704c4121803505a6000c00e8263007209260ca81b587760bfc12587bf0369090e01a82d30006210c098815102f60074131833b024a0c5444a81d9107a02341dd8243234229244ab814521fa09242fc823105920ef41c587d3005109262d585410f2e09241748de90d0d090e2d58131003a0ae413185f712ae341431583b1075601dc1218cc905bd0d063038603076a095c48b4315826200d4169800304c60c5419bc3bb03290c56098815104c60ae4023801d00060b9c0ec885d0bee0cec2d5817b02a207642a08e19083100d60ba8131000605ec01a81d90bf205442d588431992468201ac01d04c604c40a880470572206c173823704ce258c0928035119251140a243078a2a22bc86243058b860b1a121c305076e0a4c12142ff849632343a7838b06f20ddc00791b10e450bde3cf852a840f1efc10342e185c21d3a173c895287621741828da885c30ddc03b42c790da116a148c1550ba200a2077c0ef01a909fe44a838d10b9007600e804680d30c2c5e7889300d109e602e8956808f011c9af83408377193c310417f83a2170c0c2877f037504ee09d8956803b007401c415b8bf2165c2bc856b01ae0a4200ec33b04c605fc0ad887d16b600740e5c1cb0831082641f808c82b704c40ad817e824f074444a8b5b003a226c42b8c5705fe21b4093418583a206143c54195907a02320bfc26302620b4c0bf883d1076255c0468b5b003a072c1d880d0830b22540ca878f0a0a0d5a068c14f072a06140688379001506ee6d4889506ae0d7c2828076836b0f3400740f781ee171c6424195860a0b1ca1d415b82b620dc0ba417f906a056a098c343008d04b61c582c880d30f0c44d4047808e01a2094c38b073e0b22034c18126be098c0ca81d102621c040bf82d3025a04a417b82df0e120ae419d8003112a50ec174830505fe36a442e87590fd614d403486ab001e20ec1cf4195800604a417b8a8305be060442185b7130202a20bfc12905ee0b7c0ba817f00aa2a0a0bfc26303762a3c43e8181025a4d7c19d91148263098c0c0935f067604b415c830b02623e54001413386ee0b22098c2df030217dc094911f05ed04b60018263077629e441f883d10a9049e09881270d5104a6094817f05a6098c41e883514f20eec5474129830206d4380935f02522a0c0bf82d30572012c09981ab025a075c2e38a870dee1e5c0ca84310d9e116410484bc832b06049af82b9025a075c5438129150606d43808263026607140e5817f05a61e5c0ca82df0dee16b439a86ba84134d7c2e385350b5a306c2c441958dee4d7c2e382b90096098c19d8731066e40b41048459001e0bfc617827e825b098c0c0935f0266072c15c8195066e04b20cac18126be04a443583071666098c09981c5035606d43808a8302fe0b4c15c83f105be1a1401c853b05c21e5c6db883d05ce15e2099c181036a1c049af812902fe0b4c13183f1032a2a1c37b879704f20b7c0998b33060e21ac2bc883d1b6e4f4c173c6cd10d104ce099818126be0ae402582630676171c172c4ad19090a062e38c8501ee012c61285d5001e0c14104847900ee14042614279826606049af82b90096098c19d8731066e309409685c7190a0824915412d85721cc40c081b526be04a4541804b16660c1c435812d197e15d20cac18126be04a415c81d71666065422c807c832b05fc0c0935f02520ae40eb8b33036a2a0c16983070e4e012c19d812d032a2f62099c181036a4d7c0948a8302fe0b4c15c804b067616b413c81330e4e075c183807d025a2f6422c8195897e035c2188fff1bd504ce0bf818126be04a45418263057216b40da870105a60b7c18a815d00960d644c083f106762a1c5d888530f2e147c6ac8db707623c8c22c8133060e21ac2bc8869032a0b540ce41338b8e04cc6f7800b0792348425e427982fe0b4c41a9220840f0e2c3a741e38dee424a0dac18126be0ae40da833b04c6078c3c0800283c7081c0778737061630a440788930aa62a3c03b81cb082a0ee469241b584c60ae40c0935f06761cdc311804b06160a040f1918b13aa06d2077c6230e6e0c2c17285d50f6a03ba0dacc51151e0e3c692417f800606049af817f035604a454181750302098c2d685f9089e1a020bfc18102522a0c0ba817f017e00da0bfc1291506060415c833b1c66) (ReplayFast.packedGroup 6 0x9a63ce8797091e19cc42187031076218443180d915b62684181859b21b61ce48088693053a08cc21d910c84b70064339884313522c2456f81e51076036405683c084ab21b47e94019829a2c8400d80190b7e095412d8957156e079458d8b0716223564134845915120ae484f8a52857316d41b8425b8036006412a85bf091e2c6c4ab8239048e4bb40568571156e2c1c58881e516be49140fa80b90d6e35642de8269087611b41138905126909562df847d014e0ad44ab8ab71d722c6c5838a6f05e607ec2c1825b04220104375879520a614d425e84310d7508e64ab812b960e42c453740a788fa16fc7e989650e4e21b41c3858f0dd24e4c5fa401995ba2c844218673003608a44ab81e5156e123c2cd826516362c1c381875d0032095458892ed27a6177c1e3401992ae09942cd83810036123c33988430e061d7c3ae825510760dc42a4829d14a605a487280b7086217340ed80bf07321bbc5378727009608e41c7801909821f440538477025508a64ab8229164109be0b290da84532b7458d8b070e0609942cd81e50e7220ec34982f90d721adc0f5c549086506f649e837c8037206c0de801b00be0ae441d883d011a07768dd8314838320ec02f41bd803605440a2810702f6017c0de8a49024906f600d82b900be04c40ff4141804215242b54131907603661c6826e8037206c00d402b98da118c410401b8ce600ac00d8aa900b22b4c2d892a5107e2c3c5938ad30e1e26d44218140815f0d2470a88410d79006e0158059161e2c9c56985b10572070400d86cb015e036416e8395026207ac60b80db05321db452d41318e1e16c49528f450ae22afc4da8a9106920f5c1ec834501b6031c46e88fd01da42d419681dd03f608a206cc0af00b22c3c56985b1157e26d43398ae50ada447c95281650bee09bc1ca82c10e72418409882570aee23d485a81bd0632100a057c059161e2b4c05782d880372c3c5938ad30b621c3c58c80d90d9e006c3af875d216a11740ee80211e8902be2d882dd072a02bc06d8a5b216a1bfc82b40af8e1e16c49528f450ae22afc4da8a91069202bc795834501b6237407690b506320aca16ec39305b90b660e08059161e2b4c2d88abf136a19cc572856d223e4a9463685f7163209bc1ca82c10e72418412b88f5216a0c641ff82df037909be1a58336838301645878ad30b622afc4da944d068e0b641af81c101b21d7c3ae882108b209bc11780751522427c1d7c0db14b507063ca85b10e1e2afc4da86cb0f520704455839504de0d121afc2d9136a2b9495281650d7a0a343349190868f2b4c58785b1157e3d1416083af216a0c641fe433796b20b841df82ff829e0e42015c02b1556206c55c867310862acc011c5b10e1e008a015c81b00560f5417f82b901a60cdc186d1bb06bd07ae3e087bf061a003c61381eb02022f7a19bc29507ba0f541ef811710c60cdc54e8a97130a0f2454a4337822e19cc19b8347131a2b1c560883b071a0d2c5648bbf03ca3bfc1e6c693078d0d1e19b8117237636a41e6883b068e0d2e3e087bf06960ee21e6c6731086008e41d802287970a342bb86690fc50f262209075254a0d4e14686690bf90d2e1d1800e8057206c15c834b005620f44348a9d107618941c682dd07920d1a015c2b905fe0d2c14a8353107a21a441d802b0c4a0e341e4c2d3077a0ddc107836086a719cc421811710761a4c011898d1582439c2ef83c706a6436a1e3c5fd0aee1d7c039c47b0fd1008e3498441223e31cc85a92a50c1e1d7c011807285bb0e341dc8b5905b90ee63e087bf076f003c0aa83bc875f1f6c639437d8cd20df21cac4431fb90df62a185770fd50d7e41d831486970ae43ca8337068720f4015433790760702198c64117dd0b865ad82e083832d6416e83a3073e070218ac39305bb0e34198837706f246b403b82dd029e0e5217fc81b159a16c44d4867310860a5458484411076447c34990b506964a94158854885cb210470a808885bf18f40c58cd685730ae44ab42d387260cc215cd38b16362b2c3878ab716422694339884304de20ec0a0411386220b6c08991b88503075c537427d8d0219f40b3853f036d09ee1d4866884ef135c3a7426b86ee0a44005424986d236d2105c20b156d07961a98000839720fc015415b80ee46b48d4413190762b4c572845f0c7215d207bc6270c562b9206ccc31161d034608f826b04f501d61eb83f680e7095c4a140479e0a04da01cc1c501b100760988263003a00e40288002806b071407b401d8006011c15c8035009604c400e8263067601cc5be807502b6217443e82d3007220ec124828103fe0344823807682b701cc13182b9008e007401a833b0396056c16941cb96fa090c0ba887d03960f1a0adc83b04c601cc1d8807710be00740988039052607fa03ac1311086467a039c81b008e04c401a82b900e6075c0a28263003a090c153872703ca01d40ec804b067645e4209803902b601d40da837705bd01ce13e826303ca21f416981310572011c00e80350486076403986250c560b241bb803880e704c413e826303ca21f41698047057200d4025801d067609dc398883b05ca01cc22384fb096a0a044ab914f190a07fc88e8e9a85cb21f44ab837719bd0a06131887d02620ae419d841305ca43c40ff407380e6012c140841305ca43c40ca42e584d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c3398843028244cc5838bcd07822b720a0c0010e6e155c448838d015e04fc1cf800f0602303440991ad182904fe35286ab280a0ef2085c343014e000438f8557112209c4361800f107602ba059c8910b2a09140e38d4d0d5e216c71440af871a10ba053cb21003a210c3398ab700021f5c042c83b17822b2c5838add0e120f02000c81b0001006e67d8a5a8003000402f801b0329007e1a1805e80370004042805e800307940004019861a0d0a000c01b157e0064000883d061a2a4a00dc01b0032000406185bf003e02bc05980a71632042c36784590232048e1c98588823320fc554410b815e006c00c80010166007c55485bf0f2a20fc1c6839305a60ef4329812d1df216341bc940301fe048c35440a78282029c3e0886c8167006c000801f015e2aa45488ca901ae20fc1c98bfa815f007c1a140a782821a6c500401f8036006400080c3027e19cc0ee8085136a2c3c0538b19015e007c3678459213e296c2da82b919f602cc1ca85bd0fc21f8c300902f07e6042a00fcb19161e26d40ee83810186123c33988430f321e6c39c8eff00c2007c53b82f302de261c0c680cd0ddd007e12386ff14b616d40d680cd02320e5400f40b3857233ec30083c4815f021458780a7163200044da801b018604fc2df848f0ce62a4416880af0d9e147c22c8eff02e601841ec80b282e71b3c22c8ddb0a2216f423387e90eba008418e83f30167344c19540af810a2c3c00d8001018604fc0538b1915220b444da848f0ce61e6477f806107b20a5c159803b06561004155822301c61f6c0129190814f0214587801b00320004061813f08fa029c53b81fb0b06084437587950166333446b80ae828311f47d28254827f2c9c0428342818716fc37680ad08fa0dca042c001061a0062039c1fb103101b63768c03015900362008fd107fd000600082c1001a000402f8b0f164e1c0c572859b157e19cc0398085045601b43af875d014604148298a7701862efc58c41058a22144c80840c380be2afc12480af8572296a051caa900be166c55f89b50ff62a4486d8c71045e23c40b98c8e810b00640008b0f001a01cc554805f164e1c0c572859b157e26d400d848f0ce6210c042818707a6436c0518a7701e62c64154946f11320e6c41f89830d260502051c7031b660bcc082408580be1c0c2cd89b5091e19cc79683cc80e7017c5938ae50b362afc00d8d3d010a01ca030c28d017201840de40858ce62aa40518b1900be1c0c572859b136a210c04283d321b622641cd883f0d26152405b40858ce6028c58c879b00be1c0c572859b1a7a26d424786db051a02141af84431e5a06f2051c795173a228a039c05f0b362afc4da87fb1522436c05788411c2a226405c400d80020b041c0800100be2c3c593870315ca166c55f89b50032006c24786730146030c548813f16320aa45df851f001a29dc179821b00e609bc0c7400d80be1c0c572859b0a3e2efc5488381136a123c3398843048e064c0c7869305f208bc10b88ff11b2089c31e89b9001a335c52d80bf01ae17341b48ce683270bb449983a900e5063e3ee90db017104fe02f8b270e06166c55f89b50036123c33980d903260e5409f83c70c7201b480880d70a22414c5ef8a76827f017c0c3818f01e651ca061c01b0032000455f8b27161e028c02f870315ca166c4da848f0ce604fc58c82a90d9e0b445df867f0d2621040618670827f0e0402f8b270e06166c55f89b50036123c33980d917e20e540c983c70c7208ac03690110cd2039c28b846511ce0b6c09f81f5001a2f0c2f0419381b2017c30080cf21c9028e1c0805f15ca166c24788431a7a028c548819316321e6c02f870315ca166c69e89b50e720be434980b9042e236431e818f19ae1f6c07283c483271e5402f87030d9603645ce8a7705e6063c7a086bc831f059416f84008147017c381859b136a19cc0518b190f361a4c420828d05f206f2051c6cb01b22fc435e83d705ae40a2042d0db0cd22dc432d4001868600040a280a3010904c60d4800586a2098c0fc8005026d04163af8072810b041c0bd81a9037e006400d883b01b202b4092810506a207e409b81e927a6006c00c883b0676098c2e6804b111a04c40fc85df010904c61c682cb02621e8a042c51f067a021405c89030752033c19081f5044e36da098c625025a003a082c83b01b204949e981bf10760364092848f0ce6177c28f8eff01720bb4039c04500e502e6162828d045e19a42218cca814700040bd80190f2e04c40924005849207a2000c381003219cc421800513122ae45598aad020a1c0c41d80d9156a000428f808705f21a4c0fa854902d1001600c884304b609a4002899d15b2166c0f2883b0bbe03640568b0505f24f4c2fe807f0b3a0e9c70b407f89ea13dc2b4400584d2096c00c801b091e19cc381827b1322079441d8eff01b22b6c3679245000a020c2de85190a2219a48ab886920a61fa447e83f32891001692287030d9e028c03f83df10d2064c0cb818f1b0623e420083c505e619a447e892d044e001423640a3a48a028c3d180b90c86251c33440a38e06028c26e915684f71c0c2cd883b0bbe1a4c0f282650036123c33988430b361c0c39c8eff04660f1c2a488e10c7e01b467d8f3922ae03aa051c28d01461ecc611827b130509a612d801900361e5c13481311609) (ReplayFast.packedGroup 6 0x42e044800101921e7c3ce80af0b5a042c5428ad907b60d244f4900121b6253c15d410b827e0004064879f0f3a02bc2d6810b0ebe1d743ec845505ee055e0db88ce827f09944c8410b8e060004064879d015e16b4365906b01fe29fc03e886b200233b41bd873901461adc4968ec881ff1c0c835879f0f3a16b41ed8349079e21846768b5f0d6e0cac3b480250146038c14640fd849a02642bb879081cf1d743ec80c5836e1a12044c0af0b5a2c244d4807f000203244218089018a03fc07e847d01ce1f043df883b0462086400740ff8b5a26a48c0869510d2035c05486251eca2b32062c0c90b5a26a41b68adf10d2460466b903701ae0ce475e8159046a168c8588a70811302bc2d68b09135201fc00080c910861e54062808901ce03f60548acc81cf3d8c601847d047a08ec7a48a551b4e08c42c99289020203fc23f800e8113000405785ad0f2a2c244d486cb0192210c8c0832f01ce084416b86eb1ec611645668d7b289a05e429e808922e618dc67685a281cf2a2c00089e5019103163ca80af0b5a26a436580010192210c1b68adf018a03ac073840d0aea33b400b84590b461bac15882ad042208d41298a7081d71bb460382b481cf1e542d68b0913521b2c75e85751a7a33b422c86eb0dc2084411a8a7101fa0d7424782ef045e24bc5ca846e818b2a2c19790110167146c17240af80024124064407f80fe255a051cced042e180c7d8407f903601fa04ec00115f502162d68ab080ff2adc00080170002032403f92ed015a2f3458d80850ae22bec2d68b071622147c3678f231dfe026c2f1892f013a0f7c1ee8865069e519204ed485182218dc2bb864b080219dc2b440858002032403f8b1b015a2f345998afb15ba2c1c588863119da07ca03fc14d103601fc1c080010192210c00b808515f602742fb8b070b5a2adc58d875d134a0ae4529814b015202dc56586ef05010276421800100fe069c04e8085002e2bec42e8399160e2adc61b85ad0572294c18d80a903f60a04565409d80fe00044218759010b08e4042828903ae0a3a042cb07156e091c58d870320d62bec05485371596075c529407f80fe000441d80c880ff206c0008843013a17dc1d883ab00ee0a8c5838b3301921b2c0428afb15ba01fc6ce843f04ca37f431884410876041410b8b65202102160428ab6813b00040d38843014621741cc8b071666005c55b80c9186e1b2c0428afb15ba02745ec8dfd02ae02bc58d86690416237406380ea815f18c461b88bd13ca0f9c07381fb03ea1042051c00110861d6455b8b07010b032400b8b33014608e41238085091e08a412481110a6e294a042c29515ba41ac04240a39666007455b8b0715ba08a458d8ebd1bfa1ce4381822b151227a4254408596662bec14a8acb16363af46fe8d3f0c62198a000c08500be0654000808500be04fc085881b0ee2028c44890ef02de21748d68555015e05140ad8599016605cc0a840af912221748d68555015e21b47ed80c50d5647642e0819f22e20ccc130881482df063409f415b828a1dc4877816f021604940d4889110ba0e648d6855502b60afc2e8818f0b9a169a0c7d00b026d056e7e18150827f255c042c0a31036056c5878abf010a166c2da813f15ca296c55486ff11450216042815b0002206c587832705822afc4da877111221f5c421819715523cb40ac818f00fe168a0cbc001010a056c160881b161e0c9c55f89b50ee222443eb884302de0e5404b818f032705642d1418f8d721adc36085590bee43ec18e413f8002021409f818d9b52216c712413f8ee243bc2ca8891027d05ce2e882be82b700040a0808482af03348178451064504fe42e91ad077e155482786af0d4a071c43685d1057e045a042cb211036021208eccc710b902be2df86531122155c14d800f015e1abc08e8bcf10b2371a057cda910b624c2042c83b0109025e30089c8810b028c0008891071a02141c983bd1fb6500c3558555029a0e3444880a7282502160a6838d0002025c05188911086029c42e91ad015e03140428ab6818b03143dd40af871a2244053885d235a1554057813f073e047400740858aaa055c14387d70109055e39b89a3027e202c180839f0fa902163398084812f0004051814d107622441c680af054225bc053885d235a025c3c985550f764edc21a86dd254e08741d6850c814f2f3c42c82fe81470004051805f014e05060b983428217042c1a140a792ae028e00080a3014e00740ad81411036055c55f8b1902322c3c4da877111221f5c42190ef10da465c77f91bb1b524ffc42e8ad3235a31cc27385a282af0004051815702b70004053877111221eac08587511036034c1b587210686248c58740a7829a2c8400080a3014e055e41d814191220e341c982d3077a4ffc1ad81230b26170c14240a7814620ec0008891071a0e4c05783bd1aea053c0ab815b0aaa1a9435585c303a5028e40d80a7003a19cc0a087fb06862afc5878ae51522253c79583270b361a4c05141418002029c00e814102de06344da8abf161e2b945488b19064e166c5f88c350d262efc17c91970c11063600080a702e720ec0b7c77111220e34135941282830004053810b06862afc01e8b0f11462aa2085c7ab0ee2224412582751b5221748d68555096e1c8444b40a790362c840a68ab70216007441d8001014e)) (q (ReplayFast.packedGroup 6 0x603781c10126002c0068001015e0a3c0098f1b103601ec04280b38b5a2bdc534807315f102be000806f0016003442180af10362c0c2fc8569006e025c55f89b50fae2c3c19383950ab2064c35c4029805210e2057c83b00dd024e40d806f001600340008843038200743eb883b136a2afc5818b0f0afa00dc2fc8327019e031c05b856902c60e9c22185a30d7101be40d80af00be0654005800d0ee2024c006800b0ee201ba057c00d001602740578abf107a2a4a057c00b001a02743eb8001108602bc4da8b03161e15f45548327002e056477f839b063a031c1e28ebd0b4502be005800d013a028e41e80d2813b1dc4148843901270eac135407f81ce0ef41d8807680df0a4421c40458c061e32006c81b12ae2c8441d800c807f17e42d680550809003655b8b07000201140378afb0b5a33b400587d7001a210c4d28b110de200fc34980a902b22b2c2d18e5914de14dc3088a52807f0004022806f00161f5c57d8b110f461bc44d285ad19da210c56e8fa309da3af40ac85a30962039401f400d829a22c42d68ced134a2c1c17e93bb15122c4475e886911320f9c3d08b7f04a20032037cab7160e011404e807f0016000441e8093154201bc1d28231054208f419c85871f49024e2d68045000233b400587d7108604fc7d180d71d7a05642d190b117be29ba03fc07f0b5a002c3eb884319da269417e93bb151221a43ca8ebd02b2430c05485a304222b2c85891cf14dd01fe365800b0fae16b456e82fd27762a242ba80b310d1011655b8b070002002c3eb809d008a005c318884310c2269458886f1015d00360db8913001901165838045013a189400580011086005c2d6883d00fe0cd49dd8a89065602a406b8acb073a023a03fcaa100df01bc04783d102020a840078f6b090a09ca022d3050139002e40d8001019220ec0498045000203240ca800b00fe00040d3833701d646b405183b103de1d1c42e40eb8efa0ddc073837f2761028e8d680a300fd039e1d58132812701140058125020e05ec00081d9035206fc0648145054e40dc0f9400b808a01fc00081a7019220f4046883b01261f043df800f02aa0e441cb91ad0e9a0eac00540c587620eac46a40a39c4a01da049c83b107a02345ac810a80af4f840f740459036015c00080c9108602b4022898915622ae45598f35156a16b400b8db70a3e022441e8869010e0b5480b85e303ea07ec47f891105ea089c3f483e9069d022628f8db70b5a18d431b883d010e405c0fa80b900620b3c9be404580ae02b400080c91086005c5e69049014602242d68093160a405c022886928ca1e8c1ef80e70a760b141a78577069a2312022c5ad202e18d431b8865129e03141768715008a1672062c2c5018a0dd40ab40e78c0614fc86940c5857615dc9b683a71105024e42180010192015c00b9049015a028c04485ad179a3c8c07f8f23179a03aa044d049015a2f345848b130b5a49140448571015e33b43d1886901261a4c1ed919704a2168c48190b1044d02be2d686cf0c6a1a4c054814b232e08bc2d1892f0c964642044c36d15be1e8c9e9808881470004064807f00ae1e540518797107620f419b8a9e81470004064879500fe20ec41e8337154502262d6836d15be32bc6768ebd232e043c0624057903602bc00080c91086015c4c48ab9156616b43818089002e028c41e80a9010e2aac0fd920314c1028e3818989155a2f6441e808701ae07ec5ef8a60811302bc000805715722acc03f80c9108629ec044883b107a2a4c00b80a3066e1f043df800f046205541dc82c307561d341b040a38e063c8c2d68989026a2ab46b8908f13d237f404381fd0339022602b800100fe03243ca883d152620ec19b4057811202bc03f80010192015c05180fd002e039c13382b524062ef42348a8481cf20f454e883b01ce056c11882990f82305a0adc06f05c6293a073c99d0b5a2a141ed915701ce180c0abcfc70ad103f602b80af0b5a022400080c90e063c8c5e380fd01ff21a4a328ced07be0f7429d83ca81fb1c0c791801701d72194073c6370c6a16b480b80ea814700040648057015e16b404480a301ce267456c92630bbe21a41ee8cd7206e035c19c8235056a29ac0be946481cf16b400080c90e06005c07387031e4604fc2d680fd10d233b41ef83dd079503f63818f23027e16b431b814b10ca03ae2bb93a28147000406480a3150a498c8ab40a38b5a00040648703002e028c073c6350a765192051cf23027e028c4348ced07be0f741a940a38c6e21ac1ed80fc80af02bc2d6808900fe1b2c00081a701921e5402b832501d6005c073857101fe2674430883d153a055c05182f1074e100c0dc8171182e01bc14c819103be08c20abc79f0f3a0a3443181b11af2115207fc79f0f3a16b407f875f0eba1f6422a82f7178e055a07fd06b01fd039e3ca80eb01ce20f454e8b591076042e17083b1077e053c0f793e110b9039e09f879f0f3a16b4430810b0ebe039a085c13f01ff2184431879f0f3a16b43498b5f0ed2056a02bc089000203243cf879d0f2a02bc2d6810b01fe2a141ed834913ca253c12682111ec61bac14a8ac708b2150424b849d08aa10f402b40ff800203243cf879d015e16b438180ff1302005c39c886110c61a4c0adc1b7184103fe3cf879d07b60d2407f875f0eba1f6c2008335036d) (ReplayFast.packedGroup 6 0x2c3c87292f9019e110c05b8251123220fc1da4017801a20ec1c6400d803a000444a800d004e00ac00b8a9115ca2c3c193803b03960eec014885d01e61d644568a7680770c9c4da848f0ce6210c06c8aa91e5a009407984ff03f6261c786914b0a9208cc0b4821511823d4a012c025000100ce3ac86b50239005e00b802b804e000444a8b21160e2a2400e8335029a1c0c00083f110860e041dd885d0eb22b741988693010e0be435b81f503fa10ec1664027964e2c6c41d8026805300041dd885d0722051c5ad402781b24d62012c3a301ce0ef4363814916b5003600088950ce6210c14a800d136a2c9c5728b0f00b22b4c2b4856d20c205b4063805b0d6e1d643af885d0a920eec0e5400d801a005e41d801381b20d0a006cb21163619cc4218b0700462b2a003c62d052e1a02002c8df058a03b481a4001903600040158007000a09e40ec80130512041c0bd800d015a04940ec85ab02a2004c14481a9002e184403981e8802f04942d581510b2a05d40df8181003a255c41f808d02ea20fc77f82d10a3e17e400b80b9069e18a43cc8683004e0c7406383c50eba19a44738024804f0fe43f44025917a0c740fa8161004213242f040179dfe05d40c3896d002e1d64646830700c9005e35c8ccb078a1564071813d016900362d58151020e04c40eb81e9056a07ec18f85650d750016003800104f2001c00081a9002e0d4409b833b02ea041c01581d9000a05ec056800d024a17e428f80971e7215a436080250eb2255c0ed883f011a0ccc07a93ef12da09dc0144017800205d400381a9020e00ac0ec8005015a17e404b8f390ad21b040b1875912ae0c6c1cc839b011a0e441c780a1041e00ca006c1250bf2060400e8eff05a206fc05b86c10a3e3ce42b4839b0cd200940b18907044645a2002c00703520014000802b000e0034000800704f100360bd817503b217e408381a9037e025c1ca8f0500aa3ce42b4813702a2058c006824903d20ad417984a7117e019a006c10702c6060405788bd004a0e641cd81db011a003435c86ed056a255c3de80f30dc211dc391400d8eb2255c3de87510506078410882150dc61c9c0f440078056000401380070026021403d85910165001e0158017000205d4421800d1766025c0038ab102a62acc55a8ebd1e7215a437886c102c600fa003c0010056005c00680270076001c02e8b06800f05d457b8f05149e17e42b48f39070a00dc5828bb3064a2c24056800715b203e48c4833914d6497c10889b70da6094c21181ed0632044a003c5f902ce15a43138585195e3d1c02282050442001a01dc02b002e0034013800102ea210c01d800100ba0664203814c80770e5404b8bb3064a02b482685f91e0a0e1402a8f390ad2058c21d8c8902b202dc35c85a302ce1bbc2e78a6d116601ba006c027064a00ac00081750d9600345598af7070a002c2c88ad8801b0004013802b10860244365832502ea00ec0308ab102a625cc02a8aab1e9204d45568681001a1612030c175012e0e545d9885f00c21ce410b825711ce24dc41f904d0bf200dc1c2856902ce058421d8c9509950186365832502ea2bf41c2800b0b222b7a01dcab702ea1b2c1928afb0bf23c1401b83850ad2156400580dd15ba3d245294027805600040ba884300c2009c2d6904c804f017400b8175066a009c056809700762acc57b8a8516122c142fc8037070a059c61a8f390ad2096416288ed107e058403182bb06ce09f421b85730446189c0e686d280c70e9c18d81f1268e0c4421285e08077025c056839500762ac40a980370ad21b042ac803f82be022a01dc395012e02b482681590bf200dc1c280631e7215a4018855912a610ec35c876b02ce173c4e28a8707ae087c01d4027802e017419a8175012e20fc82685f91e7215a40138ab31572058c3818086804f05d482685f90ad220fc04b87bd0d960cd402e8385007e2a145848a9d02ce012456c806d10be1b2c3968fc7004e15dc04c807507ea0d3418d40498bf2059c2b48627246a433c7a380450c2900fe82683850bf215a479c80371e0a20fc04b86cb066a0e5405480b70876058c0ac8217045e018c01088dd127e254c01f857101da0124545896714fa1bbc0eb8a5c809303241958b5f009100fe49683950bf200fc0b38b5f08de032403e403f8bf20db456f803f020a19f2064c7590ed61d440b38283051a087c0f0406d80da099a013c7bd16f2009c06f406180560bac064802b000205d40308bb3012e41342fc8199156e2a245838b111e7215a40568b1b070a02bc1ca843b02ce173a030c017176641340308ab715122c1c56e8c350099032601582eb0056005c00081751086032441f904d0bf206644d28b071636447c2b58acb0402033c066856903ae02dc22186ef14dd0326365802b002e00040ba8061a09a17e44d28ab7160e2b7488f856b25f23ce431380cf088610ec0b1901106360e9c6b08233020a4432015c00102ea01840158956815f07f41d388bc8057000401587cd03120532015c00102ea0184000887b17e64a3c0008175005601860e5887b28c21dea015c001219202bc000867302ea1d240568bcd012e2c6c5448b0715ba2c440158bf105a22ed40308ab6815f27f400040939c5215ba037cab515b60e14005400d8316002e2fc85690ad6189c91a85851ac22ce47a384910405))) (q (q (ReplayFast.packedGroup 6 0x1c0c1c0801d00432f1c00083f110864a1c0434013805e004c00e8a89001a0e0457d80010e062f1c41d85ad06de04241f888430d2602a480b8087159607d40fe804b006217dc1a0831d26d6008402085ad001a405c10b89370e060004266842708b2010c9768b1100b600ea021c727190612ec39f89930591010604080830c6a067201dc2d101720fa4434402380020eec0114013802600ea015cd53010d004e0158a89002600ac5838a6f175a294a015c01324d2004c0158a85148223a452e402b801a004c15a8289008220ec752811100020e041f888430056015c021825f147d015e582879727f5010e5d6800107e2210c5369197049e0d04780404195ee2a0c5268bad14d1004e021929500860034144838115f6015c3188b1b15ba0034144801d00860e0457d80570c4a004c41d8335008202b4976805b80020fc44218b0701122c42020c01d05121c9c23e808f01ae0a14161873f0082294c100811480af2c6c19a801d00020fc44218a8914a60f9c8758d0709d20abc1a081ae808700bc01dc00d003a0cd400083f110863ccc41e8a9d1546290c0558703010e3c041578340805f0034014c001077620ec011c0c521fa008c1188e290d4200ec5ac82e0804704b41db4013800200340118029066a2bec09c83f100c6016c01780430026189402b406395f63b6c5658add151218c484781a480b7003457d805b005f17dc017405b866a2bec00980570c4a0ef4142808e80af2b2c58d8d17160e0304529401380262c1a029c5890b1a0d6c14282c280530034011804f0052028a021c2c9077a0d6c98e402980020eec062802910ba06d408f8001077637448dd90f1041a459420780d0807700041dd8071029e07bc03f838b012500a60628001109a2d6c5dc802903de0e2c007402b800200ac1d883ab10ae0a4c03b402b800206d44268029021a0cda011c02314aa29340b58a4680473c1426880da801b008c006859b15ca00042da8a5b0b622b4c0e88595112a00ac14d82c70076258c6d482fb083500ee00081d10076225435481cb072500ae0118b20804f00041b7804b0486049c0c240239036008c0068001004e00ac77581c305360182013c00d0b2a008c013802b801a000444a824506ca02ec051402380560064011403b80022254019864f091a02c4354402380ae02b497680231512014c537402b80ae02b4006803b0056066c021859b15b62e6c5324057801a165402b805b0376018601980a280b700040068595022e09140e880a3000200cc3df854b16b20d5a02bc00d00761654013c83b004d00ee947800c8067000444a91bb21e236a4031402b8002165408b82450096090c1b78126804700340118342804f000444a838d05a60e4c09186a509f21082011c59500020eec2da8a530002061417340178b2a000408b80270489003640d8001112a0034011805b00ca2c3c02b8b1900763bac0158a5b019a43a400b8032807701945878057163200040118b27136a003402d889507e2210c00e8061072a072c41f851f012e0eec128891900760ed41e28ff5016d015e0328001001a015c7758c7524f5015e006802300ae072c0c68065001a008c02b800100b6007404b8b0f072a2a4459389b5112a210c1c083bb005221743ac806714ee07ec8a5831b1e6e1bba033c00101e605fc02c8c9114b5019600680190045005e0008895077602ec878885d06c601e400b4063805220ba030c001112a0e341698393007e0ef41bb837920120a1405e405b81860a5202bc001071a0b4c1c9803f06ee3f4c2ad8b7d11a500ae1d983590056296a022c2011e8a2b2a015c1d1231e1db2011cb21160e00ac0568b1b25da0034339884316221b3c22c883b00460e4c71a8aca805700ac583403b80020fc442180c7105a0c7415783b480570d0c006883b00020eec1c9827f1fa61d64009cc73159500360008895001a02b4009802b164e2b945878b19008a00ec01983b306b2382c52d8e5b001e072c01f4033800222540e5838d004a00fc0078e0b09fe07ec72c80330d7501164da8a91003a147c17c82d1177e02e407481651b0500ae009800d0056000444a803b068500fe1c68128807700041dd8be5017643c46e8836506c60a64120880480570004015883b26ba0e341dd827f16b6053c02b402b800200ac0568bcd07e200ec53f8adb10760b4441e86930f2e147c54b8b97077609fc3ac8b5b03c605742e4403b815a2f3441d80010ce6210c41e869301a60eec13f875916b61adc35c815d03fa07aa015c0ad003a2f34339800110862c24589919710760d0c17c83bb04fe1d6435b86c108861522009cb21001a004c58d8b0700022254000883d16222a846db8be5017608441b28804804f06141214013801a2c6c583801d151202b45e68b1115ba0be428f93d305a20cc405c400d800200340098b2715ca2c84013802b18ea0eca015cb0f039600aa013d1bb1b52000444a8be50176009c1b280a48057000438189b5112a19cc421838d01b22aa463a8f2d09fe07ec4c38f0d0a924be401986b8802720ec0094027800247bc44a83bb2376217487f830f002f381c5ad4013800222540068013067602ec1a1401380262c1c06c935c8027004c00b8703178e003400083f1108620f40438c75250d005e0098b1a801b00041f88843003a00342fb838d1b520a8c00b89b515ca) (ReplayFast.packedGroup 6 0x60400e8001046e017c004814501e6025401983e5011900460028145026e09b48304009903600640008011112600bc03480350086002401c828f15f62c1c4188bcd108602a456540438072255a01ac03501dd00e60178019002206640218039008a2c0c587805515a501160088019005e20ec01cc04300020dbc01c823101ce2df4628402f802206640178043164200440cc8009003200bc0218045179e1e24000889310760e0c0a68001029e2ee41f7404580020c2c39b8893181a2df406a885d10ce25ea021c00106161cdc4498c0d16fa1dc406a909d0ba231147948c46805f00440cc802f006e017a017c01902720024008804310760114000889306c600bc12e82310b1a16241ad82c905860ec46a040458012006400080111126014c1188bb90299010e00c81390012004441d8039046216342c4805302020d6c2e8908a80731dc400087b126c23b044b040198022006400081d100d20dbc2e1833f203e1b1a00cc0110032000415e81c3007100ee00083bb07f500e65838001057a011200cc01100020af40288bd5003200de02c83ae802f00043b8830b11260d8c70580170ba2003c2a792b4802f072420e40098086004439080010616224c00481d708fa30345be80170542204c374854c802f3114794808e8013010c01b80010022224c0048069045a00e41504009851e000418587210076005c09c8009002e0122004c045001101263908955125608c4241808f050a107a021c00100221c8415e801712aa310c436800f08560c140228b06808300041dd841a80770d8c382804f18b900de0088957002f000444987ab0ee22d42008c0050022005c02f8019006300144ab40178f9a255a008c005000204ec002800b12ad0036002805f107600c40ca400b800a017c003c83b00460652002c81b001a000443e8005000e002c189814c801700440038001001a001469a887d10de14c43ca81750d16128466985e91012002a004caf70012293a005c2b5158a2be40048a50800f0034000823703662ccc0028d3510fa21bc29890a5001e061c84d86cb064a05d457d800b15b9001600680050f9a2c6c000800d000a08dc3e68017251e001a00bc00d2192001600b8b1b006e001200bc037000a005a01bc00d002200040ba83f10d9606cc69a8b330c4a004c0958afb15122b7472a8265202e2c6c2fc858500921d7c508401180020034008802b8242000443e8363034100460088b1b002f0034000887d02ea12843e681f7107e2a8a008c001001a21f400880050f9a001c5f98016800f003400287cd02ea432404b8b0715122b745888395176a2fc428f82d109610016056800d00562f3400282eb001a00ac00e80ad179a00140ba85f9006e15a441f8b0700020fc44218559010d001600e800110fa05d41f884a1166607dc002883f1539001678285f9072a02dc0028a7f00b62a1a002c5f902ce3ce47829017000e00ec44f8adb0bc6001201dc3550de60b441d08a9e805700348268174802300340008175046e06cc69a8625209a004c0088727209a2a245998add24b2012c2514011819600445654013800221f484d400d9036004c5908013164e2c3c381800d136a00041f88843007600ac53b403b80262c9c587800d160615f4000804100760d9408489b507e2010c02b8ad3006a36d45728b1902361d6402d85f71cb6382c007838b1d0204b202dc70309da147c75e8dfd1e7215a4351843b0c66173a02bc9b5108602a2021c365021226d41f88055012e17e456980351b6a2b9407b8b190a3e1a8a01dc00d00262c0c52d83590b762c9c01d8b0e8083004c5908013164e2c3c381800d003a26d400083f11086010453b821304bd01060068013161e01042be804302122c9c3818a91003a2c0c4da800107e2210c1b7802315523cb40548ad30096015c57282a501f63af458c87270976016c03187590ebe19a410386f30ffa003c6d280bf038a0a346f580d72069018e115872d0fc5016e12382e91bfe45e415185c880af012c5548f2d06de2c9c5878b03136a171c0eb8b190236465c168875d045e1ff405f8e33025e015c0d580d70bee360c34084290d0d015e025836f02120fc4097852501ae35046c183bd07c618940ce404380262c9c381800d003a2c0c4da800107e2210c2be8097006e17e4063856902c620fc0434041801a004c5818a5b0b762c9c587801d007726d408d80cd018242ea009c81b002500ae10980f104bd004e0098b1b002620f40208aa2805343c40004013805600a40098001001a3bac8e280d71f4500ae015804126b900ae41e802a806b03e402180350d6601aa015c00d002600a4381803b008200041b283f11086261402b80f10055015e0818985064a36d43568a9f08b21e5c04d8db7152a178c48d804327062a5c434816505aa0faa021c5c7167d010641d8030807700348244029801a00a457b8a4f019a00dc41e8a9d160e00c60008be5237643c414c820f006100a6014803b04024514537403b801a00a4009814d005f00041b183bb17ca37248788725208e287414f4029801a00040148213005e2f948dd90f10532083c41d803182aa053c0078b5b00ee1d3c29880e6805f03c46a98d07148500a60068703002600041f88843209231d45e68029107a08fc5218a9f1e02147c1a040138146004c0178b1a802700bc583802f0026)) (q (ReplayFast.packedGroup 5 0x44cc3eb8843179a20ec5878a771632025c1ca8e59232e168a004c81b00020024449800700360664008801907762f940148eeb001a37244ea84a508360c2414f8de718764a8c00a8183062e1d643ff8c4310763a0a00dc0010012224c008801907762f94014803b06ca02946e48339094a106c0f38309053d00660a6801180020024003805d0ee2004400b83bb17ca00a418b8dd1041e05dc84583890ba22cbc0d1401790760462008c00900ba001c007c09d0426034a006c00111260eec5f2803b029e05541b28bcf03aa0c5c20d830907050026002800912ae000469a887d10de14c40ba81d919a620240234009800a00344ab40079036001c0008009001e00440118b208023000415e805117aa00d401b4009801e001c004801115ca017456e4011800e003c00880170032000400d8023839e053200dc011000e003c00b8b2100330004449800900ba00f43b88b03163217e407b925513a203bc56940178022003c0ba8849152200745908175000e2c0c4da805f007a008c45b8aa9009a08941f083288023003c0038011002e0064003401780020c2c449805100ba005c58185d10bf200b400d4011800e003c0ba8b2100020d8c1858893002e1744818841701ce2df2007c00700120004013802b00220af401a803902860104007804315b9003e000830b11261c844aa842d001e215c37340438c760a2c32f404180020eec053827e807300ac0a640358bba0002008c007006a00ac000830b1126002494a8bb900222b6c00787b504e2027a007c00107760104715800e802300040038011004e00ac01a929507760c2c5888721116218c45449011211e116452986e110660a8201ac83b00561b2c004885f000e053401c8737006a2b7201cc00107760fb417f8bce806b1b2c57d8631192d00ae0038141005500be01983170a9e1ebc6d6402580021dc41c6827f255a00941e185d105c100ae41d80230145009e0038027003300640a64027800e00041b1830b1126005c2e890450839005e00b877100020c2c449881101aa3b04845401980020d8c88d40118002001c0288956800f206c00280010022001c015805e800f00144ab8005000e0014000801106c6225405d8194802300144ab800500120004008805f02ea1f34009c1f70411004642f8005002220ec01181fe8023002400281070022004c0c08019028a04dc12280e1228e00fc0304013800a04940a2817b02a2292402f87cd03b20a9c6574011800a255c0088013001500460088c75000100662e68026802300144ab800100220dbc0e8889500320e3401f8025247a003a00cc005000208dc0e04011800a00240088957026e) (ReplayFast.packedGroup 3 0xc004800100160014003803f00661f3400f400b800e002400080050f9a0702004c031000300240038025039600043b8802e8013002400380410299002641d800700022c840e781ca800f001c000800b02ea21f400484a10025002e003800100120144005400992ae001e40d8005000e00340ba800f0012001c006817504262c1c0038717003a001c010400d800a000400681cf00ba0532006d04d001a0004004801d000e0fc4421883b161e2b944da8a77056e07ec2fc92f9002e110c1c0808b0d71003682685ad001a4134002819910762c842fc8f1b25b1003682685ad001200740028199000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h53 h58 h59 h61 h64 h95 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2900,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3980,Z872,Z872⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2336 42)⟩,⟨⟨(R u7 Z296 7),Z3296,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4068,Z1003,Z1003⟩,Z1784,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z519,Z3501,Z519,Z519⟩,⟨Z1196,Z4145,Z1196,Z1196⟩,(R u70 Z1944 70),Z2657⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,Z2201,Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3089 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4000,Z911,Z911⟩,Z1640,(R Z2380 u106 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3312,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4085 u53 53),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1826,Z2480⟩,⟨⟨Z562,Z3612,Z562,Z562⟩,⟨(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),(R Z4161 u53 53),(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154)⟩,(R u71 Z1991 71),Z2680⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1486 26),Z2229,Z2823⟩⟩,⟨⟨⟨Z141,(R u61 (R Z3129 u53 53) 61),Z141,Z141⟩,⟨Z947,Z4017,Z947,Z947⟩,(R u42 Z1707 42),Z2401⟩,⟨⟨(R u26 Z424 26),Z3353,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1099 70),Z4103,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1849,Z2579⟩,⟨⟨(R Z602 u5 5),Z3696,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1378 26),Z2028,Z2697⟩,⟨⟨Z768,Z3944,Z768,Z768⟩,Z1522,Z2255,Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 Z3225 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z4035,Z982,Z982⟩,Z1752,Z2424⟩,⟨⟨Z484,Z3425,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2063,Z2767⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3964,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1545,(R (R Z2298 u41 41) u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2905,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z892 u90 90),Z3986,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1627,Z2345⟩,⟨⟨(R u71 Z302 71),Z3300,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4072 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1795,Z2462⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,⟨Z1204,Z4149,Z1204,Z1204⟩,(R u70 Z1950 70),Z2661⟩,⟨⟨(R u7 Z688 7),Z3913,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u61 Z1443 61),(R (R Z2217 u105 105) u123 123),Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3093 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4004,Z921,Z921⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3316,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4089,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,Z2484⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4165,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,(R u71 Z1999 71),Z2684⟩,⟨⟨(R Z735 u95 95),Z3931,(R Z735 u95 95),(R Z735 u95 95)⟩,(R u26 Z1493 26),Z2233,(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z164,(R u61 Z3168 61),Z164,Z164⟩,⟨Z952,Z4022,Z952,Z952⟩,Z1722,Z2410⟩,⟨⟨(R u26 Z433 26),Z3375,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1105,Z4107,Z1105,Z1105⟩,Z1863,(R Z2590 u113 113)⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,Z1382,Z2039,Z2730⟩,⟨⟨Z775,Z3950,Z775,Z775⟩,(R Z1530 u90 90),Z2259,Z2850⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z4040,Z987,Z987⟩,Z1760,Z2430⟩,⟨⟨Z493,Z3443,Z493,Z493⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,(R u6 Z1909 6),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3871,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1409,(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),(R Z2776 u53 53)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3968,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1553,Z2317,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3990,Z898,Z898⟩,Z1632,Z2357⟩,⟨⟨(R u71 Z310 71),Z3304,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4076,Z1037,Z1037⟩,Z1800,Z2470⟩,⟨⟨Z537,Z3546,Z537,Z537⟩,⟨Z1213,(R Z4153 u53 53),Z1213,Z1213⟩,(R u7 Z1965 7),Z2665⟩,⟨⟨(R u7 Z697 7),Z3919,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1477 u89 89) u95 95) u125 125),(R Z2221 u123 123),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3097,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4008,Z929,Z929⟩,Z1693,Z2388⟩,⟨⟨(R u1 Z373 1),Z3320,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1835,Z2541⟩,⟨⟨Z578,Z3645,Z578,Z578⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),(R u71 Z2004 71),Z2689⟩,⟨⟨Z749,Z3935,Z749,Z749⟩,(R u26 Z1499 26),(R u42 Z2237 42),Z2836⟩⟩,⟨⟨⟨Z190,(R u122 Z3197 122),Z190,Z190⟩,⟨(R Z972 u148 148),Z4026,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1742,Z2414⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,(R u26 Z1387 26),Z2048,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z784,Z3954,Z784,Z784⟩,Z1536,Z2269,Z2856⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z994,Z4044,Z994,Z994⟩,Z1772,Z2434⟩,⟨⟨Z503,Z3470,Z503,Z503⟩,⟨Z1178,Z4137,Z1178,Z1178⟩,(R u6 Z1921 6),Z2649⟩,⟨⟨(R u70 Z661 70),Z3898,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2170,Z2781⟩,⟨⟨(R u26 Z850 26),Z3972,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1587,(R Z2326 u125 125),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z3996,Z903,Z903⟩,(R Z1636 u95 95),Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3308,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4081,Z1045,Z1045⟩,(R Z1821 u164 164),Z2476⟩,⟨⟨(R Z553 u140 140),Z3603,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u26 Z1286 26),Z4157,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u7 Z1976 7),Z2676⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R u42 Z2225 42),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R u57 Z3112 57) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4012,Z937,Z937⟩,Z1699,Z2393⟩,⟨⟨(R u65 Z399 65),Z3327,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4098,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1842,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z587,Z3663,Z587,Z587⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2017,Z2693⟩,⟨⟨Z758,Z3940,Z758,Z758⟩,Z1510,Z2241,Z2840⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 Z3202 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z976 u148 148),Z4030,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1746,Z2419⟩,⟨⟨Z477,Z3388,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,Z2626⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1391 26),Z2059,Z2753⟩,⟨⟨Z790,Z3960,Z790,Z790⟩,Z1540,(R Z2275 u106 106),Z2862⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3292,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4063,Z999,Z999⟩,Z1777,Z2444⟩,⟨⟨Z510,Z3489,Z510,Z510⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,(R u70 Z1935 70),Z2653⟩,⟨⟨(R u70 Z670 70),Z3903,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u90 90),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2785⟩,⟨⟨Z858,Z3976,Z858,Z858⟩,Z1601,(R u42 Z2330 42),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3981,Z875,Z875⟩,(R (R Z1613 u64 64) u160 160),(R u42 Z2340 42)⟩,⟨⟨(R u7 Z297 7),Z3297,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4069,Z1004,Z1004⟩,Z1786,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z521,Z3505,Z521,Z521⟩,⟨Z1198,Z4146,Z1198,Z1198⟩,(R u70 Z1946 70),Z2658⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u61 Z1432 61),Z2203,Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3090 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4001,Z913,Z913⟩,(R u1 Z1644 1),(R Z2381 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3313,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,Z1827,Z2481⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z4162,(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩,(R u71 Z1993 71),Z2681⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1487 26),Z2230,Z2824⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z949,Z4018,Z949,Z949⟩,(R u42 Z1710 42),Z2404⟩,⟨⟨(R u42 Z425 42),Z3355,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,(R u122 Z2581 122)⟩,⟨⟨(R Z604 u5 5),Z3746,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1379 26),Z2033,Z2698⟩,⟨⟨Z769,Z3945,Z769,Z769⟩,Z1523,Z2256,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 Z3226 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z4036,Z983,Z983⟩,Z1754,Z2425⟩,⟨⟨Z486,Z3427,Z486,Z486⟩,⟨(R u71 Z1152 71),Z4130,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3867,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1406,(R u42 Z2128 42),Z2768⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,Z2304,(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u90 90),Z3987,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1628,(R u42 Z2346 42)⟩,⟨⟨(R u71 Z303 71),Z3301,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4073,Z1032,Z1032⟩,Z1797,Z2464⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,⟨Z1207,Z4150,Z1207,Z1207⟩,(R u70 Z1951 70),Z2662⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1449 u25 25) u157 157),(R Z2218 u105 105),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3094 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,(R Z4005 u53 53),Z925,Z925⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3317,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z4090,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1831,Z2485⟩,⟨⟨Z575,Z3641,Z575,Z575⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4166,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R u71 Z2000 71),Z2685⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,(R u26 Z1494 26),(R u42 Z2234 42),Z2833⟩⟩,⟨⟨⟨Z187,(R (R (R Z3184 u58 58) u64 64) u190 190),Z187,Z187⟩,⟨Z957,Z4023,Z957,Z957⟩,Z1725,Z2411⟩,⟨⟨(R u42 Z434 42),Z3376,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1110,(R Z4108 u53 53),Z1110,Z1110⟩,(R (R Z1875 u5 5) u53 53),Z2594⟩,⟨⟨Z612,Z3757,Z612,Z612⟩,Z1384,Z2042,Z2736⟩,⟨⟨Z777,Z3951,Z777,Z777⟩,(R Z1532 u90 90),Z2266,Z2853⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z4041,Z990,Z990⟩,Z1763,Z2431⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,⟨Z1170,Z4134,Z1170,Z1170⟩,(R u6 Z1912 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3872,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1410,(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),(R Z2777 u53 53)⟩,⟨⟨Z845,(R Z3969 u53 53),Z845,Z845⟩,Z1555,(R (R Z2323 u105 105) u125 125),(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z3991,Z899,Z899⟩,Z1633,Z2358⟩,⟨⟨(R u71 Z311 71),Z3305,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,Z1804,Z2471⟩,⟨⟨(R Z550 u140 140),Z3550,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1214,Z4154,Z1214,Z1214⟩,(R u7 Z1967 7),Z2667⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1478 u95 95) u125 125),(R (R Z2222 u105 105) u123 123),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4009,Z931,Z931⟩,(R u42 Z1695 42),Z2389⟩,⟨⟨(R u1 Z379 1),Z3321,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,Z2557⟩,⟨⟨Z579,Z3647,Z579,Z579⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2005,Z2690⟩,⟨⟨Z751,Z3936,Z751,Z751⟩,(R u26 Z1500 26),(R u42 Z2238 42),Z2837⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3198,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u148 148),(R Z4027 u53 53),(R Z973 u148 148),(R Z973 u148 148)⟩,(R Z1743 u106 106),Z2415⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3384,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1881,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,(R u26 Z1388 26),Z2049,(R Z2750 u125 125)⟩,⟨⟨Z786,Z3955,Z786,Z786⟩,Z1537,(R Z2270 u106 106),Z2857⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3261 u95 95) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4045,Z995,Z995⟩,Z1773,Z2435⟩,⟨⟨Z504,Z3471,Z504,Z504⟩,⟨Z1181,Z4138,Z1181,Z1181⟩,(R u6 Z1923 6),Z2650⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2188,Z2782⟩,⟨⟨Z852,Z3973,Z852,Z852⟩,Z1589,(R (R Z2327 u105 105) u125 125),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2977 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z3997,Z905,Z905⟩,(R Z1637 u95 95),Z2369⟩,⟨⟨Z315,Z3309,Z315,Z315⟩,⟨Z1048,Z4082,Z1048,Z1048⟩,(R Z1823 u164 164),Z2477⟩,⟨⟨Z557,Z3608,Z557,Z557⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R Z4158 u53 53),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154)⟩,(R u7 Z1977 7),Z2677⟩,⟨⟨(R Z709 u143 143),Z3924,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u26 Z1482 26),(R u42 Z2226 42),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 (R u57 Z3117 57) 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4013,Z939,Z939⟩,(R u42 Z1701 42),Z2394⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1846,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z592,Z3670,Z592,Z592⟩,Z1375,Z2019,Z2694⟩,⟨⟨Z760,Z3941,Z760,Z760⟩,Z1511,Z2242,Z2841⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u122 Z3203 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z977 u148 148),Z4031,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1748,Z2420⟩,⟨⟨Z478,Z3390,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4126,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,Z2627⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,Z2060,Z2764⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,Z1541,Z2276,Z2863⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3293,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4064,Z1000,Z1000⟩,Z1778,Z2450⟩,⟨⟨Z512,Z3491,Z512,Z512⟩,⟨Z1191,(R Z4142 u53 53),Z1191,Z1191⟩,(R u70 Z1938 70),Z2654⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1424 u90 90),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2786⟩,⟨⟨(R u26 Z860 26),Z3977,(R u26 Z860 26),(R u26 Z860 26)⟩,(R Z1608 u160 160),Z2332,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2902,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3982,Z878,Z878⟩,Z1624,(R u42 Z2341 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3298,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1005,Z4070,Z1005,Z1005⟩,Z1789,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z522,Z3506,Z522,Z522⟩,⟨Z1200,Z4147,Z1200,Z1200⟩,(R u70 Z1947 70),Z2659⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R u61 Z1437 61),Z2205,Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 Z3091 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4002,Z916,Z916⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3314,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,Z2482⟩,⟨⟨Z569,Z3632,Z569,Z569⟩,⟨Z1322,Z4163,Z1322,Z1322⟩,(R u71 Z1994 71),Z2682⟩,⟨⟨(R u71 Z727 71),(R Z3929 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1488 26),Z2231,(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z162,(R u61 Z3166 61),Z162,Z162⟩,⟨Z950,Z4019,Z950,Z950⟩,Z1716,Z2406⟩,⟨⟨(R u42 Z428 42),Z3372,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1102 70),Z4105,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1851,(R u122 Z2582 122)⟩,⟨⟨Z607,Z3749,Z607,Z607⟩,Z1380,Z2034,Z2699⟩,⟨⟨Z771,Z3946,Z771,Z771⟩,(R Z1528 u90 90),Z2257,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 Z3227 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z4038,Z984,Z984⟩,Z1757,Z2427⟩,⟨⟨Z487,Z3430,Z487,Z487⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1407,(R u42 Z2132 42),Z2770⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,Z2306,(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u90 90),Z3988,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1629,(R u42 Z2348 42)⟩,⟨⟨(R u71 Z308 71),Z3302,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4074,Z1034,Z1034⟩,Z1798,Z2467⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨Z1210,Z4151,Z1210,Z1210⟩,Z1952,Z2663⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R Z2219 u105 105) u123 123),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3095,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,(R Z4006 u53 53),Z926,Z926⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z368,Z3318,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4092,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,Z2486⟩,⟨⟨Z576,Z3642,Z576,Z576⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4167,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,(R u71 Z2002 71),Z2686⟩,⟨⟨Z745,Z3933,Z745,Z745⟩,Z1496,(R u42 Z2235 42),Z2834⟩⟩,⟨⟨⟨Z188,(R u122 Z3195 122),Z188,Z188⟩,⟨Z958,Z4024,Z958,Z958⟩,Z1731,Z2412⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3378,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u7 Z1113 7),Z4109,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1876 u5 5) u53 53),Z2613⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,Z1385,Z2043,Z2742⟩,⟨⟨Z778,Z3952,Z778,Z778⟩,(R Z1533 u90 90),Z2267,Z2854⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3258 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z4042,Z991,Z991⟩,Z1768,Z2432⟩,⟨⟨Z496,Z3446,Z496,Z496⟩,⟨Z1172,(R Z4135 u53 53),Z1172,Z1172⟩,(R u6 Z1918 6),Z2647⟩,⟨⟨(R u6 Z651 6),Z3896,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1411,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),(R Z2778 u53 53)⟩,⟨⟨(R u26 Z847 26),(R Z3970 u53 53),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1558,(R Z2324 u105 105),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z3992,Z900,Z900⟩,(R Z1634 u95 95),Z2359⟩,⟨⟨(R u71 Z312 71),Z3306,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,Z1812,Z2473⟩,⟨⟨(R Z551 u140 140),Z3551,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1215,Z4155,Z1215,Z1215⟩,(R u7 Z1968 7),Z2674⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2223,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3106 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4010,Z933,Z933⟩,Z1696,Z2390⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3322,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u70 Z1086 70),Z4096,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2560⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,(R (R Z1372 u89 89) u123 123),Z2011,Z2691⟩,⟨⟨Z752,Z3937,Z752,Z752⟩,Z1505,(R u42 Z2239 42),Z2838⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3200,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u148 148),Z4028,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1744 u106 106),Z2416⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3385,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1127 7),Z4123,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z622,Z3818,Z622,Z622⟩,(R u26 Z1389 26),Z2051,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z787,Z3956,Z787,Z787⟩,Z1538,(R Z2272 u106 106),Z2858⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z996,Z4046,Z996,Z996⟩,Z1774,Z2437⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨Z1184,Z4139,Z1184,Z1184⟩,(R u6 Z1924 6),Z2651⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R (R Z2191 u41 41) u59 59) u171 171),Z2783⟩,⟨⟨(R u26 Z854 26),Z3974,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1590,(R (R Z2328 u105 105) u125 125),Z2891⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 (R (R Z2998 u90 90) u106 106) 122),Z35,Z35⟩,⟨Z907,Z3998,Z907,Z907⟩,(R Z1638 u95 95),Z2371⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3310,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1824 u164 164),Z2478⟩,⟨⟨Z559,Z3610,Z559,Z559⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R Z4159 u53 53),(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154)⟩,(R u7 Z1978 7),Z2678⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,(R u42 Z2227 42),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u61 (R u57 Z3118 57) 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4014,Z942,Z942⟩,(R u42 Z1704 42),Z2395⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3351,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1847,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z593,Z3689,Z593,Z593⟩,(R u26 Z1376 26),Z2022,Z2695⟩,⟨⟨Z761,Z3942,Z761,Z761⟩,Z1516,Z2243,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3208 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,Z4033,Z979,Z979⟩,Z1749,Z2421⟩,⟨⟨Z480,Z3422,Z480,Z480⟩,⟨(R u71 Z1142 71),(R Z4127 u53 53),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,Z2630⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1393,Z2061,Z2765⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,(R u61 Z2279 61),Z2869⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3294,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4065,Z1001,Z1001⟩,Z1780,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z513,Z3498,Z513,Z513⟩,⟨Z1193,Z4143,Z1193,Z1193⟩,(R u70 Z1940 70),Z2655⟩,⟨⟨(R u70 Z674 70),Z3905,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u90 90),(R (R Z2195 u59 59) u171 171),Z2787⟩,⟨⟨(R u26 Z863 26),Z3978,(R u26 Z863 26),(R u26 Z863 26)⟩,(R (R Z1609 u64 64) u160 160),(R u42 Z2334 42),Z2897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3985,Z884,Z884⟩,Z1626,(R u42 Z2342 42)⟩,⟨⟨(R u71 Z301 71),Z3299,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4071,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1794,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z526,Z3517,Z526,Z526⟩,⟨Z1202,(R Z4148 u53 53),Z1202,Z1202⟩,(R u70 Z1949 70),Z2660⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R u61 Z1438 61),Z2214,Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4003,Z919,Z919⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2383⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3315,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,Z2483⟩,⟨⟨Z570,Z3633,Z570,Z570⟩,⟨Z1339,Z4164,Z1339,Z1339⟩,(R u71 Z1997 71),Z2683⟩,⟨⟨(R u71 Z730 71),(R Z3930 u53 53),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u26 Z1492 26),Z2232,(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z163,(R u61 Z3167 61),Z163,Z163⟩,⟨Z951,Z4020,Z951,Z951⟩,Z1720,Z2409⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3373,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R u122 Z2587 122)⟩,⟨⟨Z609,Z3750,Z609,Z609⟩,Z1381,Z2038,Z2729⟩,⟨⟨Z772,Z3949,Z772,Z772⟩,(R Z1529 u90 90),Z2258,Z2849⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3231,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z4039,Z986,Z986⟩,Z1758,Z2429⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨(R Z1158 u95 95),Z4132,(R Z1158 u95 95),(R Z1158 u95 95)⟩,Z1905,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3870,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1408,(R u42 Z2135 42),Z2771⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1552,Z2311,(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z897 u90 90),Z3989,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1631,Z2353⟩,⟨⟨(R u71 Z309 71),Z3303,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z4075,Z1035,Z1035⟩,Z1799,Z2469⟩,⟨⟨Z534,Z3545,Z534,Z534⟩,⟨Z1212,Z4152,Z1212,Z1212⟩,Z1958,Z2664⟩,⟨⟨(R u7 Z695 7),Z3916,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1476 u89 89) u95 95) u125 125),(R (R Z2220 u105 105) u123 123),Z2802⟩⟩,⟨⟨⟨Z88,Z3096,Z88,Z88⟩,⟨Z928,Z4007,Z928,Z928⟩,(R (R Z1687 u105 105) u113 113),Z2387⟩,⟨⟨(R u1 Z370 1),Z3319,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1833,Z2487⟩,⟨⟨Z577,Z3644,Z577,Z577⟩,Z1356,(R u71 Z2003 71),Z2687⟩,⟨⟨Z746,Z3934,Z746,Z746⟩,Z1497,(R u42 Z2236 42),Z2835⟩⟩,⟨⟨⟨Z189,(R u122 Z3196 122),Z189,Z189⟩,⟨Z963,Z4025,Z963,Z963⟩,(R Z1741 u106 106),Z2413⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3380,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u7 Z1116 7),Z4110,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1879,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z616,Z3811,Z616,Z616⟩,(R u26 Z1386 26),Z2045,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z781,Z3953,Z781,Z781⟩,Z1535,Z2268,Z2855⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,(R Z4043 u53 53),Z992,Z992⟩,Z1769,Z2433⟩,⟨⟨Z501,Z3469,Z501,Z501⟩,⟨Z1174,Z4136,Z1174,Z1174⟩,(R u6 Z1920 6),Z2648⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2780⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,Z1560,(R (R Z2325 u105 105) u125 125),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3995,Z902,Z902⟩,(R Z1635 u95 95),Z2363⟩,⟨⟨(R u71 Z313 71),Z3307,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z4080,Z1043,Z1043⟩,(R Z1820 u164 164),Z2475⟩,⟨⟨(R Z552 u140 140),Z3602,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u26 Z1283 26),Z4156,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R u7 Z1971 7),Z2675⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R (R Z1480 u89 89) u95 95) u125 125),(R u42 Z2224 42),Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4011,Z935,Z935⟩,(R u42 Z1698 42),Z2392⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z4097 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z586,Z3661,Z586,Z586⟩,(R (R Z1373 u95 95) u123 123),Z2016,Z2692⟩,⟨⟨Z755,Z3938,Z755,Z755⟩,Z1509,Z2240,Z2839⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3201 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u148 148),Z4029,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1745 u106 106),Z2418⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4124,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,(R u26 Z1390 26),Z2054,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z789,Z3959,Z789,Z789⟩,Z1539,(R Z2273 u106 106),Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3291,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4047,Z998,Z998⟩,Z1775,Z2439⟩,⟨⟨Z507,Z3488,Z507,Z507⟩,⟨Z1186,Z4140,Z1186,Z1186⟩,(R u6 Z1925 6),Z2652⟩,⟨⟨(R u70 Z668 70),Z3902,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1422 u90 90),(R (R Z2192 u41 41) u171 171),Z2784⟩,⟨⟨(R u26 Z856 26),Z3975,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1595,Z2329,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z909,Z3999,Z909,Z909⟩,Z1639,(R Z2377 u106 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3311,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4084,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1825 u164 164),Z2479⟩,⟨⟨Z560,Z3611,Z560,Z560⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R Z4160 u53 53),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154)⟩,(R u71 Z1988 71),Z2679⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,Z2228,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 (R u57 Z3124 57) 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4015,Z945,Z945⟩,Z1705,Z2399⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4101,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,(R u122 Z2578 122)⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1377 26),Z2025,Z2696⟩,⟨⟨Z766,Z3943,Z766,Z766⟩,Z1517,Z2254,Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4034,Z981,Z981⟩,Z1751,Z2422⟩,⟨⟨Z481,Z3424,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2639⟩,⟨⟨(R u6 Z635 6),Z3865,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,Z2062,Z2766⟩,⟨⟨(R u1 Z798 1),Z3963,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,(R u61 Z2286 61),Z2875⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3295,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4067,Z1002,Z1002⟩,Z1783,(R Z2457 u176 176)⟩,⟨⟨Z516,Z3500,Z516,Z516⟩,⟨Z1194,Z4144,Z1194,Z1194⟩,(R u70 Z1941 70),Z2656⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1427 u90 90),(R (R (R Z2196 u41 41) u59 59) u171 171),Z2788⟩,⟨⟨Z868,Z3979,Z868,Z868⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2335 42),Z2898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
