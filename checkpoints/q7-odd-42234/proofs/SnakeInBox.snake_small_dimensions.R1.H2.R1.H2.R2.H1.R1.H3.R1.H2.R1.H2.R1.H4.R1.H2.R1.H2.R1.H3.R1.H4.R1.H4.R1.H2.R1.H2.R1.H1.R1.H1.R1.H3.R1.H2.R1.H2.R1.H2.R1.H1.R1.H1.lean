import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773485287) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 3490121) (lf 11476967587) (lf 11476967587)) (node (lf 33539064487963) (lf 126457259802696) (lf 33539064487963) (lf 33539064487963)) (lf 13893198023)) (node (node (lf 253969) (lf 141303956185305) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 3539315) (lf 128105521160359) (lf 128105521160359)) (lf 34638576148527) (lf 120960977551514)) (node (node (lf 84022336846697872777953286) (lf 3195139) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 11275395112) (lf 12819226795) (lf 12819226795)) (lf 9445602264933595545760) (lf 8302034753247350751392)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 34638307581975) (lf 123155503644696) (lf 34638307581975) (lf 34638307581975)) (lf 119310502125705) (lf 66527500509225))) (node (node (node (lf 1597603) (lf 62129856946225) (lf 1597603) (lf 1597603)) (node (lf 774711505958748292) (lf 3473749) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (lf 101553901283135817486237712)) (node (node (lf 1695919) (lf 16980484285) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 3473791) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117047) (lf 69825498701915)) (node (node (lf 10330428900450345598984) (lf 3227913) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494649641645356941328) (lf 15436144742) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1613893) (lf 7315726405)) (node (node (lf 6375596055) (lf 3244337) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813337) (lf 131952670539816) (lf 31339772813337) (lf 31339772813337)) (lf 1486237360290627659) (lf 131407546245323))) (node (node (node (lf 1122439) (lf 141303419347177) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (node (lf 95507501207548606221221916) (lf 139654620758136) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 2785348)) (node (node (lf 3422740499) (lf 140754602934462) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 12080685108) (lf 7315267629) (lf 7315267629)) (lf 1581121) (lf 123710025195679)) (node (node (lf 32437539397651) (lf 3522835) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187619) (lf 12080783412) (lf 3557187619) (lf 3557187619)) (lf 56629748359235) (lf 13208364209916567142438)) (node (node (lf 53330676293663) (lf 3211577) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524816023577) (lf 102266795671606) (lf 66524816023577) (lf 66524816023577)) (lf 5167996997) (lf 8389500973))) (node (node (node (lf 237573) (lf 2072825) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 3342701) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472861) (lf 123159866572952)) (node (node (lf 83417800140907063963435012) (lf 141304224751809) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 1917061) (lf 3288719403) (lf 3288719403)) (lf 106115691389105) (lf 193520556703776)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 1917073) (lf 31339638464533) (lf 31339638464533)) (lf 44535120453701) (lf 7047274537)) (node (node (lf 123708011454617) (lf 3506497) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288703145) (lf 15704997946) (lf 106115288703145) (lf 106115288703145)) (lf 8707854109071898132676) (lf 62129856897071)))) (node (node (node (node (lf 286739) (lf 140203773485231) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3244363) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834534455804051482) (lf 138551887888456) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 16040714439)) (node (node (lf 647175) (lf 2072701) (lf 647175) (lf 647175)) (node (lf 8560118009301034123428) (lf 3219847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216705567) (lf 123709890977949)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 12214919222) (lf 16040583343) (lf 16040583343)) (lf 1597507) (lf 9445746396616225063072)) (node (node (lf 14832345237) (lf 3424553) (lf 14832345237) (lf 14832345237)) (node (lf 11437260579666835849238) (lf 136349643374616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 128107668906181) (lf 136904835915977))) (node (node (node (lf 172037) (lf 111225344864161882050265136) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3408215) (lf 1368103) (lf 1368103)) (node (lf 33539064504365) (lf 131956831289446) (lf 33539064504365) (lf 33539064504365)) (lf 132505178595533)) (node (node (lf 270353) (lf 69826438225983) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 1105925) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309471) (lf 6510338079)) (node (node (lf 119307817394327) (lf 3244301) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 16107233392) (lf 132503030849705) (lf 132503030849705)) (lf 565315) (lf 1603340847951921188)) (node (node (lf 12819112095) (lf 3391797) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023607) (lf 100067638165556) (lf 66524816023607) (lf 66524816023607)) (lf 129206509478091) (lf 130857723322570))) (node (node (node (lf 1122313) (lf 132507057660081) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3375461) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187757) (lf 22817570836)) (node (node (lf 10403094675) (lf 141304359002361) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 12483338298) (lf 11879686315) (lf 11879686315)) (lf 35738356228129) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405331) (lf 12483436602) (lf 3691405331) (lf 3691405331)) (lf 6912794691) (lf 128108608413863)) (node (node (lf 53330676293657) (lf 3522875) (lf 53330676293657) (lf 53330676293657)) (node (lf 94300641405253634983526424) (lf 123157516910646) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 7315497029) (lf 132507057873069))) (node (node (node (lf 630829) (lf 2039929) (lf 630829) (lf 630829)) (node (lf 89464347826477860678582308) (lf 3375473) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298010295745849426076) (lf 190221820584010)) (node (node (lf 99516339658901) (lf 141303956250849) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 16644087928) (lf 3154468903) (lf 3154468903)) (lf 141300197744817) (lf 123710025179345)) (node (node (lf 981886983818403986) (lf 3178785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464594523139899412) (lf 16644186232) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12101532530700077023300) (lf 66527500755017)) (node (node (lf 8265006124671624741008) (lf 3391811) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 6376005711) (lf 69826438291503)))) (node (node (node (node (lf 1204357) (lf 9372026984762366017710) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 3490125) (lf 3020234789) (lf 3020234789)) (node (lf 105016045559963) (lf 15705260122) (lf 105016045559963) (lf 105016045559963)) (lf 53331750412361)) (node (node (lf 1302673) (lf 208915598770236) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 3441021) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96114251527134608856825886) (lf 139103322218653)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 12886007872) (lf 62125695688745) (lf 62125695688745)) (lf 5033746499) (lf 6913024067)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 104465954168998) (lf 100066832859176) (lf 104465954168998) (lf 104465954168998)) (lf 8560262142083443769540) (lf 136905372803241))) (node (node (node (lf 1220741) (lf 132507192107241) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3539287) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570860061) (lf 16108044400) (lf 68723570860061) (lf 68723570860061)) (lf 123709085556937)) (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 1187845) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 140200551833775) (lf 8523604059)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 16912539772) (lf 132504104607917) (lf 132504104607917)) (lf 630853) (lf 1892455)) (node (node (lf 14966579355) (lf 3522869) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542185) (lf 119858847760436) (lf 35737953542185) (lf 35737953542185)) (lf 120410416439491) (lf 130857655943338))) (node (node (node (lf 79791760605864921497911300) (lf 9445818464107210014928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 3506533) (lf 127005875298467) (lf 127005875298467)) (lf 103916399665309) (lf 22951804950)) (node (node (lf 29138736029715) (lf 141304358969585) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 13422862408) (lf 11879686309) (lf 11879686309)) (lf 11806208975238779568176) (lf 1144037465621381278)) (node (node (lf 102815008792731) (lf 3277079) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 13422960712) (lf 1482805) (lf 1482805)) (lf 127007083520195) (lf 1071984270166769830)) (node (node (lf 88521357631641) (lf 3162431) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107974297) (lf 136351656640566) (lf 101717107974297) (lf 101717107974297)) (lf 14832738507) (lf 139104396091565))) (node (node (node (lf 1679505) (lf 8121024568) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 3482023) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356244527) (lf 122610379350219)) (node (node (lf 1237015) (lf 9482770506747171700960) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 17046741118) (lf 7449468967) (lf 7449468967)) (lf 141300197728441) (lf 141302345474265)) (node (node (lf 4093878299) (lf 3391779) (lf 4093878299) (lf 4093878299)) (node (lf 12148056213) (lf 17046839422) (lf 12148056213) (lf 12148056213)) (lf 12101532530700077006856) (lf 7584161865)) (node (node (lf 3422855203) (lf 3162439) (lf 3422855203) (lf 3422855203)) (node (lf 136902151184537) (lf 126456722931776) (lf 136902151184537) (lf 136902151184537)) (lf 7449731147) (lf 140203907735787)))) (node (node (node (node (lf 1335431) (lf 9372022478413690945710) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3342673) (lf 95119098552483) (lf 95119098552483)) (node (lf 104466222637210) (lf 139652607492186) (lf 104466222637210) (lf 104466222637210)) (lf 62127843418185)) (node (node (lf 1433735) (lf 17249050845) (lf 1433735) (lf 1433735)) (node (lf 1342104577880981547) (lf 3359103) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 106115691405471) (lf 1135028616763637916)) (node (node (lf 31338296188951) (lf 3547567) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 14630838362) (lf 62126769446953) (lf 62126769446953)) (lf 13356277955) (lf 7047241765)) (node (node (lf 2080595991) (lf 3457325) (lf 2080595991) (lf 2080595991)) (node (lf 104465886920854) (lf 119858042454056) (lf 104465886920854) (lf 104465886920854)) (lf 8560262142083443769480) (lf 1117024664621465768))) (node (node (node (lf 73735) (lf 132507192074449) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 3490139) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311917) (lf 136355548954736) (lf 68723839311917) (lf 68723839311917)) (lf 8265082710607389065360)) (node (node (lf 1543675923) (lf 141304358756543) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 10201636888) (lf 3020251173) (lf 3020251173)) (lf 9371810785588751548574) (lf 8523604047)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 10201735192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 112163408068740) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 3473719) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119913) (lf 131953475846196) (lf 66524279119913) (lf 66524279119913)) (lf 981897982156300482) (lf 7584194605))) (node (node (node (lf 7379454313395251101828) (lf 9445818464106941382832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 3424615) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557138605) (lf 123709622395033)) (node (node (lf 29139004497941) (lf 141304358904001) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 15033475168) (lf 15906218149) (lf 15906218149)) (lf 11806208974138999439392) (lf 193520556818512)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 15033573472) (lf 33538661834773) (lf 33538661834773)) (lf 1035937878814244998) (lf 1908841)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 15906513101) (lf 1135039063399170220))) (node (node (node (lf 1417373) (lf 17249018041) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 3391859) (lf 128104447402149) (lf 128104447402149)) (lf 35738356211743) (lf 122060556427466)) (node (node (lf 3691192343) (lf 9482770504547611443392) (lf 3691192343) (lf 3691192343)) (node (lf 11879702695) (lf 1187975) (lf 11879702695) (lf 11879702695)) (lf 106115288670369) (lf 123709622460577)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 34638441930775) (lf 102264782405656) (lf 34638441930775) (lf 34638441930775)) (lf 119311039013063) (lf 7047028777)) (node (node (lf 3422904355) (lf 3375433) (lf 3422904355) (lf 3422904355)) (node (lf 9150449853405299277976) (lf 138551351017536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14027448523) (lf 132507192058063))))) (node (node (node (node (node (lf 155655) (lf 131407411994831) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3539273) (lf 11476983971) (lf 11476983971)) (node (lf 34638576115739) (lf 15705112648) (lf 34638576115739) (lf 34638576115739)) (lf 14966972619)) (node (node (lf 385041) (lf 141303956185273) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 3252619) (lf 101716705222793) (lf 101716705222793)) (lf 34638576148511) (lf 122060489179290)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 12080021511) (lf 16040452267) (lf 16040452267)) (lf 9445602264933595480224) (lf 9445746397716005191840)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835947558) (lf 126454038577176) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 128106595147913) (lf 136905372803303))) (node (node (node (lf 873787397950718084) (lf 62129856913457) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810740302977712260) (lf 3490133) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (lf 101553901350691461298487312)) (node (node (lf 927837191354318982) (lf 16980353213) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 3506559) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117039) (lf 53332690034719)) (node (node (lf 10330428900450345582600) (lf 3293449) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97318524526761) (lf 1916935) (lf 97318524526761) (lf 97318524526761)) (lf 4899512387) (lf 7046996005)) (node (node (lf 6375858207) (lf 3309873) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136309) (lf 136350717116456) (lf 66524279136309) (lf 66524279136309)) (lf 1486237360290619458) (lf 131407546245291))) (node (node (node (lf 1237127) (lf 132507057856721) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 3473761) (lf 100616656707747) (lf 100616656707747)) (node (lf 95509714830349899919622172) (lf 139654889193596) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2785300)) (node (node (lf 3422773267) (lf 1153061708313116862) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 12214255621) (lf 7315234853) (lf 7315234853)) (lf 35738356260921) (lf 140202833862863)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 12214255633) (lf 3557187603) (lf 3557187603)) (lf 5302198343) (lf 13208364209366475784230)) (node (node (lf 35736342732825) (lf 3359035) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524279021593) (lf 105565330604086) (lf 66524279021593) (lf 66524279021593)) (lf 7315497035) (lf 13429788193594314162220))) (node (node (node (lf 368645) (lf 2039989) (lf 368645) (lf 368645)) (node (lf 31339370061863) (lf 3285391) (lf 31339370061863) (lf 31339370061863)) (lf 9298023808194401697964) (lf 136354476007576)) (node (node (lf 86321931657363) (lf 141304224686305) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 16107044869) (lf 3288719399) (lf 3288719399)) (lf 106115691389089) (lf 123710025212121)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 16107044881) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 57729259987013) (lf 66528037642343)) (node (node (lf 7084274890716363292816) (lf 3522881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288703129) (lf 131953878499386) (lf 106115288703129) (lf 106115288703129)) (lf 1695823) (lf 69826572574799)))) (node (node (node (node (lf 548883) (lf 140203773452495) (lf 548883) (lf 548883)) (node (lf 2751766563) (lf 3260747) (lf 2751766563) (lf 2751766563)) (node (lf 11584825526706189451290) (lf 139651399532616) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 16040845519)) (node (node (lf 647199) (lf 25502392428) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 3375485) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216672815) (lf 139103053766861)) (node (node (lf 711652314142883974) (lf 3293443) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 12482723847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4765294659) (lf 843875)) (node (node (lf 14832607389) (lf 3457321) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579116744491030) (lf 138548666662936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 128106595131529) (lf 136904835915945))) (node (node (node (lf 303109) (lf 13577312605488510795824) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 3424599) (lf 30239321546787) (lf 30239321546787)) (node (lf 33539064504349) (lf 136354877866086) (lf 33539064504349) (lf 33539064504349)) (lf 123709085573321)) (node (node (lf 401425) (lf 210015244632158) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 1089543) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866551) (lf 69825498701903)) (node (node (lf 119307817394325) (lf 3260685) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607919) (lf 16643981319) (lf 132504104607919) (lf 132504104607919)) (lf 5167980613) (lf 1603338648525766692)) (node (node (lf 14966595743) (lf 3424565) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (lf 120410282221763) (lf 130857723322538))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3391845) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187741) (lf 22952001606)) (node (node (lf 10403111059) (lf 141304359002353) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 12885426181) (lf 11611234469) (lf 11611234469)) (lf 35738356162593) (lf 1144037465621479630)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 12885426193) (lf 3959840803) (lf 3959840803)) (lf 6912860231) (lf 131407143297191)) (node (node (lf 87045020344130017658339344) (lf 3178813) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94300641436780481776779288) (lf 126456051843126) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 12249124497688531386436) (lf 139104127639757))) (node (node (node (lf 9887797121271134814212) (lf 991336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347790445215167578120) (lf 3408241) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808193998979228) (lf 1558297154224209946)) (node (node (lf 702645114753925252) (lf 141303956250817) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243499) (lf 16912449541) (lf 4228243499) (lf 4228243499)) (lf 141300197744801) (lf 141302345490641)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 16912449553) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 1335331) (lf 3424579) (lf 1335331) (lf 1335331)) (node (lf 136901614280857) (lf 109964048269376) (lf 136901614280857) (lf 136901614280857)) (lf 7449747535) (lf 13503521126143398363182)))) (node (node (node (node (lf 1335429) (lf 8855513644349823500462) (lf 1335429) (lf 1335429)) (node (lf 3557105701) (lf 3178833) (lf 3557105701) (lf 3557105701)) (node (lf 103916399583387) (lf 131956025983066) (lf 103916399583387) (lf 103916399583387)) (lf 62127843434569)) (node (node (lf 1433745) (lf 208915598770236) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 3473789) (lf 1400875) (lf 1400875)) (lf 96114251527134608588390430) (lf 1135030266232520908)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 13422362631) (lf 62126769446959) (lf 62126769446959)) (lf 6644359235) (lf 6913024035)) (node (node (lf 2214846487) (lf 3195179) (lf 2214846487) (lf 2214846487)) (node (lf 104465954168982) (lf 102265856147496) (lf 104465954168982) (lf 104465954168982)) (lf 7969930299079227113608) (lf 132506789159081))) (node (node (node (lf 1351813) (lf 141303419363565) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 3359067) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738221977645) (lf 16644915320) (lf 35738221977645) (lf 35738221977645)) (lf 132505178579145)) (node (node (lf 1450129) (lf 1720444884026638398) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 1089553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200551833759) (lf 6376087583)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 17046683655) (lf 132504104607913) (lf 132504104607913)) (lf 112713432342723) (lf 57731273482311)) (node (node (lf 12819095703) (lf 3359031) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542169) (lf 123157382692916) (lf 35737953542169) (lf 35737953542169)) (lf 129206509461699) (lf 1941613))) (node (node (node (lf 110512261243017) (lf 9445818464107210014896) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 3539301) (lf 127005875364007) (lf 127005875364007)) (lf 139100906021045) (lf 188022797156374)) (node (node (lf 1677893651) (lf 141304358969569) (lf 1677893651) (lf 1677893651)) (node (lf 12685025453) (lf 14630469637) (lf 12685025453) (lf 12685025453)) (lf 11806208975238779568160) (lf 1144036915530023070)) (node (node (lf 120407194837147) (lf 3326231) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638579237) (lf 14630469649) (lf 31339638579237) (lf 31339638579237)) (lf 127007486189767) (lf 127558852591782)) (node (node (lf 106113677910173) (lf 3277119) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (lf 15906480331) (lf 1135039063399416012))) (node (node (node (lf 1286277) (lf 8121024568) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 3506545) (lf 97318121824421) (lf 97318121824421)) (lf 35738356244511) (lf 122610379350171)) (node (node (lf 1677910035) (lf 9482770506747171700928) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 139271) (lf 7449600047) (lf 7449600047)) (lf 106115557105825) (lf 141302345474257)) (node (node (lf 2214830101) (lf 3522851) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 92369177608216) (lf 846777897163456660) (lf 846777897163456660)) (lf 119310502125765) (lf 7584161833)) (node (node (lf 6644080675) (lf 3211591) (lf 6644080675) (lf 6644080675)) (node (lf 136901614182553) (lf 15705047104) (lf 136901614182553) (lf 136901614182553)) (lf 6375989319) (lf 132507192090831)))) (node (node (node (node (lf 1597575) (lf 1974385) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3375445) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295844155546) (lf 126458870415456) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192781)) (node (node (lf 1695879) (lf 17249050813) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 3383707) (lf 102816082665643) (lf 102816082665643)) (lf 140200686117051) (lf 1135030266232406172)) (node (node (lf 31338296188949) (lf 3383707) (lf 31338296188949) (lf 31338296188949)) (node (lf 91880723694654925561987088) (lf 15033171975) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13624713411) (lf 7315677253)) (node (node (lf 4228112411) (lf 3457327) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (lf 8560262142083443753096) (lf 1080992019110232232))) (node (node (node (lf 188423) (lf 132507192074417) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 3318163) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311901) (lf 138554572243056) (lf 68723839311901) (lf 68723839311901)) (lf 8855378520966094717072)) (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 11274616837) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751483038) (lf 8523603999)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497287824) (lf 11274616849) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 112163609419908) (lf 13208364209916567371846)) (node (node (lf 1318945) (lf 3506487) (lf 1318945) (lf 1318945)) (node (lf 66524279119897) (lf 136351522422836) (lf 66524279119897) (lf 66524279119897)) (lf 1053955576194228418) (lf 68727060930637))) (node (node (node (lf 237585) (lf 9445818463007429755056) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 136904298930329)) (node (node (lf 1946361877) (lf 141304358772929) (lf 1946361877) (lf 1946361877)) (node (lf 15906349229) (lf 15435874309) (lf 15906349229) (lf 15906349229)) (lf 106115691421873) (lf 193520556818464)) (node (node (lf 102815008776339) (lf 3473689) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 15435874321) (lf 29140480991253) (lf 29140480991253)) (lf 1035941177416278150) (lf 7584161895)) (node (node (lf 106113677893785) (lf 3408193) (lf 106113677893785) (lf 106113677893785)) (node (lf 101717107875993) (lf 119859250413626) (lf 101717107875993) (lf 101717107875993)) (lf 14832738501) (lf 1957999))) (node (node (node (lf 1679517) (lf 16712016089) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 3424627) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956087) (lf 999920078253801626)) (node (node (lf 2080563219) (lf 9482761497348356702400) (lf 2080563219) (lf 2080563219)) (node (lf 12819243183) (lf 10200743943) (lf 12819243183) (lf 12819243183)) (lf 141300197630113) (lf 141302345441441)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 6644129827) (lf 3408201) (lf 6644129827) (lf 6644129827)) (node (lf 1531963) (lf 139650862661696) (lf 1531963) (lf 1531963)) (lf 14027448519) (lf 132507192058031))))) (node (node (node (node (node (lf 286727) (lf 131407411994799) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 3162443) (lf 93469629776035) (lf 93469629776035)) (node (lf 94902964506261946789871642) (lf 131954818023496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040714443)) (node (node (lf 647185) (lf 141303956054201) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 3449251) (lf 128104984289417) (lf 128104984289417)) (lf 69823216705591) (lf 123709890977997)) (node (node (lf 100615582834835) (lf 3227907) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 12080701492) (lf 12819226791) (lf 12819226791)) (lf 9445602264933327044768) (lf 9445746397716005126304)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835947542) (lf 15704719384) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 119311039013061) (lf 132506789404873))) (node (node (node (lf 1089541) (lf 13577312605488510992464) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 3539285) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738222026797) (lf 139653010145376) (lf 35738222026797) (lf 35738222026797)) (lf 114912858317001)) (node (node (lf 1187857) (lf 1153060608667254972) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 3539327) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117023) (lf 6510338127)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 1917063) (lf 106114751783085) (lf 106114751783085)) (lf 4899512387) (lf 7315431461)) (node (node (lf 10805829787) (lf 3227955) (lf 10805829787) (lf 10805829787)) (node (lf 35737953558569) (lf 138549740404776) (lf 35737953558569) (lf 35737953558569)) (lf 113813212455107) (lf 130307900137643))) (node (node (node (lf 1368199) (lf 132507057856689) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 3490145) (lf 127004935774371) (lf 127004935774371)) (lf 95509714816837451367415836) (lf 22817570836)) (node (node (lf 10109040946669330530323) (lf 1153061708313116862) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7315365933) (lf 12214902838) (lf 7315365933) (lf 7315365933)) (lf 35738356260913) (lf 140202833862815)) (node (node (lf 32437673615379) (lf 3195157) (lf 32437673615379) (lf 32437673615379)) (node (lf 3959873587) (lf 12215001142) (lf 3959873587) (lf 3959873587)) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 53328528777241) (lf 3391803) (lf 53328528777241) (lf 53328528777241)) (node (lf 94298575369917379513745432) (lf 109963377180726) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 5436448837) (lf 139104396091627))) (node (node (node (lf 368669) (lf 2072757) (lf 368669) (lf 368669)) (node (lf 57728186064937) (lf 3309935) (lf 57728186064937) (lf 57728186064937)) (lf 9298023808194401697948) (lf 136354006106264)) (node (node (lf 99516071190675) (lf 141304224686273) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 16107217008) (lf 4228259887) (lf 4228259887)) (lf 141300197744825) (lf 141302345490653)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 16107315312) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 40136939708425) (lf 62129454243913)) (node (node (lf 8264866511433774596240) (lf 3547567) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184565) (lf 136351925076026) (lf 136902151184565) (lf 136902151184565)) (lf 5436465227) (lf 69826572574767)))) (node (node (node (node (lf 548899) (lf 140203773452463) (lf 548899) (lf 548899)) (node (lf 3557072931) (lf 3342667) (lf 3557072931) (lf 3557072931)) (node (lf 11584834533905444192282) (lf 123159932829786) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8781650092566125297862)) (node (node (lf 647215) (lf 208915598770236) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 3391869) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216672799) (lf 139103053766813)) (node (node (lf 819742003801809030) (lf 3326211) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1450033) (lf 12483354682) (lf 1450033) (lf 1450033)) (lf 5033730115) (lf 811075)) (node (node (lf 8117414157133615939732) (lf 3506473) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091751) (lf 139648178307096) (lf 105015777091751) (lf 105015777091751)) (lf 128107668971721) (lf 128108608430249))) (node (node (node (lf 565253) (lf 13577312605488242360368) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 3473751) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723570860085) (lf 138553901154406) (lf 68723570860085) (lf 68723570860085)) (lf 132505178595529)) (node (node (lf 663569) (lf 210015244632126) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 1106053) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866543) (lf 69825498701855)) (node (node (lf 101715631349897) (lf 3293453) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766697) (lf 16644104312) (lf 106114751766697) (lf 106114751766697)) (lf 5167980613) (lf 1603340847549022244)) (node (node (lf 10671579287) (lf 3473717) (lf 10671579287) (lf 10671579287)) (node (lf 66524279136297) (lf 105565196386356) (lf 66524279136297) (lf 66524279136297)) (lf 129206375243971) (lf 1071986469458493610))) (node (node (node (lf 79790579942186610048679940) (lf 132506789224625) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360931) (lf 3424613) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472891) (lf 188022797156374)) (node (node (lf 84672462880915) (lf 141304359002337) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 12885991488) (lf 12684992683) (lf 12684992683)) (lf 35738222010401) (lf 1008928926708908190)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 12886089792) (lf 3959840787) (lf 3959840787)) (lf 98531217785703672605851654) (lf 130857454854342)) (node (node (lf 87046200935750735069642768) (lf 3277117) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288719541) (lf 15704965174) (lf 106115288719541) (lf 106115288719541)) (lf 14027432139) (lf 139104127639725))) (node (node (node (lf 1286289) (lf 8121024568) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 3441009) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1564735) (lf 190221820583962)) (node (node (lf 810733704834072708) (lf 141303956119745) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468971) (lf 16912523388) (lf 7449468971) (lf 7449468971)) (lf 106115557171377) (lf 123710025113761)) (node (node (lf 2214830107) (lf 3277089) (lf 2214830107) (lf 2214830107)) (node (lf 12685090997) (lf 16912621692) (lf 12685090997) (lf 12685090997)) (lf 12101532526851584983048) (lf 57731273269289)) (node (node (lf 2617548835) (lf 3457347) (lf 2617548835) (lf 2617548835)) (node (lf 106115288604825) (lf 119859653066816) (lf 106115288604825) (lf 106115288604825)) (lf 5302214727) (lf 13503584176538181550126)))) (node (node (node (node (lf 1597573) (lf 9372026984762365821102) (lf 1597573) (lf 1597573)) (node (lf 3557138469) (lf 3211601) (lf 3557138469) (lf 3557138469)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 62128917192783)) (node (node (lf 1695889) (lf 208915598770236) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 3506557) (lf 32438613270563) (lf 32438613270563)) (lf 106115691405495) (lf 1008927827197264028)) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 13422878792) (lf 62125695672361) (lf 62125695672361)) (lf 6644392003) (lf 7315726435)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 101167352037526) (lf 105564391079976) (lf 101167352037526) (lf 101167352037526)) (lf 8560226109437932765320) (lf 136904835670185))) (node (node (node (lf 1613957) (lf 132507192107217) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 3391835) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738221977629) (lf 16913350780) (lf 35738221977629) (lf 35738221977629)) (lf 132506252353741)) (node (node (lf 1712273) (lf 141304358887647) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 1187973) (lf 1417261) (lf 1417261)) (lf 7084410014100092207262) (lf 69825364451407)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 17046757502) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 918844288368394372) (lf 61029942616135)) (node (node (lf 14966579351) (lf 3408183) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023605) (lf 126455917625396) (lf 66524816023605) (lf 66524816023605)) (lf 129207314800843) (lf 8389533805))) (node (node (node (lf 6198790635083801870468) (lf 8892402629997261095088) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 3359079) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100906021037) (lf 188022797156374)) (node (node (lf 1946329107) (lf 141304358969537) (lf 1946329107) (lf 1946329107)) (node (lf 15906250925) (lf 14630821978) (lf 15906250925) (lf 15906250925)) (lf 11806208975238779502624) (lf 1843297)) (node (node (lf 102814874558611) (lf 3375385) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579221) (lf 14630920282) (lf 31339638579221) (lf 31339638579221)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 3309887) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719529) (lf 139650191573046) (lf 106115288719529) (lf 106115288719529)) (lf 14027432133) (lf 1135039063399415980))) (node (node (node (lf 1417349) (lf 17249018089) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 3539313) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956091) (lf 121510733373595)) (node (node (lf 30238650343447) (lf 9482770506747171569856) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943850287122169894) (lf 1187847) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 141300197728433) (lf 123709890896033)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 98966247473176) (lf 1499191) (lf 1499191)) (lf 128106595147973) (lf 8121032777)) (node (node (lf 3422871587) (lf 3227975) (lf 3422871587) (lf 3422871587)) (node (lf 7084382990303170461848) (lf 131954281152576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7449731143) (lf 132507192090799)))) (node (node (node (node (lf 1335443) (lf 62129856946281) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3391829) (lf 99517413531813) (lf 99517413531813)) (node (lf 103366643761306) (lf 15705309280) (lf 103366643761306) (lf 103366643761306)) (lf 62128917192777)) (node (node (lf 1433759) (lf 141304224653533) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 3408255) (lf 129204361732267) (lf 129204361732267)) (lf 106115691372719) (lf 1826911)) (node (node (lf 10330428900450345598996) (lf 3178761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91882494582086001678942224) (lf 15033491552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13624729795) (lf 7315677221)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558581) (lf 126455112319016) (lf 35737953558581) (lf 35737953558581)) (lf 1663051) (lf 1117020816129196200))) (node (node (node (lf 319495) (lf 141303419363537) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3375457) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68723570810925) (lf 139654083887216) (lf 68723570810925) (lf 68723570810925)) (lf 8855446076609906966672)) (node (node (lf 3422724115) (lf 140754603065566) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 11275378728) (lf 3288703013) (lf 3288703013)) (lf 9371810785588483047582) (lf 123710025195727)) (node (node (lf 1269787) (lf 3358995) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 11275477032) (lf 3691421747) (lf 3691421747)) (lf 1630279) (lf 13208364209916567371814)) (node (node (lf 35736342749209) (lf 3522871) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737953443865) (lf 138550545711156) (lf 35737953443865) (lf 35737953443865)) (lf 1679437) (lf 68727060930605))) (node (node (node (lf 368657) (lf 811059) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 3506535) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472885) (lf 136903761928345)) (node (node (lf 3556974613) (lf 141304224751857) (lf 3556974613) (lf 3556974613)) (node (lf 8707709976289488486564) (lf 15436128358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691421857) (lf 1585320401457250336)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 15436226662) (lf 33538930286629) (lf 33538930286629)) (lf 1035941177349128326) (lf 8121032807)) (node (node (lf 123705863938201) (lf 3440961) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614297257) (lf 123157785346106) (lf 136901614297257) (lf 136901614297257)) (lf 15906480325) (lf 69826572574823))) (node (node (node (lf 1679533) (lf 16712016057) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 3473779) (lf 97318121824393) (lf 97318121824393)) (lf 69823350956079) (lf 122060556427418)) (node (node (lf 3691175955) (lf 3162371) (lf 3691175955) (lf 3691175955)) (node (lf 16040468655) (lf 10201653272) (lf 16040468655) (lf 16040468655)) (lf 7121298999747529801888) (lf 141302345375905)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (node (lf 34638307680279) (lf 109961363914776) (lf 34638307680279) (lf 34638307680279)) (lf 114912455614601) (lf 66528037642281)) (node (node (lf 87650737709102135901454371) (lf 3424585) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638710399027) (lf 119860189937736) (lf 34638710399027) (lf 34638710399027)) (lf 14966989007) (lf 140203907735759))))) (node (node (node (node (node (lf 548871) (lf 140203773485263) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3195211) (lf 1351717) (lf 1351717)) (node (lf 11584834534455804051498) (lf 136352864600136) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14966972615)) (node (node (lf 253959) (lf 1153058409375531192) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 3187075) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705583) (lf 139103322218715)) (node (node (lf 100615985504407) (lf 3260675) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 12214255623) (lf 16040452263) (lf 16040452263)) (lf 9445602263833815416992) (lf 9445746397715736690848)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 11437233557518980268054) (lf 131951596797976) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 128107132035269) (lf 132506789404841))) (node (node (node (lf 73733) (lf 13577312605488510992432) (lf 73733) (lf 73733)) (node (lf 810742502202318980) (lf 3359063) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 68723839311931) (lf 15705358438) (lf 68723839311931) (lf 68723839311931)) (lf 123709085573325)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 57349) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309487) (lf 8523620447)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783081) (lf 16107044871) (lf 106114751783081) (lf 106114751783081)) (lf 5167947843) (lf 1603340847951921220)) (node (node (lf 10805829783) (lf 3375413) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558553) (lf 139649252048936) (lf 35737953558553) (lf 35737953558553)) (lf 120410416455883) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 141303419347153) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 3514795) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187765) (lf 22817570836)) (node (node (lf 10134659219) (lf 140203706269886) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651620) (lf 12482723845) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 35738356260897) (lf 140202699612367)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405347) (lf 12482723857) (lf 3691405347) (lf 3691405347)) (lf 6912811079) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 3440955) (lf 53330676293661) (lf 53330676293661)) (node (lf 94300641436780481776877592) (lf 119858981978166) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 7315529805) (lf 132507057873101))) (node (node (node (lf 630813) (lf 16913465524) (lf 630813) (lf 630813)) (node (lf 89462576903014139050622984) (lf 3342703) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401632412) (lf 1794139)) (node (node (lf 99516339626131) (lf 141304224555201) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 16643981317) (lf 7449485359) (lf 7449485359)) (lf 106115691323553) (lf 123710025212065)) (node (node (lf 981886983952629915) (lf 3277083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363446580124630417428) (lf 16643981329) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 57729796874309) (lf 62129454243881)) (node (node (lf 8265006124671624773776) (lf 3359043) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 5436465223) (lf 69826438291535)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372026984762366017742) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3440973) (lf 29140078370853) (lf 29140078370853)) (node (lf 105016045559979) (lf 126458467762266) (lf 105016045559979) (lf 105016045559979)) (lf 1712209)) (node (node (lf 9961593105864873607174) (lf 25502392380) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 3416479) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96111964126363120197550110) (lf 139103322218701)) (node (node (lf 819742003734659206) (lf 3350935) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737416622121) (lf 12885426183) (lf 35737416622121) (lf 35737416622121)) (lf 6644342851) (lf 811043)) (node (node (lf 1302559) (lf 3522857) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 98967321215016) (lf 105015642742935) (lf 105015642742935)) (lf 128107132035209) (lf 136905372803273))) (node (node (node (lf 1122437) (lf 13577312604388730732592) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 3490135) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860077) (lf 139653412798566) (lf 68723570860077) (lf 68723570860077)) (lf 132506252353743)) (node (node (lf 1187977) (lf 210015244501054) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 139269) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551866527) (lf 6376087631)) (node (node (lf 119307817394313) (lf 3326221) (lf 119307817394313) (lf 119307817394313)) (node (lf 132503030833321) (lf 16912449543) (lf 132503030833321) (lf 132503030833321)) (lf 598085) (lf 1603340847951675428)) (node (node (lf 12819095707) (lf 3506485) (lf 12819095707) (lf 12819095707)) (node (lf 66524279136281) (lf 109963242962996) (lf 66524279136281) (lf 66524279136281)) (lf 129207314784459) (lf 129758144315562))) (node (node (node (lf 79791760533807327459983364) (lf 141303419117745) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 3457381) (lf 127005338427555) (lf 127005338427555)) (lf 103916399665325) (lf 22952001558)) (node (node (lf 1220629) (lf 141304359002305) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 13422362629) (lf 15906218155) (lf 15906218155)) (lf 96716463925156082222497824) (lf 1144037465621479582)) (node (node (lf 10404369013426501156891) (lf 3227927) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 92484965266054652776169490) (lf 13422362641) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 113812943986883) (lf 130857454854310)) (node (node (lf 87046201075363972919820304) (lf 3309885) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 101717107974313) (lf 131953610063926) (lf 101717107974313) (lf 101717107974313)) (lf 13758980293) (lf 139104396091597))) (node (node (node (lf 1417361) (lf 991288) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 3457393) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35738356244535) (lf 190221619118106)) (node (node (lf 810733705035423876) (lf 141303419248833) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243495) (lf 17046683653) (lf 4228243495) (lf 4228243495)) (lf 106115557171361) (lf 141302345490593)) (node (node (lf 1946378261) (lf 3293473) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 17046683665) (lf 103915996881045) (lf 103915996881045)) (lf 12101532530700077023240) (lf 8121098345)) (node (node (lf 2885984291) (lf 3490115) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184553) (lf 123158187999296) (lf 136902151184553) (lf 136902151184553)) (lf 6375989323) (lf 132507192090855)))) (node (node (node (node (lf 1204359) (lf 9372026984762097385646) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3244369) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 104466222637226) (lf 138553095848026) (lf 104466222637226) (lf 104466222637226)) (lf 53331750395977)) (node (node (lf 1302663) (lf 17249050861) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 3539325) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691405487) (lf 1135030266232520860)) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446957) (lf 14630469639) (lf 62126769446957) (lf 62126769446957)) (lf 11880144576919061954627) (lf 7047241797)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 855785096552431766) (lf 109962437656616) (lf 855785096552431766) (lf 855785096552431766)) (lf 8560262138234951729288) (lf 1117024664621465800))) (node (node (node (lf 1105927) (lf 141303419363561) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 3440987) (lf 56628540137507) (lf 56628540137507)) (node (lf 68723839311925) (lf 17047568510) (lf 68723839311925) (lf 68723839311925)) (lf 132506252353737)) (node (node (lf 1204243) (lf 141304358887615) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 10200743941) (lf 3288703019) (lf 3288703019)) (lf 9371810785588751548590) (lf 69825364451359)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 10200743953) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 109964384813188) (lf 61029942616103)) (node (node (lf 14966841503) (lf 3424567) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 15704948788) (lf 31339638497305) (lf 31339638497305)) (lf 129207314768067) (lf 7584194637))) (node (node (node (lf 7379382255801213173892) (lf 9445818464107209818288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 3408231) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139100906021021) (lf 136904298930377)) (node (node (lf 3556941843) (lf 141304358904033) (lf 3556941843) (lf 3556941843)) (node (lf 12684992677) (lf 15033171973) (lf 12684992677) (lf 12684992677)) (lf 11806208975238511067168) (lf 53332689952801)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 15033171985) (lf 33538661834789) (lf 33538661834789)) (lf 927851487757353094) (lf 130857387475110)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288719513) (lf 105565599039546) (lf 106115288719513) (lf 106115288719513)) (lf 14832771277) (lf 1135037413930401964))) (node (node (node (lf 1679493) (lf 17249018073) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 3359091) (lf 92919941079177) (lf 92919941079177)) (lf 35738356211759) (lf 122610245001371)) (node (node (lf 2080579607) (lf 9482770506746634698944) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 1105937) (lf 11879702699) (lf 11879702699)) (lf 141300197728417) (lf 141302345474209)) (node (node (lf 4093878293) (lf 3195173) (lf 4093878293) (lf 4093878293)) (node (lf 31339772796951) (lf 100065759117336) (lf 31339772796951) (lf 31339772796951)) (lf 110514274869385) (lf 8121032745)) (node (node (lf 6644097059) (lf 3342663) (lf 6644097059) (lf 6644097059)) (node (lf 9150418326558640242840) (lf 136352327729216) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 7449862223) (lf 140203907735783)))) (node (node (node (node (lf 1597587) (lf 62129856946257) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3424597) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (lf 101553310987325458780586000)) (node (node (lf 1695903) (lf 16980484317) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 3441023) (lf 102815948431523) (lf 102815948431523)) (lf 106115691372703) (lf 6510338139)) (node (node (lf 10330428896601853558792) (lf 3211529) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91882494649641645491191824) (lf 15435874311) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 111063963566275) (lf 6644342821)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 15704850472) (lf 31339772813353) (lf 31339772813353)) (lf 1486230763086635074) (lf 1117024664621220008))) (node (node (node (lf 581639) (lf 141303419363505) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 3408225) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723570810909) (lf 138555109113976) (lf 68723570810909) (lf 68723570810909)) (lf 8855446076609906933904)) (node (node (lf 1812127763) (lf 140754603065534) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 12080021509) (lf 4094042157) (lf 4094042157)) (lf 9371806279240076607646) (lf 140202833862875)) (node (node (lf 50029859676187) (lf 3391763) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959857203) (lf 12080021521) (lf 3959857203) (lf 3959857203)) (lf 4899528771) (lf 13208337187768711561254)) (node (node (lf 53328528793625) (lf 3178809) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524816023593) (lf 139650057355316) (lf 66524816023593) (lf 66524816023593)) (lf 5436448843) (lf 8389501005))) (node (node (node (lf 630801) (lf 24831082546) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 3539303) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472877) (lf 136354476007624)) (node (node (lf 3557007381) (lf 141304224751841) (lf 3557007381) (lf 3557007381)) (node (lf 1433647) (lf 1916933) (lf 1433647) (lf 1433647)) (lf 141300197744829) (lf 1585320401457250336)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 1916945) (lf 33538930286613) (lf 33538930286613)) (lf 1646665) (lf 7047274569)) (node (node (lf 123708011454621) (lf 3473729) (lf 123708011454621) (lf 123708011454621)) (node (lf 136901614297241) (lf 126456320278586) (lf 136901614297241) (lf 136901614297241)) (lf 15906611405) (lf 62129856897103))) (node (node (node (lf 918828892453732484) (lf 16711884985) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289447) (lf 3506547) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956063) (lf 999920078253801626)) (node (node (lf 3691241495) (lf 3187075) (lf 3691241495) (lf 3691241495)) (node (lf 11745452199) (lf 11274616839) (lf 11745452199) (lf 11745452199)) (lf 9445602264933595545776) (lf 9445746397716005191888)) (node (node (lf 14832345243) (lf 3211559) (lf 14832345243) (lf 14832345243)) (node (lf 30239992635415) (lf 119856968712216) (lf 30239992635415) (lf 30239992635415)) (lf 128107668906183) (lf 62129453998121)) (node (node (lf 11208532131) (lf 3457353) (lf 11208532131) (lf 11208532131)) (node (lf 34638710399003) (lf 123158724870216) (lf 34638710399003) (lf 34638710399003)) (lf 16040730831) (lf 140203907735727))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c40008ae701f22b0c6cb8dbc9b83023c24789d3926e298c4e94dbf8a8e1cea6dec00110de2b9a6ddc3bb10dd36e64a58a8712d135be3fb88bc939717a44e54d2787c2357a67cc3e11a4d33a61f0833309f9270e1c084d692770ebc437490f811e243c49d400181e2000407c8ac319f20e6c6748acb1b3a2b1c6b7891b1386218c55f8861067e0e4c575846d1b6f10b42044db594aa2a6c4fc4cf981f203c467c4d578d3e19b267ccac310c62afc6da8acb07b23674563833f1aae33e26dac863157e3566015802910c235645754db388da0e4a6d8ca1d151e28fa6d7c8790725244e571802d0052192450f89131b5b2a446d5c7b5111536a60b0841e931f24644c74da78fce22aa4c4ca85131136966c5888e9b472a6448d8a490e55000607880f9158600046d18ae69a0b00b40158d049b47365c4374d798f9e216a6aac7cf1af135462508d2e9a8b0f0443740019aaa03e456180f1000211b46a78abf1aa235145654d8b98ba26aa6a8c46d027a0ecc6c5842107fe35426d0cd851a71367e62e8a1e800303c40cc8d5501f22b0c000839b19d22b2c6ce8ac71ade246c53b8863157e0edc19f8abb072a092c56d870b10bd2abe3ee89a98e161cea200c70b0e7d000609e8029004e048c4ab89111352218c55f8d8b084200045578aee8003009c014812310c62afc6c58957122226a4015800115960f646ce8ac708020d9a6cec4950725366e125874e955f24cc563840119f124ce25584188003009c014812312aa246c54c89591226277400084d680c31a9c457400180c22abc0008aa7115e22b435c86b105ce24ca6ccc80b1179365e1e183bb15762afc68c824b1b2b2b6c6c9c75d10d536461258d189b1f22ac6c6cd091479362e0158029004e048c1b58d7d12ad36262f2859e9b0f0c140514ce9876633a26c2ca23111e245c54a4c9d993a2a626c1c53d0e7536066be89da9aff1b7c4e5c5eb1155110e4e584429afb2a3c4d44cf9805600a467c4d7b93f6292e5478a4a9af31f4403f495d948e25726b9cd73157d35de21084189aeb26cc54d89d892c32a1c4b04d7390c62b9a6b5c1b7097935a645785f7115924ce047814d1266258e54489629aab0664078811901f235545658ac31ad22b5c6b5846d09422bbc6b8c6a7115e2a6448d8d6f943634e26b6c7b50eb6336a6b1cd63134d35ae5658ac310de35145734d6980c22abc00086d5039e25a447f8961029621bc5738d6915d600ac6ab886319ca2afa6b4c02b0052219455f833f1ab9359e32585f5115535963f188aa9ac7246c54c88ae9ac311741e685009abf0ccc2824d5d9aae0d9a229c4530831356e1ee83929aab046401580291aaa2b9c4308aeb10c62afc6accd57086e0daa6abc9af122e288c69c4d55823221ba6a9c62f10ad354620c8ac69a9f0f4c1c94d4d884e223a6a5c9ad04da262e48a898a9a93217c4d38a9b14ed351e22684189a8b0f641c94d43849635061ea83969a7f1fdc45f4d3d87aa0e4a546ca8f151934a61ec8d289a77092c1ca4d39805a00a43224d379902269a69ac49b18e534ce4888a569a631a844574d2f879a0e4a696c3d51a5712841cb4d2989420e4a693c3330a0d34961ee83949a4716dc34149b1923226c2690c3ef1a3f0ccc1474d1d934e246c54c88ac9a37117c03f4d19879e0e5268bc917144534563228d13949e29c45104d11948e26ba687c9fb1a1b2a3c50e4d0b997226b2684ca9b15312426484814c9a0f151439d4d058e161caa681c367135e340648b8a230c892606541898099ff246c4e14cfd805600a41b34cfb922228743224cf986ce33a267bc917140133d62a5864b0bee1cea679ca2b150a2a7a4faca8313e933b60478ced126533c6357854b0c9533be1e6899499db240c4c9829699d71fdc42c4ce990c62afa4cac45d0a0d24264b38909132a0a5a673c3d30729339619f842d06c5338e19e839f04660d9c39f8ce1934e337e54d8a5499bb14bc3954cdb8e161ca2668c60919a1336640686090145335e15587b099ab09143c5875299a71fbc3d84cd18612028a667c8d1117933362e98680999709a452a8a9b130933263fe8cc7919622f2662c0ff01fa318a661cb8101ba2eca660c9b914b729c452d4cbf82a2106265ec1610cf932ee24c8418997324545274cb781f20e1265ac233070532ce3278cb18c8632be64e8a26995b177c3d44cab913222f2654c8bb0831329e48889a906c932964658ca38fe222fa650c90301ae327e480800e993b246c50d4c83801e08546414c9b8d1601fa64cc4ad083d325e22b8c78992b1eac3d882db0ba601fa649c305040932464308c22991f0ed462b4c8d9266249e0358903124d322e47f80d711fb23f40074c898b6e1eba643c0df190b003c641c06b11fa2a1c4924c81953626ca63ecc7d126131fe5028c7d950e284a63dc91b0a8e295439d4c798f9a1f2c03f4c778b6a31d6363867898e7111c20c4c71890a22b2637c7b518db10dc4464c6b8a5e2ffa634c54f18cf16c428f4c6591322302631c23704723186007808f12022a244994c5f9266023a62ec9131521316e28d87a898b321ac437876307522fd262bc76310d931563b7886c98a71d8c4354c51976a1d8c5dc4c4f876a2f0a626cbc318970efc5c84c49988e2f0c1da8ba8988f0e8c1d48bac988b3114615875b187131163ae876f1851) (ReplayFast.packedGroup 6 0x3b0654f8ebf950a296275ec21306c6342c66e4ebb9546345c3204eb98fb61ea45b04eb78f8a2d824cac0b301620e6c1d48995169933be05980b119dd35860588d61169a22bc23a845316911b8e04a80911d6e1b8c3684eb780e201b475a869b0d7e1a6275ac8611132227c5b48e399c7221aa759ca2f1d63291c4dd4eaf94522a3c53c4ea784662cf2488c91114393a1e2a3852f1237192c6578640922f02d4057809515f201c455a855d0a721652372ce8716c11b8e37186e5122e246c5b48ea716993ab64328b409d5721643fb875d16b9246e48b8b690dca1a7448d8b391d5321ac437875907862cf473a8e3d9b262d72513c0b301620e6c1d78e3c923702d405880af027204cc1f6839b019e2cf43218a1b1236289c32588710a7a1d643c08e8a9d4f02c40578d451672396c09c4917815e1b94058891702722ce434e807100da218c4308b410d361a6406e86bf0c862dc450d891b144e2a647468b45072611b44574e338842223a48bc6e50d3a02c4057839b10c62d0448b8b3902660fcc1f880cf167a2d347198e9e9d4b0d9c719ce33135d372e6e58642922f218c5a0839b01ba190c50d8a231236245c51389af1d1a2d141ec83dd169a2cf474fc86116da10dc109836a9b8f084c6e34e9990c62d0274aca27123628f436d4cb383921b6a372c69d00e201b4372869b19663a4e4308b68996703c405a80b1015e32cc32780cf144e3a5448d8b41143603743208ded167214845a6813b07da0e6c74c46e581e21a7405880af1d262d043728b691966033c06e8b391cb604ea372c69d0dca3a4c5a080f11d3e2ce406e8cb29d47218434c4e9f968202c4057806d156a3a7c08283df01da04ea74fc0f1016202bc0488af9168a043c19e801d018e032c09d839b07e60fc459e8b4d1d3e26ec750c917145e193a74fc09300de0e1c1c2823308da11ec2378b5d16e22d2445f841f10020aba749ce931d2a3a6e4318b689d2b03c405a80b1015e024457c864f144e246c50d86410a423a54086813b07360f9c74c4e958a423a5400f810516723a6c74ec52f16a13a6e05a80af012a2be42cd85930eb2157472288709d3321c459e87590f023a5e2cd8b509d2b02c4057809115f2042c08783d102753a4e07880cf19653a46657864e9d1f21645b24e8d81f2193a745c59916a13a2650d80f91236289c3274e7b9cf60d92743c0b501661fc43e288569d0b0c644134e838cae2d44740c52f0c8139fe3ed88549cfb02cc05783dd1c3139ee6e489a69cf31f6c45e4e77837e1b7a73ac0b3015e0e6c1d78e4c9ce709443ab4e7184a21d4a737c5bb0cf139b62dd868293c702cc05787590eee0a4459e49199232278a735c5bb0d0139a635388aa9ccf190c732cd9f1125317662e8a4c9cc718744124e618c3a20ba72fc0b3015e0f741484e5d879a141a72dc39b10dd39662968726993f26cc54d89548acb19442b2811e92032a244804903920614a464f4c8d991a023a6dacdb50ad1395e19e83849cab02cc05883b5074638f45a64e5381b20d92728c0dd0c89393e21184d299d702d405988cb19d52496492806a9c7302d405987590ede38e2726c28f04962d12725c4a11c93092c70a4e4781ba190a722c78d07862cf2721c52f0e4d390668a872691ff14842ca48fd91fe23f271fc5470c9538f67188b449c770e6c2108507169938e642d8b649c6f1dbc5b24e35952a38ce68b86429c6312842824e2f886e223a716c0dd06c938ae29787271c53344c3204e27811e1fac49c8a3b14c9389606e8213076e0d9a502ca871409119628d85cf0a71118e232807908c5388e3858c2b0fde30ca710c88f1516246c54c8c709c3f0d9c1b4839b1c3b10842834e1b87aa3866125828e9a37118468d4e178ff6093c3a74e1587aa0e42709c1df0d221c0a708c8bd118212946684e0f8bb614e2702ce050ee21dcc5cb4e0d8ff62162705c06f00e202d43eb885a9c131de46054e07876e012c0914e05980a1de45d04e039c0230043bc8b9c9c031d7c3b08b969bff069c0d9850299371a3464d4dfd8c0a17e442c48c589461ffc4624dfb8ffa18b442c4df9894223026fbc3ed03c204e26fac6590e0d37ce2a9874c9be31e143a74def866613fa6f6c3b510dd37ae124828f05fa1d3a6f4c85b05fa21426f3c3a910dd24464888a3f0db527fe53889fe9bc71da44354de184521d5a6edc53d0ead370e24280609b430b9c26b4d738eba21b26b8c77710d9356623d88ac949f08a43a749158efa21b2489cae71ab235cc4898dc3149e24545108d3892270e6c443886310c22afc575891300022adc6f08acb073603c46d08421085a2b1c6ce8ac306f20e7c6b88abb15de0ccc24d84fe9ae72b9c6b98de31bb537966ef888a9bc721845758de1886e36826efcd09151536f66e2873e9abb1d643c48dbc9ab32b9c0008ab710c62afc6ae8d591bbe2b2a6e1c86115d61d64016802b1b85377e078802b0052218469c8aeb1446245c4d7836719ca0cf45638d9d158535761ef8ac3067a00ac0148d5c9bbb1fc46674dc39b861cbc3da8ae29bb72b2c47088eb12262baa6ecca911115375e3538dd29bab2a6c5244dd388f622ba6e8c6a700c2373e679864a9b9b2a145154dcb995e192a6e4ca9b144d35c632d8d7115ad371e18c82709b8b337c5244dc38eb21e0c6decd0515b5365e0dd81388003)) (q (ReplayFast.packedGroup 6 0x3f7602981309fb706ec27e4fd98406105a63ec61f0fca31f27ebc53d0e993f5654c88269fa7014c32e81389fa320044634fcf8fb61d324e9c2370e261cf2248c7df0fc2023c4e9849098fb31f40474fcd8556105a7e1c53d1f853f2e0d2817903c93f260dd86de9f8f07640af81b89f8b14847e1c60f0b253f063da888c9df31ed47dd4a559df229527dfc795110d3ef6477863710b13eee4138fb9911a3ede5468a6a8fab107c20b817d19291f4e3e9807d0fa927c654389f09f6b1c2c3ee873c9f67092c1c84a59950a296439e4fb18ee63a127d7c345090a10227d6cc71115a3eae23a8bc2897309441cc44b78972027425b4fa99522290444781750db53e9e2468fa58d7622ba7d1cefb18e13e8607c86509f3f1d047ceca59150a2a7c4564f9b9736307c6128bdd063211d42684f998aae17ec30488548d231a3c348807e9f2f1a9436f85e70c953e5624f810707253e4e5f0842717e53e462ec86389c571c2c7154f8f874a3e361a28f8b88de0e0a53cca7910bd3e263e28b9e9f0f158436c4f858a5e2ff26bdcd7b0ad9361e0228d869f071ffc25688be9f0314bc6014f7f86521ffc42c4f7d9d022f627bdc4b311813de619f833d17813dce1098f731ba93dde59680a29eeb1c2c6134d338a8e1d7c42f8d330e7524c654389309ee7342c1b14f718a3616ea7a5c73b1b8a1c9a757c85f1d5e192a75ac69f1e6d3a5e3fb8b649ceb231c45e849b11f5287e5ae8eb516da26545b48f4b16b221ac3ac876f0eea1ddc5b28b51167a3ccc4458a91150a287c320886f0a4239d474b865916713d2e75a8f4a9edf21ac5b44f6d811e040449b8a6312a13dae6c98b689ed30cfc1b14f678c82344c3954f6581e219427b1c4ab07313d8679a864a9ebf1d6c2978f5d8ad2343e68786409eb71d6c3944f55919222f2747c42d1d172a444494e83867a32da63dc319105d28763ad8726932b26545ae86e3016a02bc036807110c22db434d8a1d16e231ec378887511d22d943ad8f010a7a151c7454c7b943a2dc43858863168202d405980b10e0e21ec32d865716722d4406e85470ebe190c50d8a9b14aa1cec55787db1d1d287638580b50162234c38388bd16c2195c74187db0fe22d4450d8b650ee231ea4cac06d00e22654430869a932b287405a80af156a01c44ca8b510cae16642cd85510a7126565b089950d0e2db450e80b5016601bc57c809500e2157c7aa87ef1ea62d927accd9f0c813d5e5428a1e9eab1d342ab85b70f521f644748858943b1e0c3c48b6516a228745b68f538f6a3d462978f4f8c823d3650f8a851bb13d2e038806d0daa1a6a50ec78916a21e0c5b089950dc61a1c5ac852f0c8228745478a3f1e96232479f4f4b96ca2dc43538ec89e9331743944a4d950a29324acca8512b13d0e7a18aa09d6314743414a019d6228027a3c33d1c5e0e747a34edb8e161d8476d4f018f6a2abc780888a93fb2a144fe4f47952226dc1c249bd93ca26f27a2c75910d53d0e52d873a9e8311b42814f3f900222f2721c70b0f6a390a79ec7db0f553cee29786489e530fb427e4e4d819610624cac6e3016a02c40368071132a1a5434c870711c63ca44738b6516d239345a64f3984260d9a6b7c8cb1add3cde325873b1e6b296c5164ea78eb21e447534eb7816a02cc75b4f33816a02cc3d98f2710a93cc63ed87a89e5f11b41c84e4d816602bc435886f0eb21d8c3be839b07522d747268b3c9e5b2a844168f2b94e229ba794c8df0e0d3a9e753873c9d5b18742b44d119e12192a511ca231a220d92751c475115926560368071132a3a8c5b44e558fba151c718cdcf1155358607c83a71d1a11ec675ceb3070926565aa8f290de201b403889950d622dc434c886f073639547564a2b870a33141c14935926a023a4cac86f132a2dc479486f116aa33ac6778b390cb22d441cd80b3016228ac5428a37153e19b4457813d08da14145a683b507522d046b08b449457287c51586410c96158e2b1886a99df0f041d783bb169a2d146778b4099d701b40388698932b3ca4036807110de265434c4a27944e2d324cac6f1073639545a08995168a38c45a683c1167219645a88ceb10d53ca603680710d293ade3ed8eb710ad3c9e3f78b609d5702d405987591d553c963c088729e471f6c42b4d8d9b1a1b6a790c80116c13c7e1e18e75167933ae3ac87690ef62d746758b649e3b1da45ae4f1b919e37e2522ca47148939b600f81611cd93c663da87269e2f072474a8e8c9e2b235405980b109423c4e1ec85049e1b3c3459e4f11885a223a787c0f10c9d3c3670d8b5c9e0b02d40598f049e1712ac45f4f099b9228f2783c203055d3c0e3d98f0310ad3c1642c8f038fe22d82780ccdf15153bfe44782131dfb2a5c4d883629df7209454cca991df32a6c5344ef7902e1ea277acddf111d3bce6ef88aa9d2f02d405787590eea3a5a778c49516913bbe21b8eed8db6223c775ca8d147d3ba63c58b3c9c6302cc05888cf1c613b9e3bd886a9dcb0cf41b14ee388da3b864138edf8fb622fa372c8cb0dc93b7626386da9bab084c66d49b39baa26ca76dc2130e553b6605a80b311ba3b5e3c188589dab1dbc4354ed38fb622aa768c7b30e4d3b3e66f8a1a9d9b03741b34ecb84661cf2764c61d0db13b1e119885f0e7a34ce6998a789d8b11ec6e98ec387062a7c4dbca85136d) (ReplayFast.packedGroup 6 0x147a086c1b50219412e303855ca0873eac821504988ea12145e14fab915e40e47d55047a0722f32822c1b102c5410e5eb8dd3178141063da8c30a073121445746cf813a1b42365c6cf013e1b2a81bc09b012e1b427efc83710821ea27b9c1b50215351e0da810e80b302bc02c4b35966a2e441d38b72966b0ef41d28b7696632c245d44b2d96fe03e45e34b29866e0b54592c2c90f552c8621687b51612362c4464b1d80f6058a58cc047008a1d5a58ac7a915ee1f62588cbd114f2080c1c8421f8402087a586cb7507be2ea2584c21319c92c1619f83b11603084c1b14afd88de0e942684af98b6e147a57bc7a9059e1ec256ac1c9077a136210fc2cb043d2ad61a2846f074a08cc1c18aaf9aea1342556c21119b52aa636e8a6f105d2a6e19e9038951f1d847b94a898eb62aba011cae500452a065668a8094ff2b1453f4a7d95da29f253dcad914f529e65748a7894ef2bc453b4a7195c229c2531cad114c5291e5608a4694772ae451d4a3995ba28e251acabd146928ce5648a32945f2b545174a87892a351a051cab50145284655a8a10941f2acc5074041805e010201bcaab006d275e01289d6950b00cc7ef4a8385ee40da02cc02f00b10156017805480af00bc02b404f814e013a026c0a7009901460538050809f00e4027404d80720132028c03900a1028e55680a28037006c05140198032028a00bc0170145008e594802295032c440114a7f9612008a53ecb31004529ee58e802294f32cb40114a77966a008a538cb250045298e58a8022948f2c140114a3b95fa008a51ccb21004528d6580802294672c340114a2f9632008a508caf90045283e57b8022813302640114097812e008a023c047004501160228022808301040114037806e008a4ebcaa90045026e04d80228087010c011406b93ae01aa007c9d7001d254e4eb8952811f28ec047490b9476242a4b7ca3b12dd248e51d89229257298c495490d94c62432483ca63120d282e5318a0a869f2a0c1a74905950624124bcca8312f1253e541894e928f2a0c4a3492195062482503ca89140d264e544899292ef2a244bb4945951225124e8ca8713a12646543899092fb2a1c4be494b950e252a4d2ca8513492506542894093df2a3c53c4971951e25c20feca8f03f9031654780c493db2a3c51a49c5951e27124cdca9b133524f654d893c925f2a6c49749e5953628ca49cc9e5127124de4f28936939327944e4495f93ca257a2e5ca470b9524fe523893e93d7291c51c49e9948e28ba28bca710a2d0bd653882f4858f29c4163485f9502217a4f3ca7f10bd269653d885e933729dc42f499994fa217a2e5ca110b9525ce50785ca8a2f27b428b497193d2145a4a0c9eb0a2d24fe4f78516927b279c28b434f934a0d3a17ac99b05e90b1e4cc82c683fb25c40fe493992e607f2062c93f018924de4a080c4925f24f4062408f9272023a495c937011d01ae497806a925324a4035490d925601aa007c90d001d242e485800e920f241c0074905920a003a780c75b1e0112463ee84909d7b1de475e4f4b8e163d2a715c75f1c55331601d8cc498c700f4631503f90de30827ccc0471f31390e3b28e429d3f0ec474f4e11808e3842705c0b31c153f8e1f98fe29f6b1d6c7da4fd387e63f4a81ec3d71f2937563b08dd49d57232c75548c591b22312709c8e71c2540ee1d1886e99b3011c66c431f81560c7a18ec0ab06390c860558320839702a40e541cf8152073a0e6c0a903990c6e055831a842f00ac10b41018076040211ec03d047908ee01e823a847f00f411f454d807e153230fc0ad0c3d013e013804e809b009c0264623815a188a310c0ad0c410146013805081c300a40704fdf85963f7a81bc0b3206d3e4605a8f909cfb1e2c73e4e0f806a383a31fc0b50c7d1576023855c8aaf011c2ab4559808e15622adc0470ab514de01a853680b3010402c4639816a18e231ec0b50c7918ee05a863a81d700c407540ed806203b219bc0b3066d0cd60598334867702cc19d41e38162078a0f4c0b103d10156020805480af010402b41e581620792668c04719a1042e021810a821b010c0864255808a0952087c043021d03be01880ee867302cc19c42278066089a0f3c0b103cd0966022825884af011412b4539806a14e229ac0350a6914ee01a853a844b00cc112422180660882111c0330445087e019821e9f9702c47e54fe180623f827b8c5cf1ee1119601a8464a07321741a382170e5140de1648338a06b07241d984d2a067062c34d903180fa11aa817c053027140b62fd874ca0571c1437f81e10cc940a654c88aca04f16d43d4502583b6141a811c60b0bfa2162810c8530bfe216a80fc77510d540762da8678a03716d440187a8a033014c2cc501780a604ea80ac7a50d01404e0af8418a0230d8c4d5ca851355403e0bc8500a01b3fec713500b83621062804c6350e09401e3e387c900fd40161518416926324c404750038b521ea2800c6bf11813ffe34e88c09ffb10fc4474ffb85e60bc41c14ff9891a3fde35688ae925b01ac51d892c9feb1ac432546f98df2216a7f9c8530bb22162537ca6f14e2290a7f8c1ab0a093fbe19e80f907420e1c75986529fdb2a345144feb9f7220927f4c1df0a052406480800e9fcf09243a94fe58842105a7f1c7950cba221a7f0c0c902f603b27efc2010449))) (q (q (ReplayFast.packedGroup 6 0x441e3db861b104943a6109870b1baa1fa48745105913e326c3d487ab0cea16d42db82c9053a0a8458c80171bfe0332881c2130e5d44063018f70a1732e3c5de8861217143fe6109071173543f63f7874ca1f7272455250f998361f7460f50f790c243d68388c40a127084c84950d9867e4362879c7dd18e1256e4ff895a9a6f34dc58250f190c23052877c3b71d4943b628a8d630e1e2404007896b141a072c36e85bf1b1143ae1df886ca1d31cac62f85c9124d439e3e1806b14c14396839886ca1c72d6c58f8c8ca1c3072c37050df846208b463046178c2e1b6286ecba3218630e286dc31909a1436621490d7841e0d8a86ac27104de07b411f50d3863220b2868cc310c3a300a867cdb10c81433652286d8a19733cc45550c992322a92863c345074a0e0a862c5471e6d430e18c83b109a143062428384a17f27bc85eca9d115542ee3048556a16f3a345e743ff8d960fec1ff508d8912121c646508b8b7e167a841c0f107253df60a48c84992302b405486de87ff0ffc2368f7d19222e4c5d58be710c241c45f24a0b92ce282c2cf505d8e162f7c4008be099234174648908b211a1a7c85b4c9199221a7c84a4b5596aa006c00b8019145d417684190b720ba2e3c85cd07d1775417682e908d973241c460a505d867e42345d1905d1336279c51e89e913d61b6c6f6886f1b76193c33683a31b714176846905d11794236838908ca16f2e6c6109071176542be4d38b04956b0c6455a5083a1064252856c70b181e200460850839922420c857509d90022eda841c869211a429a82ec70b173a20045cf4f7da0de3df4841905d115e2a7c54e8f571b9a4274325864f13da34e432186690c8202e428885c10a5e00fc85650b3867e27ba84ecb9920fa30527bed06f17d22b1c5858bab17b622bc8598a9f1a1a27b46e68f7d0c82190c33686690abe14a406f80d7216d420e837909521062efc55f8b03115e2a7c54e8f571b9a27b432086430c96193c334852f0a6214a405c90aca10721a484188af184a42345d35083867e2a7c54e8f571b9a26944f68d390c9619a42f6909687ff0ffc460906f213a2f745f48ac716162d1c5d58bdb216634344f68f7d0c82190c33686690abe14a406f80d7216e27a46e48aa3147a22bc45586db032a17c41799083029542de325864f215606644f7814b068242d64828964a1672f745ed8b47161628a451f8a9d0c96193c36c86db115e22ac2f3819305e6243c49589f71432259c85a866d146e3d5c7be86412166157c29887dd0c4142d60c980bf02da052a859cf7d0c82157c294854ca1632184621509da13a42be4308bbca15b17b485589ef0696423a855c70b0e1e4262854c4871ed9427684a909d214f21845d250a5a072428e4f78a9ca13b41bc4348c91211b0cfc84e8a29147e192c32786d90db6179c4898193211a0e7c1d883b71b7219b451b8f57212e26926dcc193028605240e58db90201423605685e7007e084c851870d0e1e425c50d8a2513ca26c433686691ed2050c0a485bf2119425e387870d0e1600fc32086430a5e035c84b50a3815a084c19f89a513ce217c51b8d17136219b43348643160a3da40a185bf01ba10a4850c1cb213f24344b6509d867e34346be89ed13de34e43208643160a19b4334870b0e1a1c3c297853101be037406b81472132192c6e48a3d0db21b6c2f2909b8396167c505896ca13300fc2f690978a9a003c4fb509590c2305a849c33f1a1a35f44f783671ed21c3438780df01ae10a447e8925212314c4320508f8b3e241450443ff91820ffa845cbb320ff1a7c5d843ffa0de417483f8ae718422e8c5958c1517ca30fc5dd833f1ac6422c5f28d6317ee0cfc1098b6716562da45748ae720ae0ffc1cd83d717123a9606e8ea4a0ff41748378e5b20fd4176620905d10d542362148c84a0ff41fc5738ae916d230845d18b2b16ce30545f28c3f17760cfc6b18bf707fe422e54f8a9d15463d5c4d289ed148a190c386870f0cda1b6c05d816f01ba23f40a3908992d2072a1ffcd63067e084c45788ab0912121c1ff83b72112290451f8f571b9a26944f686430c961c34387866d017617d463050898db21b6c4e5892b12da072c0b681730cda190c843cf57146d0ffe4579087148228fc4d589ed07fe3da2843c8af090e122419f86d90db6272c0dd8c5f0a02281c2108d1b1ed216f44d389e5133619a4386859e9ac711d46b18b04a0ff41fc842d07d1725420e4b18c5ea0ff41dc83e8b9b174a2e3c19f907f153e3d5c4d286410e2e21aa83fcabd167a22ac3ed886b0eb21dbc5d0907f14823d5c4d290818e2e190283fc6d90db6183c0dd88510a0211846aa507d8eee21aa83dcc5f128a038283cca070b3d41de4379075a0ea0efc1da8b8ea0eb2e541dc8baca0e741cc1d683b9175141ce5c783a3172141c61dc886e87ff0ffc3364b0588462c12837d06f0d4e1ac4606506f984a1a7c60c506d868a0e0a835c29d0f5941a62fe86070b31419e5ca877317e9419615587d4837f2b9c6108b2b16ce30e45c486db0db207140df90638c36185464645858b0a162442a5061a0c22e441e18b76a0c30ebc1d68b72a0bf06c40b2505d8eee2e9a82dc303060e081282cc24f0ead415e5e88be52072310282ac2ab200e1eaa829d0070f51414605086030f622bdc156504f8f0a1d32826c6070c06) (ReplayFast.packedGroup 6 0x1e0c3a6874f1392094454b888d207a1ecc88585fb10a145f68be917fa2ea22b28bec33f085a0bb420389c713562c228bdcb9b0cce45d458d8b57085a35a4495808f12ce265c7889179867e2a4454589ab134a33fc204840703f60a5c032820f029a45de06b8368a2eb2a748b9ca8d1e2145c64b08924a2df3c44896d12d151545ae06f83689aff199c7888a911eae35fc1dc8b2b16ce317c4b19129029a458e06f8642a253035c3214d7f9e222a447ab8d39152a29145458d0913560cfc216886f1ed2444c86c836516562d9c10480d722510f2e1ff848508ea35fc1e58b9b22c60edc8b5516d94b626628b5cb8117de2f241ec833f1e222a447ab89a51d021c2c5ff8c1b22d319743c48886a2cf1c2c75e51658f1e221a8b1cb9b22c32c248afc9b1152e3c426b3c6b91acd45762fa864aa2b71ae46e78da6879711d42438485091210b47888a9115162a547ab89ab1a12291467e915b15fe2cec43490b9126226fc72383caa2b72bfc55d8b3b090e122419f8f6922260d9406b8d09041a085489451558f821efc6424cfd99fa0edc788842d22a9456635386daa2ab2a2c6848a95148a42e45488dcd1356121419f821306d2035c353864f192200ec8544cfd9e222a545228a8b1a122a446e689ab1eae121c244833f085a33f47b4911321b20d9410480d70d4e193c648803b225135fe23a8487091211b444483fb1afe2e6c59d8aff17462e547888a8b152a3424522886f1b760e6c8a94d7fa2aa35fa81fc3b9207d455e14b840aa2ab11d4243848908da22241fd8f1115162a546848a45229e0e6c1dc83b716562d9c5fb91538d4e454636d88ab0db206ec2f585010a0a24c4169896908d205ac0e5514f9e222a545228a8b1a122a444d58f57090e122419f842d1ed2444c86c8cfd06ca082406b886f16562d9c894c52721731aac89445279262149c62f43ff87fe42e28a6c7c5176d452e06d80d30a4f24942938900a293451c4cd872b0696240a8a3c70f0e1a2402892c3d722493a46353864e87ff0ffc7488c229f930ec42118475067e269c4d78d7d19fe342468b89db0812101c45688af09a6067417685f702da24c44b48e4703993a465cd88611aff41c461043ff867e0ffc7488ba5188635fc5c583b71f922fe423a91189f93084c06e833f076e36ec61f8fc906ca26bc4ae89a71a1226b44c58061076e2db457683fb08da12145e983d907220e4c11480f1023a06ec2808505061a0b4c17c826908d21d840c5817d185a1a0433e8251036a180c8854fc9842610a4215842101ba0edc19f8367134e26bc6848d17148a01845758b6b165e11b42448485090e2f4c89383d90d56272c7e48500a27f1d3c849c203055935fe5d28aeb165e0cfc333909307360e7c1d88bd317f235fc81e82130d4e44fc0308a9f153a26ac6e689a5138a0da4327870f0e1a102406f80d7120a06644b2814ca27f2db45758aed16d62cbc19f846d0912121c1c8839301e2193c5148d7d13de0da4387870b0e1a035c4808c2d227e317a854c489215135fe5d29093073e2f4c1d88bf907362bac5b58b2f084210ac214835f1afe45160309143953e45067ab8642a27f094c12885e3221535fe353846d0912121c2808393037603c43278a2913d237246868aa3147a35fc8935093974a424c89ecbf908ea2c144d3912d9a120182849cba510de30fc1f88aeb16d62cbc84990f7a25a0182849caeb16d62cbc236848517a60e4c35380f1212628a43274e9187fe3a4487b51198846446287bd0f7174d44ee5fd846f17a944e65118642a26b266c52487289d2321847489135174641cc89c86a7115e2a7c6e6886b1b261d643b78b9d1742192c29e874d0fde2e7a89cc3bb16e60e6c19f846d07260e4407881050d4e193c51489e913de2a8c385886b11562e743ac87750fb609443a68b970aa228d289ace91073621841cf83b907620edc5fb91390d4e22bc54f8dcd1eae2b9c19f864f134a192c89d91350116425a89dc08d212d44d654f89a50e1a1c2c7ab8b6716562da45e89135129e127424f85e31eed44e65c48b6915d22f4419f83fb08da1a9c89a88ab0fb640f41c9839101e204143278a2913de1c2c6198c2b04a2094c021910b0b6e41443d4889f0cf144de63c8c32a26b2a7c6e68bd1224b1a9c887d0830c9d253e487893513ee253c08080d71e761532748c861221e44944378e90a20b029c05582709d2344d42368489090a121c5e88b6915d244bc35388ab0fb63a446d387e3185630e461987c50f5216bc68d88a50d1a326c882833101de0f5c27f4e9184261a9c5b38b2b15ce0cfc4988935129e3a444d389af1b92345c325909713353a465b38ae7067e444c86c8367124a035c06e853102023a443205135a25e0182899c13d0cf944c617382f104d144be5b38b2b15ce44b68498a9ca257108409e8408a24f24c449285310c91149e2938640a21f218489286a70cce443c4578475224d44a64e586d8a21f443c893c86f17ed443e54f89ab21b2444c19f8aa512322a744e28475084644542688409080e3da41b2830f221d44964378ba2a247035c32251218a5e1cba88fc7dd17e144761f883d916ed446e64890a10db5446606e90351b020d9288bc2a10f55445621181c109a5444e19f842b2223037c1b2510f81ae07bc484510d8356140a885c01b002e0112884c04b0ae1)) (q (ReplayFast.packedGroup 6 0xa563988667153e3d5c8b18b8916ce2cac5738ba31546291454e89c5153e37344d5833f0c96193c4f7851301e2365c7cb8963029a427c214820f08160da414a8ca09b2f157c30e80590cbe365c36f50ed8cd219b40a4814721d944be0df811b235244bc5d14f9792d627cc7cb854ca3572a7c4d58f3981ba3ce28d4d1a920e22e928d4d07110d621bc83a88e50ede2e827cbcaa3148a2a7c6e6808b1f2d427e36d86d90326072c30d909ea06b108c81a51a7828619b26edc2291bb54686025856ca2a706c4340514b839644fe495896ca1df094c3ab50e18b3a1ea2175c9c513b506fe87f83fb037e1a9c81c905720e22e420dfc11b05d61a9c87088af08ea121c19f8dbb187e2fdc47281bf041e43ba0dfc111037e290488ccf571c8d43866dd8ba29ca70cfc2158e52a1530cfc88c42eb86ea046c1758ba516762cf455e8aff0d4e22bc4558489090e11d43ed8b9511ca2e843f190a9173d0bae08d86a705d622ac3ed88af08ea121c244837520e230fc5748b6916562fdc4728c390fc630cc854c93112d243847ab8dcd225242a432750e1867e271c52086db039605ac215816d18f2102c1ffc2930f550bae8388b6682370ffc175811b177d4306244848718bd426e36d86d90396171c84f43cb8f822ab21e3c34521810b1e45784870912223c44586d9217210bc2e38c8c82372ecc5c782c707962eec1e383ab1752046c54f8a9d15463d5c5468a45111e222c8a88421085e10c48d0411b858e0f1c5d9909b15222a545228f570d4e1b6c08d8642a1372ecc1e58bbb21c2452a1e3c3cb058e2ecc59f8abf171e0f1c5d483a521362a7c54e8aa31eae37345468a45111e222c21784310d4e190432786db0b9203fc850509b858e2ecc1e583c71b862ea21e3cbbb167e2afc1ba909b00c22a74546888f111635342178431078e1efc49389c0a13722241fd846d0912121c23a90e115162a546848a45227d0f2e163839b17662cfc55f8b8f20ea41cc1df83c32136452c54f8a9d15463d5c6e68a8d148a223c445842f08621a9c1e5514b80c22eca896c78110d544962e68638a1372cfc581888907f611b4244848721362a2c54a8d09148a454a84dc487091211b45ba8b3f16062afc447888b085e10c48928a41153e426a892cdcd22490b1e5d9886f17760b1c896914aa34b109c0e484d2a2972ecc4378bbb058e223c4458421085e10c48a59151115e2a7c5518f57136e291436d91a117520d141c291a38226190a8d0cabf167e1b642e38927142a1b6c0dd8d4d175a0f64280849d093e467c2f18dab1d0218828cfcb41002e006c00c8a46a2a31a9c5d9514b911e10c42178d4d11160b1c59f8abf0d4e018454f8aa31eae373452283cb8c82193c36d85c9121a25b40c981ca858f2cfc5818b8f11120fec2368489090a121c23a8ba9175a0f648708a9115262a2c54a8a4d1eae26246848a45227e42e449a89311302284c35386db11561b640dd85010a0a1084186914b00d208443e08e81058e188414a87730fba0f2a8a5c6db038a2c0c59f90b918be2afc49387bf18be249c49891270a62034c8a5914704161cb289fcbad07b22cfc5819152a1c311d45d6848517520f64243848908da2cfc5818abf07f6223c4458421085e10c43d9850109fe06ec3df892718be1aac36d8a3d1a1222ac6d387db0fc62ed45db8bb90f061eac198832b227d426e85c8931230a25a42e390e085d70ffc17591512135465608986daa1372e9c7888a95148a2a2c4f28a911eae3064612833f22c20ec41db89a520de19a43368143028e145436c85e52135454617583fb07fe22248ca919f17362cec57f8b9923323c442368489090e11d45488a8b152a2e547ab8d09148a1a841cd8e4722a1467e17583ff233e41bc8be519f85d60cfc1ff8489090e467c58d8ad716ae30348378f1115222a2c4d289e51a1219a433688ab0be205248a38c5ea33f46541db83b107360bac1ff8487091211b41fd88891e222a445458a9513ca3424522919f0d4222ac3508f5709120cfc4d286690cda17c428a81432137190436d86d90b8a426a8cfcb1716a62fb48379150a33b121c244833f182a2cac5b386a11e222a445458a95134a27946848a450cd219b445585f10a2a050c487892b141a25b42cf81cb0b7e1b728cac2eb067e0ffc216919d17362cec55d8aff17321a848cc8f110912121c5488a8b135627946848f6906ca22ac06b89a50cd207cc8ca519da2c20ffa8cdcc9121721b6c844c93102e642228ccc6a122f9465e6ef88ae95e7167c506806b15e6003a8cac5f10a2a31820a6c199017e05328c9c70b0ec21caa8c8c0191469463e00c8a78a31b2a548c5ca450db507be0f782b9052d462662e888ca30f02e43275185924e42e462f51838052009c000811ea3030824642517b817e193a1e5c23f04d10bae333833f07fe10b41e58c2515de2ccc5b78ba71e222a445458a951eae373467f8a4522c20e7c1d883b70c82190c89489a50a1e037c1758409080e07ec4828965029a1aa40c886da85d70bac249c1a3032a1b6a175c64301be19042879129067e124c175840b029a259438789048927124c4ea896f011e3e5e0e58f9687970ffc1e5916f22f61aec8bed175115d45ee87f8b9b22f645f41cf83b1076e2f245f78b8122fe0b7c5ac8ad9067e10b43ed87e50fd20bb460f8c1b080e) (q (ReplayFast.packedGroup 6 0x1c228b5c33f085645aa8f3c33f21b2444c1b38c8b991624928f1c5310f6e440a8d5c11b03c22d9c5958ae7067e0fec45788ab20ae11b424484870fc60f5c62f8501084245da48ac33f076e24548d588ae922b24541db833f23c646ac45551e396ce2cac57383b7067e1f8c86080dd0ee6084c1b389ad134e32e46e4864f01e6452248ac3b7122947868f091e7122a2cac5b38bf708ea478a8f3d1e918723c9460251e1a3d2479c86491e0a3d71e7c3a650c988ea436c86488aea3cf30e45fa8c050f0243aa8f2c5b50b5e18ea8d4c11b235243768e191e523d2479c6be89db21b947a61dc83b117ed479e8f391c2a1bb245486e51e7922a2c145fb51e588ea20fc5fb51e3a1ba108c676c9dd13b627644d589c51a1243647b4840919da101a86dc42321b5478648a8bf6a38741c461c50dd97ee108c86e51a991ce293e61f8c3b107f0ee448a411b8236293c5df8bb3238620fc8d486a711d62eb48efc475115e477654e91db951a35328d4ca4f177e2ecc35391a89e5b1f941888f2ca3b310c444751d79156475c55151a9949e2efc5d991c3107e046c44488f7177246a46d58a9523af291476451d5885e1ef63de888ca3532ebc8d491d1115d468e6e68f572346193a8d4c46d090a2ea41ec91a923a722ac8e8ca9d239f2a346d551a996822b043ed87dd176a1e243a7874d04a2094c2a88553235201128e6cf571b9a291432191950c9d426e775888a907f470c4448a4f177e2ecc08d88f511e21a9c41f8bbb171e22bc54e8aa3151a29148e48781175e13045dd8b3f157e2ecc5c7876b176a47343fd87f9233e063c437888f11160f0c2178431213547365c78bbb0ed62ed43ac886f20e60f0c5ba874f209e094c2a9903d233d20fe5d986a7107d472e217888c907f2eec5c7912d175e20fc8e4c86b17753f6e53387ea907f11b45dd8bb323921f6c41f88ab153a2a8c5468a4510de223c36d839b08423f6a8e4c48517522e3c5dd876b176a1d642368ac10e9e413c12882530aa2154c58c919f0212396c1c951c3949e2ef443091c29e5b3cb445651c78f6e20ba8e2c3bd0392135a8e1ca4f17762ef45c7811b238641d44728bb90efa21aa8e1ca4f238321bc5dd51bf846641b28dbc7b9104d08b6389822d0e793f2628d85cf0a69293e08d833f037e2bbc5998b6f174e3f242169071188246dc1d883b717f623ac61e82130ee61ed44468a91152629344c489ab1e563754881872906d230bc386870f0a5e14c48bb80df01ae302c48f89050f12013c49490f7062a1f6c527826aa36f45845d3518da31a3c427e4c1bf188621847e451b5924224a287ac64b129f253c2b44fc9837e43d45d34cfd838e1b6a14ac70b185d06fe08d81bf052a2e6c67e88eb1f922fba89fd13f03993f265ab8b1b1f922c1267ec295023606fc67e8c23085a2e6c5ab8ad716360cfc60f91b7237a22bc6b488ad0fca3e6c5488a8b135633fc204819d236a317a8dec42d23772a748dcca8d1f8146de08d81bf052a33f460f8c23173646dc7888a910d7226ac58d8ad716ae4304216833f236946de14a81bf023633f4611842d17362d5c58d833f22be3e6c5488a8b1a1222ac3f190c115ae2c6c8dac9a522ef084c8bb91469f3710b47e04cfd97362d5c58d833f07f6238446e8bef08ea108c1d88f9b13ba276c4ec89ab138a342486c8f690812101c4578ced9ad222b4104819d05da33b214ac1bf02360a5467e8f1115222a2c54a8dcd1a1229140308475172a23ac5d086a711563b243ed87dd172e46b45ce516f951a26d267ec29519fa45ba8bcc33f151633fc20382ed011e24ac4cb896722f146ce1db8e2ca363362c1b251af807e00ec32a513d935638b27a1c7e70a8a3d0c6d350f7862a1ef441350a9805200ac1b450639e223bac36c4f97815a418a4a7cdc913f110a61d990a8852b06fc85381bf0236218489e88eb18760a543538aa3148a2a7454f894f171646bc1f88dcd067e46c47cb842918593e5e3c491ad186a20144018b6d15d62bb45b58b2f0c9643dc29e839f0ea62f4c1288f96a36337342368485221e2f4a8d7cec9181146b63c491538e9a389629e864a929f2a7c4d5833f1c490a5635388eb18762bac5b58b2f067e22bc81c88ab08da12242438bd3052a1f6c3f187dd185a46b460491531d9229047ab8dcd134a193c3258513129d46b65b68aed0f121d343a785510aa609441298a7d2353442c0848392a33b144c2a6519b8f52227433c51538efe187445587e32182454c4d589fd225e14ac884515394823b228a7c9e5147944be1db8e5321b2249a87fc4752187108c86150ed88ea22ba81fc5fb0c79365e30085ba9aff454c33c429587b223845e941bf823606fc44488f509820a545d18c211b2e0edc6bf8c15233a46626bfcc211e222a545228a8b1a1233fc5488f57085a0cfc81f88af115a10242038d690d5a0bb46bf503f9656308424484870d4e466c3214f97a07a442a6cbcc211746453c8b74295852a40fc5cd4295823606fc44488f1103623d4260886f07720eec59d8aff1e222a2c54a8d09148a1a9c4578487091242e436c886b0db624c44b48a130396019c3ba8620837f43fc0df811b23522e8c61f912f07360ec41db8bf711ca1a9c61c8295067e30ac650ca9d08531c2c4f7429596562b9c5d18aa3148a2a744f6833f052a30544f791a721d9) (ReplayFast.packedGroup 6 0x10dc1d882132401481e7d89205949629aa901c43b03861362900ca4d13561ca48ffc85d06c547f60d581e2a3f712ac20b51f98a5e47de8f5872694f72d6400c801714f547d633e86830316174403f51f38e1e0d044d24c83841a320a797cfb5115a08a479751ef887a1f044464f018e1e0d044f74a559e021ed452a91af14d546ee1e98390a2fb00fc8be4a558fba474445585f30a8e00fc4568a5503461d6c38587b5235620944988a132376479639391bd99722a4c44551bb8be61714353861ea35f2a34445517d924e45f252ac7dd0eb61ed417782e51f6a29544135181885a44e28bec5f322f3068c62f5177870a0bbc1c3515784960f741465149886e0ecc4d58a4d06d60d8c06c80d110ba0d04394872b0f7e1f042928c84a1ef006400d8042a1bb078409d45438a86192a864c6b51b4d43063f7874ea1531f146194f2d8c6a1c22576c33110ad073e08d81cf04ca2e845768aff15762cec216833f237a22bc89b8d691f362a4454589ab19fe101c204819d011e317c4cb81ef06d2035c8a389a495db10b41fd846d090a11d45c88b9521ba2bb432d865716e63cb45cb50a79e223ee688c8a909e5b03747888a911c5b3d5c79d4ced8fc6150c7184aed91da0f645d08abd167a2224443839104521ed44468a911d7e3ed45ce82530e8e47cc5cf4265839e046c5768ced1c5a0994216833f214e3cb405680ab0ee61ed47dc882ea14f42a44d887b5152e2232796c42d067e084c3b987b5111a2a445458a4d1356373467f8d090e52102489b8d69033a415c729d17718bd099667688a91c5a10b419f86d516423e6c5488a93151629344d58f2b1a1242a410987730f6a45ac8d591e321ee09948818927139614bc50a861e9c5b33b47298b63164e10b47888a8b0d761ae43588e2c99db10b47968ced1e5a3e6c5498f2b214e02b405587730f6a20ba853cf2d1f362a446e691af1f362a2c68488ab0fc60cfc2168a91135642a452684870912317c10987730f6a45dc3944f2da2fa394e236848508ea2f3c5fa83d911da0e448b083b7170e0784282850105f20b4c19b4e2d9a1245e44564265904a09944154e078f6a2092576caed039d33b68dd88ae95db2224433499395162794334431593922a5a0e7c315039e429a4acc6450b97345c4f345a38626134229ac3b31c59073e18a833f023625640e78861165e2dac61d8bf908ea108c1d88cec8a1f17e431d41cf90c2073c61d442b8aea146429a41cf91da13040e7877304262db45758aed16d62cbc34e833f0d761ae43588c170a1e0edc5c581e10e061c1c34486850c1e01fc15a85cb1326168c215916b135a269c65c8cff1a12266c8a491370e1e05048ab45cb98be430479645a38ee6281c49387b723c614c45248a511336172c38685a28a1f23b45758b6b165e0cfc28789a7135e34244cd8d17226e1c3c3868c5f22522402287c77304262bac5b58b2f067e0d9c8f780dd18be43042878b8a92db394c62f450f83c247c479641cf95d62dac59786d50cb6195c5c58c090a1e1aec35c8a9f226e317c495896d039e256e4d78d171c8d073e3bf80dd076e444c89781cf0c3214ac703895b2211394e8a3899a92b30c548f28861187643245fc450f809603741db833f1eae25644d589a50c8a047c1b38e5321b214ac28780f32301479e28e86010aad43261d890c8a3cb0c5419f811b10c2084c8f3865b0cae2e2c8f28c08a3cf46a43b9821315d62dac59788ed067e47d454f8a9d149a26ac6e691e313de1c3438791f723ce01641cd83b7171607847878138a3ef084c5758b6b165e1c2c386870f185a479c3c4839b110d47d65b68aed11da0fec4579039115611b45e987db0fba30d41ec8c2d0722094c8f9cb290a0a13fc0ef8469059a32528f2c3b701ba340e2978d02a3c322ac3ee8c26a353218461d4315862a43765d18e139daa2e82527c0cf0c890c5618a8a4f23d20cfc8f04ced99da436a527c3152352384c527811b21ba20fc8f251f18c1e1c1a410c82104d147be109833f21b2444c1b3892701ae478c8a391eb997226628f2c69d0d623054343902b1866479433c51c3842609b28d5c0ad015620b289bc48722471f9445651058426441286ec83f180e084c3bf8b6716562b9c19f852f21ba2a7c5268f57135626948f191030c8a45ac386870f0f72322a86ecc070a5e2d9c5958ae7067e22bc4558489090e1f6c3ee87e318be30ac8f5853d0c963abc51491471a1a448a371d1ab016202d437187089c2730e460283b91e490c5686e91a9067e046c18a91c3107e30fc5b48ae90d3a1ac460a86870426384c32c8b89076e03741b389a713361c2c6198c2b0cfa19e42da85af0b6e346c4528c790f4205e40ab81530e0a29e42bc90590031384e5b48ae91c261bfc3188d1b226e22928d5c0b1016a1c1a82bc03f0076194248ac931123a013a18ad1a92386293c08d83fb122a20fc5c481e120ae0c5454e505796d22ba445788ab20ae11b43ed8c3307ae14042828461192a0bdc5944315823620fc19f8b890cb2157c5258d7d13de46ac54f8aa113123cac18a51ed80d6286218acb8903c22d9c5958b6915d22b9c19f86d50ee6084c386870b0e1e478c8f3839b073e45ac18a8927124a247c4bf8a1511fa013c06b8e1f06d20c34210826b0a0208fc236808d0c3e3cb218ac2b5062a1ee4348882f0c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac474452fb81ba340a909c015002600443c7878924d5455608f8c9f070d137e119921280ef004c008801525de2ba44318a4709be2bc4562833d00ee29445298cb91a2e26c45499155146a0e7c109836701ba2ae4978d03f25d73a045685155802a004c00883ef25e636ac01140778026004400a92ef15d2218c52384df15e22b1403b8ab907e240fc5689155157a4bcc938cf530045437632d90dca2ab14bc19e8ab3155600941cf82130ef2337468191030e1e1c3406f80d722a940fe1f880150026004432e90dd22ca008c81f8a5524e14596475916480ef2b140098011002a01dc9778ae910c6291c19e84df15e20e8406e92f115ba4bec51a8d0314c61e2497e87b30f6a2b9453887ef25d61eaa97ec33d0742037410983671356376297dc0dd002a004c00883ef0f164a2401192f98f6a4bde71a888aa5eb46c444652f194aa2b949788abd07de4bce3c89288a5e31c2c06e83a1067a084c6a48366a5df01dc01880150026004401992dd1582111c1b9839b07c24bb66b88a34a5d70aa43f792e984aa1d3a973c2550ead4b962468385034222ba971c7bf11154b8605d814aa5bf10f43de52dda0762b1296bc6a1115e19b4236813d0831273648689cc9bdf23946f74077958a0054009801100ee29f496b8a7910ca40ec52352db8eea21c296cc53f18c14b5e0088013002a01dc96ac86114f94b463858eaea1bb0fc486e5199802a004c008865b0cae28ec568852f243501de56484df158a01dc8cc8ac125a24b4e4318ae8a5a32b14437839b075e2ae486e865924b3407c5685199802a004c008919924b24b364378a78a4b346642168af1090a0d1400a80130022496432d8a3b24db03e406e920ea4b323b48cc8af1090a0d1492c8015002600441f78a3507e228ec8cc83451612269c6408cb6a4b310b4443924b06a22bc400a8013002249b401150dd806200bc86e5199806200bc1cd83a107462ae45748ae18cb6437203bc4df15e22b245628015002600445708a4700220054009848515b24664517842d11123c44242834500e601dc5458d0919fe40e4204869d027a1a6c33e4ae18062005400980110066218c53c8ed515ca2b8472d837295c30054009801110c629e41b6886b0eb21ddc9448abc89bf2b8426f92cd0936128c252925901454b3e4d28e8aa4b3004c92c52cd8022004c00a8ae1117e235446c92c7a58e29e2965ce3308314b264de838689bf2b8426f8ac4a57b138c38152bb9c7e28e295cc0ff0c9d4a9e3d9889489bf004c008801509be291c45e88d52575137e0188033118e22f426f84e506e52b865628ae1257a2b0400a801300224ae453c84a5259223040d88c7315920d144328a7d254e266c50d8a8b10d61904390888aa5930054009801111b24b1e76a8022a58b24344e68440a583057c9608682a57b2b1495e8ae0a587057c33e52c18f4e107a95fc5471f414af600a801300224ae495dd03b14f14ae625280150026004446a88c10d3a06d40d592b91476218c9218a46a57300c401783f10261494e06e918095c32b8492952b7889a105a95ac447082d4ace17e8336a22b11cc88a448989123fda958c4d702ea1342957c8cd11794ab62e28640a5574aa426981730c854aa60bb8642a54f005400980110e1629c44008adca54b0c4c7fd882699db1ae467652a384920c9c18552a1861a183c417450f83c21c0c38286590a1d4a7e34f8ec8a53b2034051529b848e12741cb529985521eaa94bc47b07054a56546888b252734344f7871b0c814a462508d3ea51300bc0199288a51f1b0c664528d8d8a028a91cd2352472079a945c0f1037604c2944c33305214a1e3ff87fd01454a163a687530ff60952791c70b046641b44da89b91496262c4ff8a5b0e4e09bc2b8873d0f660c343078f22a4ef084c5598aab004a478c93b8cdca5071c3438788fc9a07084c681528180ea00bc019828d05220be419c527f802a004c00887830f2228e476d8a34a4fb0c64134527b8eb20054009801111da234c4748acd15e2008c52a87b518da2b74548878b24f3482451a526ba4d6008a93bc70d0e1e321293accb9220549b693681cea4e70c6457e52718f122b72937c9e713d23e82936c78b24d7295451c4e7b81ba39ec746526984261dcc18c920113ba1342933c6b11ba5499609d8137034e079a931ce3f1e123b22930c7c50f5140fe01a802f00ee165c81f859aa4bf07244888e46a4bb14bc92dc2131ecd2b864048ae0a4b3414457052578e9e1d5c92ac7890aad494e051880715c1494624d88d5118134466888ec8a49f3734325524d8f6a008a925c015002600443c187910f1e28e451a916715a1492606f92478a6214a4642524593362a2a921ce8d248332bc723523f83761b6a91ec031005e07540838130a47706bc25a52398352230291bc131246b06ac0f352338d4e410a918c7c108722252917c07b00f21f5a916c65124573cd439f5229846603e42a3876d00963e845168a311316257c4de826f0242132c1c452278f1e166a912c5490a963182911c385244326f442f521f936a487606e8cfaa4370374511ca230c89486631b8598a42f14642ae52158c6e1c22909ca570e7948460bf841ca41f0e14653cca71369483620c82cd083d124619e875b0e1637545478233149210dc66f8c810e7a0e1c1c1819f0921482e2138ab4a413) (ReplayFast.packedGroup 6 0x38bc53e53498b6a1fcc3d44035806a00bc00a801300223a443288ad90a7a151c53186570b2d4d1e1cd8025072603c49a18e4f91a2393a9a2c39b004a0e4c0788013002200544318a4707620edc5408ab921ba2b647488af111aa4d0e7ff864ea68300540088013267a28e452587910f2a008c568933f9c864b5299ec025005e00cc8abc78b22ad4cee1cd9333804a00bc0198d9315ba41f455e824b1e8a0a32998c02508da12840308af0a64712847d953118cf24c3e30587a8a61b201c36388c6a61706540cb88aea6130bec19c5301918e20dc46052d98956231a948c8d925214b4e1828256a51b04a40855239860e095a8c5c319086e3eea727c8d525013686268888d18af2a344ed4ac584ae0e62559c8d9094222fa555c2ef05c61342532c34913dd26864c089a093c3179c31147eb8dc217a431042b990ca29f2012c025057101de361928c804b00945608077159a2b141d492d285730094560886f25a500960129301157200bc0188ac5067a01dc566839d05722bc423d8a65070a03c409981bb0fd62b643538e4f23162782532c02524721fac56c82b915e21a9c03b8acd158a11ec9808ab900e600c401789bb136e27a44ee864f01e2299409940258fd62b6415c8af10d4e01dc5668ac508f64c0455c833d073a2acc5558031005e009462b8ded15d2197456892d9136a26ec4db8d0d1afa27a452289dd153e4aac32785430c2e4b7445880f101fe249c0988c5f0376368296ccac5067a1fac9808ab900ee2b3462b82b915e248e423d839d00e600c4017838501e204c40dd81e7034a4b64552891926194b6603b87eb00e6315c0189301157200bc562833d159a0e7415c8af108f60e14078813103ce06940dd80fd07064c5456c8ded15d2197456892390d4e2acc5558015002600940088dc3116228cc7fd8419261a10844ee89ab1b9a0d8c2a1864b03da4b62532c1bb14ca079a91cd30903524c0455c802f006206cc91c530980ee1fac9808ab900e600c4017801103ce043c91cc1330262315e43f930a85731fac9808ab906a201dc018802f002a004c00882b914664c2c91c8c57095e043c98752bb8c3a20b262bc07706a21fac008801500260ae4519930b24724c0455c8031005e4c3c95d809d0022005400982b9146601dc5668ac5073a0d446a381ad1182315c46352bba61226ec4f4807706a21fac008801500260ae4519930b24724c0455c8031005e043c09981310cba221456888bf11824a7434e92baa61301dc1a887eb0022005400982b914664c2c91c9301157200c40179309261f04cc43f8130a6134c2c008835100ee01d4039810f1a8e06cc9879331118148e603a807303ce06a40d293332471393e56287eb26022ae419e8077159a0e740398031005e0e140788e4f0265435e21990d6a5bb10cc1b182bd09a124e649c843305311d5612487549e8f035c49b4e4f8376079c0d48a65834a4c3215ccac500ee2b34237930115720cf41ce8031005e0054009801105724c2496e8ae907e628d49918a7d1e8e299407893111c9d0ae603b8acd002a004c0088ded15d20ae44da8a8d26710ae69808ab900ee2b346f68ae90cba2b44562846f067a0e7400a8013002241b41c280fd25aa108c5598aab004a3c445488a8b152e3d5c4d589a519fe246495586411ed207dc203852b0a460ae4642533990c23c4453e53378fe223ea62bc07500e600540098011083e1064157846b0fe22004464802318ae28e2986c077159a2b141ce8015002600442698e4f08424c3299ac7870e9d4cce20c9331919211aa997c33d073a488e2379222a65b0aa420f4c5798ae29e28dad1b500994a76405929ca657276c990ca8d1c5d417e17f87aa9ca7260411e4c99861212f23f5d30b10c21faa580c2a919311fae98587eb15e2234c1a8807700ea01cc00a8013002229f42358b0100ee2b345628073002a004c008846d08de28cc46084190d7e417a580c077159a10dc9858015002600449808ab90cb64c241f98a35158a0cf41ce8031005e299426981bb026603c47a34a65886e27744d58b008fd74c8400a801300224c0455c930b0cb64c241f98a35158a0cf403b8acd073a0d4403a807308f64c8c53e846b265235a47d38a650fd60e0a532cab3155610dc01289b51afa394c4f747eb802a004c008930115724c241f98a35158a08cc5598aab00ee2b3423d93291ad23e9c0478a65115a10dc1ce8031005e4c3c09981bb09a6276c5468c6f0fd54ca621b847b067a0e7454f8aa5135626dc48c836307064c9e12e931aa64b1ac48cb8e2ea64721849855321802a004c008930115724c2c32d930907e628d4562833d00ee2b341ce8477061e08bc1c189b713ba4c7e98d92d4a63b1ac4762531b886e134298cc43725a94c5e157841ca62b0cf41ce847901fe0e12888c43522214c4e36188d71179150e35c8542a62306ec0994e4f873a11bc727530f958a0cf403b8acd073a0054009801101e2043c0d68385036611bc986c41914654c2e00a801300224b7453c5309806200bc00881370276069c08753079522223a982c52912094c060088013002a01dc56693011a8a29e2981c46b0831159606e921b06ca269c4d78dc912ba1592980cac5067a01dc566839d002a004c008886114fa4bfe21b92ef81ba256c1b24077802a004c00892ef15d201dc96a52fd9c8e)) (q (ReplayFast.packedGroup 6 0xce86e8031006a0054009801100664b3400a801300224cf4979926a80eb29540114033a1ba00bc0188035004a01d400a8013002228d456480230f6a295456e8ad115d2218c9098a47164228cc24a8d9d072203c41298337006623b456c924191162a4481fcdcd1d212b4600a8013002228d456480230ee62b42681cd0304ad2b2686e802f006200d400a801300222b2481f92cc959300bc0188025002a004c0088a3b159228cc24a8d9d01e248f400a80130022218c8b28a470cae2b649208e909593437401a8015002600445648ae910c6291c929c33f24a5437601a80150026004453e886125992b4601a8872805f00d400a8013002200bc3ac8ad110e629e282fc1630cf93b8615687aa9a070c1c82f4ad1805e2b4401880351a06004c008801510c6291c3ac852f1dc228d4714852f0eb20054009801124fe028c881802301be035c3dc92769dc32b640098011002a4cf49798a390046187499f852f14a233dc2a385689a07004c008801510c6291c56890dd147614bc06e8d15002a004400990dd1476218c52380dd0a5e1d6493f802301462af499e933f1471028e1098d0310ba3372017cad124b22ba401880a30a5e0044009801510c229f44318a47005e28d410987791ece14bc3bc803510ba4a54320898713f6288465c928081470044009801510c249c453e40338022221c28281a7251900be012802f002a004c0088033267a4bcc1488a3900460c343af80a310c229f43da8a551c862bc452584a114d63b82940c213002a004c008910323261ecc56e8a710fde43f43a7853d045215a4134860f061a2152292c5250e1a1caa018c01500260044018927b959229e291ed23d14f149e6114828ca4cb213c148524b8d62193a8ccc62f10a12b360e4811c959300d44374077923a0132039c1bb1fb900c600a801300224b540398ad90026004400a8863148e2b3401a807715e200c4474927b00464a045648773146900c601a8acd00e62b6403b8af1002a004c008803114c6195c9098886806300d4566807315b201dc5788013002200544318a470a5e00c432d8a3b1e5f03743228f5715cb2a4471740318a5e004c008801510c6291c018802f110e1d645648ae524fe1e0c5248a511472372468b864501ba2ae409b85471ec92b2600a8013002229543da8c6f15ba2a4499e927880ef004c008801510c6291c21b88d300ee2b2419f9199110e492c0118b2118de2af4548933d149a28e4721933880ef009425588bf07222304183807680e7004c008801510c6291c0128acd006200bc36a926515e24a2c55c80730cba3cbc56881310a5e041c4308a7d086e19047ab8a911f823c445728a3311a24a1c785528ba4ca2bc40098011002a218c5238025159a00d406e81c925160e4c078811d12ae4cee6868e46a6633dcc460528b804a11b42558429159149960098011002a4a2c96a407380e600c40179264a517004c008801510c6291c5668e2f15222a547ab8dcd148a00c401786a71c8e3a4436d928b157136ce0788db2a5d711fc646529d8d6222ba944c8cb118148f601a802510e6364c3bb8add1f662af291cc69f0c9d3cbe01280730252079c0d4839281470054009801111c2235453e8a5515e100d60518a911516373475f8d0926762ba47978035253a437491c4035873600540098011006a4d145788abd268e4cf43ca8a3925122b4291cd2eb25393cbe0098011002a0e6c0518a9126762ba44318a47004a2a2c6848ebf1b9a28ec1db83b3157a2a0499e92f3247228e40118f2f15e1028e1cd8025002a004c008933b15d2218c52380a314ae2a7491e8af1266228ec1db83b3157a2a0499e92f31472008c797c7dd1e5d4cc691e8af101462a7452b8a2926762ba401a846d253a43740308ad8a5d74cc456c529d8026004400a839b10c6291c0128073006200bc56683b1157a4d2c94e40358026004400a839b10c6291c0128393072203c41148e9115b2437456683b1157a4cf451c80351f6a1e44572523d814628a40098011002a0e6c99d8ae910c6291c91e8acd07620ecc55e8ab9267a28e4975934725124ce63ca8a62a5d700940398031005e12cc94e838f02624ce409b529d80ea00bc0198287051a1e4498452898ebe1c2c0128393072203c41148547245948f60518a2907364cec5748025094223541c980f1268548e6012839b09420e441c988d50026004400a8863148e28ec1db8abd268e09fc28281a70215028e0098011002a0e6c99d8ae910c6291c012928915e24bac54084a111aa0e4c91c8a3b076e2af405181b5118148e6012839b0026005400892eb150212841c888d5247a028c45f8013253a48e2978c025247a12841c988d500ea221c09488bf0a0a4a1c95940a3804a0e6c009801500224bac54084a10722235412388c1117e182c05152eb9a1a004c00880150736218c52383b107662af455c93411c9e3f8c97552898026004400a839b26762ba44318a47004a01cc018802f00664a249788acd07620ecc55e8ab926820a349a5c38f026204dc0d493398cb6079a978d2890026004400a933b15d2218c5238025092a4ce456452898026004400a933b15d2218c5239289146a0ec41db8a8115724b5468692f0a513009499d8ae90736005400980111f664d0451c92890046295496a52898026004400a839b10c6291c9448acd10c2) (q (ReplayFast.packedGroup 6 0x2cc058899516d23c3454e8a8d1a8a21bc71d888e9e1b2654778ce9f0dc619945b4856516ca2ce405980b11a8a21bc4358b4d07361d642828fbd08da1f6c4564565967215945b4886b0eb24f322b2c81b19de2db474f86e3167202d405889950cae1c145a8869d1caa2d747868b4d10c602cc0588093012202548cf8ef1168a03e4746833d074228c42b289bd08423d0465b4ef1812a024c048919f114e02cc0588e7d07b2073c77885049e1b2ce45a8869d1caa2d7404a80910126218c8cf83b301ba4f4c5a28e7d21ba2cf274fcb3919de2db47868b6911a623b45b88b4d1d3e2d1474c93d3874e037421b833d194e4f1274fcf0d16d223b45a68091012602546778b6d16724f4c5ae8e7d167a4f5c8cf80dd1d3e33bc5b688e927613a7e6368a9113563a7a9ebcf0d1d354f564c48270a7a733bc5b68f0d16d2234c5b888e914aa2d92786cb3910de0f041d78b4d168a23bc5b28f0d10d54f4606e836aa79f03dc35d864e9e1b02cc05787590ec61df4786515d8bee45726b3cdc91a12359a9e6c86f10d63c7c3b18b5ca7972a7c45553c78f661ea29dec427111917a62f485f7104933be67788df16d2238c9de53c588f632da71cc5b70cf133be3718e3910c22da49e28cef167219645a88ee7278d4f2615687b0a78f2d843e28b64a78b21845b48e3916c21f149e1cc5516c93b8e77184d0a7830edc90d4e399c723a4a140c7570e9a0a043cf53bf9b362cf29deced516c94eee62f81ed12014ee6109919ea76f0e641408392a76b06f426953b382c210729d8c7b516c947b68f68620a75f285431053ad8f6a47929d5cc5709a54ea60e48d8ca74f05843404ea79f3a3a9a781c0b501663c0a9d2c39f151d4e8e39393a1949628a29cfc33f076e2a3a9cec9ef136a32da9cdc10d01994e6605980af045208cc59e83ef0f220a3a9cbcfd904a94e560878132a72702c4057809127114e4629e90fca71f02cc057824b07b60a3a9c6c48b0fca22c29c5cdc90a854e2609d8139018e043a9c2d385270f407c5a853859e8a02d40578071270716642cd93818a3214e29bfc599242e166a9bec98304754dee1998852a5a7118463c4afd872a4b4c1c942eb88de0d1457e82eb080d4de615587ae88a3113c228807e94cf243c5334c938f420b6464987d4a6ef0aa420b83090f550b9617291228863222c44787bb086224929bacdc90c954dce1f483eb00a94dc62258159031932161a18c84a6df198402a8594a6db27ac551536b861212fc04f8814a6d3177c0c5807ea6cf05e40b2536593da19a433688af0be2066c05d816f05e624ac49a8c5f12ce24148a3814b069627ba9b1ca4d135647fc39553618f0e3966124874e93a31efc72c4611885a10f424789d1124905d630b86d90db618440ba8c8ca6bf15443a9535d894a23029adc8cf26b3203425188bea6af2d1400c8017003629fa9aac8e50666216a9a9cbf917ce3e2c5e953518c6e23bc384534f805a00ac397534b8e9e4d2c3a6534d8aa2011a9a5c55104a2011a9a3c71d23fd37863ed8de0a68b037c67e8db10c854d0e68b89e913d6190433686692666282c0a54a3b9672006400d801714754b4619e92d0a6830cf41ce8382a67f186c940533d971e2ed45d48bb9175a2ad45d54eab8a5e390271bceab1c6d4ce618b8c8ca667142c32551f590021d32008c01123e943de00890f6a2170044885505580224152832c01120c902660088098a06f004481b50538022414a04bc011012d010e00880428137004404d404580220112023c011008d2c660088b188d23004434847d580221f52803c011200d35560088d549a37004468d4c9b8022326a03fc01100fd32560088c9498f3004463c4c978022325a998c18b02fe106a248c39f09214c6635888aaa5e7173c2dc52f18f6a336a976c2cb05594a36008928ca59b06042815299830a07928bcc5e922f14a363ed87dd163228e2945c6bb08fe22c2940c6a70db1320e29885291905082e385927f041644c494052878c6e1e142ca4aad8ca217cc327420b99b62ab41055281a1be317c13482c1124d44c611891310e79065e07b864f032e047293fc2110417082c642527b8c8a084c55c852906ce0dac42e834325521ca448282c51251457e1ea84951f652af6008804500860cf419f8a7f1ec628ca55cc20d06820d9a01ac0dd21b900be32b9164804b1e444434015a2be3392009c805253100460088015002600940178abd15720f6c51a83df14f200d46b85277900222fa935c8cb117d2b0650a89e1809644244f0856c957b00d400a8013002200bc0128abd15820f4c53c83cf25d949663f787a8a47b06b40854835906a1c12909c773241146863c38d9a957b00bc01a8025002a004c0088abd15020f641ea92ed14f12af626080dd06a204440178035002a004c0088abd04b6084c1fc8e47144a26c498c836aa1bb1de42978d1501452af655e801500260044012802f07ba49ea727c433042a0daa578c69f0c952ba607b86b30c9d2b7639385c30b412b663b085470a5e4682568c637244d2b26211833f151d00ce21f80d906d500c635c8da6805f00c4012801500260044017803315e21284564923d00260094250839111aa2b443c48257060e22fa568c8d5004a12841c9801125e24cc2564c025006200cc57884a1072600bc008933315d21e547278fe32661) (ReplayFast.packedGroup 6 0x397e1d083af1d362d026f8c06d1be22dc24f1c06d16e2278c5b48df18f123c843a749e380da2dc49e180f58fee37c2036c0950126024472f919f01ea2da46dd8b3910d6397c07a8b6900da2d3403787590eee2cf41f693e513c5397e4328b6d01ea2da476a8b651cbe2a74546886b1b26222c3ac8f3316b9397e07a8b6900da2d3405980b11cbe111c7868e5b09f93c362b28b591d6f11b40304e5f8aca2d6472f8b451d6e3b663ed8e689d6f03d45b4886b1b264e1c5ae4e5f8aca2d646e18b4899c31efc6464af59d8222c207ac06d0aca2d6457a80a501ea2d744308b6d1d4e222c5488a8b152a3d5c6848a450d4e018473486430db642e424982f32346422207ad3d701ea01b45a680930122025452a8b6511d6397c1cd83e507b20fbc1f8919f168a2cf459c833d04264e643b08ecd19c24f6272fc0b3016214142838e3d88da10846decef5115903d60368b4d016a02cc3ed87dd16ca23ac42b88590f661e3c7158b5080db3c9c71e87db0aca2d6405a80b30d4e4efc59c80f516a201b459e891716ca36f476c8b5c9b7b15945ac86a71e1901b607a8b511c7a3c9c3ed806d016a02cc0578e7d07ba2d743ee870b0ebe151c5b287911cbe215414782070f6608a46de8728922f1de402583bd03920c6430e86df1482290c4c489fd1e5609c488487251cc103d62b28b59277e2ce40e486a700da3c9c71e80930122025407a891707a6497c8cf40f58fb615945ac80b5016639f43ca8b5d0fba03d45b28b6d10aa1ecc57ed09b0db5245e9df806d1e4e38f43ed8eb701222d743ee8b650f1e245c00f802102162bf275bc56516b21a9c3c4874d0a7a192c75b8a28a77f3c9c71e87db0aca2d649df8b5d27d22d949f58b6d1d4e4f6c7a9853d16a21e243a653eb90c238f29f4c56516b202d40598ed98f063b6442a874d16da1ecc29e93db8d4e192c7f6888aa77f38f42b28b590d4e3c9c05a80af012a1cc43ee8b651d0e2d4432e878f242f489c90b85989c7b2da471e8b691e4e1f6c036886b270f1d643bb93be9e4f01b49ed8759270e2da43bb875d0ede2cf45ae8b651e4e366a9f3c86304494f969f082249d6f2a3475b53dba70e3dba9ecc70b0e794e4e1138204a70f15945ac8eb7151634247344eb987be042a75bc09301220254430886316da38bc8cf4ea78f6a2d943c18f3294b307fc1104a1f877e35c2508c7b91249237623d870b0ec208cc7ce873c81eb1f745b288dd1d6d01b60368861168a284459e83a51ae22da2036cb4514222cf41d2847b0aca2d6426088a7016a02cc5b693d900da1ed45b28b6114b2215442b875911ea22043c188830f1e2d745a8870b0466287c3f387e9272611ec57a80b1015e029455889b71d7e4a5c1c4873f068e0d2407885410272241459c80f51269287e3c18ea716b901b65b08091012602542b28b59168a2db49f28b5527b2284459e847b270e2d9452a8a1f20521f6c75c87ab0b6e01b46f28dd30d3a19f2814d0291f614e1e2b28b4516da284459e938716824f6423d84c1114e02d40598a5910ae218c47a53d996da2d145088b3d074a4f644378b68a7b32d145088b3d0f663a649c3c3a504260cf421b8efd18d929663ed87ef115a2d7454f870b0ec208cc52c4a11968a02d4059938716ca4f6c3ed8a1116d21e4442c885511ba1ecc5b693d91d314f966f293dca7b311ec9ec93e3952231b29f0c0b3015e0a440ff828ea7bf0a4414781ff044928466f38b4480db02440368a11003a0aac0b14a11812601bc508816105594f763508dd2a7b72d149ed8de716d14f6e5a2847b115a4e1c5b28791168a11ec54f8e9927b326dc4d580b3015e0e7419e934104520a2c147820707e63b3459c5387968a4e1c5b483a918a94f5e4308b6ca70f2d142b28b590d4e4e1c59c8e8d279b37349c9ca9f1bad4e1e5a2847b07e64e4c32e8b510a5e4e1c9e3ca1b0c814e1e2b28b590d4e34246e488b11c7e192c3ed8b5d0a7a1e2c3a64e459c8a3c7a9c2c16508314ce63588e3e9e8300740b146e39c9a042a2b2c5650dc6196c32c938716d13c764578995833e193a3bec6bb18bd1b8e3be8b4d0dc623b44ca4ed7873621b2677c43b111d1df62b28cef0cb22d443be8b691dae3c744354f058a561902677c77d132b4e145b4477d8162159432d8cef16da1df45b88995016a1c0434e88630126024404a919f1de20f7c1f98b45167a4ca46e94ef1816202bc036813b0272031c0764ed78aca21bc4358de7077e1d645a2938f1679289e18993388efb289c4698b6911b62d3446b8b650aca21ac3ac87630efa2d7459e8de7271e2d12513c5650dc6196c32c8b6916a2289c7738b649d3f19a44458e3b8b3a4f1a513c5650dc6196c5b48f451e0923fe05a80b30fee3b5a2b2c56516e23a7c59c88ff16d23514513886e91ff15945b88e9f167233bc5b680b501622654382869d1c7628a4746864f168a03c47788a911eae23fa778cf15169a38bc6a68b41169212ac6a74e3b9a1a23fe7238e988acb3a7c37180b5016602c42b28b651c761c1434e88ff11561f6c42c8ef11672195c3c8878316a22cf45ae8f0d95b2151c9ba89f891ff02d40588e9f1c761c1434e856516ca1b8c54f8f571b9a193c325853d11fe195c5a88e3f16ba1e0c87e8b6091ff2ce405a80af16d21994437886b022e1d6447f86449c7733bc5b68e9f1672)))) (q (q (ReplayFast.packedGroup 6 0x1ecc3d49040a2f30bec147514b83663342885c8d3117944262908596a1c7014c14850df80a60a3a86bc30716d942ae5e18ef116ed2db60368b6ca13f20246135099a4262e72308c4370c2112463da849084cb096c1325093876e4bea741c4c12465073e45381ce837f0d440df4e7b874e4f12408c33d1cf5203e1d08e828d2f203c05088108d271a4c03d8696a113324484f4611887e1842828c3b124d10996453826495631dc455840a38ef2028a7b7c02b24fd320e0158c829ed70e949144f27807e4892790c33f2301073e1a881ce837f229c0df4f1f807a437a78ac769218939ee1d08e7a9e1b02a48a54f0395b6438a564c3b115913bc61d992fe9dd30ec486b4ee58ee6478a288c51121313aa628a90aa9d4f182c82843cb8ec20f2a74ec7fb26c13a6e05691789d3320043ab4e9387aa4a6a73ec2ff2125397e10092ec9c6f01b400c8017003628e2705cf53178937ce0368019002e006c5404df19be6360a66cc06d101633645b887529b0f032c91e46e3895610641cc81ad0dc5360e03680170036006458c4d4b97a621845e84c559746092c6154b7180da361a5b6c01922152da67488c4296cb257c5124b61915e11b46974b5d890a41b25acc43716a30e747724b4d8d421b6259ec4ab07212ce60258d4b1d99297e00f816291ff2a448e68a9490e710b497a40b381ba0e841b24095884e49ca049c6ab1b4d0246216888c80e311ec9a0406fa592297a036c07110c601b45b88071016623245b688d116ca2da446a8b4d10e601bc59c8093012202548cf8ef118da0fcc5489213167902ce0368b7100e22d8447f8b5d16b202cc3c78b5110e638aa5b0cb5916da2d940388b69012a024c0488b61233e21cc0378b391de20e6c1f883f3169a2cf421b8c6d04261dcc9008a9096d301c40378b390cba3d4c5a84b6190c601c25acc86100e121ce0388b5910e64f5a5acc07100da2dc446488d127622db25a4c427277a315c93949cd84020882222c9cd08892d166c1859280e301c47b74b4185561eaa038c07116d201bc59c806d16e21d643ae876f0eee2d745b28b3d271e23645a28de7169901c65b4806d16e23dbc3ac876f1c6e01c24f1cd0d0c81245e1218390815f0074076407181662d92037c06f00e22db443991bd015d21ce0368b710f6a3c0c5b2406f80de01b45b88873119623246228f6e90e702bc65c8a9300de2d740368b710126024404a8b6d1b262da446888d516ca2d344318c6f233d1b9633b84188acb1fc446c80b5893622fa057c0af16ca01b45b886e5015e2d940378b5d0e1601b45b8856511a23c0c05987590f1e3a7439340b380da2dc405a80b310b21fc4705456580de3dac5ae40af80e22db40378b5d0eb64bc410387b5016602bc0498091012a38ac5a88873122e218c43f8565233e0a446ea8b3c922f3b545b4487380e22db40378b5d0eb61ed43858e2b16a21c9c29092f1016a02bc2cd856518a62da22b2c093012202543ca886327722cf2058c7950b3501c67548e9280df15945b4806f16a201c43c68b3d078602c2038c56500de2d440368b7102223c8403845659d3201bc5a889e300da2dc45b088010aca2da43c4874d10e62cf473e8b451cbe03e419e83871d663a6a439c06d16e215945b488ff16ca4c8c4f183b704261dcc752885d067a1ca45a28a531e2a263c93e8b4c8acb01b45b88b61100201bc5a8811110d20eec03880b18f0a4f0a038c565016a02bc038874d0aa2198c29c859a814b0cf41c3406f93c601b45b8806f00e2157c62a8df116ca21cc5b480b1169a029459e878b1dd21f6448b8b60956314bc9d64917812a20043d4874d0a5b14742ab40a58aca2d640e4861d014a2ac41de804b0632245c137898d131626244ae8cf713be29b409191090ade2b548e2882f105a05dc29682c505e645f2058c87316d22d040588ea71dd22db25a0c06d16e2235493b8b60816321cc5b48f1f167a01b45b88f15168a397c46a80b30162126c5a48ee916da3c9c5a083e50a0e10844468a9113fa3c847864f1f816602bc037878b07de4f849f382909e1b3ba40378df100e21f642b28b5916ca187462a8093009615bc29e875716c2424c3d54ee99d2621ce62a8ee910d2157c6f888730f3e01b45b88e4b168a397c437487398aa3c7c4394df198aa01b45b888ff16d237c446c8ee9969a3a5e1e088729be301b45b888ff16d21fdc62a80b5016621643c38b3d078621ca62ac06d16e21dd43b88b6916ca23fe46888fe93c701b45b8822913c62d4462a87590ee23a5c3a74c559be22d1472f822921121d3c62a878310e22da262acb651be22d1472f8c551e19299e38781ed0e511fb653387ec98ab2d9462a8a6d0aca2d644f18b510c3a08a484487570a7a1d3c3c58b3d009615bc4fd8a4b1dd24c8e75393d69dd308a43a7878b167a15945ac8b510c3a20bc12e912098ab15945ac89e316a2187411490890eae14f43a78df1168a397c4fe856f18aa012c7748b68a11301b47908b709e6700842ab4df180da2dc479089e316a237c45b48e7d167a012c3bc806d16e23c545a6856516b208a43ab874f0a7a1e0c5b2861d122e15bc34e89fd1eaa29b45b687b518f53c9e19f92fa9c8b128470a4df180da2dc46f889e325b62d426f8c39b07860f0459e93231699278e1148df116d239144f14f0d98aa2da274dc53d0ca1) (ReplayFast.packedGroup 6 0x164429e86510e76192c39f81a101721f849dd53fd90c621845de87b510ea1e5445e8b8f0fb63ec29fdcbf117ea4fe638593f78f6a4fd6922888aa7e72f8c5c98bdf168e2f045858490a7e3084c5c94b3196622e429f7c39d07622e4299ecbad1756109c99e53ed836612d29f5c6830cf205fc0b153b188ca4cbc9d88590a7d301e434d489197722eb45d98bab084e1ed499e889100a62a5c48c93d6a7cf1ed45f153e58196058a9f0c06d1182452c45e53d7975a2ea45ba8bab074e11bc8d253d591161ed45dc8e2f17e93ab63b8852f1d594f163af875b18094f0e5dc8bb51c862eba9dfc06d002e43da9dcc3010f6120863858820a47b1c2c50e4f31976a391c5c148218e761d843ad8ba08aef15dc2be85e0823b2184616923d184604744688c3b1042371e7af8c089043218491e811d11a230b44108c2310ea21dc46a8bf91876371c60b93871db6218c2c8859b1e6218049d8c51d0ab93cc65fc8c23177a1a0c33c817f0d36177c79886090f5230d29ccc2a5082d3cc629e8c2d0eb61c2c2ae85092732286c66f873b1e6230d29ccc0490eb61c2c5b58b2f15d6391c321864122522e2c06f8c8300a62e9418c83b104e2261466f8dc90e7e192c67a86a91e3d4e1e99786830cf205fc9b0c5d70d354cbe2fc85cd0c793d7e2a3861d1ebd3b6e23286830cf205fc2ed869a9b8f21843ad8863177a371c34f8e8724be30245c5932f143628846868dc9197228fc91c86db0db203c40dd860f1fa616445d285211db54cbe92f8b8b268a2dac59786412252148464185970b220124029860f174a1b6418c83b127aa29026e3c75b0e162dac597853d0d3e4d1479b864b145237345258d0d1482190489486d91906207c66d482191a2235443b887910ea22e434e886118761d6c5fc8c2310c62ef49318c09104203c40da864f145228b45188dcd1a1a262c4af8a41159a2e2c997923f1b8d4cbe1ce83b117a62e941c88053048e41a49124dc78c86033c80b813b174a01246e352f1848e0e42566c0dd07662b320f4c1e703d206040298136904321844318bbd15d62cbc5b58bf90d3a21a41c988211a9549b603682a90fa9327e0c3846a9273181c2fe86030b222c542ee87a890430e7419e870b25a2217c4f792ed0a9615244d88a2908de11dc23c864f126a023c07e8cc5120a265c106893906c50476430923d185a208408e88bf0fe230d24e4c3dd083e080c12b411d90c2308c3858863177a21a423689c91a960cf464f9387023a2fe425192250bc61ff445e869d24d904769c3846d0982108c5f384ad244a1ff445e869d0c0604745c58e87186a302457b878f1fc60cd48114c9f90c2327c61a526d90be4b4474389bd0a9249b460452ed9d5e217c2a58549137a28aa64fc86910c21c2c4e48d4b10c62ef46ee87f1036e4bb49128f830946327c5fc52ed8d3a218c4308bbd0c061ea43d98e8725e1327e6ee81b70d3a1fc419e84c1073a12d405083010f561ecc5478ba50f223dfc64f8f90939311b44308863177a12cc25084b1095648945fc8be70ffa108c19f88bd0c06217c4e48407186a484e14987b09043218491e8c2310c62ef46168c3b25f620845e992ed2732484c25084ab26c1484e4308c2d247a308c61d92fb10422f4c976939908424e3c4318bbd117e23043ed88072426489412b81b51fb20e4c5f383d9265d4bb61ee92ed117e23041c88393100e06d486b52eda71e21844318bbd08da12cc25084ab244a2fe45f38807117a10a434e8b8b24c64bb29ccc861185a48f46118c3b25f620845e98863177a2e949cc846d094212ac5fc8be70762436e5828d8121b54e664308863177a2e9410992fb185a48f46118c3b10422f4c9c7875b117e23043ed8807242648941148257036a06c49ec82030726295c20f839b1afa3da45f3538f896236d2410c86110c620845de5387894a12bc9b0cbf908462f9a997c42317f14bfe40388bc9b6b202445f48218eb61c2c41088c1117a11b43ed8309100e489425284af17f22f9c08e842317162ad45d28fe31812151c297861d1b6a1cea410c33d0e161a7497f854b0a9220844cc532387e21402410c69d24c630243ad870b16d62bac65c898b14b64c8c746864f171633147f1873d174a0e7c10988211ba94c8e5b58aeb145228c468689bd24da11b445f87db1012201c9ec9225031e44a4631526d867a2dac5978aeb1456203c1cf926ca5ff0cf4757526da4da2e924a7c94f1c7d4bee4308c34a5e3302464fc33d10222e2c7f193a5174904761ce833d01f203740e48cb7193e0472936cfe3171548f64308c2d11a648a491e88bd061249b4912880718694bb67f18c08a5930cf406e83a1196e4a6e4da927d9a1a190a936c8d3247a22f43ed846d10c2218c5de8869094a12cc0d981a9095e2fe46a58be71ef20e74211927d24da2e2a653cca7196d49f6385927d1812151c3af852f24ff1cec767cecf0c8149f63858fd3174a49a66a48b04a47b21843858b6b15d6218c5de88690d3a1b0c0db922505be128c25884ad17f2352c5f38f79073a4cbc211885f13de03fc07e89b114523da410692339e4e192a914c86111a622fc46086c30d8a48944048c34a44b01b400c801b002e29f2909c06d0d3a2184616870b07220e641ee887f10fa0f7c5d280551ee61d84862801f1812478e2ae91cd8b2e16642ea8538a2fb)) (q (ReplayFast.packedGroup 6 0x21845de87b50d3a2edc55f85e30d8e180c5d88b15111616f49fa93ad15222a2c2948a4d1eae37344f28d6d0796190c336866903e2461c0b78af29123218c2018bb310c22ef45dc87b5286606dc34e8bb7112224e432e888b11fe2dd2448c863176e21845de8b71233e0c0417d84ad0962128c3d88891267a4ec4a1ac87f051d50ce4318403117e235443a8877175a50cc4318bb9176a1d6c3858861176e24e45d9869d177a2afc58193b10f522c542ec85dd0b2214f479b864b0fc228a46e68a8d148248c436c86db19fa07047cb543390c2218c45f887511aa1a745de874d0a7a192c5148a8d27a950c67518ddf277950be122828ca85b0574066542b8342413a9ffc52f27fd50a6129874ea84f1214a12c9ef153a22caa11c1b70e9e1d343038b70a833366c5d4541580da05840ac815f0b6a16bc2db919f00fe291c15392570f560c2482d82d7082d504e3a68bb4a7471aec457819f0ca9253e4318403117a253c5df525780da16dc2d7815902c201fc6498098929f218c4308bbd129e2edc9368bab27462a74546888b111e36ac6a687b308422ee45d6832b24ae214a9d1c06d10c649b45d5903921da2ea45d683d907220bfc17c84ff0a0a060c64a525790fa13fa4a7c86310c22ef42368301115e2a74546888b0f665052201c86310c22ef434e941308062efc46986c30d8a1afc45f919f176212b418084a317562eb46a68a8b13ca19a45db859d0f61100e34e886310c22ef492b8bb514aa2ee4201878f1d0e2eba201c69d2826218c92b8bb510c22ef452a8bb911d2253c9d1941910a21ecca11919f036e100aa11c69d14aa2ee44a788e90e16181c743888b175e2a4432b909d0b322934443852105061c9c3b08b8e880701b4431869d2826495c5da8861177a29545dc88e9129e4e8c16a87b30e1606ac36081b117623a1c44593f5175e2a2c32b8d0913ca1c24457866d26d2100ca10c419175550664318861177a29545dc832b05f62eb4a0c88510f6650749368bab283f4ef46ef90eca83b218c5db541b951a4ef2a0cc86310c22ef452a8bb905ee2114a0ac7ab176d4e8e385885910ae1d643c787b3175e14bc9d18e3e929f183c31b8baf0a5e151c3af894ea4af504c34e88630e62495c47487830e9e1d3429e8607282a1b048cf8e9d05f22e3c42c860f0c6e2ebc297877921e950564318861177a229c34e8b3f16062ec4369818f036e06c45db881b1c4e2a2c445888f0f66108442987ab08320b2473e4e279a12279445788ab0cd20bcc2f88e26a4af218c4308bbd28261a7459f8b0317721ed45db92571762222c5488a8b1eae34244f288af115619a433682f30fc616740cd8b1518be16f4503859f273714a4320525790c61a7435e86c1233e495c5458d09115e11b49368bab21da40e45d68ba904a60f641c8525790c61af4360919f10c22ef45dc87b5111a1084a0a87b10f5619dc2d785b7083a1f645d5807905b20b549de8bad282e291c92b88ed10c62dc4129850303c203bc9cd5417849e0812a0ac86310c22ef417f82a906020bdc3a78bab10ea21f49de84ff1759504e34e886310c22ef43ed9413282a2efc4558a9d151a222c3da940ea82b182c362880d233d504e305869d10c62ed4a099415177e1b148cf8809176d50564318bb50e161f6c4308bbd14aa2ee445588e9153e293475f873b0a7a151c5d786570f1e18dc44385910b32504429084650e4e1ecc5db885b0fea1ebc16482830669504e34e87590ebe1d6c3b08baf17722e3c32b88e91fc6221c5ba83dd07de2ea45d68e8d1b9a2a7ca098dd3177d504e30586c50ffe467aa08c3d907e20fbc5d48b75171e08cc7468f350e79503ea058bb8a81b16dc2ab540b8fde2edaa04c06d0f1e18dc32b91650dfe0fc41f78055280f489ca02c5990a32383aa01c52f0a8e4ffe3af8f4aa13b1e3c84e51f5894a4ffa84ec6570b2129d634e886310c21b54353869f177e2ec476d89c390c621845de89c317724ff43da8a7510ea21dc2c88baf1c562ed48fa8bb694eb218c4e193fd118222f484e8a74a8030d149fa4a758612218c4308bbd17721ed436a8bb51c562ebc53a93ffa33e201c5db4eb1817a0b8c7934a75894a12bc259933d11221e542ca49c390c637745db458397560d145d441a180da218c4f4853d0c961a74353869f03422efc5d88bb911a2333c46087f70ffa33442ae81af1d61068603688630a7a21845de87b527b62efc40d8d170c8214bc5d7852113d21b5434e869f27fa2ec432881a110fe21f443c859b118222f47088cd10c1212bc0d784b311221a0c33e8551100209be2e885ba834303c440d93fd10c614f44308bbd0f6a4f6c5df86410a5e2ebc32180cf0a4206845d480f916ea197409a8137037601242c18053110e2e3c46a8773175a4eec18c83a51f6229b453a89891232270c13741a180da218c2978baf0a420e4c25084b109662eb48cf8cd10aa622f443b81a0a7fb218c4308bbd17721b543da860f270e2ec44458eeb27af1a7c36c53bb8fb622f443c88c710c621845de8bb90f6a16440d0886310c22ef4260874f0aa60c145b681b3035212bc2598bab17520d142138e67252a033c4ed813527ad06864318861177a2ee43da8bb51116218c4308bbd14aa2efc3ad87b50e162cfc55f8b0315222a4c5268f571b9a3afc7958d6d0e4e190c67a852927fa) (q (ReplayFast.packedGroup 6 0x100c0d08bb91bba2efc2a3915b0ebe14bc59f8abf16061ecc49e8863176a151c3af852f176e1c2c3d487db24fd24f62ce870b0c823d9c50d8cdf1b92266c49e873f0e7619440f882f101823182892c863176a2edc20181a1177237745df87f31d0e38ac35887b3204e2ec24a7c863176a2edc20181a1177237745df854722b623a459f8b0305be1fd44a786b10d7624c489287ab23a71ecc715512580da218c5d88bb703422ee43fa8bb510c22ef459f8abf053a38ac3d987bf0f821ea449285af02d601fa758c3f3202d31f62fc912494eb2a7463849c3890a0d1467541a190c621845de8f53175e01b443189c310c22ef43da888b15222a2c54a8f571b9a34243208643019e06845d9865714ea2efc52a86b10d721aec5da8bb10f123ac429e85530ca203c48e9874f18fa2ea49a58253285a005a63ec863138621845de87b511162a540d08bb30cae2a447ab864314ea2efc52a8bb50f12373432086b90d761ac45d88eb10a7a1944a088bad151634242a980f123a61d3c05c8529176e2cfc55f8b0308f603e44568b750fca31f462f830524da24048a38bab06964fd2a08c8ed110e0f641f88ba901f22dd28e9c40310c62edc4308bbd0fb64f543a588ad233e11b49608399175612145d44eb190c621845de8a55176a1e2429485210f6a222c5458d0915263cac2018bb7167e2afc58187530e9a164418387db1006183c8cf88ad104a20ac236871705ca4b049fa8c5f17560d2c05e890094eb218c4e18861177a1ed44458a9503422ecc2018eb1221506860d08a749d63218c4308bbd0f6a222c5498f2b15223afc5268bb7167e2afc3ed93d51002201c8cf8bb5031e1c2c3ad93d90e764fd44138a671d6146b62428345071531f64318bb310c22ef452a8bb50f121d342a9919f03ae15443a7855f1036100c5db8fd318fa011c10187b10f5616bc3ec807901da04cc09a857d10f21c1a63ec863171e1dcc5d981d710c22ef43da888b151634245498f2b15223d5c2018b3f160600740ae80cd04aa06e4067903d08da191c5d688ad0a6231f463d49c390c621845de87b51386474c4458a911b9a3d4c8d68baea803040c04b53fd8aae1d329ddc87b10ea1bfa8e9c9c310c621845de87b51036100c5da870b14aa1d6c5df88bd11a6235443a887717662eb47158baf27fa474c9dd85910a7a3cda8e9c86310c250e45de49c390c621845de87b508062edc3ed93d523a62efc4008807176a467c385875b28222ea44e188c1095e50045d549c390c621845de8bb723a62efc4008bb50eb61c2c3ed840311a62ecc79b853d138650e629093aca823218c5da84030966230443c8393072203c411493d91e6a193a8e9c86310c22ef43ed91d2961b0f747d9489182ba12e404b440390c62edc4308bbd0d3a22443ed860b27aa467c0db81ab161a100c5dc87b528422efc4008bb5282222d43ad888b0a0a2a4c1868f2b104d504638583ef171e1dcca0854219de6222a9a1c3d920f5100e58688631122182c4308bbd176e4f548cf81b1035606dc20187db0d3a1fc44758bbf11562a74546888f0842140c20c833302362eaa586c8631122182c4308bbd176e4f548cf81b1036e1a745d68b0d17524d0c5dc87f128422efa9a1c863175a21845de8bb711224f542018bb3161a2ea4305919f031e1f6c34e87b528662efc40086c9176a2ec4445870b0eb62a2c54a8f37275a266c5228cfd0a9614c41a28349268550ce4458ddf1ba54f5640288090fea2ed45df93a994aa2ee2586c863175a224430587db10c22ef45868bb90f6a4f545498f2b1f622e3c1ee907b21ae467c1848390a0f706d40db8392961b0dd4448860b0fb61a744318bb70fea1fc4201919f177e2ecc0da81b7072622ac9d48b0c9123218c5db8861177a41ec3d987b50f521eaca198bb90c0650e48cf81b5287622445d4839310fa0f641ee8853287b0b2419a4891a876100c4318861177a41ec3da8bb90f6622445df869d287a2eac08d90390f222a749bd8a8d1a9a2eb2a1ec06d10c62edc83d87b30f52180ca1c919f03621674a1987ab10c22ef44488bbf0d3a10641518421111e2a2c68489e51ba62eb4225807f0b5e19a45d8543b90c62edc83d87b30f52180ca1c919f036206d44308bbd0f6a2ee4a198891177e1a7443c88eb07262eb45d494219ba62a74546888f1a9a1084a10543990c62edc83d87b30f562a144308bbd0f6a2ee444882ff05ee0aa45d5840302361e44429887905114ec603686ed03be401c42b536f848e385283dc86310c22ef44488bbf0d3a2cfc58184031766222c5488a8b152a3d5c6e68d091ace29143218e911cd2018436d9187033e044c179817320f522464318bb710c22ef444888d1117e06dc99e8bb50e164ec45d794330f661f243e3936f2872467c7c184b1175650045d4543990c6100c5d98861177a1e3c468869d0142408c445833515222a547f18a4516ea50de8d186daa6df01b43c781b711a2100c4318bb70936128c8cf86070bfa408c75384e10666008444385390cba4dbaa19c1b710c62edc3d487ab0c060c048cf53b190c6224446888bf267a2ed434e8e86a67b1e0ca11489190c6100c5d9869d177222445d789398a5e433c7644891a86622443c49422912350cc0db886310c22ef45da88910f2a2e3c49c919f095a12c4251933c9273218c5dc875b0e16) (ReplayFast.packedGroup 6 0x24f60db81af0cf91b9e0d08bbb10de21ac76b91c90f6645345d98f4d07361d640d08bbb0dce2efc23694230e9e1d34a0c88ef127a2ef48a88ba920e60ebc1998b7510b23ef40f085fb0aae141c5b8851d084206bc341888d176250e65458d09253945463ac874f093e45445b85419988e506483a514da3921ecc0d08bbb10d63b5c3ac942d176a1d34a1c914d177950e629e86e727b62efaa16c1a12857364c5dd51c983422eec435886f1dae1d648e4942b17663d3430781a117761d3c3a683050bf6467ca16849f1b3641d2a16c6e7177e1a9c0d08bbb1752311c24c8bab20722a8c5229280a8571d6431b8baf0ed21e045da8b8f1b362ea462392e191de4dea8e4c1a1177621bc435875910a221542748c4720ea2ea46cd8f4d9b262ed276bc1a117761dbc5dc46e78dce2eda399c33320451b9e0d08bbb0dce22ec3998f4528451cce3738ed70c0622ec3d487b315ee1ec40d08bbb0d3a1ccc5d484ab09422eac73e8bad1e9a47245de4f4da77a21bc548839b1b9a3c3c1ca4733976a1b9c76b860311761ea43d981a117761a747a68c4709362eac1a291c9177a222c9fa8a911b9a192c399886aa39306845dd87c5238331144354f4d8342470276bc6e7117606845dd91c909de2ea46238ed710d91b9e37384ef0dce47245d481a11776311c0d08bbb1e9a35cc5da46e783422eec7a68bb50dce33246298bb8a39312cc258919e9e9b1b9c6b78bb918a3068476a8bba8dcf472425984b1233e1b9c40591511e991b9e37381a11776314443551c9a3922ea2952c439062e13428fac925125224c44bc8a9b254947268e481a117761b9c5dc91f5176a4b840d08bbb094a128c8cf886b0eb21dec3a68553175d47d60d08c531775472618491f52391502e0f08706a39306849708bba8dcf1b9c0d08bbb117a23648e484b32815472645e88d9285647248cf542b83422eec258940aa3932ef47a691c903422eec45e88d928172ea4970cc4710dd47263ac88bd11b22eb446b81a1177612ac5d59151176a1da43b58baf171e18b46a68a911eae37344378d4507362dd402991c9281616528e4cbb30a7a1804321864b0ca2033c34f80f11fba2ec40f381850cf145463ac81a117761d346cd8553171e1e045d74f518cde19a40ce92e09e9b06848e44f158ffa22f276bc1a117761d643ae9423176922863c9885a8dcf1fc45db44ef894a128c8cf4403880613bc373914d11491b9e03686910dce2126198850689df100c277806d1aaa227c0ef87051092141a277c06d080606845dd8f4d176a1d743858b3f157e2294343869117620cc4283915109fe078437a846d16ea3d4442d87db0612467c2f186b11e2a22cc79b8baf153e15243c98f571b9a3afc4d28b8f0c862ba49ec80bd1e3d100e03681a117763d345da875d1146228468d8635080607840ec84dd09e613bc5ba88570fb63b5c5d483910452435c9ec860514ae1784686940b8a42190276bc1a117761d741d78870880701b468d86351142228c0d08bbb1e9a2ed43ae87050806215c3058ed70a0a4544184919e880701b468d863511461c2438288a103422eec5da875d06560ccc27690e520f6467c3058603080617842c4879c9e9b502c7a65415836e1c128a8c06d03b2141c28288a31a3606dc8044f4da29a06845dd893d1e9a3d443c3875910ae2294195844d09b613cc276870503422eec438907320f60e44128919f1d4e2eda7a8c06d113e2bb43484f4d80da1d644218635109a346c45286f51dae141a49ed14d080701b44298851066218d43488d1b1149068643181a117722edc2018ddd177e3d3449e88e922a124f643181a1177224f43c18bb70fde1d3c87e8861177a505442888590f660be4a15919f0aa63d445d7542b80da218c0d08bb9176e24f43f78783282a21448038f4d080637745df86b11762054c33e868922a150560368f4d10c606845dc893d0f062edc3f7874f21fa100c6ee8bbf0bf650543e490072856334c17f8e7d233e054434186b1176150ae0368863176e06845dc87c7200e24f43c190fd0bf6100c28e85b9285619f40a98157233e385c523542b80da218c0d08bb9176e401c3d9893d0f0643f42fd87ef10c22ef4344888b17663e44a158a94a82b01b443181a1177224f43c18bb721fa17ec3f7874f08061ea43d588530a3a173417f8203059239f42dc919f012e01fca0a867d0022062420c9411836603329eac7b30c1e21427a6c863176e100c0d08bb91bba2efc4308bbd127a1e0c87e853d0c96373454f88af08da22ac5148a8d1a1a1fbc59f8abf16064f5494a493d90c621845de8bb7080606845dc8ddd177e2cfc55f8b03176a24f43538e872696018473480310fd2504451f92810926243c50c86210f7e3d34956541190c62edc20181a1177237745df893d10c22ef455f8b3f176a4d2c73487db00c211b4353870b1606343454689ef27ab1904321888b111e14a49b287b308420ff45d887a91756505420c534b8d4e3a1c54f8a9d15463d5c6e68a8d148a1904321864b1116223c940853102ee152c3e091eca4ff2164429860f0f66485e84d86d8927b01b443181a11772100c5db8861177a2ecc474893d175e1e3c32b8637110e1bfc3838185200e214442d93d50fe6467c0eb9125a42e253e036828300a924f64318bb3176a253c892919f031e38ac4318bb5176e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c625984b1003155beab3956d82362fa45ef956b94aa2f8aab4c17b02c5559e08d8be69b6f0cfc6db5565a08202448818b92830304dc09c818101d9515ea2b8b9aa9531284a54556382362f82a97d52f013e119400e80210a7201ecab0c1630d0119fe363867eaabf2a7c457555d986e22bc54f955b949a55667ba953b8e562edc1098b9eaa5f54bc010953b2aaf1e3c29b555590d630aaaa9c86b1881551619a88f510ad47867ba9041186230dcaa291e0aaa32cbc5b58c2d174a2f4c5de8443867a110aaa7cc430d4e308aaa6ca552a971a9c60d554996de2ccc5d38c2f177e12445ea5547987a1a9c60f553f8a8e300aa9acc290a8e3012a97d53b2a5e0084290853908ca14dc2ea85750f1254fc9bc9534aa8b2a7caa1ca4d0e4d54d634e846d2a6a1902aa0c061183954fe9bc86970c1954f63538c20aa771194a9cd3792a6f1d64a995535943634244578c36aa6721ac6195531a08246baa97c6c72a5b119433c552b88ae01faa94cc630705549e03f85af20a554963d587c7200e11448a65523860a12f2a90c1ad0196043aa8fc5470ad233dc4f3551d80f601f4234551b84260ec4136448391de502a240c4810906317aa6bc01929ad3cb64778f2caa3317542ed8708aa2f0c9ca8ac49d0a09544e1998787051d544664d845f0d1a1a1c543849502be13fc28183d703c9543e3f987f5277d543629985950b9a147aa17c21b285d37d631b8df4aa170d344cd5509819e04eaa83c86517a5541610e8372a36b071c0e491b49efb050c7be550388ca1652a80c0dd16ed53fe25986c5118d53f60d8841f098a0b3415754fb885a0244a7cc315081153de1eb8396a4d71ffc93554f5848e3912a79c4b10966006aa78c247072d53be36192aea9db0c9c14354679016519aa75c607118d4cd63fb9334a9d316dc3d44f2181ba2f5c7908bf8a9cf10dc26954e587b6016409954e3a1ae1d4aa70c3d51a75537e24a8418a9b7092c1ea878729b5537668d88a4a9b744c472454d985f6215aa6bc017003629daa6ac60b036e0c2400c54d3893e2dc41e6849d277e0e52a68c80510064efaa67c7f90ff64efaa66c85910a20b5419a54cb8c1e21624bcc979125153263fb88d91185531e2db9446a98b12cc46354c3879e3ecaa60c80114e152fe18c8fbaa97b005c02354bb8ffa435a2d2c5a50c1a175428f54b988b60792a5bc28f051a0b4419c54b5900e231aa59c3cf25e152c63a782531be152be2fd8556a95b094c2588390a957202c40693bea95323ec45e54a780b2197c09b54a580b204e237dc137026205e40f386fb1179503e360940ea9471fd4a50c32910a9363e6c786dca93f0be419b549d87de13fc280832d030a01faa4dc3d71b39526625288be9b1b3e0c45f87fd277d130ea4c888f10de1a9c26184cd1b1a0182a4cc6a715162a546848a4510de018426486da88b3116c22c807ea91b19f433c81590b5e01fa39cc47b0e725232515c9b7134a1c4451554978f62525657b8e7c9b0313446c08362a9270f7c1ee8054a00b11548025491a9222dec1d48b76a9230f041d78bc2a91f2e141e08bf2a3fb1c248fe86fea19f14bc86793d6a91b22b49908a9ca91712c48e45489960a1c2c6a450bb8e9e42ec3a942a7854e0062a43c78d0aad521640688bea90711bc9a0484b90961c0aa40c44b089201faa3fc45708aa01faa3ec4ab167a231c1cc83db1ee551ee24a8390a8f30a7c20b5477917e2304181860b002d51d620a9442a8e71fcc3fa8016a8e31d743bb8b9ca5a71ddc5d2406d80da4b4a649c06d19254da60369368a6e701b49b9401180da004287bc06d21ed41560369054a0cb01b4832505380da414a00cc06d0031005e0368016803701b400d469180da1a423eac06d0fa9401e03690069aab01b46aa4e1180da384268dc06d1a35326e0368c9a80ab01b402a405780da015a668c06d19a101fe036807e992b01b464a4c7980da31e264bc06d192d51be16292c4a8db218461d8b8b18122fe45d2865d004951ae036841708320a8c0ac807ea8d31e143fc94678aa61d42a32c06d16da005c00d8019008e1d42a31c7f701ea1d342a98b70a8c31a7c71f545f85ae08928c7c06d0036463a7bbc06d0d8e1b247bb545d9202249c1a08ee8a8b722fc86b8398a8b330f423d8bf4a8af2f241198c1aa8ab0ea443654538e061c1c2eb863a88a301b4228545185b60b641b951ed8db233f48f6519180da1e242ca85910cba015241ac06d18f21eaa419c8331069452e036801b232144c603683950ea6452c3a74fb79f6e2092805c17f22a113160db900a88870e7c11987610e16084c3958a4914a6337c640898f13624f6439f8383070e44c4134836306ce17d40cf82bf098a05dc4988442a89f0c1c12a544d803e007429c807d0449512e76093d8a8931f7457a8fb4a88f1ebc3d48303055946de18b91b6a88b01b400c8017003628caa21c3010559510654f8a410d4e39a47fc80310fd21b647d4888f1116317c95682c5124d50fe52e89e90d4e38faa1dc2330eda1cfa012c3ef11d60092a16c6010a3a16e2a0cc0210b660abaa07c06d0b5e01fc49bc68902a619f20a0c78b0e9d0356493890101aa050449b53e5813a02842ab801f0215472640688c6a2a306b49f2514d82b2107286fc79321bd3b5e1d78ba88dcf06845dd886b0dce50b43b7940f1769) (ReplayFast.packedGroup 6 0x37cca2290ed29ad5836b2c86c12c1a19f2b2cc5b50d7a19e2aeac7ab21ae575440b5657983636fc5ff56559d1a2e0ab29cb87179e54d47d05651905a0b044124f5d8c3a151c7ae564f886e2f5ab26c7f11185592e1428130a01f05f48075649978a38fc5e552cd830e4b32b23cc9116ad59166f38bc8ac8713fc28183ed1f9525e64bc8216ac832fd42378bceac7f0d145e8563d9b06416458c557daafa2f946208bd117ee2e246b0c3451ac141168229536818f031c02150459c1e11948228678a08f411c5f0563b8f520c0c3d7563987460eec5bb4f1997be40e45e54075802e01d214ac2951e3101d69128e37003201d4a6b5637853a58dc04c50459c1e14e4232807b00fa4112835c80920d558de1208204ac6b2ef47288b8aac670864102560d813a205cb065631813a205ab17c1d5202d58b65f18f11177158ae4049629853a1eaab13c15d012d589661f8c2b2b8e30e2b11cfd1203649dc36488b51d321eac17f8d82a1ef43dcac1c24707220e641ed9582ac4320341248756ac3f29545e7561d94aa2fd2b0dc32709fd58660488bb2880b2714202561797ae11ec5e051bfa37e2a7ab0ac1d926a143ee87d8406881710b42055613854e1eaa822c681208a0074a23560d82a60574b06807eac2323749ab560f97f639a45f756078cf2581c3404fc99f9249643ce560da22e025ab05cc2d1c7e30222c1cf790b0557e660e95f900c158261c98391008609349df5607836255a2b02c8650235580e1298398a1ef005c87b8b6d073158062428bd0abff2f9c2428bd2abfb176c33c55fb97ce11d45fc55f997c211d45f955f784262ef2ae8c32b10ad56f600b8162a3cb383c37f44b7ab7a12dcae891e4abeb1af430655f386020bec16e5317894e4c5aae8c51b0f5e55dc62d84150d0606dcae855f18e4e292c5358827186157be15187ae943f2fcc50f8b9e9e3330f478c8c42aacb06dcab255ed977a2f4c4078b8a896f383c25b55ebaaee0a8caf4c7ab0f5e16d440b55e7882a1a0aaf2c6710f52182c40b55cbab92572c7885589803e16dcac455e3984a2efc5fd925f17195786344807eabbf2a2c684886b115a3102ae1c09f2b8557765db8f1117c1576e07c8b78abb30c2445e55d790d656b2271c4e309ca1c1aaeac2050131502e46d940aaba72f445dd92c917115746305801aab7b479425b95bd0ce256dc0db8e0f00423a9c00d55cf8d4e5082ae6c1b3035e033404b55cb862a101aae4c42d084e2eb2ae3c70b275946fe4db886d17ca2e8c61591bf17a1536618494d8ab8b1a9c60e55c3814212faae0c01b2b7f0064ac855b9aafe56e2ab2c09f035e3dc434151e5aaca12dc2ed853b0a421d64a99878f0f1247927c9cf93111d56f625b8e0f08ca007cac4d5890d05479661a957f1eea4792addc86b187d550eaa18a90ab732a344458c34ab1305fc0d78162aa932f3c5d08bf526522ee258ed549187912de58e84b708ca1ebc20a8680a7271e3c3c48816a03b407400b4b1da7262c7425b5573988230fcac48c2a963b1194ab995b7163a3a9c33c4b1d88ca2c72adbc3090f51567665e959d0cf156d600b8603274d56ce9d38a70ab63309c3ee8c30a9f70cfca7d55af902a360a95ec4e5257956b65f28c41039e2eeaad5c5cb0c8156a65f28bbb067e1022ad3cbe71886073c5de5183a3062adaad2c33f08461022ad1d5a1176e073c5f055a182362fa2acfc0a1096956767b8851b0135566e9f88baaab332f541d18bbeab2f151c7a5559587462f32ac1c0cb021555ee549886b277a2fdaa98cf932b15313e21b9050896f119425b8c4f2a6221d4a9b555d84460b72a98d57b1149313e62793932aba54c2973c78b25cd560600b8022aa635604a96869d08da30d4a988c37153a22baaaed393189e54dcac0846508da14843ac87910f0619e434e88632ab95606232957318ea564a627c4b708ca11b41848305092e12b425386792b02219443086e7188e1d64aca4c47988e2f441ce8bf6988f311c6275581ab06148434e87592a661d5c4319580ab2b21b461944b7a72612dcab29594963b2c74340559588ca55cc3ac95952b2e561458e86790d7a54cc3c787890f2a30d4431956cab2f1194340559588ca31d458e867f2b252c7600d8017163a14e2ac9c01b2b23005c538558d91ca215a25bc4b72acb2184a9b44b788ca1a0433c84b72ac955a60649568aacb119434086792b1a0274ac2869d08da14843ac95370f2a30dc4578a9f153a29345468c352aca0682ac7c09d01421b42ac6c09d2b0a11b425895370f121e5461a813d208206849f98f7929f512de04e95850b16162417d8305061202842c3885711721e3c25b95750da112de3ac88b9186612dc47a86ef10da0e6c1ca80cb021655a409d558ba0822232ac4ca551871561e5f38bbd17f22c145d255858a6e14ec00f8b1c8b0f161c2ea853aab0715d428c8536ab033dd43ac955d0f225602ab0c21905b954e6182952f854a0812a6ac4ad095e00629c9d5612a5e008423685210eb214e4232853700fa4de42ba8679036e535400c8b71054a12b482c95390f2a1e3cac188652725560e34e8f752b0330dc4578a9f149a1c9cabfd041186955f6a48886caaf710443405579974e287c5fd557786120c043d55561804214e4232807b2ac155d64778856aac35584ab9c1b7035e19eaab0c01d2ac1)) (q (ReplayFast.packedGroup 6 0x295c39e822906160c34af857078dca176c29c801f0a7616242c3846524b614843ac8edb0d061a24b83970502c6069438388d72c4b21acb12570388ca5c0ab83c6e50bb614e492d8edb0d121194341801f0a7616242c3970502c6027c0d287072a6e3f7cb4457058dca176c232925b1db61a2403f9703abde54dab80cbf7086e2eeab7fd04922755bf644795baadf731045f2968317ed5be64358c38adef56c461b56f5976e38bc5f956f38e1636fab77d5672b4259fc6ef960eaddb21acb335331a9020a8c7e682230662520416e530f8f1214ea959d4810835496e9878861266212dc98790012dda1b9433985db0a421d6434d8079030a062c29d87950f124acc20c925aab4710dc5f95331a61e2184b76930f0dca176c25b96ef2b1e14e429d869b00421e543c480792bca0abc99895a2ade3140c44184fcaddf5bb498786e50ce21a742ed8e0f2d8e14ecb1d8789186e5b14adc8a9caddb4c3c37285db2dd71e3c29d56e984264d8ab73cbd9172e30045e28f8f17d55b8e36386c9290a006a221c44317a14c3e9879536ad4f4824548530fad4e008400f86e50ce21a742ed84b70eb2316c644930f2c765b1c00d86c9036a06acb71944700f20b34164869b0b165a2429d878d2dcb2194aeb557d90e231022c5d44700f21d647ef87ef10ca140c29d80ed0b12162c3c9813304ae0e64abe56e3854601fc0c584c4ad4f383c372d6a710c21b92aa6c3df2a994ace46a8503256622faa98ca8d2a6230d2ad1c8632b455b1e35e86c100351b96372851b2d8e47842908c352afe3d3ab70c87529095b7e17f8390adbb21d427f56db98ba5b4ab6ccf570c815b5eb548c36adab55fc54f8a4d2da72edc8818b9eada3105c17b84fead9f0e6cb66cc03173e2edc01a8b84ad930cac28156c7ad4e1e0c372851b23c21e44290875910c65b0e7ba953b9c5254ea425c84b0e015ade17f83030ead2b365db8bf3183a2b345c256a78dca146c8f09536ad4b10dc75e56a381f20292b2fc4490536597ab50cbd108f62fdaacad595176d5a4614d96b705b9588e62695b387520eb45ca559d8592105aa96c29b082d51e62fe860b10ad47866bf93112c76006a880cbb9179e490c5c3505b864e5b1a372d52d2d42218482291e10dca44046bf96a12d4e12dcad994790d8e0064aab969110ea416c16b85370f2a089aaabc8d11f0551e6b5091e10dca1084b48869d2d9e30dcad888ab27332a7454696a4a3c31b94b509045096e21848f0959d28f25b0a8f0d101274e35fc8f086c714e24e6400c51e1a20235fc29087592aae56cc7ec8417054a0064303860b0d7a1d5c8f046e58dca411423296ca8dcb5a8482284b710c21b94b6686788dcb5b3c25b90451f9a14843ac86e52c465b24b5146e5ad9e12dc8228fcd2d421b949d396912d255b3eaab96a09947234465156cd8b9e51aab65c68108261ebab64c6c902c22c04ada56c784820c2ab62d5b111555b0e33c867d0b9e056403f55b3a20256cab60c043008a0e6c1d1839714fd5afe0af841e9f931e143c38fc8ac47406c25b96230aea155ab5ec6070c161d5ab5dd52f049e0062b5cc29f0409416e46088bf0d8e416c40956b784f20c2aafbd5f717495ad619e8bccad67026404d80972b5d5166a2c8bcea05723bc81556b197e211ec5e556af8556107ab56cbcd08f62fcab55cd092d532f346e98bf2ad4f383c43196a0ad4b562c61a56a39472008cae38a7c943f287c61956a18eb2411423293a72a6e4de4b4fc86b14f15a760af86c10cf554bea978018ad374de404d96898f5258ec40b5045a08a2184b445699868a2f32aa6d6630215478661b8c35186255348f056938132026c04b8074a417482c621568f84a60e42b43cba7177e5a1c5fd5689ad12411429b878f0f2a1e24b4d956f2d36411429b87890f2a1e3c2c4853900f611942c38e0f2d1212dc29087592d1e23b438481e12d265a64b4bc5832d2e5a549f9569387b25a72b47d69b208a14dc3c487950f1e162429c807b08ca161c7079689096e3bdcb49968f2d3b0e4c8a88680ad37218c8225671ace22a2ab4ccbe9188630bc61e8bd50e161ed41a291f6ad2f160c5f38c2d18762e945de8bd32bfe08cc3ee8c71073e3b0ab4ac1cf17722ed45c78b75175208cc3ee83ab090a3b0c6385693986a482c5f081cf2b922ee455acbb5171e2eb455a8ba89def58ec9888ef6a4172fa46178c3d174e2fec9058bd4ad1f220c1ef91fcad134114b4796892d231e2429b568f90c241129f9d3f317555a365ce8bf1160a2ed2b45c7b516915a2625b9045200214843ac85390a6e01ec03e878f0f2a496c46a8863118222fca8e86c9256613fc28183f103c9496e4319689185a2e945de870b24b55a267ac967ead0f1ed45644f5d97b22f745ef8f5d17c540064699000ad0b33cc71f56839a9a377c75156818fba3a8a7c7c2331f1d59fe44795c9175659f67178bd6acf75724b278baaacf3041c9df511fa1da447c45556779d8231c2b3ac84d0a0959ce5b693bf072d59c66848be118e22f32b37cbe3039e2ee2b36c0cb008529ce67b8a72a27744ec5f4566b97be11d45f85663836a598ab34c47b17ad599ea9e8c40accb57e461b5663835a19eab07d60f1d4639a45ee53118b6a4c42b30c29d2cbf0c9416e4d41808601146a0530f8b6a4c3ab2ec6a717b9447e88f8bf4acb7) (ReplayFast.packedGroup 6 0x22242af881b2e8e308422195e72a55110e5d18bf718562d9c5738bd12d42110c119833d11ba4d0429887e7136a26ec6be8a451dd247b2bbfc69d2e8e599a998d33117c91156ba4845505464ecc53c8fcd222e579c20e815f1931463e7a2918f186553a683294e914f1579e25484a72b7216d43f995e70f595df6a7b95b8adfb317c310930b0db9463e8c78866990f30fc3858b6716562b9cb7e870b15ca26ac9b191f3134a0dac2948343190d5de69bc8fcd0b5e5202998d5d126615bf6ba28c5d2df95dce23e92eaacef26ac5724e7780d6249c50c8e76aa8b1f9c2a5873a9cef317c3108e76a31f3d1461f8c2b0e162e8c3ce87592a8a463cb3b8be52ee630848de8b6715ce157c40d934b1b4e5de2bbdc3cd07215de63858c212ee22d9c5958ae7115622bc3f4975d15222a54bbbca4d148a5d7abb9cf4518562e8c3ce870b2a8a463cb33576f84520e428dec3cb0f8246f2b3bc4472cee5d5463984170b5e5dcc0af82a92692006ab3bd3492ba3125c24c95b8a31f18dc8c788ef17ca59dc36086bd2b721fd4ae856778c6e5d5c22c88ef0eb257c4ba983310fb61fcc3fa95b903b239745e896771d95551661f8bf72ede55148ef8be4aa8b2e8c61f8bf72eda1c2c2af881b0eb2463c61097712eee5d5403e85af0c6655143ed87f30fea22acadc8a9d02be2a34965554591ea5512bbbcb6716562b9c23688af153e2a745518ebf151a29141188cef00d6249c50c96eb0bc61f9c46e8bd12eeb12a425395b8add7317c31081c10db9463e31b97572eaa463c35e96eaaedf5dbc31997572ccd5dce9bc816114f15dbe61f976f2ccd5dc63df91bd2e895dbe34e918f0bed5db61e58c5d246117de5f284270e162d9c5958ae70eb2199c447968315222a2c2fb87e9149a5d1435d8c5f1336281c1a6834b0b42240479385291281463e228976d197a38e433c8a790b6a0aaca7b841d02be463abb6d533054632249d9841d14f219d49bc571382b25c4abb5c04f04e15da6a40946aaecf0d347935765815202ac26b514b802e452abb1c5e70e755d863e285af0c661a2c2f0575f8db61b6498589311426188429885c70e4d54aea3590052a555d768ec908caeb7284c3105545aa8a215c17b87acaeb3401464d57578f8e0c8cba7423184621fa49ec575588a251aaba9c63711de57c43e48aecabe301fc0ef95f0aea30a8c03f574f8f8e16bcba6c6850bc15d2e01f803d0e7d5d2664d948cae8f1f1434388e30c6e2294aeb86ff0306196433e8679034a16bc68d81e29da316bc2f0430b8eb21484768830a939b0b2c4e652eb99de4baaba2c5310f7e1c9aba1c8ef2e8307846fa573f889a2292b9ec1a52e7705e40f15739867a27ba874c7e721d15cde24a8416ae6b534c1c957338c6a01fab98c3bf07822dcab97cf2b2e5b30c460e90d110495cae360867cae533a145cf513da27a2b92a5fc427297d5c7e0828042abd31c4439d424d9a065c7c12695e8ae4f05fc34157258f663cf2b91cbaf07462f12b90c1570cf9188e4878a190c453cf64e38a9f080e22b41498f3cae3f080c681571d885a0cfc203571b87720f0c5ba46238ada15bc2e28622ae33070c646571797260eb45e05715a902537ab89d4812e231a043d2841cae1f22bc45594590fba5ac2b86c449059e105ab85c8f10a0d5b5e68496d6ad435a8462057098b764e9ab83cfed1c5d5c1633b851f013156d6ada8cbcae071b1c78a56f98a8e3022b76c4a9094e0062b75d577036e56e2b72c5b70a3e1ea43049688ad934de415582050b6a1eac1838816ad87379445656b98cfa19e40ac85ab00fd5a460b08cbd241a106434195330316174434d567182be00469068010abe354ccaeb55e188923f64b5c55df8dfe13dc380401180221062aebc7050b1a1c0a634cc69013556e600b918eaafb5234a99c6852bc153deabb93e98fea49b2987c49529ed496e24b96c8a08b1fa4498431f9262267418f4fc98b62006a62dc07d27d12ce620c841d06020aba41dc39f067a08cc59c46e595ca30d22c5c2d708d5161e0b08c72896f2a44b7a43238dca176c185930f096e0c2c92d83231fa254da215c01b02be1a0a191c30b0dca0c8c2ed853b0f1a1e1421587592dc910ae37283232e06326a191c30b24b61b942ed84b72e0a411400f851b0d0605fc8a8816300fe0694a9b8c5b19123f243ed82cd05921d642c3853b1db656ec2c4878d0e0e575c4798d2f09fa0e6cabe96f910da1ed45e88be511161214aef430b8646218418543238dca496c18584b718ca119437285db0a72496c18586830d1a007c3ac832302c6027c21596892a6510ae23286e50bb614e492d830b0d06007c346832302c6069404e868722a2326c01084b70eb254dc62d8c8910760b34b76858a8647119437285db0a72496c18586831936161c21584b708aa57bc0af95b90f321a5c306801b06465a42adcc4650dca176c1858c9b2bde14ec29087590f262194b61444396562d9c615844317450c2e92d84b72e0e0c2c8008eda86170c2c37285db0a765c1c3ca96eb0a72008400f85890b0e119492d84b71db61a0c344915102c6027c04e81a52d12095c383888311da30dc1cb8c352b6259c47c9430b8dca176cb8396eb0a72161c232842b24b612dc29087591db61a0c344815f00fe57bc34b860d00360a6c34b957f1eea30dcadc95b1184e))) (q (q (ReplayFast.packedGroup 6 0x1b049c49517277d2d165a28c33168a309c2219783168a30c45f98c8f176d2d16bc1975308861e5c7a28c2b18722fdc5a2978f192e5e42bc7c7dd0e165e3c5dd5791864651fc34585af26623b449d3857b0a3e29e25a2c4431e8a30e461587dd0e162fdcbc18bbb2ea62d1447c978518f21a3480a978f97ca0cfc8518ea2af0b110c615870b17ee5e0c5dd9753114a5e1cbc24b45888630e461587dd0f2e1e6402997530eb21a1c32c978f0f6631e43e6979117ca3a8c54f8aa1149a3afc7958b44af230564a4686bd0d8256e4154841caf1f5d4c3438c2b0e165e0c5dd84430f2e0c8cbbe96e52cb25834adc93772f0b2f9419f89a52f095e36bc28be2a02b056480a914c968b209430787590e161f741858b44af171c2c3ee8cdb1492292c66f8a6b0e763f0c412578997e20ed45da578799361f3434595eb2a555e1623a8423067e3cf2bc1c8652ea55e062d385ab0ab95dfe32c83e701d2077480b577d8c623b42bb0ca55183d53b612094ecaebb2a14143575785560812b40cc3b17f25a045f3575388863d14ab9574f8d0a18c437f5747889a125cb218418ae2714bcad5550baa1623f2b88c7c72661110e22196139e8a3102af3c2a3083944360db910caa6f4bac61954e9867e5092a6ed14d02b2531e1808418a8e70cfc4cd53b186561fd49d8539f936a0e0a975c7c526924bac45286811afe5b2cb1d84612b794bae3e285af29b91f463e8845f114929ee00d8a7aa37f520424b8502a22f0f8410e82868887110ca9b46adaa7a3a1a22ac33f1349110e22187931e8a301c61584551d0d161ea3f88a488ab161c3e2869d1e8a30ac385953d0d0e238c43286ad1c7222945dd84211a362fdc22a8be5067e11d44d28f3ca08b2f7419f8bb29c671a9c5ff46ab815a02a437045878b0e54da2b7c0ad014e151c2b745878d56110c3c987590cce3d145738b2b16ce30ac6038c3f0e163d0c2c38bbb1b4628a471f8c069b4714bc3858a4b151a3374ba291ef1ffa08344928929140a16844f78343120a15044b84587987e1e4c60385871b461c2c5f287590f26301c7a18a4b151a5d148e5968516ce2cac573975d115d161e61f8793180e161c6d1ca291c7d161e3ac8793180e1c2c7a1852f14962a3466e97450e4e0b0c3d996850b0d321e1f38b888b0f2d9c5958ae7115622bc3ed87e908da4baca74858717ed25ee1ad86449087472cbae483186660f84477845909fd1ab631a97568d573d146198f45187e30ac35586ad17762f9419f870b248a3c445f246ad9e8a1aac5f28c3f08861e4c6038c2b16ce2cac573869d0eb225ec61088431e8a1d642218ae716562d9c6158793180e30fc3558be512f6308434e86ad298e20c24bdc52f0e165dc471587c112f63d64822497b8a5e3aea418c3232a6620c2356cf450d5630fcb3384430f26301c2978c2b0e161a747ac821d065e01e415a835117ca1e4c603852f16ce2b9c12d87591c6638e49cf8bf728e64ef46778a790f7e24b40f5911712f61f6c10b8da31d451aae7a28c3f08861e4c6038c2b16ce2cac573869d0eb2321c5dd86ab18421ab4421c84110861f24b0990068d5b46fcabe46ab8a5e1c2c35586ad2ee23d648f78ffd124a24c43f495e714ae2a74177d3d905de22b2af3c52f13c546fe8df8bbb08861e4c603852f065e24dc2248bf723a73d647174c879e8a110c3c98c071856474c2218f450d3a321cb33479d8f921e72822c6ab0d5a4764bae8925208a22b249bc2a327660a8453c4831906201fc49b972114f138ce7198d4d2bce2fda8e5c7c12395584ea99870502f219f249bc9372692584c00c54c78042531ab09c7f52c255bf64778cf8abcf0f844778cf92a220dccaf380eaacc32f747888bb28543086415082dca73f0874197807900fa0f844778459273e5444b308373203a03aaa39c67d2cb2057400b94732c515bae0268570abcf076437a94732ae954461f681e10a0d50465ef8d4d17e14e7e47781d919f14cc62d79378a3db5a44a088016a37f16dc9a494f7085542a60ac8682990f1e74abe48318c6a5d3a3cec44f065e0a8c2fbc21d05b9110e7a2844321523d146198f45190e2f9461f84431062211442087b3174630ac5b38ae70f3a157c40d87590f92401c3e3816b0bee507c5fb91ed1842046c8df81bb0e16222cbb891bd15162a544938d09148a285436e8da70c4147b65f2941f17ee2e8c615953303be4d4432c8b89237e2eec216939ea37f2f9422d8e5d0a0e140c5e8839b08da46fc81c45f7987e54f434e97530bee2fda643cf4518663d14221881b0f92401c3e3879d18562e8c61f91ed02d61ecc3858b6716562b9c2af8759190e30844459771237a2a445458a95124e3afc6848a45142a08c46d396fc990f30ac5d181590eb254cc99897131776084c61f8bf72eda5c048f48c86a6631144b8851ed82d61ecc3858b6716562b9c3ac869d2afa308435586ad11165dc48de8a91124e3afc1188c5e88873d142218c32a31f326c19895109ac72854b7544438f3a463c19197611e8a110c4728d1b10ca22949a48bbb19361a1c0df933088873d143ce918f2efe2e8c5fb844317ca358c774c8651775110e3ce8f45231e5dfc19197611112157c40d83fb10ca2eec77491ed1842110ca9581b7094e4d24adc51ed8d821af4bbe4ee99e8a463c3ce83232ec221945dd83fb2efe) (ReplayFast.packedGroup 6 0x30cabc9c643298b037c2724c77968a5fd4beb8c76a41f03f406b920e98ef5fd44328f45168a5fdc63b867d17ee2f94a628bd108de0d1409e8c2b0e162eec21189a5138e1022714ce2926215316a629792afef5fd46558b44afeb3d1441b8c39187e1ed45f28b45118e5fd463b867d2fe204f40d78bd129f256e42518bf6afeb30e461f87b517ca30ac3858cad11165f0c54897f12fdd5fce25184a52b7153e61a28427277a11bca7c57f1a95253fcbc9d793118d5fbe5e8834513495fb618987e11df15fae5d68ecd16f55f7ebef8be0afd318142dd57e797ea2f3c7c78ba0afcb32dc5c257e381ca025abf0cbf307522f32befc46f1799567e04f959eafbb12c446357db813e007c2d881630d0524262378cb685c3134426982e103222422beccba91c8e2ddabebc8cf11795f563858bb4afa71824302851f01355f4604f809d10255f3e46d935caf9b5f1cbe5d5330cf15f26a99940f0cf15776aee8c34af8f16d457b54a9a952231abe2c309094a511471b9357068a1c2c4cd577d91820c24bbe57c38b6a2c52be0d673020e4edabdfd7bd02724e2425893beaf7b06a40d98138af77222c44793e70f6a109c5fa524d802e006492657b987c2086c1b957b79b5630a2bdad791179d32b62d78cacaf67128c2529224af630cb427e57af834e0e4abd6cbe717a60d144cd57ab8bbe19e2bd4ce4717795e66bcc8c2aaf4f3e3c660943aaf4b12bcb488096ab7b06940bc95bcaf472a347c95797896612c4bcb579f8ba21a0abcbd7032b814c06339920c906f20dc7a28b4526023ddc61994f7200e05645805301968a4c047a28b45106e12b425795b92f2e5c0ab93c5b5204e5c9c63b5797968a3d1441b84ad095e56e44209349186520de7a28b45106e5e7cbcb926b1eed5e7e7a28b45106e5e7c7bb8c332f431f14abb579f968a5e5e6199795919651d250fc4a509465e5241bcf45168a20dc46c9797143e3ddc5a288d92f3b1ffc45f53a5868a10b49d257979e8a20dc5a284a5094656e446c9702a04f401c9a44a1f91861fc46194837968a20dc46b86bf1e8a51d461948379e8a30845f28c3f17ee109c615870b16562b9c40d8b450eb2223c5488a8b152a29347ab8dcd1d7e2914ba288370c82190c2978529133633d405e834b068a24045e88a152f2e287a41bc759187e1c2c5f28bf7084e30844478a91149a5d1454a8a451d7e37347ab8a8b16562b9c40d88370c82190c2978529133633d405e834b1202285450fc62126021a7436c4837906e210461f8be517ee109c4478a91136e5e74603879317463e3c5e884b3096256e48138a1eaf3b223cbcdca911eae3a02bcccf8f17a15e5e25984b12f2b5c0cadc43ff884e2a344e293bd080e1ecc1ff5793896256e2bc8c34513dd15be5ad856f169d36362558d8d28b55e363548cfc86ff1cfc1bf899aaf0f51cc5d7578597be38fc5ec5783896222fabbec4b324495d4e5468f931869584e0ef8704ac1b0fb4282553d895a419404c552bab922232a3ac7f1117947862db91e0a6f32fbc6a68bdca11322e4a3a8682a02b296c79587e127b20b8c4134b45818a584a2c6c58d027523e6844864e89cb035c641444383260732062cf4518663d14615844318722d145c4978317765d4c3ac90151842139463c87cd0d1a23e403687dd0e16031499d8be4a6231c2c988533b867e24de4cd8a1b1c8d031606e816b0f661c2c5b38b2b15ce199c0ac948d29be1a745e88e411d1a031451448f998722fdcbc78c790d1a5e32272c8f9064640547a28c2b088630e43ee870b2f062eecba98799126e139499d531199b6320c39344e5a6f216dc9bc85af09c923e680a84431e8a30e461597832ea61e5c47c8bf72f0a5e44bc749379e8a40541918c2b088630e43ee870b2f062eecba98799262224dc99dcbe52a7a42f2988c4431e8a30e461597832ea62fdcbc3978ea02b3d14615844318725e0c5dd8b452ea61e5c9888c7902d61f343e587b30d0e1f743858b8916ce2cac573875926762fdc47384612be2405434e9792a67703743858e410a621f7499d8a2914ae29ac9e78fb5104e0b8c18b89252a8a24c2988d7530d0e3d14615844318721f74385978317761e643cb83232efa5b94988960d2b7255dca958be5216642f454e869d18e219f4ac18bd0af1b325c80a44e5a622346ca35849909c9205e5fa978d1771139668d88a528d64ddc2728b712bd60064ada8041102d4dc6997863d0bfe1ea2768c2a327652d167a28b451865323e17f820304b12d167a28c2b088630e43ee870b2f062eec5b38b2b15ce1e643cb9753168a323c61087590cce54f476887b30f9631e40b5868d03b63cdc85e85490a962f940ac93712e2a033c5e88e41018a28a452b864f198a3ed2062c531067a1c2c85e8a4b19b60854641890d01fa03144b38e91029e37340cd95d7953e22c2768c4430f321e5cba98c8f2a7a30ac61c87dd00a61d6419195d70b1a42f45f2844d126e3b449bc946b0b6a574249bc44d19360cb4b728936abaf54f46158c390fba575c79b853d0b264cbc9bc979397ca42f685990bca6f34e9c9bc96e514f1575ea9e8c390fba30843458c9b1e6e14f42c9860f265e18f494085ff147e1eb485982a317c93b860788138902f0894143832709d2205ca958ee0aa2f058404d4c8f87da014c34388e703c219646fb95d70d7a)) (q (ReplayFast.packedGroup 6 0x2eac9f1d20927c535763da870b0f2a1d64a958a9115262a545268a451aba35b439397450a52405475f870b2e9637344d29045069a0cfc1a58b8f175a2cfc4808cf51ede5e3462f583597c62e845dc8bf53037084c1d88014af0f371cbd387b52a6a57c67158bd8aa6b1ed4385952b15222a2c5268e432f0d0c2e3cc830b0f2a368c3ac953530525ff479ec1a1085a0cfcc1b8c3d1e7a3012a9ad82927ff55fc61b95b1273f2954602953527fd47aec1a97fc86170c2cbfd858330361e646d1968711da1e6c32b974f2be20ad43ac81a1303a5ff48f58c3d17422f3c385839f04661214859939e86171e646d1879b2ff65a1cc0d81a111da195cba795f1056a1d64185981d97ce2bac5978b6b18762e9462195f730620cfc38590b310be266c52b8a9d13622924118954522d63b94846892511661aec498430b8f3206846d197fb2d0e0f64c0d97fd085a0cfc8f5870b133230c465c830b303947ae19f870b14aa1ed45d391eb1ba96076476879b0cae5d3caf88ba10e16217c4d289b1152246cc4498b870f660784b7287070c566072c1bc70b14aa1ed48fc8c0a88ab1c2c22a5835ad2e2e9c5ea8bbf073e2c82b43d8352b4e5ff452a9686b06b59bc61e58339c563012c18cc3b0fba310ab18c09f2c6160bec088c08b05b23b427f582b97ce310c6118b8b17f22ef4214d5fb085160a661d8c0918861f74c084455affa59fc5488a4d08aa4f0abd4d7a91715609e2ef87d8b04b3d4c60558238426037467153a58f6a4e92c10c70b0b95607e9778b8caf17310cafb978ab03b23b4c0e83252aee1412c0ec8ed0f364e4c59480750f5607641668506b0375fec6d1956eb0330cdc282581780325602c0ac5cd0c75604e2978c0ab02314bc76796f2b01f0c5c77c57b597c654d45c38bcf1f425ed4514580baf9e5f1400d8019002e29240118e4314c55ffe2d786850cf13ede7db888aaffb55ac5f44dc79846371c61d57b391aa230445e88072f65137e5d08bcf2f6a137abd3cc050a5e3d64bdd567791aa230445e84a3094a201c00b8019003649347158a62aa770d145e153a391aa37e2937c8a714aa3014aa38e869b47368c61687992a763774bfd8bdf176a10b419f87990f1e30042978791173a046c9e08b83215e44765da8bdf17e259dcb464da38f3254ec6ee8da30e162fa43c78c0b0f222e9c3ac8863301e2efa6d1cda30f321c2c3c78c0917ce1e443ac8863177a57dc19f980ca15f602cb3a4da38f321e3ca9d97fd0f221d643858da32ff642bc5ec959b300142be38587910f1e44745cb8beb2f0e42bc5d7511dab921d6479ec5470a5e1c2c0d0833f21663abc8fb89a514ae1eccb7988a91e793c8e1a2926e95b327a44f34a038a5e151c824870b223a2b6479189fb13f2280c5618bc3149634346848cdf1b92246459a976d13a24aac9d197fea23b2decbd38b769b471c2c3cc878f0f2201643ac866730222b1c5a38b9316162f642a3915b10c62eac6d189fb1452295c56c865128762de4078911d03c2196c09c58118e161e643c7886330225e1c5d78a8b1e216046c0a85832cea1c2c3c887590a5e60444cd9813143639445c7567591d21e3c3c8805907e2078432d81390e0e4e240d99674b02b602c38587910eb214bcc089813171e0cfc2e58e50b02714bc6878ad8b0232dd45b9980f867e084cc06c99b14923372c05c3d90f1e1e4402c81e10cb604e409d884b020a1a24076580983fe0112bfec7992a7637743c8878f2ffa6012c03cbeb1c66477ac02cbd92fea2f72bffc70b0462151cbff5609a9a65822c01c70b300314bc7b357ffae9650ec39d8b430fce3232bfec11b2ff7218c3cc57f990c6046a791c04b090a0eac79157f7986e3074bfac6a71d0d5fbe2979558aedf5dbc916553b8f323dd43c8878f0eb2300c29788632a75564634285a70cf14ede259957129e656428fac8072fe503561a2870b1332217c8fb8a5b0a6214a439d873d13a6152c11c8cc501aa317a889c4a52b81402e31a84589e970e7c5dd4c778cf2402c3414c6581f20eac1c347999e8a30cc3cc8c771e8a2d1440388092b72129463288cf118131967a28837187230fc3da8be518ee2d1440388092b72063c3ed8c2b0e162d9c573875911162a445498ebf134a405439d834b2ecd1e667a28c332fde2194bfb97ef1e8a31dc5a28809100e56e40c78bf718561c2c41b879904b62f9461c8b6716562b9c3ac8bbb067e3d2c64d82b5134a279c42f89ef133647dc5368c6513d226c44de8a57149214c45e88c47222633d48fa4f4b97ee2eec211833f1012201cadc818f0fb61c2c5b38b2b15ce1d6433e8679127a5fe40a981ad0b5e07ac9db807f17a2311c15a846f2fea483c7938f4b0e7614a42988a57120a35f48898928afef5fbc43297f6aff338e4b13867cafef3d1463b8b451012201cadc8bf718561c2c41b879917ca2eec19f97f70cfa24f409e81ad276e2f444d2846f138e5692bfbcf4517ee31dc5a297ef177630ac41b8c3917ca108c19f87b90fb61c2c3ac866718ca2f4462389a5252611bc89c89c713ba295cad28407241e037c4e982e0afeb0c4c11c84d127b2337c4ec4c659012201cadc84b318c95fbe7a28c7717ee30ac38588370f322f9461c8c3f0f6a4ef454897ef168a202440395b9096630ac75f87db0eb2219c1e7839104524f6263bcf4518ee) (q (ReplayFast.packedGroup 6 0x48847c7505f8062333c3ff8ddd1eea2344b8188c110c6047467084a50966160c9228f9299c3005c00d93eb2fd201ec2e8905e806300c467093f99846306cbb08c2499c300c46708bdf185230b4bdb87b515222a2c54a8f571b9a34245228863176a0cfc937cc2f15b6552c9fa864b2172425a670c03110c633845f39831177a1c2c6b0cc432a9e42f2670c03110c655bc18597fd19c230f45df87b50e160cfc9fa4ce1a4de03acbfe8a550d4e2ee45c3962d231a468c54840eb8cba014c76d93870b3500c601880eb103660e46708c2317ba30945f7870b1ac22ecc822913d934a2b926b0c3d307d62f249bc8b8099c333849fc83dd07e63582670c3d307d63582205c3b3227900c62058c1b184a1c2c0758bef18462f745ab8b1b15ae218c5d990452166269454e8a912c1e00c4876888b19de48c43f486bb19c14f56afc8ddf1f254de61a289ef136a39ea8d2c70b1a9a5a0c8ef8a910fce1fa435d8f57134a24d4320834b069a4c12205c0eb3072218c075840b17ce310caa78bf9177a1c2c73bd0ed109f42cc54e440b90c603ac427881b06164de48d288872cfe39dc5458d0919fe0684b0795f90cfa3b6c33c8e830fb638e409e85b5067e102c2ae82930b22211c3d5537997d22fec5df833f308a38ba8d2ce770cba1c2c8d28e83175539debfa980481d7218cbd3886301d6308cb308c1a82f71c2c4cc8cb90a5e1d7cb79951f0e4e1f6c9ea40eb861623ac43180eb17be30b46178bb52bba552c19f8333252a49fc54e8ed881d70c2c42788630cfa19e447581a1110e03ac0bd8be72f520cfcc10417b9f9606840bd8be9171a0cfc385893682f704f4475881b02f62b1c5a386a7269622bc455846d17c21f6c282900f0662549a0bdc1a111d65fe419f842d1e220ccc545850519fe11b420440eb834223ac32e983d01d62fa4605833f2e2503aec02813d02360cfc2168f1106662a2c6fe8cff08123ebc23697fb207a43da064c0c902f603aa427ce7711d660e44278c2326f21c2c54889a510c64112427ce7711d6316c40d830b10ee218c43c81a11db63a0c42795669d072b1c5a38be917ce2f5c353934b2cfe22ac0308a910fd211fc7ab8dcd23e644a4919484f91d6046c19f884f300d3586c1a8d611d05213e02992270b2e18b4427855d0522008411255678e1646968d28c4317f62e345df93f1867e3bc28d2d1a5067e610a8d2cbbd30762eb273bd3f10342218c40d830b1cee221c1cd95672bba0fcc8d25567b08e60bc9fcd56702365684b77870b27f259fc5638b4716162e4c3f387e90abe2a4454a86a726961d84bbb4e779cee60e2c25cbeb16f6612606e8f3a9cef06844318e77305e611e6119661a08a5984c22c70b248960bec228be917ae60143538fe3305d611619f98071fc61c2cc21d83f3083553c5fc925f171560fe922967eb00f601cbfa983daa9e3a1c604582fa4be2de29f8c86306164fc4bd3c39b07de0f641f897a6b0471c2c3b09822a7e3218c44397e70666577473bc1a118b6206cbfc8ac7168e2fa45f38b0b17ba4fc45c986a7300a1c2c3b091bd30064d2c32e97711cd200c45bc8be10fb61fa472395271a1a05ac51f8e76a34b2f7c6168c2f18362fc4b358b832822315c8d24e8398862fecc178bd49ac33a0c5e9954f171635845fc4e839d0660ec5658b4b2696370a741cac316862f0c9a58e82b00f302cb89c70b2e255fd6bfa9806b0771a9c8ef5835958e2d1cc1a583997be30b4617954b23be2fc2c1acbe917ce2f045eb9833a696375ac17cd4d0e160d1492257fb97aa5fd45e257e7af665f9c34d57b38bbe5ecabf3c18b030a141abd9c5d710b55e9e2c1811b1756566c7528b78aefb3f84098560baa9e582ab4acbb51c562ebab3bd833185134de5d08be318522ee45fa8d372fcd1e665c78fb117590c2e3cc88610615577608d8bdeab2f0cfc5db5535977e302c92e8ba6a7f3568408d9804a2173a4460e4da386323602185c30b2ff62ed48858c2d17be368c61487991e222a444d593f90f2a4d4c60053f9976a2e74b468b2127460e7c5e553539ea630b2885c30b2ff62ed41858c2f061630b45ef8da318521e640e787951ebb3d4c6004ac9873e0edc5bb4aaf955e4d0248ad3bf002e060226fc58317565a545df42e1841a0b82185d7fb122a160c1858da30f322b243ca84df17ce2e945e98bbd073e08cc61a97b317f234dc9a944df8f321e542c1875927f2137a6e3c70b27e9137e3858be324d2137c46a8e7895930c2c3cc8da30eb22b246048dc711a639e4c084ac986161e64bfd8da30eb22b24bd387b52a6a2f642978f5d2b2e1f6c8854ac99b465fec1858799122a160c5644e8f8e1638ac4d28e8f175d2b263859677134a2a44aee491586161e64bfd8da30eb24e8c48a900111a611b445e8d5d0f2a60bc5f38ba5177a2fe4bbe8ac9100e55fac17c7db0eb2313e93487b52f1a2e4c5eb8c4f17555e36ae487b50e1654ac7dd8a91149a3afc4d28d6d0e7a0cfc12e8b8ea4d31c2c5f18ba117722fd419f92689abb1f6cc1787db1aba1ed4a9a9787a8062f626aec70b17c630145dc96f3067e45b248ac7592f0e157c3ca8d5d17ce2cbc5b58c3b174a308c5de95f717f21c2c19f8b0507620c6421189ad134e35f46c0898b14b637244ed847308e209c467a8ad5122935763ca8759306a1ed46ae8b9317ae) (ReplayFast.packedGroup 6 0x310c5f493f117193dae8538b82994f03741d08ca69d6319747584f5d936a203a79ec65b1d1d3cbe32d83eb110d3c8e382973b0cf53a3e1f988869c03559c1d38b749a67108c19f8ce381ba0ecc89c4817ac76397c3d74455ab3e231a0bdc76119c500c60bd8c2d17ce00c4185845511da205c6998c090ebe60a4a8f8a029a6723b43858be72812195c61d88870eb60e6c1ec83e507de5eb45de981d174a269c86c481791da1c2c45e881710c64e8c3ed8c090b0634ca22ac17b185a1c2c5f38031061611546218e012d022a7485981a09c0330b447484df1812280c19f8d5d90c62ef2501c70b22d9137e4748657110e3c8c8924455823a05ee018845511da05ec18584df17be4f9cbfe88bd102e1f6cbc344df861600c422a8d3702f6137c6148a0317061ed4600852f034210b47328e509a6f23b432d83f1110d313e1a2842d0742486a501c8ed0616195c40b8887185e0f641f283ef07e25a5a26fc03108aa23b40bd830b09be0f64443865727464f1450144df8e1600c422a88ed02f60c2c26f93c5189e221c1f283f10b065ed4c1b9001117a128c27185ff3015313e385865b2f6a1ed443185831d1d137e385803108aa23b40bd830b0cae221c1cd83e507de0fc42c1881709be217c8f589b116122e8240bc8ed0cae221c1f883ef00aa400470897cf09464af427185970c56006c707445582f600c4185845517be4f9cbfe8bd711a622f43ed940317b2195c6278bdf2ffa234c443839b10c606849f98583086e4bbc1f98b7888ab05ec40b84551eba30a222ac81702f600c49e2845511a6280e79e93fe88ab05ec431845510c6357445e481782f600c418586571406205c6148bf10f6a109c9de8a91151626ac67f8d371e5e234c43181a1185e5a3419f966b00a610247b591329a6f1ed49de8a971232195c5e594f9012a04f45ce83f300a6221c7b5867c902f00c432b817b0e163804385803102f6205c69b4f6b8de650142cd4d37940600c432b817b0616221c1f983eb1a6e5a1c3ad88bd0fb65e32501ca0317e22e0c9f881a09e5f221c43183dd2d1924261a283a71211280e018865702f61c2c5018e01989e205e46988630342572419f89a51522562ca9587b30f6a205c61e4c4f82f600c4185888710c60f74b439269200222f43ad846d0fb6313a501c70b14060e6c385817b10c657242c189a513362a444d381a106ca03747e08b86940700c432b817b0616221c46988630b062694548952b0f6a30f45fa8b87179e4f4c5dc440b8a7a183c2c8417b80620c2c474840b0736280c1ec940907ca0fbc1f8858315a205ec5d5848197262de401a8bd882f71c2c701899b13de5bbc52489a713f228a452b8f2f2e8a3414598856f20ae33d40bd8481172e44bc5d74ad1976a2e745c180351801280e018840b0616280c1e983dd07be2b445d58b9316f200d45ec86572cc24492568c40b1406524c1ef83dd07a600c4ae48e01176a2e745c1833f006a4f0460085210cae2b42700c40b14060f4c1ef8031073623a41858e0103425984892905e9c03102c50180310cae0f4c1ef839b11d20c2c700905f157e2c0c59f8bad234a2efa700c8e920023774bcb4a038062102c1cd830b14062f7c5eb8bc10e16380432d83eb07e63c8c5d5858317265a945ec4e0197ae2f7c474830b16f238045ec86570c6e44943839001199e5c0c0d487ff2889380629785471ed63e845c98a2907d234347288baa9407102c1cd8a0317e22f2c23783451c0232dc5c183eb07e64472700c427136a26dc54689ef1eea377461797251119280e018840b1c021c2c474830b14060fac1f9858313de26d452b8f2302f65b9a791c8e90c6e37d437f812d280d280e385839b11d20c2c791912514065d82892c8e90c6e1c1c37f81852a66078c04f809d224a216c42c87c910313c8e4749001199e1ffc43181a1096a57242c181a90e0e18dc97797609c0300c4205830b11d2195c32d97610e160e6cb4c8a039e4641247978583068a0fa45e28b911c02280ab4cc39b11d240046ee846d2d323cbe38589ef136a295c65b817b1789102e01888e90616221c32b865b00ae102c5bc8bd91e5e2f5c43181a10df200d45c94f2f91d2221c32b8bd90a5e196c5bc8f2f034100d61db8034881700c418588e9110e102c32d865700ae218c0d0833f085a1be4bbb8b9d1706300429793c0aeef068419f870b2dde0374216833f1336286c54589a71ca2024439283688df30ccc147829103fe517c112850705b21be2bb0cb77068a5bba205c40b00613c8e6058b8d17aa151c791440b861623a4443865b0cae218c0d095c9067e5d845f8840b17055d8619f870b20be5bbc1d9916d17d55bbe3858b7d22db45b40bd505f867e417a93ccebf229210041039278acc323a48008ddd199e5c0c25884b319c1559e1ce83a116f5417eae4870b20be03746a48364a0bf2dec5be8ae51d7e05ea018c031023a00c4ab393a311aa218c2c188bd20be59849f3905d27e959860189567034210b4b3096839516223ab30c8d50342230423688bd274633fc6db813d0d061814be25567aace0474018556790c6559aafccef116f155be9228c6eaacf417c185956717be30a45f897b7176a2a4419f8ef126a626ac5c18c0101d65a32ab3c70b20be59fc5488f57149a60fca8f8be3175635b41ad8642aa3f0cfc0d04f8f868a))))) (q (q (q (ReplayFast.packedGroup 6 0x3022b68c3f10cba4592399c8610d3a5b44b77833f0e6624dc5c04733867e0d44475869d203a2dac5978b8b1d5e42cc42f899b0a8e28a44d88a1b18122da4b1a91630f1e03cc6418ecd26860edc368873317495bce7238b8caddf0cfc80e8aeb16d62cbc6218b8b2bfe2f4c1d092ecadb72e347468bd4ada31a7436386c92d4a28ec921935707b21284b3956a589465a66468979cad2f1974029879520d21b440da81ab1fa5213e427911ead0f005c00d801914c5438e1d98b769d0724fc74190e32d0321845f356558a8e3aba871c93f1d061a74871886128e72fe473b8c42a1c724fc741811ca0330b4c42b4e838d3a3a0c80e8bdd17ae4d1421b8be3168e2c2c9f3888f0eb62a445268f571ebf44a49884e8391120d4440d901d17ba2f5c7418bdd0d3a497c5bc84370d8e1b2446894450ffe22fc17d84b11ef22f041ce8e8717b21e3c7f1885317261ecc5474ce38f22214a530c5491d5d24fe0188c2b0e16298449f803117ca0c2c7af88e70d0e51cc50d90190cf230ccbff850f19c5406634392eb18653d7e19f8c2b187e10b44cd8a8b1ebe3f0461c4f5f9336286c4778a03180e5d04671ce47171129860188c2b0e1624fc530868700622f945fb8423067e30ac1858f5f187230cc80c8c41255e23343ed8809100e5954adc8c07211a338c5c4508d8cb2075c381501998720d44bc74f5f8d0e108c19f88e31406266c60389a70c6e14d437f8659171129860188c2b0e1629826bcc6590c6e4062530c03117ee00c461f803117ca0cfc4cd8a8b1a9924fe0188c2b0e1600c45f2830b1ebe24fa3e1c6331af10ad64448c3916562d9c57382b5211a249c03588b314c21fa43e18c5f01f64c427afcc2118562d9c573901d187e51cc5248a1b1ebe206c8598a57188a47ac87156759882599c9f8c7dd217947ae84891a522c6249a871cb2b16ce28a454e91eb19ea438c62f51a58f72085466d50e3a26e1f84620873d1e3608e45e84f5fa03a30fc19f8c3921c623946209667140642f47578735234924fe0188be5203a00c46158be506a224fc6038c21187e4fc47af8c38a7e3199c0188be5216a5e549f850e98ec243a2218d1d50861572ea5995caa69f0d449a7440391ce100a653c33d194d46d605491b4a81306dca04566b8ebe5bca7a3c3431e8d506640d9418acc3200446988bd0d7e1b0c45f81b716e21d5c6c183010f6255dc2e9942caa530e1407f80fd2a51082e3b0820a858f3244163536580524d9293dcd3924f5449e054912682eb32440ba56558ee26042b15ce052db5510669c94408df755a437d46f991de1be28f6c16123d9583e453960e955f0e745575609864e5d1aae5c3e72f814d3e19f95ca88072194201515b8a96456a54dd34f153556a63ad97ecab130f34b0450158eb64052ac1d6751a6d0c7e055831eaa7b125cb6854fd813a560a03ac01b00e946d601391b4a8130274a7e52578f4a495a9d8c8eb2811324e1558c9284cb0d44132524d80364932377c6ef276154de363972684631d8411854e5a9ca04d2a31c78528c521ce19f8872a5d72394975551f901254f2a15c6c52f9d445e1969116a8331cc4b7b5407ab1238e284ec63721394ffe1fd96fe9c03130470047d191ca1f42957c6bf255d311e1a88c46a6d3181c2ab536781425062979c1a526cd146e28d92f2a4670b6c9b44235924e249462f823511f947ae54e8a290d5212243278c4101fe3c6c5e851a59842407461f833f16ce2cac61c90b3145228fc52b8a9d133233d465c90e31882599c45587e92ebd438e47297032fe64a2215ac8e5056a326ca9b501d867e49147884d3387da438a655c6150db129e605480ab09b124fe8d291eb00620c2c3338c2b18422eec5fb90b5067e108c6998b8927e229e4655870b127d32ae06f913894f32eec1cd91e9188e2e8c029923314f204141c98395096612c45b8901d100e32aa53cca791c7216dc3468c9b0d0631dc63c80ed2fb658acade8fdca467245c12184b1296d449e0e086d7246538a6354894183821b6a11ac7e1046a1cf249fc66709cb30e4211833f18562d9c5958ae7188a139406b8365135a269c4d78d7d1972296c6e48d1713b633d432291151282336c3dc893f224d250610a8725202a449a272c42309ca26b44d389af1afa32e452d8dc91a2e276c9888cf5212244543dc8925126224fe3f08aab0e791396211833f06ca3da410a820d09ca24fc3db8e28927f108c4928927140a23f42a4894113ba445449f8a5d0e7e1cec55592bd8fbe317a49fc9e9127e192c35285a0928315246e68ebf128233d42d051eb806247ac01892bd27fe501676a8bf4a7ff37b476a8bb8a57b30ac5dd8c3f067e4af28d2c031234a47aa977c47d0fd222c28d2c03125de4694bca8667216a4fce9e08ded1e9942d65738b2b185630845dd8bf71882599c19f842308ea43b454f8a9d154637344d289c5148a3a4438887132b5233f40a6917b21694fc60188c32a5df00c48f5803125de2fdc9e0cd9317e14bbe977942b17694bbe6f6833f185630fc95ed8451e2149a638589a4a3d72f945eb8ded175546960188bf3176e37b4619403190c200c28b6cbb316ea2ea407c8e90a16f2e1caa390b6a25f59545e55125987a30bc6128f5f1815447642d90210c7140d681a8d75101d436686c876d0eca2e8286ccc050ece2e5a82fcbfb177e) (ReplayFast.packedGroup 6 0x2a2c684954108fa3242854c5b52152409a6b1d09f10c221a43568d630da2563c26281b1036a06dc819841f241a1a04235807b030e033485a4d6390c2427c0d0881b10d21ab48fa93f129e259d416f96ef186a32466138f752fee3074481d15b2cb60d041a18bf30d4e38bc5488a951eae373452290910c8234e482b8c911206358ab3ad225002e38dc5b693bf0036006453d839913ae283c9a58eb6a9e347d4a6b96ef186d4fc643486ad10c247d484f81a110364fc4a7896ef1eea59d46168bf917a62bac5978b6b2a9e11ec1ce833d25d959d6b5a9674addf53dc3e49007291a40cca6e56759eea596e4cd8a8b2de953c691280171c6e006c00c8df314f64d5c4eb8a0f30654fc6430909f034221a43568c2f29ae2fec6218bd5086e0cf41ce9139303e033c9fb94f11d62302c61b93f11c5553c60f3818329b94fde5fd8bd5073a0cf421b8c2f174e30dc54793f18f6653da8fac09d02be19f434185d12066316c34d841d031247b485ad0b50b76008415750b58b6e0aac04b509f8342218443486ad2aae2344b8190b50d3a1b2400b8e37003600640208abd213e412c74396870f1e19748e650b591a2555c4608ddd29aa12bcac950a5ac3e2f4a6dac65b2711285641687b70c3d1ab66da8c2b0e1636d450a8c4117ca03145dd966718561ab44328c3e8d5b456c6108b2b16ce2b9c52a86ad269622ac24488af0fd224c450990a5145228fc32592810e6a5dc431050a59a1a2a348488842943f0d148524a15942a36d40628bbb143e2f92835c8c123ea22f250fcc2b0e1642d45e884a11aa20f3450f839101e23114114922d10ca30e43858c2116ce2b9c61f87b520d6222c1a6834b15222a4c6e690150c9e1aa479350b5985621941a2870b20d6287e46c8a1f2e063ddcbf9979ca0d730fc9fb8c38943f236450f88c0942b36d4615870b14293c66148828d05f20962338c671193622748354a15818a36d45f28bf718422eec6158b2b16ce2b9c4328c3f084e34f46a686a50d522a4454a8f57134a291432090910c860d341a5852f0a5224044838a1518be2524ad486210dc207240e380e09b6b03140d044ef8d8e1b2446a84ef1b6a467a73bce8d1d66242269ecd4d15222a547ab8dcd134a291469c86410c86415c999834d069633f436d88fd0392250c070493f868a2b6474644e58f66214a15ac4b12d31031649f86ef18562f9415a84e50e161afc62080c518561afc62086c10d7a56e434e8d3d27e230e269ed0b3145238fc603832b1f7a1fd461944e58dde24fc15a86bf17ca30ac34e870b188239dc5fb42b58dde30ac38586ef18422f9419f8c2b127e1a7427290b5188242cc4f3899b1d5e28a454e8d1714923a4478c82b52cea30e215ac0f122c6152c40d9091056a1cd43b088b3174611b42428d3d17a142d63638f772fe63c644678db518653c6680e8c3e909f0f6ca7844e58dde30845f28bf7127e199c1a890b5203a30fc427869d268a3ddc272839b0762311c5d184b125e1213e7bb8c330e675e8493546ef927e1ccc42786ef0e162f7a377c6bf0d7a1b0434e965b10c21c2c71b8c2f185a10b43778c29039e3f045488a8b1b9a34243278f1901e23a4a377ce3711da1a741a88f6b06562e0c4088bcb07b212747ba86ef0a095a0e1f78fbeacb7218435f869d0e1630bc5f891df1859213e427965b10c230b2b2dd01d17bd57764cd9682aad71e44747484f927e1ccc35f86bd0d821a744278be9288a5774430944506a255ac5ec85471d5e160c1ec849d07260e4407882472ede1db45c9556b97ce0d44a39956aabbb2fa4333886117ae0b7c5a38ac7161657745ec85471c7e3abc8ad8a291b9a0d041a18d0d153e3c14457847f121e317c50689010b42148c4b855dd97ce55ac5eb8be705be2d1c5638de90f6631b45488a8b134a34241a08343115e11fc7939374909f218442752158cae4852427c33f127e1ccc35f86bd0d821a741a8884f11da407462189e7133627bc4f48a49153a38fc604865728e630ecc1888b32bfe0f6444387590f2a4694c0e54739ed61e3c32b8637004a4b3602a937e9ed723b469b81e107e2196cb68879100b24e2409d8139020a4efc076832b093a4b3237cc3ef0df200926a4cd490a69213e19f835128e6279c4cd89ef13d22a2c54e8e3f2a56596c3d98f6b1bd2213c3da8c3c9bd323a43c786371bd13dae5f590ed1815338e1948ce28e6724fc39988611ed5280650085709ed71c2c60d8bdf0d3a0d4461696ff2dde57747b590631e225a5c5488c011eae373432085610c955bbe36386c911aa5bbc71b56ff985a306c5ef8adb17e238bc54890631eae373432585e7212d5bde47583ef0666408c36881b71fe15bbe25188bf10123dd27c8c8591f22214a84fcdf314763a0e77892248e6724fc34e8733163e306c56d8bdf067e3a0c61790b3134a279c51f8a9d1522345c8b18861058e30b2741c6c70d9238dc74188d50946427c45f4e8397be1a745f88e831cee30ba741d6ef17bd1cce49f8e832dee1cccb7f972790c25c96bfe8be6adff5bdc3998861203a60c46b056f78d921b1cb77944511aa128c45f880917c15bbe80e811cacab128c6da47338d3a1ccc5ee965517d25bbc5bc96d130095bbe723924314362f046848dc907b201846d9864eacab1b1c36496a528891cce430869d0e665b4419f901d2caa)) (q (ReplayFast.packedGroup 6 0xcf4bec44efaff62c4c5d78c0b169e2b3c73244e591d62ef4aa7870b09de5b44604960b0a5e1d7c5149551218a292c19987910fb613943934361852a21a4356849507b20e441c9976900f601f43e393312a4e340ca8787912dee4b0207dc863052a21a4356836101f6235424d88c1117e1b1c40982df0606218460e957f11aa126c460869d0982309c0d0811d082e108444a8a91152a3d5c6e68a4522c6391c82b864f0c961b6c0c9854b1e1913be5e99243171503ee1b08f7510c255fc61393f901f64fd4ba0888b15222a2c5268d092e762efc61e835b1eb50d8614a88690d5a218472088d5093623041b08b0127f65ad434e84ef25de006c9df8f63002e3a1c92180412d0e28ec1f8865d0301390614a886110d21ab41fd93f901f6068485a8c2f15de2ccc5b78c3d224a1c2c3ad87b51c9a2c745ea833d27963902726cc3d0f6a30bc14a886110d21ab424a83d91b3a0e44bb480f100fa16bcaf28e4d174e09346ea9827149219e46e4869d0c9d42d643093f909820fec85a8375092a0f646ce976901e216f479a4e41971a03741d092431c8e390489c86a50d522884298843f087a405464650b5a16a2ed46148bcb067a1ed494a888b145228fc54e8a911eae49ba85ad61f14aa2ee45b18b2715c639969a590b51cd139366ce8495122e35040828e4d171a10847328e469e6b1a9c7488a291b9a34345468a41153e3ea469c888b111e591c36d8e6900c251bc98582f30c2103ee9fc829510d21ab46168bbd15d6310caa78b6b165e30ecc18926318123cd48529243171603ec5d293cb8f2a03aeb4b80ea81f703ec9e54f35988612541ec8d9d072203c41148b691e6a3ed2ba0c6431436342461b973b8d4e5b12b88cb8524862f32982cf57134a19041a4834726092b5662b8ad4adff0d2448256e5ab6222c2a92c2ab2dca54943f9801902be1074b888450addf039408180ccadcb1fd41549524a5df2c0400c94d525dd32b6656807e999b1f64c138cccabcb16dcaf287d9304e177471c8d7f209a1b42af2c5b71dee5b94b1d95e51db50a5643182949673114403f815916714aee3b292baad6b2c0498692ef1c6d0b9e17382f305e22aba7b1cb6d277e3d8c9ab5089a1121ec2b3ad20d055d596e7178c42acaf11dc18984d6abd31524af4420f923a2494027820f04e1578ea908136aa972e1caab88d12e064fec51d552988ee3c9aa8fc159083d52d65dc955711a25c0c8cf93fb8d9247ae25788c081f71d6c353870b1e6e15242a58a4d1eae373475f91a51dca47ac8b18e91046208b44948c5f01f624120e2c1c50db54d4e5258d0d23d5481e9038dd4a6930cf423d839d2a510a56430829492070c4c4134295920621a43568295176a2ef45dc8a55177e2edc5808361233e40fe25792ee960340fc0b08b00a5df057cb57809d0d924264bd251b7895a12bc6f950998b6e10aa81fc8090552547c2db87b086c31b1c98685b5100e31d43418c5b304e10543d6429592060a546118c2d17f22bac5978b6b023a60c461d870b1886553c3ad93451e6e15241b04c858e161d6c79b854b148229b454f933f25de4a2c49891b712490d863ad870b11562a7c5268f5723e626948d2909119090a5648188690d5a0fec1b093f911ee0a5481f954b17e230a492f8e2f0f6a4d4c5c18a9118023f8c84c503f94aa40fa14acc2f16662dbc5fd8c3d086e1ed43ad8895152229347ab82952f2635b21b0c903269221a435686c71db64e1c1b093fb067a2f0c25594b517e50d861b08c1b183e1c2caf1875b18de12ac96c8a9111821f6c3048ebf10ee21d42c8965686c310dc2f18e2f15222a545268f57135637348f98a450c82391c69c91630c8644a482b8e290a5214bc007890713ee25441b08b5b0a9a53143288b5102010d86af18361095652d46184361886e1ed43ad8fc11ada4c4454b8361123229e29a4c90326922b6c58f8b5b18362fc461484371c5e3d4c3da8e6715222a5406b80dd1eae26ac6e691f3148a19047148529298a003c4838b5113ee25440808651155a15329a4c90310d21ab49a48b0f16964fec5fa83430f6a1d6c4458a91149a3d5c8b19310a693578c25584370e1638bc5488a97149a3d5c6e691f3134a24643208e471a72458c32191292122415c294835506b6241453c8d6d12522e1c1e583df17422cf41c982472691578e3858e2f152229347ab89a50c860cf41ad8d6d179d550662d9826a9e312b4404926ca6934efc36491f4a13f0cf44d2503fa13e4d245658b4b26960184249819f207e29029f8c4c5241a327c06649c9872627241cc5349a13e456c5658b0f16964d2c0308e6905e642d46e0513d915e22ac23687db20c9449e19e913ca16b01843538e8722b61c2c19e92d1134a266c39a848b14822924baf509f8d4e38bc5488a8b152a3d5c6e691f31a12291469c912925de1b6489386da9ac744e45b78b331eae26ac648c641298a0d8a481c8610342427c6488d630bfa181c9f886030d3a206c43486ad1206409c9a481590f661a04819841908da465c6118c2d308238ac3858c090f1e1974b4b8591174a57dc29090b4a32f465c4454903986a3dd46138bf3183a38bc7438a8b1206342497753f18d3a30bc3858e872bc6302c32e878f2d2e16445d38521042642d63b08f669923218484f8d6310d21ab48548c37103630d45f981a11c5e) (q (ReplayFast.packedGroup 6 0x5544290978a85071e3c7f182832f8a216442d83031c9b48bc726577799325fd425e569d8f1e3f8c14197c50fea21629dcc6850b5e5a7464c93b909795a6e9d391e12d354b0e25e86c102be4b0cbbb97c8b0af55dcaf584bd2a661b04a465855886e0c641198aaeb0a730b46218bf917a62ef45d29831224a0cf41198360b0a32fec5ea8bbf171a613e21b8ca6b09b2f4c5de8b8b101e26d468697a8b08b611461b58479ca22e12c22d57f2b621e64c215207a40e2e9a3ccc8ad153a2a845468f2b111a587421b87991771610e6168c3b17f22ef49038ba49ab32fe45de8d5930830cf4851583d8c56153c7e495f4b07730b461d97a9143b1c2c6898a1cb0732f0c7468b7ab06f1b04bb0552fad220284bd38099043f54bc10f951faa3e162ac1aca3b2d0e38dc8cf93572296455607c80dd0742012c19e823322a9560eac186c11b691be647487910df23cf402b5833884260be4578ddf111960a660196a92ab62a7ac10cd87083d556e52697ee896f14bcaad84b6a2cf30bc6058bfb17aa2efc5d38437224a0cf48b357dbafb6196c37f581f8d3a1af436096871d0e38dac0ecbf128062faac08cc2d28063022c05ca3b22965a1c01a919eb00f0cd416482d3082d58468a58df32c2238dac02c2d904495feea9996b8aa5b3904a9657f7813a028418190d7083e105c14581590b155fd617d8858afdb2f545df881117195f6e382973d0cf95f3e65e82a505365ae404c57c59be64894a6b935714764f4c8cf4325864a46fabe0c8ed1a6e0fc40f0865b27120a163cd82850a09586e1f7961a9b6b0fc40f08db4af6f30bc6058c3d1c7e4e8472153c3a14a5c3c54f8a9d149a2a349e1833d134a1c2c5f88c6f18515ed61ee8d2516e20e4a9e5c9a716a128e6b628a9d151a28e282dc057214a30dc34b979d0eb2416ca40807f2a7a0cb47e4829104325a4a82dc07d0b4e4f2c03a8497054a416abd6c8ed03c2196c381579d9eea55fcbce8bb518020cf48fc579dab6255fc9cf577987e2078432d8134abbf5dbc342953329022a0424c849700ea3e7e23695eb2f861ecc3ed96c32f392a06a998ed11f9a5e8253eccbd1c725a4c15580fb2ede5da4bbc87d51f9a17643d987db0842111caef979d0cb6298c7458a4d13564f0c059c33d0165298e5c18a55170d291e65e86792cb25234bd0801919264ddc16b96c894735e3c5f94739948e29f453f8a63004628e45408a770eca1f742a3847b224e1ce47cf57a78b6e38e4a9992332bdd5e96b588a5528b15e86b4985b71c721a1429d8b1515f25f4c2ad579d985e500c605561dac3a2fc2bcbd5b111595e4ead888ad153a2a345f98c352f1f31b45db578d87be361abc3d30b09a55ddeaf582a3246610726acd5b11ab15dbe61693c52edd42965ea90a517950a5619e839d05295dbec148c2caec342640af96912d5e025a84cc09d013e4262b95c15f09524834a99972aaebf126c4605753813e47d29d4cbb5177e4ea45de41e5865612740f2574780f601e43ec4ef59dea22aaba0cadf16462d7c646573b977a2f4c19e8bbd17a62e2cb88c3a11d995b9604f809d02be025c21582af0ba24acab55c3292d4b091c1475411a82230b2b34d75315395106616870b28814fde9fb8c42a98f531c20e53f7a7ee535ab0fc4a727d1582e42d885105fa0cd2af2cbc317d62dec5ca8bad21270cf4849554b97162ef45d280351811543e604852f2aa152d65d4933116ed515eb558a8aa8831d7c66e53fb86520a3a9e5c2251e314cc67dc8e2ea5e32fbc6118bc917022ecc977c33d1de149be17f8305082d18f62cc85970baa18f21e3c385078e59a26a7cce716e2353a86ccb6d296d42d686c8c29173a1dfc600426f8d0609bc33e4821ab6242d454f8ebf104145b66138bb71862481c5cf5145894e4bc2892c39d074a2e3a410c821184d395e1ce8e56a16b5ab4b72500d894e12a403a4f5b85ae089a79ac2d9044d3b0e17e828e9ccb129c2548b6d0729393620b8e4185b611aa409c2db199913be2ee853a89cb010c022839483cb141427f818303c90d8676188ac852b46c444740fb90c60a5407d88eb103621a4356836109365a94b8188c1296a4fec71b869d1ec63a1c92196872da2552a1b0c361184e0d8414a80fb10c221a435683fb102630742728c3710361a9c74384ef2da25c44726481390d21ab414a80fb06c2390440997f717fd390624a83d907260e44b688d870022107c906958f1e0d204e43486ad052a12541ec839301e20dd41b084c107f6204c61b8e911e6a28a4686909090274bec1b0c8690d5a0a5407d881b10c20d8480690b5034213044098b1b184a308c5e48b9b28ae1c2c19e82130ec20e7c4f78999130e26d452b8cb91eb5204e43486ad052a03ec40d886106c2403485a81a107f613943858e650e160684475881b0d4e3a1c27796d10f1e204c3ed927f0662549c03d844b1c8251aa85ac86111d60ccc3c883ef2dee5f9c854948d0cfa01f403c87c90892057ca7b885b0a0e2db431c90df03c9403658f8b5b18362ed46178c2d17960cf494a89b5145228fc54e8e91217239a47fc806106f240327adc231079609a41c19545091a0c7a732cba717aa084c3b0839f067a54d475296d11719393659f8b03177e2ea48b68a291b9a343454694409c8311b48a280610052037459b934a902739a454f8f57134a) (ReplayFast.packedGroup 6 0x3ec47683fb10c6218414186572d064ec4ba782850932125c03a862b09c61bfc38388872a660784aa84285a9020044b4884df082e057c0ac86970fa65782141c21f049a218c0d080fb0506016414295830dca42a4abe87c909be53dc24c98348dcb2e7c56496cc89bf1ce4bb4428587f6087c126886310c20a0ca878e0301f6429458e979d2bbe0a1424c8a7c8507087c12688630342218407d86f9214a0cf4141846d09320a147ba8c37134a1e62142d5df148d0a0e07d821f10c2218c37c976f07de093447680112d22057c0ac97c10506520403f832d30590a0e342873920b619e2126c0fb11da12541ec8d9d07220a0c12686bd0d8259ca126c3d9092a03ec4768e3d049a078432c974f29021402141c2ff05f2107c28281e11b0d09361ec849501f623b443180111c7a3f8469b81e10cb642bc142813a843f218c43080fb043e23a412686bd0d82137c37286570f1e18dc443937f2eee0a0c1fa812d242a4c04a9942838f1e5ddcb4e82828dcb137c07d824d0d821af434e821f07f6218c0d088610dca607c701950f27ee60a49f494f708da1ecc803982f08425372372c4df01f6093436086bd0d3a087c474886310c21e446ac80572f8a0ca43728a032eee548c64c86350516338c16c87d694070ca43c8886310c25fdc806922f19c51b969f494f7055211b43d99007309a6144c19914c89bf03ec12686bd043e23a426f86570f1e18dc443949326fd137e07d824d0d7a1b0426f821f303e587c253886318061b941cd83df2d991b961c882291f3d137e2ac8a80849b087c43181a110c203ec12684df1406380c6018bf32ab61b92501cf6501f6087c26f8861049a23a443181a110d21e446ac8057140643dc2369851228a1a24a99832f216a1f6c42982d91c820b3c145841d02be548a8a2cd590f2223a433e815f2e7a12f4a918703065250d287bcd590f2223a443188610022057c0ac973d201a5f1431797db0e0e54cc43f832f05220b64810500d86525fdc4298ff32a5a1f5a501cd4b181230b419e8a029ecb03ec10f84df049a3dd44318f651c06403425bce03096e300a85ad5a31b7940364318861181257dcc0044df8f1e137a7cfce032fde292466f8c270a8e10027b2c0fb2e56087c47487910ab2356426f8a810c5e3d940b0973d1b0e1c1469286852a66090c29d832f2fa621627b2c67d0d0654cc1978dfc9c7b00446c3839295034efcbda424d843e0fec431886101f642a439c824d2afa0a8c3e495ef191253dc3d584650aba1f6c84e8a811ab2543c8b3961102be5d8471e841c9ab323a43c88f3c950342a4be2815f2ec25f2423682a30f92613420e87ab30a2108451cc7db1b79093643180fb2c3e5cac00d93bf16da157429c97b5072a42741ef980a843f068443080fb043e1a74126957f186a30dcb628a9d151a31b4b0e455987ba4512126c6c110c21af403a88630ab20aa412693b930ae326451c424d882e107c0ac86730cee3904b4d421f90c2218c0d0824d1eea087c852833d150230f45fd956f18852a068528f751ab22694bd28799953e5e5a10fc24d0d2e087c430886301f65cac3cc846d094e4034c1e984501f62184806862b0cae1e545408161082a3d94b498601048619e4b199532950319f43418e0f0c0216423ccc0fb10c25cac1268697043e0044b48879915013d9631586572bea119433a93bb0b212a064308c3710c630d4ad8957f22da58723ccc3dd21ee53f448b983d2d250936431886101f6093439c87992586615c1848a398fb20b6c58a9257298d1e6639c80112d220564a3597a71c82162cb6496928e7301f4342948c8b63014c2adc3f30301093607d821f0cae218443181a12e5609342ad846d201a18acb2c85b50d0a54cc58a95eb0fb633443d985b10f3230bc61e920717f516c63ca85910b32148402997f5185e30f43ad95c68ab703ec430972b043e218c00881591fc2156c2d896590b6a1a14a99946b1c8257ba2d8c075055249b420b90d72a5d093607d88612e56087c32b8863185a60c4126900d0c5659642da86852a662c54af58cd10f66610c3ca85910b321484029983a849b2184616983101f65cac10f886300223f842ad98430f6609341cc978d0721156e32b879507ba43dc44383932cb21bdc7588d86843f218443180fb2ede087c34e86bd0d825edc03a93c30ab255fc51c4559894e49b415490d71b520e641c883df1ee5087e430976f10c6068410f8697186e55fcad89793303a11b423d8c6d00225a448528a9102be37342ad83dd0ab20e4c29e8f648ab756c4abf90b52ab64e7c600455990c20f7487b89172d2616c42d2853b0a3d087e07d88612ede218c540821f0ab2156c7cf8e38843f575410f93b92586615c29d82a90fb20b6416d8af92a724ecc39c421fad2260dcbd08a471f9a41947cf90d7043d5756aea93b92586615c29d82a90fb20b6416d8af9276658daaead691306e5e8452382ab20ca54cc7cf90d72c652a0607d88612ede218cb958a470d1254cc1518f9f201a2a04b488e410b165e9caea4f9faa660a8c34486851f3e16d45408e410f5d55463ac95510f6657acabf5551aaa24ea2966c8ed0cae5a0c69b92cc864b18c43769481064a537403f55e1950a01fcaf0965f2d2660f403a585bafda2044c2cca631715554602a9551163a5fd6531978b9f72222aaa8cc2d1876)))) (q (q (ReplayFast.packedGroup 6 0x3cd4009516d98d221840188c89a2ce1264523c86323e922566348031112a126424b9167148e56ba44ac861006245b43c48a4718d23e643c5805910c632240af81591fc256bc5b881e7094e1d5c43d887d0a7a04ec44a92f0991300c44318c6922da291c7cc88610d0619f42e88c5b206616ec98b851d1e46280a523c0310f122184634920702be058420a8a471c725504644520780621e244308c690d0619f42e885b72a821a6cabb818923da025c523516d90c231a4018916710c65d4a8b3c4df16e233443a74f9986122052791c3050ead31a663488612d2200c43c18f23013e02843fc8283050a37c43a685550bf6026c12282031fb2107c0ac8f9911d65204bd588509f331e0cc038f9910c63902806d54f18462fe45e993cd0c953c8e01887831e46459c47588612d2200c43c1900d229a438c62d96e509be006c2a8832b0ff63e42791c0310f063c8c8b3ce172ce20062791c8612d2200c43c1900d229a438c791851d08561a0c3fd81590e9e1a6c17c85df0bae21528a6c045008e1d4a871c6790cfa057c26f851d008d4036b488f650fde401c58c81591a453c8e4308c5b00621e0c3a9874d0ff6435c157815f10c63356819841a98d300c463488612d22335462d8f23013e02848068fc9229a0a0c3c58789066e438cb78929907e25b728a6c0211c1e21847ec82452902175c87190b58aa646427e4c0312d663b6c633c55518cd3c8e791803110c255fc4318fc90f161e2482dcc35216a222a7e4d57f1c7a3dae29e90af186d3d261f78249064e0a22791ccd500622184b4897612a823d9400987891e4533566348031197a218466a809f01423d247e496b31ed619ec0ac905b0f1237c43ed8c37228b55fc87bcc1d2b9e30d282dc8610fa614dc82d878b21c63f6420b829f00fe17842ff85fb0ead438e61a957f0842111c44790b59f0258aa82dc2831fb252042f085ff20593dae0508605050a169c3008e730f1652049cb87569023553c5e98b8b10222ef266acc6910c232f401886790cfa057c7b595af20b65acc2dd88632d7601f41138cd50a7a30dcabf90af983a4f6c61a505baf9e5ae422484169ed719f40af8c6910c232f40188e39291a11247e68045008e2c6404c87532726291a671c58b2d7531a667180a1013e00c482d87890aa637c42ff8f6b10c25a44634802119aa383c8c84c699db631a27b5cce30062028404f905b0f1237c440187db050608a42a98cbd1f92026c7b58fd919aa10848578865186e30d4b568dbca15f30dc854cbb7179a2fcc61896ad173e0c64557505b99c6028404f803110c2218c00881591fc2079c82d900d18b640cc20b82af04060a0c3c5887b10fa016409d839109c5416e671809f002205640f388631fc22184b4880311e923f2433c809b0c020a1466a8f6b10f6138c02c9394a01b406cbac95409fcf44846014fc98142027c7e486789f3f302c5df8ba7006a2e327b5c2511ce612e41c886052a993d2665e88031c72419404d4ce380622184431969123ea3d243c48ce32a8240cc7b284172b5e38f4152934c99c700c47a4878900220564430886323ea5a4467195af1c7a5f3c2a88047082e162ca0b4f4990c2218c8fa801102b2079c0188f9f2a8240cc7a484172b5e0bfc18181411ed61d3a7cfc86110c647d4008815903ce5a440188ce30cf256bcbe784170b165aecb59851d1c7a343c7b5c87b10fa0164b47938909c53d96b4897610026006c00c804714f93d26b4880312ec2004c791c01b148d38f63a9874d060e2052687c78b1fcd338eb4880312ec238e4523878914fa011c59ad065100a006253ed4e32c79291e2ab963d100a0064b4392712449280e40a92e6912b30c4601852f1a1e3ab23ccc74f049e080cb5f94648ddf1d5cb1e82032d7d138eaf28b352d99137e3a990d70e99087e3c5855719aa087a142c6050c021d32141c74f0c121d4a10fc557008a1d4a018c0fb043e234c35f9001006212b425786ef049b087c08e88630342218407d86bf00620fec80084af11a622f466884ab095a494414286572e9e093431588070c0a1bfc38387d30d0654cc0b084152a421044b9e85b106760b741038223004214e42c8875905062fc45878b4b172a2f0c2488bf4850710dc271424d895e12b49df8017049a16c41414285843e047443181a110c203ec35f88d3117a1f6c0189001095611b492884df050a201c30285ff0cb655fc3e986790d061c1cc0e86852a66058420a8411037610dc29d97d318da2a5c48c94e709aa4fbc18695608ddf5c0c6ee86e5a9aa564a34bca6d2e51138eabf8f751e92225226fc4af095a5a1ca6a801b002e38dc91280230f6a500a142c4ab0d7e22f43ed84af0506201c30285ff2afe1f4c791981d302254ccb4a843718da2a4454b89ab12320c94341846d082a104414243259c02438a142c4d1061a0b741038b512a020daa141c4af095a11b48cf91b71ec64894c278a3a849b12bc256846d233e53548db8f630036005c71b922522966154011421f90d2068437788630342218407d821f11da0934141869d0d7a1b04142865728e6429403a8325259a21f4a9e842129021a1438481e130b50a160d08285092e38dc9ab96870a8e4b42142c8630342218414286f91ed6602c9f486e4850b23b4bb790a52f6e01d4be08a631022108420b961b05521b92141c21f049a) (ReplayFast.packedGroup 6 0x3814634d54b1bb229347ab96d30a5e391c5be48958cf217e49dd429b802200c444a878b0f121d6427088610342218c113829a912b00c427080110446218c01082270142027c4308283050a08a412282510cf212f47078fd90b621ce62108e052afe30d44458a91149a1ce22d8c62b2169088e01884e10022089c0508861044616c43e9832318ce5acc0b096910d061254302916c8b6300c414286790d061a140b0809b0aaa147c3a685ff0a76104669b88ed0cae1664b418054844700c4008886309c2089c11180310f121e2c3ac886103420a6eabf8c3511162a4452696d31fce14bc1098b968447138443080310022218c11385e30142027c14182850cf21a0c3429533027a058404d85090aaa147c3a685210fb617fc208829b067609540d08c352afe1f4c29d822311160b7432b859915222a4c54b8415292629347958393191203c421b8ce31e8e225214dc24b021e092c29081a10a76195c2cc85b10536568c63444118e9a1f6c290813d10c6108420881a12afe14ec32b85990536015412a8c3507be223c1c98a9115262a5c0788a4d1e563d1c6448ce3112b22546de4ce3987a3ec45d34895949a32247ab864708fe2252644d0672da5225623e802923e62c8c5af8c608e5b2934396835b13490a6e125805318d2223c5488f57308d089e2da88032f9900462708031044e1e0c64480110042385c00c815f04dd004601884e1044e32244748783112a453487197fb0d0a0044a4083310536006c24c8dff1f8d00462708031044e1e0c6448895229a5fec008829b08563dc428e909d19c50a6e3c1809d0536459c20b4ce3802200c4113878309c22184431874d09be1d4c3ed87fb02be10640d0846d095209546ac8c6919c661422e5c33d0b95338e6de88ad086e2a7c7ab984a802300c4113878309c2322444a90e3229a5fec430886311d21084169923310a61f6c3fd801b0856057c28e80110ea611b425482551ab261346de985099131fbcabe8a0385461f243d546ef8042007404e8499102a1bba39cd0a930265b4a2c5c1ff04021d3c7cc8416844f162c01084e110c21ce4018957f04de057cb5d8207044e1d643c48c3511162a445268fe6844f0084137815f0032093c15296bb10c6218471e91670f320bf420b8a0305ae23b469b822707de0a3c443858100ad280e01090310b7619e4341868902be338a2c5c4e110c21ce4018858b0fa61e2c431889504465acc64497fb00fa597c22495af02be5c545014c899912162a501c8952d661e2c431822310c21f4c341867d0a3a54cc501829b2be6106a644cc890062218c3c4878b00b21ce4270887510f621f4a298da31da23f84af1973c9da30044a6381a92b5d368e6d18ed100213226018878910c2218c21087392afe1e2c3ac8c889da30e44b47815f16d9368e7cc84a70352360a2c5c73909c221840188e3d10c6225402390e30a3a15443429533085602748b38da30fa6162c476965f29025274111458b89c22184a99829b0d12162c20b4c6998862f4c5fc847b3099162e018874f0fb6218c210858b1da231a41cc839107be4f92768c2fd2fee0a241f980569b470a6c43182f9049255fc3e982231c0a0b742108c89986a223c5488a4d1f025b4a634cc3519125164523cf5318051ce627080310e72291c3c4886118d255f443a887b28a606a400c96bb05b2004a644cda319122efa6d1cda3191322b454e91b92a9131a6bb08b34948f1ce415584e110c200c4434957d10c601e40d08a4708da459c254849902be10742108c9505ae1f6c10282451911291ebb08f6505b25aea39cc031148e1e243c5875909c2218439c957d10c618ec03c8c691da203b48289099100a5344bbc980a9da332f476880172466004a84cd0510fb620148cf92251be6006c8a5924d2316008a828cb190b6e2c52634d57d00f2218c430809d213260dc04b91ed035203bc43a865b0e0d291e270886100621ce463498370932291a634d1672d2245342db801b100a2c52523c03109c2218439c88632afa01e452382a310d2027484c9837012e47b423681b303523b4406780ef084232540d087db18d21d4c2ab8fd3191332246de8da3987a2fec5d387b520a1322661d8d4b174a2fe4afb833d073a368a634c1a110d208a46348dbd187a2fec5ea87b5268245bc6364c699a962fe419e839d2271291e52391671eca3904a354a47895260da44ac161148e32f2270c031112a1e0c63491f5003a008470b8c89013e1fe41418df10e9a09141288203295e016425e810f10c623ac42c84e709c2136c443841d2efa1982818c07b2061495e5f78bc926822eca903d329115947d601888950f0632243fc82850e9a1a0c2aa9516991322544308c6900621e0c6444f3598b61a6c157818b276539be2da91f4912b218473788950062218c79a92070f161e2482d52079db64e1c0188283048a42d482dd57f20b547d64018cd69f9318143008e729cdf22540508c69006239bc24a8fc90c0a0a148b6c60125cd3f2644a88611e6a1a0c0b08fc89e6b39b40184e6f806231a444a886110c6028404f84bd1cda3f240b08cbd18b640cc98b4e6da03616d4aa08678948f5e7c736489598d222545238499092e0062523c861006245b43c588951e6a00840188863148e5aec113807d18b639ba79ac03122da1e2c44a88610062218c52380192d76)) (q (ReplayFast.packedGroup 6 0xc419187890f1601643638d11095a2c04a4288811106218c3a444e39d3229c2191c01110261b1c018879909c6005c25683228f330064a6a880d0f31138e00888130d8e00c427188c91c9a2216256948489c719cc00888131cd6043c36380311c9a20342568b0101321d3445f851d0e9e0a6c431824900b2225444284e2912b3354340488582b23f8444a9235110939ae00888130d8e00c46d18e4d803645326d1c80d013215443a648138ce600440188af9166a204c65e801910ea366265ec673166a00c40088af9197a344600d8ce3a982360a65ec0110062202c04d8c671eaa3b6a59ac03100222be400e8161197a005c341880b0b6a169c7aa8f3495f312b48e4481390c61bbc00c80310022202c0878283048a37c473788131b3122164428130912b05647f081e70265204e02c887710f21d260c084e28ddf0044018914d0dca459c8e4801a8dcb202c2aa874c8ce70044018966111a61afc8008d99095a1b92152c2530ea1088e81890332e11004600886730d8200c4152878304465bdc0db815f013a4d0c37787ef2d5e4ba2377c03104460a94339809d00221b040af81b70f065bdc9a186ef10c60a7c430869d0e8a1e64262841f0fb6108410187530aae5b44bf68ef510211d1604e8dfe8ddf1e0c01082550e9e1fbc6ff46ed9c2e0062339c22300620a943c188eb00220a7c368829f0ce6006467146738ff60cac7068ff30dda46fa152c011054a06dc0af8031044606ac04e86730f16483443a887d303119ce00882a50ce62184360809f0d3a1bbc3a4853d0aae14746bf8c5b304e1ea43ed87448e93004415286c10dde06dc0af86732d5e00c443081b50d3a1d343ed8749012e033426280cf0842225477a8c25187a204c60548959876302461188138c8636c476447498b6e147c29d8d7e8ddf00441528223036e057c33996af006231cc36081b50d3a1bbc04b80cd098a5da406781870b5e03bc6bf96971c1e175c8c8853d1b951d167188c25187a3444605453b8bb614ea377c6730b6e00441528031044606dc6bf85510a3e176cbb4467380220a940db815f013a088c0188dff013a027c40a80210dde49543cc457785920aba152c2a510c2004401888130aee39bc00c45778062004411182a510c215dc33988130f121d643a28a7b1b06489400d80172d0e1f6c92680230c3a3eda3a2c86110261e2cb5e86030c16406cbe382550f622ca4666849507b2104cb6e4673853e1b422bbc03110c6218435e85770f161e24409805916da4efcc05930f1b6915de35e916709be2cd435e8da319c50a964308031054a13863c4878b10c6416a152c03100220a7c8b395af053636a439c84df0446218c15280212d76093c20f84170ce619dca4087d31eb60fbc1478577043d0a960188011053e459cad7829b1b52137c02386d10a32154428e8417006200441118d3711da218ca408449044a1f4c7a4974d0dd25b3c4434223802200c4111878310c20a7c15280211c2e0064360815f036e1314b578863206640c473542a5806200441118783053e218443182a50fde43f4501952702b213843608f648b172fe423d8bd289c3459c6d19464854b00c4008822328121e0c431829f10c2459c152914d002e0c8e14d8da8854b1e0c14f916700361b443fd829b0e7223a47268852853f181c305874c8447218411180110d3a00c443183230b161d643c5878910fa0a7c0af81b720f65abc270429f8062004411188630646162c3c4878b0eb2068434e80192d760a944098f5b082e5bb414f458b8b1602740af81b72d5e20543cc458ba2ce0064b5d82a51026547c2c543238062218c1118011112a1d643c587491d72204c768815f1e8e025c2db8d7f2a821ea4191874515f13b4600b801b1da13ae675c8749806222543c5875910c6088c00887491e46204e009880505521ec433b8813298d3c8e36096c7002e3b466f9919f1b0648948a580230fb649348c5474980221b0401888950f121e2c3ac886304461a74ad78ed10e92138443e84a7072113865db829f986a1384abf8c6d17f60a7cb544ed1912a00c43e9832304460044b5b8ed11b525c1420f4ed19f323c8a44ac895044600443688ed1112a00c4431801102be3d960db8f47229a16dc6bf903308313d1e0da81b727e13b4644a8eb98022563c0188223002256bc0af81b71bff59d420f48958062088c00886c109be459c67188951b47201415487b11b5216dc0234ce38d825b1c634c01722992256018822300221b048b395af053636a444a968f1d72580a44ac0110d3a138461a8fe52b151ce617e82f90e9d1386b6b8a8a85370bfc181874e8447218401880110c16181c3a687890f165af4050809f10c6088c7378251097a0a6a111c03110c60044303860b0e9a180c35e80a1013e088c80d8b152a821774ada8c67206d088e35e80a1013e1f4c1918c67206e56d462d9033055e4eca008c4e100620044111878311d21fe4317828510b2214416a97ca8b632efc5ea880f17190a7eabf8a9d2daa2a342978c6d17d50a6e11487391fb1089e09680548447004427085b1112a00c42d8878b0f1201643ac829b09c200441138861044655fc0d08863013e1a14a999481053e105c24a8db518d132265c38ba1006a30122d8c4e1053600c40088861044e088cabf81a110c6008414182851a6e091433c8e0f0b62) (q (ReplayFast.packedGroup 6 0x11c072945119991cce46796548ce3088c58086710d5a4f0433887330d3a1b1c364822316021ab43b18837189a12c46c99411152235146f68f571b9a2e0c5da86430c9e21bc6d483d12966033c07894a6989b4f0459ccd931bce2f2a3b1c8fb271e4ba4435876316c62c9c5718bf517c62f3cb20870b07520d1497647bd9a722f745f18be719fa190471486d927663e5c59c87bc8e67088c3998671188a088c5808671148721ac35646718446202458086c90d8e1a74338873314862fdc5f28c3f1a9a2a2c863945904a649c43a74a4384463a74404886b10de1d64ad9874f04a63132338c22316021b24363869d0ce223ec93b830522ce55dc74c87590f6614f44358bf717ca30fc32584271fda2232338cda31872088c5808be517ee3084404869d267a4e3c12987570ce214f45218ba310ca2eec5829375134d290e111825310121d5c29e874f09622c045f28c210d8e1a74a61922d0f1a2eec4fd89f913fe197c603855708460cfc6be8dc9148618742db85350c9a1b7cb038b8901e206eca72533d96022f9434e8bd1218e27644fc933d1746588429e922ca67b2c047748be4a45b39343c68ead180d3ba623790c31dd1431e6e48c8117a2192c237853d1d32588411490c71745368e111886b0eb2393443290768447088c6d1803111aa4d626d1cc331b46088c251922d24d61ffc91bc8d9065620dc7f988531cb613fc282948108b20b6c0c18468a45b368c70bcc3118a6309a6d1cc33044646c49944223aa021ffc1118031267a5a62111cda304461ab49169501106e21bc6c98da997e235141d483bf17062f2ca1a8b9c967333f4714893108722492111cc332a0212b49168da3106e1ffc36482231b5221bc435839b28e20ca470b9255021e014c86f931705220bfc1208b39082e01ec1b79236a45b30cc6d1916d90d631263ae87751801088ea8086c7044654043ff907710de312470bc24728f9368ea80869d245a21948b694731c2e368c6d48c330ffe4ee49d3853d209d4e9e3258a29151a3e4c4378bf907522f4a6d4c7ff095a05846d4841905ee114431988552466174c9d3516daa0245b4619952da15221aa111c01f095a05849358223298d48b6a80922d22db1e1c8b6550f868a3abaa80cc312a020c8c018886317c22fcc5db952d2a1e2e7aa96c319067e108c10983b11642360461a846d119252126edc9b71b9a0e0c6ed864aaa3f0c645d2551784920502a87c78b22d954069948c32a9fb219461a47558f1a1d523bdcc051f0e192a3b4c76918021dec61454e3813a02848b38fd0990f2f946438bf6a9ab236445e54c18c5a2152a4ecd932f1152361259466a7874f0c3415477895e231aa39c785106d51aea38886ca8b3094c07a543587b6014cb555417967e441459d540980a64dfa9fbc77717414fc63da8bb8a7df26a461653e9813e16d49f553e5988e31245dd4ed7ac723b5c5ba53c38c021474137502f87da40ba0b1c07b0b56025c0b153bb98762ee42168be2a5874b0c5ef53b98962094c72d8390a767171436c4e598f1a39629cfc5510a3d4e567a2874ea72701542ca535d89462024461503fa07e56e2530c71114c14a961148400a3ab475462b92a4a5d338dc974938f17954d361e88392a6533b5461847698ec61da46024c8797a25e644848c8717454c5e197821d05214c3e3078e7ea603436c5de52f1865e0a4416c8854a5d3379c5f852e7989221ba961cbb5085a30b294cc15d04dd49ce2528d82a4e3200493885b70aae3a645b882ff24ee21043d552718e923f7c1809276a4ab52444375251afc221ba91ac8c708aa459a916d077186547d646391f50962092ca3286010ea147d68b684b4a3db0cb427e827505b946fe61d8ba51d0a2fe28dcc80d239222f425188faa36323649ac51799afa2a347c99586a2db203472c515197d62f149398b96a1c758645ee50db97ce56945fc4c6798ce006a85acbd326822fe2794c1d51e5142a63ba8777172d426663b85bb04de01ec8a8505b918e06bc137868320b314743a65051813a231c0d7826f0d06008428e92e6a06f38147c9972f152511564058454a06b1fdc6674fe59fca29ac546978ea06712c4a424fe7856655727f2ce052e593f1e5fc8ba517ce436c5de4f8187622dca7b8c6c70d92006a14ac43705293d9621b8c6d067a0e748d84f5b949a35b223cc4791e4e48b27a4c77327593b0e86c90d71d853d1eacf84b516e245e279acbe717f2308c5e98b8b206a2ef26bac3851aea539a791d68d17bd3b463638d9887a71e0c1e94eb991aa1b249ae4e6d80620a7c7364e6b853e0a143414e4d900a3962688c8032f8533562ab84de997b092c1ee8b35a2623eca538cbab17ae2f049e98b78912b0a1428e84de91071e2c12583dd02821d4c6688fb290272f047468b788e9320143d8432380220c8c36484af2ce11bbe257874487a71fdca324323802200c43a4867306460dd425588130dde007c0b08b351b52106436394771ec62324a568b0107a6088a409c4ab09720944a558b3d0e9e220c45f46ef80221d2419184ab06ea00c43778cbd0d8e3d8ca56888329091bbe3a4832306ea004401886ef0d8e3d8c40694288e93004401888d509364944a4296e324ee1b1cadf4323802200c440986c706461e243cc8749002e12b4b704799804200642ab880d20b11d260088813021e) (ReplayFast.packedGroup 6 0x311c86184231afa0d945b38b2b1921430e1a289b513b63e2c861822917461d3ca438756992334346be8c909fbf16d466997c71fbe39f43a7473381721e646298733100e4c342da97c70f62510c00e93e89ceb033c7ee4d839fa2200493947639bce2f4a399c799049e02e46c18cad0e66128473a47338172093c3cc8d83195a1d8c8a884b30e65454646393371181360e1278d83189a45442528732a2a31e646c18c4d017239d673a91c0a1131f848a84e7591b259326c1c76318a61e6412780b91fa220046c188bd08da1294a0393ed035223ec73790fd0e9e155c11492e721122fe45e18bd7068a24ec94a8b7b136a0e0c1cd8e752b654226973886f24aa0e6c3638e75848a5f8c7ee4e6f90021e143c388410aae1eac74c8c75840609523b1c7990ec6201c05c85b5233622f23b1c7990ec602e41278c75195b3f4440084b31b051d8e3cc8763100202e463ad79523811d8e3b180b92fae093c62984b5117a226449e4c538f32093c05c8c53195a31d481f4cada11256e425792c128ed314e3cc824f0172471c7378c5298eb201c2da8c750d06316c0ac8cac9cdf0dd4255930d2ec23d8a629d1c70f3202e462988072a6e39d2629cc53095e126c12793571bce46da629d1c701725a443cc9761049e39bcb5a930d118e006c00c87f118a6008a844c807211222f28e3c0b90f325e541278e6f238142262da8c752e92227415187ac9cdf3f4440084af117a360c2da8e6f2f8e42223cccc330f323dda8dccd3303fe09627bbcd93184d1e6605c879914864ca27b8cbcf07462ee2670c929124a24147bb80fd22ed290e3fb94d48f3330cc6708a431ee249443cc824f2372364c2f1886b06ea2b6c58f8c1b17e250445ef97a31a8a2a445458a29147e3d5c71486411eea266c3ba8529069a0d2c007890713ee25442a681010ca146e69f98d9317e238dc6a284b31f8e2e0a889cd9318353dc63cc9251049e02e47a28f710fee02e446384b310d6366ca3190a89ee323ec6cc93b7118133863cc8c349993231c25991f518e9290e92883750f32093c05c92d90956230447d87fd1ee11e6612780b90f32233c8dc8a43186222f446084a519923382521d11301721e6440d8c45148646e6467975e8d4b152c35251aba35634e44138825255a289a8a8c23927b1444e12780b90f32233c4608d992225431e259957129e656023cccc3317e621bc1da87989f8f041c9a64f77926223f407e8aac8d4b1a943254f71ace23d8a774c80b2b81396612282829c4b38949fb8c389c4b1dcc3b78ba29b53346461c8da38eea301268cc76f0ee2301a671c52f180d093e127803101720c8c04e880d239222f425884a310ea48d2625c8972aed24e67568bea8f3321945db424f849e1e643568b0118651e6612780b90f321ffc46297dd18991e6612791c08d531aa495c424f849e027405c91c923722be440684a3096224e43cc8c3292734724182809d0142538c07a92708f3321ac3ac92348d8f0ea4625424f81721b1c127879923821ab23cccb011866093c8e047638172231a363c7ff198d138e9979502849f02e46b7935b049e50145fb424f901a02e48e48305013a2be41278301117a35bc363876312722f9461c879909c630ca666cfdd17451e6635286a905be2cac5b389351242317c050880d060a12c45e88ae7060211b404e809922ce1e643ac855f1cb22e8c18c83a5199a276c53584d725621b5c8e38caa999b0e9418c8b2b15ce34348488ccd13ba26244db82051212081cbb54ccda55632aebb28a27124e10942684939814202747a29166849f007c12787568ec71b1c05c91c909620c146b78763127214f474c8c32927347242588bd115f22f946b78c390c9628b451889ff123230cc9168ee917451d8e6f38ed5179d1b1e05c91c90962591461044e38f5620d444e9720849f14749f540b98d8e1b2405c8f7116da005c00c8047049e138c018424f8d921b1c05c8f77049e1cce6c98e368cef467c68c914a849f02e47b886c90d8e088e00b801919c502e611180b90cee00c412792771012094c43a874e8cef1ccc34e86c70d920b7c1118b01017200c4127969924ee235446487630cee2fd45e18345127214f43259295145124e626f8789106f3d4c5f54677806219c44048677179e2e84b208d4d068a0e946ed8a908cef109c0188671101219dc6a68a91152a2a5c7ab8dcd148a24643208ec90db214848a8860f1c4a46423dec03b1ed919de5e48b9b068a11bc33b80948ec72f745858b4717c62f5c3b1853d0c9628a46e68d0d151a290465587bc8ec72f8c26f878912722f62399c223017200c4338824f24ee232446a8b0117f22f9c5e98ba508de0e941279699006249dc4648c3b0ce2235458088631f8d19de1ff89da8ce31e2c726424f8062202436486c7060a0c048b38e990f621e24a0640b984462c0405c86ad0ce21ccc2518809246e470205cc2230ce21ccc260880905be1a748d8824f16562d9c6108c39187e19dc1ba90ef0a7a36ac5488a951eae373452286430c9a1b6436d80b90326044c30a8f6c8cef2cac16f869d17a219dc5148a3f0c9e3a3436c86db01fe18547868fa902e6450233bcb0117ca2f441a29294849f088c404824f04a64e52127c2230ce246c439988090d921b1c435886f0eb20e6c26f8e4d05361d3c83990610f561ec412785b70cee))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f43ed87590f1655fc5f994bf173d1bc60f980b900620c8cb308be088ab02e40f980312cc24bea0f9c0b90d7e11540f98807255e564479a88bc83e731640f980b90d7e115479f906b117a23045fb88090fe256e425784b3113a2f945e88997187d07ce62c80b9119a2c045f28c3f11b6235c22a86bf03e65fc46568e6f0fb656e40c78c2b17ee109c61c8b6715ce311438587b52b5255ec4468cb914b62a446b6873b134a07c4bb342df874e2e220f9c0b911ae31644668b01187e236c16f86bf03e656e45f28bd117ee03145dd8997118e476c91d93ed035226d44848c87171219f44668c3f11b62fdc3788d4d026a2a440679140932f063c2138c390fb63114c0780d5985630e45b38b2b15ce31143da80d485bf316405c88cd16022f9446d8bf7187e235c61c8bd108aa11bc40091db13b602545d189b503e61afc7e8923b280e56e44848b8905be1d3c114824526822c64b778bba85bf316405c88cd187e235c61c878d1ea6301a0f9cc59017223345808be517a2236c5fb8c3f11ae30e422a86bf013a202446391db136a276c4fd8095174607cc1858c2b17a22f945fb80c512122eec5c48c871e8e01240298c4519c6301c2a3856c83e7316405c88cd16022f9446d8bf7187e235c61c8455068a11bc40491db13b602545d186bf118e0b7c2138b2b15ce538cabb87590f1a338c3d994f9111a2a445458a4d1eae33fc3978727080e07cc38681ef0c8e265c05d890a9603316422a8b01207d316622a80b90d7e360c97f84551b063b5405c86bf18b251d405c86bf26ba50ac7744c5988aa360c76a8c5901721afc9c7824f117a1fc47744c5981721afc79f947518b12c963e48b2510a531666148c59179d227644e80b89b0711546c180b90d7e201cac888cd1e6b235cbe14d838172236c46b84550d7e360c7378ed517ea431c774886f076a0f045dc8fc7170d3ba600d98168cef4efc5b686769cdf2024bee4cad9fa212c46564d838172235c46d8d119daa2f3c6f38bf492af183c63d44559866255c22a9703265111564ab845501725704127942b24a1058e05c86bf003600640b14ccd9bce2f32664d4911ae5314e25588c092af02e446b932892732e541e18b7a918b1eec445489d8d0e24f2117c319045e44fc26b445581721afc22a88c5113a30ca462c4b11181227605c86bf1daa30c446292509123203445e46fbab922eaa364c86f1865115661980b911ae470405c88db0d7e2034bee925118650ffe0ea960c849f1b247bd41b98ffe5e0a0abd5f9175502e61ff8323049e02e401881571fa2200445e88d5113a40d422a923b03721e243a7867d18b6550473e87aa88ab32b42da901b2f5634420dcc3ff017200c40ab8801117a0c8c7e894070372155c43a874c83730c8c0188ed111aa11520abc3ff00621bec3c48323113a055c75c80b90372230425988bd0fee2fcc0d7846d2aca4e1c9e1859523221d4c0298863045254c479a8583136a06849a090aa8df70ffc01880b9037222f43fb889d02ae230425987db179a0c8c62983451d722fcc0d7846d278654c44da81a1073a0e0c11489390ea506e637d88b7037222741ff88d102ae0c8c01880b91db64e1c448895698cf3f8409a4891813e319c84c889104dd319e3c48551197a46424abc3ff11a202e444e93871db606e40ab8eb9013e0c8c018895704de04f45f9957f186a2f84a7c8bcc92af1e242a888770b2106e637d88b707fe23440dc889d0fb60ffc0ab8eb9064600c45f989572a6229acabf8c670ea6218c1258fe51869319eabf87590f1640dc8df4acd8f1632f24abc3ff02ae3ae43ed889d2afe2fcc01880b90e964f0c8dd81ad072e0f7c1ee8fe52a9506e61ff88d1113a1bec5e688b702ae3ae404f8323006202e44ab8c5317e62b3409e93c30d0619f4a9889b504de16ac1a2846f0d361d4c0c28229037203c41c54acdaafe2f34a7c8c3492af227437d87db07fe23440ab8eb9064624e63ac957f2a6229acb9646fb87fe055c05c88c70966027c018905120b5055e0ab83ff0062093c05c8d992b81055e49c83ff0062093c45b815706771e246f8415787fe00c4127889d01723b6c63388d1270e0c8c49c88d5096a22dc37d8e7302ae058c306809b0b4e19d434d818910c60334078838f020a1d443c5917912ae2b320b1c01704de058c9f541578fa60c8c33e867902c6026c2d3815700fe332443184630675332619180310f16332219dc33b1fcd058e00b81630b751bee1ff8323113a23446298031049e02e476d8c672afe24e446a84b5116e11b42ab93c30c0231dc4318ccd027a22741ff8323006202e469d80590df60684a7d954a999b0e6c1ef83dd2d99314e5f18be71ea62f6249cc3ff0062093c05c8ee9118d227643083fe8f3327a43284733951a27147c993008cff091499a440597de24e45fa43ff81721e64629873318421ab47e88801117a0ffc2da901b2f8e3f7c3d897ab187239f43ab853d0aa6301c3ec85b50f620a4c2368be52fae219444e8bf71d5a2eec33f89fb067e108c09e840487ff1e6462980b90e661ab47e8940708da200445e8be5049e56e46568d83036606a45e88bf7068a430c61f88fb07fe39bc4da8d4d0e9e1d344848a910452155c5c48f571f16190c1cd83a5019e3332861cd83195a3f44a03846d10022f94bca8c3910ca2eec5e8834517ee) (ReplayFast.packedGroup 6 0x14f42ba857b0aba147401080d50bbe10ac348940b1fbd10ae010842f0856114c349442f8eb20c2c349845d0c86140450d88cf1a1241bca2390472aa503560d9812900fa0274a9087590bc21ecc43287d318e60ab43d887db0c86286c7ab8cdf1522222c9f740c7836604a43ca87930eb203c406a80c70a66164c3078631085d03560d98129036a1e543c9875901e200842b980d50b26183c217d32f0bae598c102c5a510d6305491c8f0927ad03564328021036a06cca9080f108ca383cb3180d50842351a06ac75910ca3f7c10d8021031e13f413f88c7083208143ed886b187e2f945889001085e03522d2cc211daa307a2b9c6310b26383c38044e784f2049c02984e7013e15cc01091e28ae7049c1f684e703aa405c13c810700a60dc61b88f1889cf09e409383ed00a615cc80b903f10c616949df90690a9e18247c5801d020a219412c828f066613ec2738eb991863f922d2c127207e09e41f68053064e34cc147821b048e3ae22b9c279024e0fb402980e501d204947bd80c70ae6165c2a793bf021e0c9cb524573818e14cc22c807f065a416a13cc12707da014c3c690c704f24efc2a9903f0b3203942ff8d9b021d09e63c683ed00a650bc09381030366075404b90170aa203a42cc85970baa04a622c97b100fd049e1f6805304f21e34a178127013e42648618458824f014c1f682790f1a431c2d281270252196432e93bf0aa615cc22c913f20d60dca89fc4590f1a431c9df85531c36043c00f88650a72141c2ca862d11e115ce13c878d00a615cc7f350c784920c9c14750c38206025c2a8950ca133049c13c878d07da014ca17812906e641449df81030366025c27e855120d709cc3a94fe78aa6161631285948ae7049c13c85a50f1a0fb4029942f0252196432e85330ae617742ed80431b06041406588650b0a0dcc82893bf05061d3413987f92e151616232878d0842111c7f3828f049212fc28288f1299e16127f3c0f106661a046a345a584f21e3409386590cba03c41f680b90b4a0dcc699842108ba0ccc6a3d00118763b5461f45a58cba09e43c683ed00a650bc32c8d47084211747f3832704e616927f3c0b90f1a03c414782491fce12940da94c91fa230d4800c88f152237348008ed5182a48e46105001982648e460f4fe7a95637c26a3c2790f1a0fb4029942f025241442d282730a0e13f445b84a51be11696a3393bf02064d7c04b42799fce0fb432e8659024e04a413c8d47119e16946228373040e02e40788deb10d630e460a8c2b184235b49d092389bd730b46c98c3e9a8f16941b9821d2f7202e42838501064e126c25284a1277e54844328693031a01fc3128deb1d4e201c2d493e10c19169646c8cf884f33f9c1f681290cba108422e84470b4a081c13c8d47066623646fd90df1a4e12945b84d47988a21acaaa8c39187e35b462e888e84f31d6413c87931c8a40022d2c459088e11747f3865d1a8e1d642c487930afe1694800c86b2aaa30fc5f28bd1200230e43da8c3ea0030d146e345a587da128408289172b96010c82697d30b49351e1f684591fce014c699828d064e136c27a8d47020e0414121967309ca153ca864d4784b200746a388c09fcf19747f3812907da014c199879321be34cc0ff905b08b2086c32e906b008621942998fe500a61e4c31990010b2941ae32e83ed00a604144328fe50f2618cc800821b0b2a17744328fe506662154147830704b1416e828828f09fa0e3c12c505181420274193828f16e213f281fc3ed00a6405c2cc859703b6175481bc4592a0a01fa800c3ed00a640041478d3303fe3ae481e8105048e4efc2a78f8a9d730964050809d1d71400643183331fcf21947f2cc451fbf21acab94f8b80863dee0878f478436090c1464f3588ca1774a23885b1bd53ae62ae801f021d37ae8e08c3294ef0fb4029878d285e3ae42a9855114ee360c6f594d69d730d440d08c4107da014c3c6942f0ea61d341258eb914ee360c26f87f91da33b5461e4eb987da014c00f950d08b20dcc10e827300fe076c09884fd0366043a736c1b3097d360e08181d51fb9358e7d9824b2261332e2ff860b0e0d32f61a881a0995b3c243274c87866a0bdc17d841698b30e941198ccb1d952c6636a906f24c52c064cb88870cce00c40088be910c2068465e8c4317aa10b458088ed11d22fec89d8c3d073a475463787b510e62a445458a9729f2035c06f89ab19fe24645a882e12e392c064cb8031034200445f48861188610b465e8bd51e222a447ab89ab01662e345808025187a1ed461b86411cce19c47369813019e58bca6b4b01988610b47888a91067e2fec1ce8d629343108c653499787d22efc1ee8bd507e62e3406e83ef17f6218414a8c4285c707b417182bd047a268418d489da0861bc66ef967e8d7f10dc18c932b09a1115621b847b1c5e2b9454b89ab136e24641b19327252d093e26083512cfd08be73d81f3936e2b920b1d2b1105a179c11740b982c607cc05c86bf11a600c476888912cc2115412795c082c707cc05c86bf11a600c476888912cc20c8c75c816288ab02e40f983230d7e00c4b30886108aa40044698891247611b4768903504de4f0c01087532a6208a412a89b510c63cf42c181a1179a559c1c14455817207cc35f80312cc240d461884550de202e40f980312cc21afc430903511a6)) (q (ReplayFast.packedGroup 6 0x126425281b7035e197432c81311cbe23c411280cf00fa01e4076801f289a165429e874b106a16ec341906f1b950816514864a8253014c1f690c7018e0ccca898d3316da0754094807905b20b2c16b91ed0a0e5ef40d9813101da5134102874b0af24bc2102c595107a413a094c053018e0ccc1f695131a660914112412587da038c6c140c787da014c063857b02521e34863942f04f201fc09283332a2634cc1b78b6d03aa04c407282050aa260221b7c6331fce1fe42ee8854824b15ec13c807f00a604a43c683ed218e0dbc0728d83002e3f9c2ed81250cb2154c2718865053e1d3433c87db1016200c53b906f2afe508461a436f8af609e403f812907da014c3c6942f024a1974215836f0aa24b1a215c533258d0dbe09483ed00a61e34a1781250cba4b1c092805302521e3432c84e3273d09e6094878d08b904a643281288257233c25285008253049432e857b0cb2031c1f68053025200a406790371fba06ec0ea812b09ba10ac19990df04f20dbc0668deb09ce059c6ce926f06e1139e319801f0b7a058435684e70d3a3b6c2ca855d2f021824bd5885489cf21ac3ae8b5b163e306c6178bdf09ce28fc51e8a8d1a12359c421806089cf1b6c60d442b824a197462284e707da04a406781250cba311432c80c71fba06ec215412b818e0fb409480cf1fba06ec092865d0cb204ac26ec7590f260354215c86b0b4a30e460a8c3f0f6a1a7c57e412b818e0fb409480cf1fba07542bd903700a6049432e812b043610ac1478333064e3114b4f842f8a6610bc00d442b818e0fb409480cf1fba07542bd903700a60114299842b16e210be2a7858488570114092865d0cb2031c1f68129019e3f740ea812b04e609e41b781bb0af640dc69784ff06e223c4183958f040a18cc42a851d0f661f1c2ef8679186641bc6f5888b152a291436d911286df049432c80c71aa20dc40508307060a049c46342798252033c0958273018e0fb47ee81d50af640dc092865d0cb2137427b8d2f06e2028418381271fe63ae2095c0c707da3f741b984f31a6504a6063805307da04a40dd813101ca049432e812b0a7a09e47f2857b07da0ccc3c990df040a34cc010980884f304a40dd81250cba031c6a8836f06661e4c13c436f988a56ec622886b25f230e2095c1290376049432e8659018e04ac05c8d51085609e41998c4506dd10ae3ac879306df16944358c150d3e372a13cc42f06e104ae32c865d025504a609286590cba031c094853d0afe15e413c83330256354446c8f7f06e104ae09596671b9504ae8898cb10c96364c3538c2e82530494349812b01ca15ec2ba81290142196432e80c707da014c2158573051e0dc469981ff1aa20dbc10288f11cb91a4e2bd85750252028409286590cba031c1f68053206e3f74215857300fa189414783711a661654697949b03fe13ac79a457b818e0fb407481db1fb915d6063805307da0754098809d024a196432e842b0ae634cc1b8836f093e3ca22b9c33304f309e462284e781723f7a1b8c3ed00a646e41474129824a196432e83ed00a604a40728017206e0c9c1b8842b8f26035413c4371802e049c14790d705fe0dc431988550bba16521b8c27909c602e4ab98e172f561eb2094c05307da04a4092865d06e210ac05c80d5040a01d4217c0c700a60fb4098832720a20dbc699442b824a196432e842b0f2609e2215c05307da04a409286590cba09e4102c3ed00a64c5c102807e86e3014c1f68129024a196432e812b206e0dc413c879304090dc632c81270cba014c05c80d5040a138cb4985330cf2175c2ca420587da014c199863321be16542998044824b031c1f68053026e37dc092902f019e06ec217820509ce0dc407d80d50855139e102842f018e40bc0ea805307da1e34863801b23990dc61b8842ba6fe165c31e85d5262e01fa1b8c7930f2a09e2102c0c700a60fb409b80e5040a40bc0ea842f025221940dd80cf024a37dc02385510a3a139c1b8879508550dc6063902f00a60fb409b80e5085e075409480470aa2006c749837089cf03ec06a867926c24dfa217c4e7040a014c06381251bee10bc07d80d50ae60cb403f86250b4e57f42cd457389ce031c0298df707da04dc07d80d501ca04941478d3303fe011410e854f2a1a01fa273c12500a61e342a985990c4a01fc22ec21d065a34ca217c3510342031c81781bb00a60fb409b80e5019e37dc215827907da014c199862d051e34cc2cc81ff0a9e011213cc5a5188a09e2215c7590f26169413cc86b182a190c34f8910840b2194029820520d2181c2fe87590f261e343ca85930a425892102c0c7205e07540298df7024d04a610d94ed0031049e36680b90da104961f680e903b6405a081d11700fd031e1f680c7020e040c074812510ca0814093862b0c624efc24e8128824f049c27380c710ca08143ca87930eb209e47ef940b09421b0cae542058206049407480c7020a09e4273879501aa1e4c3ac812701e20fb40298fdf040a128430789171a82572c09485330a9e164a081c27909ce1e5406a87930eb2049c07883ed0206405a063c27909ce1e5406a87930eb2049c07883ed00a6031c9c48103837607842d2886b182a1a7c74a923881ab02e45a240c789ce1e54a9087930eb209e409383ed00a6027c04e8103036607540da9017019e03a4094807d018e) (ReplayFast.packedGroup 6 0x364272811d0036006400b8023008e01049268fb71f8a4eb24abc0d9145e5a1c36a81270032005c00d84e50046011c02087db1eaa489445e88d51be629f431e87590f2a49348a5870b11164eb454985211e56255c2c94a7d81b202e400d8019002e2d5434f8a2f2d0e4efc5b6865d14763c5c92f8a7c81b328bcb438019002e006c272802329ae331471b87dd002e006400d84e5145e5a1c6628e3700461d6c06c4cc58f12453206cd4d70d4e22ac54f8ebf2bd21a9c00c8017003613940118a0f13ae00dc9df8b6d1156456c54f8a9d154229346e68f2b0c9e1c2c39e8cc514fe339c8cf91071e02469485989ef146603046928399072a23f48a5849507360f7c49282131be6137406c8a3a94fb29fc673919e8447006c1114a2f8032005c00d84e5004618748678a2f0172535c353928d23ad23761ec8d2a89cb13949ab80190036005c023804111ba5a1c7748a7d1be629ec866865d1476430ca6b80b921322d52866c0190036005c023804111ba5a1c3c791cca18703e49e68e90a1331a7c78b4c699f420cf456c48dd89ca4d5c00d8019002e275c01b852f18d21d643c187911c6e00c48a5870b16aa237484c8e2b1ece1904b8987bf03e2286c1a495c119be27946ee943b0d3a15142a0908f0cd1426600d8019002e4b5246ec0190036005c634878300622d5471b84e526ae1e448a58a7d25aa535c6f983a50e1614bc00d8019002e283c4eb803711ba38ac32097130fce1efc50d8a211eae0d246848cdf1972262c5488dd3287633bc35b8541041541ae75d93dc98d314bc272935718d238dc3858863233e0cf4ad54a7d94fa218c8cf80b916aa13949ab80190036005c023804120d65a1c77496d114f628ec34f9242a0d729f4431919f09ca4d5c1e98e3701722d545b6801b0032005c0208ce52296157c8aa8a3b1b6a29ec34f906a9a43218c8cf4a7d96da006c00c80170082339453e81a099cb1e446904a7da9ae29f40088b5519ca1ac4835d6870032006c00b80471d0e41ac71b505b8f0643f2672ca7d29ae00445aa84e526ae5b4497e8a3a94fb13949ab94d70036005c00c8a33090a452c1cf804710c248941098ce5134e3204836823314fa38da272c01b0032005c82d83d909c941ae5b687830ea5416e00c801b002e41ac82d8a3b1be64efc5b68ce7233e011c84c8a7d8f0629f284cd4d71c6e00c45aa86b101ba006400d8017008e01046e585472d0e3ba492f8a7a9dd3195c774506ba77e2db4673919f1be6416c51d83b30036006400b83d311a2363451992530239416e00d8019002e0f7c2724ee98f1e4862634c019003631a233bc86f1a3e19dc6f94d1f90d61d641cd801b0032005c0208b6d20b638dc76a876b1dd2347c51a505b8736006c00c801700822db482d8a352a261dbc011505b8036006400b9071075a467cac48a7e8cef006c00c801710de379c1df83b50cee29fa828c079054620d281fc547287e2a22800c18b0d313f965428a83050d3606508864099170ec418c821308f6374c19e8ec5153e36041158a4d1356269421984351dca0d9c3868c8a9fbf036c3214fada6ca22aa7c5d44f0ea53dee5ea8b8d17f639dc5f441e38dfe1c1c0c281e29edb23b432b96829e6b02e45e38bed182630443f88ab29e132d4c05c8b6e92932a34686888f1116190416281770b92249448689491e1203841ac928313dd3c2605e92948bdf002c05d866f0cda17bc2cf4eb98d4e1a7c5ea80b9178d3a4e8668aa29cbb222c62e91029c2f48047454e0d986e02e46084deb88423bd26c1cc430d42305a6a3d42d0f513506a3493be9a67180c1654cfb9a124f72658c5192509327e29e8c99a1fa30d25a2cd9f1a992c4620e8417035e326257ec46d082e29da488c557295e02844884a77a2764ffcb0b4a118a5e302249ecbc708f62fb2488c7f9299923c639c8e0c82472d9409148b1820e0744074813090e721ccb2792f49087483464f84188d9b222c44785c302e251ba356cfad2c2e22b2349c0f9247116ee3db8a108b4b3d5c2af8585b02619022bfd461183115ee10987730f6a48022bac789185e084c6b645739eae0444b7944e78a821514630426d867a29245298c81131e26c4052826d022a0d9a15eccdb104e299c15e825d12f113766be89ef1e020dac1a188fd086a249222ec69f18523a1c60287950cba014c22e8bcf1d0e301438581a1067a4b44ad584d38a7a442222ec69f07e6218c2698bb910c20e4c61d80f108b9134e4318bb907be1a7c36a886118762b346148e8708ba30140788fe30cba3f4c0d484eb03d11176385864f1452343454689ef0857190c1ac888e86df0a142dd42d789a2134c1879718859706d40934279921e27dc327864b1eda002c2a6404580a60fb486382790cb2011213cc5992f7a1544a5e404584f2014c1f690c7018e04945b681d5008a0cb469982d70a0d0116063805307da431c0928b6d09320ab40d981d50262033c0d781b7094a09e47f1824b02520dbc02281890aa21d3427185950fb619ec290906f08da33ec165436f819e06bc0db846d01da007c1b7874d0a7a219c41a842b20de326c49e442b986e493caaf436f8fb61d2c27185951c1e19ec837927d05950496147828d065a0892022cb6d024a0112165ca9d11623104acc886e84f304a402983ed218e031c27484eb051e34cc5b697bd0366))) (q (q (ReplayFast.packedGroup 6 0x47565d99243170147265d88bed181a497c5bf51c7895e12b400d51bb94de1b628dcc4192e1a05fc03f51b7867a5c427f0c8e92d8a218c01888af115644f423687db072649b408281070036025c2d98b1500f640c49c248439fc2210a8cfc2ab0839264e4c9888aa3372f2481c8bdca2f323bcb094ec3894a128c00d4219a96e027476141638432058cb19516fadf630fa8aac01b04aa5af28a8d4d10f52004c2d4801aa29b0b641104a8190022a0474c514b8142200c9e44fc58ba650b47e2513f836a4e2289dc499082d445e401880500354426a218301220f126400d409b813621aa139d107221213fc19382730e9e0a0c40a51098352570c8b351078a0e1404139936b0e9d43665c683af17a943365e790cb875e2e1a862c76f1825426647381d9282a1402814c78706660a2204cd4d32985025e04b80989b472a7c6e1409b9a32368a04cc09b0132006a7e2c7a10e993bde72a8bd518823bdc80f90291f8a302a77bce5517aa3bdc620502990de31027e2c3af2b32031c5c64f638fde1f1c42a8f618b9a1ea278bd16f27793bde6f38bfa9ddf1f1c31a88509d07520424c85029cef078432c902e9cab092c3c390c09c6f1e0c3d996d1186e1fbc87e87a910a21474a574cafade632bcb6d47fb8ff61fe400d4df78e0a1c0c31b86649be71ac460b4db191ce346c2804da78ff2236479f85650c065af4a4a8cd28a2b154c82741fb938e28dc5488409080e19a444981fb0a2a170c15d8f7c9abf1c2c5c296611705353e5ef8bf1179624245c14d2d9b2630b2695c773173134963b98ba49a43304c5dc8b87183e30ec34f81c91ddd347e31b8f7e99cf236c9ac4cc585920cda62cc02100fa1774a2340378cb2014c01b4b6da53a33cc9254b5597f602e45f6450b9202142c3224abd896212cca46801a950339f43d84a7f93ca2a2a53ec03b007a02945834a7b91560bcc4574a3b8f061e2c0e74a3587da357a519c01b0d864bfa517c6b121890f961f28a0f91da221a4ebcc05170e3f8c5d0495d966e2cec5b38fe3169d02ce29a80b317852456259801a91032fb45828b988e83567c45f860b11811c4e05084bc8cef14bc5be4673a5ae30f22f9c61d219d02c602980b08ab736c474044e597b22df473b8bc488f31a8487643e9a766190215ccda70fce17cc3a0422f90ba0d041a189051e3e24d43f4873c84470b5419c416385920a2a090c0172b72347c00b886f2b7103662d787cb0d164bac77b4047a172010678686da806f18dc3c9859880470ccc3c98fbc8037005c33b95b8802f006400b801b006e467c15c88890082452c09094d7008e37cc9df8037233e353c9ab847b0032005c00d84e5004649349469028808300dc8cf8121008e139400d8019002e01041f490d90f165a4a01bc12129ae011c6f98019002e006c2728023277e2db4117914b006e29fc94680d9073211b445640d994fe0ec40118319154a24641cc846d263d00de0238df3045e452c1d88019002e006c272802306320484a6b80d9141e00dc23d833d251a088c48a875908f22d54358929d263a237454f8aa1154a03fc6e68f2b1232058c3254479802e006400d84e501b229ec117812129ae19cc0e78a32845f2a049ab835101b229ec00c8017003601049df822314760fcc32d818084470cf409094d7008e37cc00d8019002e08bc96a4121808e37cc06c8a7b0036006400b81210cb628ec6908abd04450486023801b0032005c0908a350342006c00c801700824efc1a884790ab628ea23cc01b0032005c55e8df3044721847414121808e37cc00c801700364efc5b682231c6e048453f8f6319ce28cc8cf8209867e5222090c019002e006c2728023044638dc3b380471be60c6406c8a7b11a6283c4eb83a50466048407e80ff10c6467c23c934108da11dc45f88c10fb61a743cd8f270e26082462c479b9ec21d0223cc2330032005c00d84e500461d9c4dc898b04db084c1344121844638dc11980471be60e9400c8017003613940118767063202e45aa80d914f6234c50789d7024227a4328864f0d3a1acc13689b9136e3cac4ee88c1117a11b43ed84d7105a06ec8f8426d870e0e241a483472a51048611983a5131a26ec1348387071207c442e834908ee11e203ac95d13d2048432781bb0d3a514a023c0d914f6220403a82231c6e218c0238759233e006400b801b09ca008c02093bf0f363db48a58d2904264d5c6da839f046628ec1368d6d02391e6e00d8019002e38dc4318047233e139402093bf16da5a1c3cd85471bee34b451d93571f42255e514852f2439011e47680190036005c02380411a6e221c1f791cd301501d600c80170036139403a891590c24534b494075910221f403a48dda4961ac4865407589ca006c00c80170082218c4308075122a1e243c5980a910321ec06c8a7b0cae196c9df8b6d12ae237444049578036006400b94d7229a006400d801701b229ec32b968709ca008c71b803116aa1ac472a48818036006400b804116da218c111983507de049206cc0d91102088c71b488181b202e45aa869f145e5a1c36a84e50032006c00b804700824efc440863d0cba29f451d8df310c6467c9218d2914fd220606c80b916aa1a7c51796870daa049c9df801b0032005c38589570cba220451d8a7d1be65d7c5198d29127e4d5a4abca2f2d0e1c2c3ac89570e62) (ReplayFast.packedGroup 6 0xedc1d98b94a6c32eb41de8b8ea6bf391c5c5535d9c8e2dea790cb7b1e422eb29abc8071012006a41dcb7f181e2ff45d88bc710762e62700ce012ace2eb29a6cf57267b2e147238bb6a1df0c04877852d0e914cde93b88011e7e06dc09387411d4e181c739532d867e279a915c547245638fa995cb990d622e9a993d84916e53dce1c983911ee6007412b531f8d1e346a7cacf9500354c36237906c8fa301f403c86950fa14bfe5df8be917f62e9c1048c2ea51f2ebc5ec8b9717d60824600528997522e445bb8035178949ae9278bc6a4d30cc488e524f97fa2e645d8909316fd46e62428cb6a31f4a3c8c781b91229033606680968a6b2edc5f985351709463e93592c72511420e45f81b71179413600d81270ffe333a791cb7b172a00d45f54e13abe22f7a084cbe9067e2efa021c109008536e63588c0e9473160c4d592691e45275618382f910a51b2e46a80b48ac72304252801a891f0784477850683cb02740f2446983724ba2209c469171e0eec1d183b520ea41cc1cd8e1308262e642478b93023612845cd8563174a4bfc78d45638d3e46347888a91151637344f292391b7219b2247c413173211a45cd907520e60e6c24a869f091e4adc5d2841b1452158a20dca8d13da223c3368421027a106a247d07320ea12541cd8b8f07762dcc7098a39091e5a3c81e839100361fec12896c10a9f15547a2874c891f0e6c8398b8f07762dcc83a84951472153c24782ab173d123e83a9073092a104c7098469171e0eec5b9839b091e5b022a7c2a9173d123e5ce8b9904ae0e5c59e80f1020e2e9c3658de300362e5c316854f11ba1f6c30685b3173d104e2348b8f07762dcc83a9073073602e408d8b93092a28e423480b920e641d45c7811b1726125470990830826537c0ac848f209a2e7a247d007173d104e8418469173602e45d3907502362e4c3538e13084252042268ba5091e104c4468a8b152a3424522886b1cd21b7c3ac87db0c1e25bc2e986791afe51c409390a90c0e413a4b7c85509ea2142209c4130b5e2e7a209c7b3017219e43408d7f0da2182c20987ad173d123e5c783bb074611a45cd80b9174e41d408d8b93089a2e94a409083076a2cec57f848f153a2a34210888d0f662e7c2d796ca891f1a9c734806114f64c2c24789d512de023c0e585f5249e3ea2841d07508d202e408d8b9320e6384c841886910cd45462ef92332371420e472918ea09b3f348f096c09f134b5445f4a39820a0e4a2b1d083247111a65c79075073641cc1dd83a308d223bc46d8ba7039e2e4c2b18b7303c21f3c2249481089640f4a4d8391020a28e40b28b9f2a6659641c8801b21ae49b251cc41f04060bfc12b8dff2d82006ca6885550b52189c8a8860d0bba41323e7c4fd2b3a527c1c8446996e607845c784690ac6141428082d3293e0e442b1c4a1092a2e9c0e78b9288d32dcc0f0856310922e949808f89003618bc3e780f108d201f403c83310d32141c28280b9084248cc2368ba714722bb2234c849174a54cc5cc930d0a0210840c5888f08d22a446e6924b0c9e2e9c34e87fd25b14c3623684a116da2e9a424c8490d211f3e5b981e10ac62e3c5d287cf0a02141c23684a1092a0cc45d38b932a663c44a1c8b988f9f2e945b981e126023e2400d862f0ac6108491987cf08da128426d8ba7147255d23e7c18b16e607843e785049f132dcc2b181e1093e041c98685010a0a062c3e7c2d3263d158e0f09301171e1f3c2b1801b093e041c280850505a63e2432c80590262061c98fd49b08d13e260f093512949158e5d281e115762cec31792f50e0a2e5c34e86bd0d862e645d38563146e2a4454f866d0cd2223c445929d14f6170c0cd86108ac73d5c6e686410ac63fd23e7c1e126024c3400d862f0e0a180c3058f891b621f3c98f484988be21227c4cf89114a136ca3c531f8f522e7a986c1e1093e36c4347863520f61c12980c32b2a294ba66fc942b25d14bfe55987fd05960e4a97cccdd17b14bd60f086590e113e2e7c5874ca5db2a1c5e852eb91ce2292974c6c300353a4e74990eca0ff41fc35380b9177d270e07c83ab13863a32973c1b7024d039e0738096a58f1b0c96352d58c16049a19bc5010a0e0bec19b52c78d8a006a960c607036a006a3ccc79913cd2cd61258787166942ee01090baa4f31d7c93c52b99caa30da957c7f30fea006a956d40f1afd4a36727836715720dac1a18435248d13761d882130ec21c2c5258d7d1baa1cac72785c90a5213723efc75b0fbe5d8c41252858e1649f6387823c8e27027c389527397622eb45df8ba90d6250ca910cc2f17aa2e9c4d9c39f067a37544d98cb4a0db0d14910906ca4e311b4b61526f9b2630ba2d8ca91151626dc68488b30b6149363d586050f5d48ee3d587b10ba616e291bd8411ba548d645e88bf1f0648b60db801aa44b10dc9e8521d8c96194434f8b2ca433129c9964b1986321dcc134463d813e028425d41e980622c620c0c65d00a61e540c08fd3003e07a404f855d0c79423e38585290a6200b475f8fb50fba2a244d2974b115607d454e89ed0cda19a406185ed211d0af63ad91a50f720af2900cc051812295460051f5949a3d5c4d2897b92f633728f8ce81180947b620e8417035e12f28f1c7dd2631476e71486d90296282e2f28a0aa3af2eb45e1924316f53d7e5258d0d1ebd)) (q (ReplayFast.packedGroup 6 0x12e2399c015187a044426083f110c245a4602852f0e66218c69b8bb90f162e8402c839f0e8f2b8406790dc8e6730ec5938c1f0c8201063538a1b1a1a3d5c6848d67147e3ea47d38a7b0081005600a91a88de30cf4109899b279516c619e82132269005600a966118610c9632d83f11a6e07843c4878b26b250ac02c92e92711005619285b117ea005425092771861005660f85b117ea0c941f880b918261a7c4448111179e1b445148a3f0c961b6c29e81bb034200545d0878b0e9a20046184015867a0e7c10980150b562f8c210849b0a0116c62d88bcf0de20e6c1f983eb17421bdc5dc46f18b620c9405c9169111247c45a286f08b6316c432e91f110c63d5c37dcae5177116c619283df10c6221c5dc87891c5e367c8f843258172235446488d317ea30ec19286fb07be2cf425585b10e8e092c1c98759118e2e8443182cb1772180c717917d2d4d1bee1fd86f08def10dc19e8efe8de32f3c6098c3b183e1a7c0888b6315c61b445148a3f2472192c3548cfd0db61b6407880fd0a7a06ec30786f10c8214843bd8fd323211bc650d8f5713ca2a44334866d111e16fc0a5843922e11b4661d8b63164e2b8c367cd0d1292190a2d8cb3d0956094c1c9810729564efca75874c864b232461d88d517ea234c60f8be3034238bc54889ab1eae0cfc1a88b0517423a0432083250e3660fa2d5cda506c515d610991a909732b9421b901088c7116c27e436f836e459a192cc310172304c602888b15223d5c1b789ab0f2a1b54192888711aa2fd47238437170e014c17c820716a22f3c19ccacd08b90be6148828d15060be419c822300fa1ebca1684e2864b222c5488f5707e60c921b7c65d064b391c5c342fd8f2a30f49d48575174d0b768c4872e851742ec09242758ff61d42112d805044a01f488e42739c022ddc5d483b31785050675c8bc881d700c40a0827301d61f6ca8b827481d700c405c8acd01d60044430828a84eb1e2c05c8df10e9e1d341228551012e09d4360969684e700c43c582732a2e366c05c801100621e2c0a080eb05fa006c192886310c202e4735813d05b90c963c583f30cb63cf435e82851cd619e463b95690dee04d217ec14107e600c43c580b9013e0bf432d8d5903ae1b044318e3d278606b463342fd817200c413980eb0f16004443180b9186e29dc3a7874d045214f4b328a9f136e374492b42dd986e29dc60e8733153a0182139c0eb028200c405c801110c21f6c10f87fb04e60a2e61b96690d5909ce1f981071a75087e430821e81d700c43c581411a6e218405c815701d621840a08157043f30d45238c3082af00c43c58d3707e602e400888eb06665f9cb7b86790cfa3a746fe95bd003606bc51a414180621e2c43080b910c605040ab83ef11d60ccc74e815d1eda5bdcbf3867d0cf23f2c6fe8505035e006a0aec0250df219820abc86300621e2c05c801110c2055c02b815d07ba092c8ab8e1921760b44112415d976e05745f48b8d1886604c6278bd482bb30d45f98b8527a62f320abc86110c6055c0a080310f1602e4008815d0cae23a431b8887159a087c3ed86ad0de230d210fc74f04f621620aed3d53055055e05c801120bd05064318031017200444308141159a55fc5c28c350b062edc06e8bf3076621ca0a0c141003a218c01880b90022057410f83ef0f1623b47b68057159a055c148415d82ba23b410f415d864e0fbc0a080310f1602e40088861110e2b340ae8661112a10841398edb270e09d400d8553050609f42ca4275803e027c94c4273853e1b440db81ab0a0105763c5801f01723db40ae829f26d238f20aec32d2a663db400f878b08c619f4142815d19a9055ea2f82728283218461a886310c255fc3e980310f16055c1b780b9043e008417e828b028200443a68551186e0924b6382b304ea015c5db82dd05220c342318a7717e631b41928c572635118e19697ca85bb2edc2c1878b040e517c16e8bf311da09ca16ecc6d086e0c9477e42758172004443083ef04ea09ec2318a7705ba54cc33d813d14e253ec5db428b817200c40ab821f05fa0044431858310c255fc3c587db0972343c12487390aa2015c61b828f05160e6c1f7820714ee1ab454f8a9d135626dc54697eb2bda562c63686fa897300c43c5836f01720044b638815013e4faa17ec0310f1602e44418d9b013e027440a421f90c202e4018957f0f163dacabf874d0fb643dc61b415780622184abf88630f1602e400880971cb209143a7881505fa3e6404e85ab043e042c25c88950842055c1f784fd1f9609ba0abc58317e660acae48156843f00c43c58097048a1d3c3ed8e590172004410f810b1eda195c25c8b0114ee22b454f8a9d136e2a34af6952b14e116ae018878b012e396405c82450e9e205404e8f990fb62184abf886300221a742d5821f02163db425c8f7b2d5229dc54f85b1136e3734af6952b102516ae018878b1cb202e4122874f0d9e20521b7c0b90b560dba44acc372b8a4e64823436f912a41641b748958c0a2054bf4809d112922464608d9911224e7e257801a9cbb30f4c128c428eff1dfc2978e5c88ab0cf41d88454a72b0ec463784370af62a4272ec7b51cb938d671a8e2ea70b2e345fd8fb92cb54dd672386770c81443619882cd22194daeb0e8bf8a6cb06a4a295361b0b22e327c0d36116f63e045ba5361a6c2) (q (ReplayFast.packedGroup 6 0x2a747ab8a8d049e2f5c723864116f214bc5ec96d120234f9c445424d83723f545f281a11782404405c824d208f23549d184a1117e4d0c96a424d97ba2f6c34f8ac7168e2c2c5eb8e2f24be4d1471a8a9115162a545bc80d7149a3d5c6e691f313ca29143208e810c9619a436c852119062f6429e85110c1e35b4126878f0cba1642808c1b91faa2f945ee8bc117d206845638b4716161a9c030846d20222de41ef839301e23a445148dcd1a1a2a3478091290c8247bc7d49246a0231a9c0d093311c8e2f5c50d83d91b92443a14cc29903f9403698581ca9fab2f048428fe11faa40346dd8baaa01b092c1e794c31e8a44c27eacb7907b621ac6c987591ac62f7a7bdc0f1247106e65e08be710c221945f28bab1ef63f548388b92824306e455983d5094237e43fe8393036a0482722cab3207a52ec7224fd597c62f9c4308be510ca2eac7ea83b517ae536c7f0cd9317bd3f565f388611f3321bc5f24f7b97ce218476a8be49ed70d0c06b83669e7b2334470938f1dff4b1c460483f97ce21945d58861107e2f923a0cd6f0f0e34fc3a0836e9dfb260c11e4eb98ede2f3a18ac091062a5c72750c5610c81396646488be9c7b1c2c91541238246190a70fcc230c3a30ea11ad74b04690b5e1de82d6857b01a415e4e018eb64d4a6fec8a7201935d619e8d749b4b29549a54d9f9a72425a3efc70b0fbd036605c80d8813721a404d46bf87621afa658c0211961348619e920e8aeb20042ba4d0f868a46e266ac3b324492c0605c8b00991b20046f8474582b61d12633c75b2349315e3f7905282d31d6c844416190021ea20aac0b92159025e0aa809682b7056c04b40e381c6025a072c0e5012d03b60b08096816f02dc04b401f803e03b20b2c01f02c9007600e8168989f00740b2410b803a042a087c01d021d118e1f08462968b028404e81271cdd2ca646d938f25d1252660b869f1845060e082894882f3060c0bc919e95c704145c34a81982e2f4caf68b8b137603e43588ea08b17162c6214a71987604145dc8b87179e4bbc5fa401791aa595445e88c1100e129400b4a33819e03c409b49d798462fe40e48b8a929334845fa4917a25e59243278e3f01f22df2470d38f096628ca44ad2f71845220e4698815095e12b4519481591a6230445f8809258d1dee3bd87dd115a2a745508a8d1e5620543b3888b237d20564458ba48ef730b45e58bf11b7250ca399c76718f51bf64558a9f153a3d5c546888b2f511bee72682c88def06845dd46d1abfe57b2188d53325590a9e89b83111fa9006600c82a70e9119cea63801a8593006c4018df08197125495b8a87089a54f427f8501201e3314164807f1b3a245c0658097055e4bcc3e5975923c10b562ef850109fe061416a807e863f1b5434f831f2a8d15d657b8a8086730b14850410590c2218c5dc8011187604146028c290ebe1c2c297971323ea3d9c5488357111d0c7e05c8c12820b0044082824d002230a40888339179e15d40d042b98ec208cc4c389b514ae2a7413492e504620ae418f4575867a0d442af8b6315c6218461d870b13de26949fa8987153a28dc54887bf0f82223c7fe962d084224a4490804f09722e844eb8f6d11aa19cc60f44b984660e7c3b091c28673093422e8339034111761f888d509420e4446088bf207a182c86b433980220ce41a8824d07e2218461d8111187a1174ab68d9d01e2307c25c8e9088bb00441268339187a2e841f88861187630a45b18b2715c623b40f0845d2ffa12543e783910a0a1124a4f445d8d62084c3b0870b067e42cc996885f1336295c4f589b1149208c4aa2866d22d60f2cba2814719190ce612680111eda117460f424d802230a45fa91a9111215d41f98fe30da22f3c0d0824d086e1c2c6098339111e307c5488a8b11a626946848c3d067e5ff43588fe08da306840088c290e1646a48938bf48c230e9437b4575974246a45fa801118522d8c5938ae30ec2218c5dc84370762084cbb685748bff2cf425588d3118222fc36286c321ad15d64478a910b560fae4d591f326c60d0c924836a820b09346094015841230a2008c015020a551c60f80111a1a28fc50d8f57187a04445938863177246a46e48e91152234247d4806114f6359c71786db033e3c32082c0111eae041447688df1876218c37d8bf480230684082801111c200544769547183e0fc461e81110c82190c29080cf0a5e301432e878907d612e63688a2887d73a4432580f10a7a04d43a6859103aa17fc26f401197ea0d440828015187a1cc40888b63164e1904290852f180a19744308c3b11ee0fac60980112cde0fcc56680b100a62f3c37e950905290fae21b86b1264a223c23d847f08fa2a445458dcd1ace09e2082c3eb07be45a4602852f0c82218461d886317723d5c0828ae517e904161f583df10c62ee45718b63002a30f41ba9169180a14bc4308c3b0926307c5668ba10426196c4438759144232e466e885d186228944d88a1b1b92016481e81e115c204e406780f1020a53441b48e1f249603b421093bb1652537460944938d4e190450d8d0d1eae342451f8a91115e29ec30b888f092618421f5cbcf0e662fd425c839b07e60fac5d08bb9067a15d225cd1a9179e1ccc8b48c050a5e2fd400a8c3d0972196c60f8ebb1bad12e65e7873317ea218c4438bb90f160cf41ce8ba10426) (ReplayFast.packedGroup 6 0x34ec0d9801b0ff60becb5587550afa21528b8c853204220628b0c88922e20eb48b08b9ea2e345dc8b88c36a2ef410446887910f6645dc5f9937b0fee46667ba901ca2ef41044688791085a0cfc1fd888f152241043d989a51eea1fdc99a8853234208a41868bcd2fbe2aba8b8c6d52b8a41043c8842d0f663bd48ef87db17e623ac9bd43d38f06234481987f7206a34fc42884b30bfa0f4a8abc0b910c60c8c075913582360572896c8ef0ff6466481450a187b23672814c7fb00360cac429454f843640a2274c7fb10a90eb65cf917718660eb45e6913522e213a4abf9157234a40f41cd968f00361fec697839104a2153cb8f44e9aafe469489a8b9f22ee30cc1d68bcd22ae45c481e87fb0f66534c27490a1225913a68ab8b9f22ee30cc1d68bcd22e24694a69957f226a40f43fd87b309d246a43c294c0a3532e7c896d12d180546968bb8c33231351c4435517d8cb24d4278ec6bb1e3945de65e9171973e455c89a957f0f662edc1cf83b9179a30cc47591710f0640f43fd885128521d342fd801aa2e344d48ab957f173e2edc1dc8c332da2300c7ba8e0324b9456624e849f0035455e5cf8bf3077e0ec487b5135970a2e7c1db83c321ef068461950ad91de116428084ff03be0cc403f48c3a58e230a850c7850c5a214205ac8d90fee02d282ed05d035a313a82ed66d035a05927eac9250b7608543974fb9a2620e424adc15d17ca256c80f8bd89a0f1f9c6834f9991b21fc445f88bd0f52180c7614e538fde38b68608b251cf92f763c3833326f621544778c7c92b7256c3ac8bdc97bf1adc23f88ae92b7256c5ef815d1b262f92709c8db29ea4ba2693c70b14962a344f78be39ada0d5c4464bdd82ba21ac5f24a3583c223bc51a4b798f8224a24adc95b17ba2de40ae8f9896f30dd40ae8be507460ebcb8b8bab018e2de25f0c8d923621fdca4c8df097bb05745f28de717ad2c2e24e968e92b73f545e081b912b62e4a563c69d0e0d283e31b88ef11e21fec6f8495b82ba349a0dcc24b1c920f54898415d8372057241fd27709424cda130c3d9141d07b630192e6837306e40f6878917b21e2c5c980a317c63d4c41f41ed90c6256c5bc95db06ea06e43988b4716162eac2c180dd0742391c50d8a25190237244af89b1014a45dc556811f032e46dc0f6893504c2394a4adc1a12d020cf41a880a317c62d1c58593e7158e2f5cb3d839d18de256c7b24ac781464f9c69b80a317c62f744458a95148a2a446e68f5707e2130419e811103722b1c5858f5327ea1aa48b1912917b24a0c8b4896911aa072c8ac8be88147384c051815d17ae21845f38b47161610dc19e839d1c5e0a544adc5ab15225314b6c40a3814606e43c1886311d600945d588872b360fc41ec8b791782256c8db40a38146195c32e8bdd16f23ee45eb886311d62eac7238a1b19020574921833d074232dc34e86a708da23045f440a397b2028c32d8bdd022221845f381b90f062c2c29786411eae2a445f084c110c623ac5d5815d067a0104ad58be920ba34fca11903497c321848508be681472de45ec8fb917ae38b454881b90f06218c5d580dd11d621845f3888b0f663cec5108cb917c21fbc9bd8b93076e028a716c863175603747164fb990c22f9c2608fb8821706cc085508f81e6034c5b2c64516ca047a126c65b11da5eb40f083f1064a04e4384824d036a17f43694d658d72359274ac0f10ca9172e4708814849f1a7c74a94608373093c85681b889031a843ad91e3153e3d5c8478640849f42b45e085cb049e2f7c89a90f710c621845d58be709021be4bfe51358b962de44308be71f73218cb3f8fb9175543de1ec8861005e5c92856c5cb16f2218c1ba8bdf0e162eac2c189369c27218c5d545cb849e2f7c01890ad17ae1c2c43081a102ba449c5f3424f97be1c2c5a38b0b1c26068408e85cb16f2093c4698fe317260574248833d17c62694b688a912cf9093e0d081b9067a26945488dab049e2f8cb688bd68b9706840ae85cb1c8d23fe34f88ff1b55384e87b811d27ce384a87bcbd90a5e190450d8be11b92377434e9784a15b2f6c5f490f7215a2f6287bd6d12e4d42b63588e86a143218cb3f509783c20f5c28250898f263dfa652d18f0fe21f146529577210612d2842cdc90d5139863b8852f0f720c5c4f18a6b1cc1417e3b887b90422448282cc177099a0d7ca37408b8cda19a42f7814b0116167a693d07d17c9069e19988d90942354482c8d27034e52e282cc4a107aa13fa7f0c25100853f560ae8be517ae2f047ea886f07360ed41df8bab17263f84808d4c304961e1c8984fd582ba2f9476a8be29f4b11fc7d24fbf8fca11f4456415d83722f0443081a102ba234c7ea8fbf056a4b1c4608ccf09661ff4a224fbf97ae2f9c5f193951ea62e4c5ec83dd0cae3efa7eac8d307b24ba42509783060e0e42126c8ed0062196cbd6916903c21af402c813b0e126054b03415d90c22f9c0d0886303722f041268b791c8e3d5c5488e2f20222f5c1ec802f02ba1202126c86117ce068443181b917820f7c32d824d17ae59ec7178a91149a26ac7ea88e91ab2221c5c9959b0eb21e3c1d891ff25f13f564308be703422f8cbfe939517be2b345c9424d91da09345f197fd1ea62f7c8b48bd8849b34dc3ac87832da235645ef8bd92b36600a0dcc1b91faa2f940d0824d153e))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec619886319f630cc1298f7520822edc1528c3705f630741ac901d01450d664759557258e5d7a17dccfb18660a9461b8bb704a60bec82088eb16163dd436a919902ba1b2caab849b2ebe1ff482682cb036227245e69243067a2e1475796d12a7d0a965db8cfb1866094c17d8f7520821ecc45382a5183a20645cf83590eb21e3c92e8c0286b333ec61982530062304417d904111d63dd456f87b306b21f6c4288b2316be183c5a68a41147e3d5c72386ce86b322ac77a8a9f1eae26941ac86429033229c475879107de0ccc732937b10b606ec3ed860f1b1d0a965db8cfb1866410415288191eda1be2152ccfb1866094c82096d1054a300a40ccb9f19f630cc129904111d61ecc5c28055006a300c3c786371bd2195c9d8885120d2206217dd04119f630cc129869d1ce230dc0188c110d4230749d8886318062edc37c82a505f539c68208cfb18661a74475975f014639c460e93b1180614bc3208f5715223b3678881a09ce3410467d8c330d3a23acbaf8e709ccb0ccc9bd917106121412450c8ef0666228267dcd931615228631b88a09617094c6134755a03e300a152cc270ebe14bcb6883f11ab2016457080cf0c8e288465c88632ab1094e82082a518661e0c67d8b0b17e6094c5c28d3722ad094e4448253179a0a946198863176e0cf43aa8a9f135633ec07583ad1e722e7a3aaccfb04a62f3482087550fee30dc3ed82a5186631c46d7c32302b933ee1298bcd054a30cc8208c1110c62edc19e87550fee30dc3ed9293153a4c62585c253179a41043aa87f7186e1f6c23d88ad153a2a345858e2f176d2c2e152886318651d561528c3320822c2c4748c1d11d62fcc1298bcd0eaa30dc43191572dea304467d8a8a9617094c5e68755186e41041528c330f061ecc4298851061a183c5858c1d1b5e218c5db915718221d3c1148e65110e0fc45f996ad086e2aba732c2a5186619748678c029b5f30dc1528c33283a2e141298bcd2b8a490a585c2a5186641043c187b310a60c341298bcd10c62edc19e8b0b170a0e84666c0dd0c86286c512899b13621c747664b0b854a30cc8208863176e094c5e68755186e1e0c69b8bf32d5a1d3c21b8229155d1d5682082a518661e0c3d988d110a21d5460e8e7111a222442fe92348eab41041528c330f061ecc46888530e721bb23a2c8d71f061bb696388bc854b0a945f9825319991b2624c9012854b094c15246619d3a006a152c889179a0a9480f886f176e300c1d683af018e2e12152d03b1799094e820888904a61b248d08b9f075a399415283d916160a9436482530abe41043d988630f060f644758851110e1d342fd801b0dda40f433042a59112094c3aa8b9f075a39943aa82a50d92094c82088630f062edc7f09429003636bc0518745023536be7f090410f061b24129855f0eaa40a4a14801b00421ecc25487832852601c6ff8853035a36ba814c78327f93f8682087830d921d348208863176e1e0c3aa8bf3054a30dc129855f0a7a155448888e91e4b57148bb47558d921d52152d0410f663c9425984b100360f4c61982a510dd3c9682087b307a622243648253208230cc5598bf31bda2edca618b9f075a3c92738c863014645845db4e659e4a30ca3a8c78704961d42364ce6520821b244318bb70fee30dc3ed8c1d2b8a39a454f8a9d15463d5c6e68a452c8e391c69c90570d9d399682086c910c62edc3fd8253159a1d162af805905f6041c32d83df03ae04e2376d0410f06222437c8d37075a5b32364c253203e30ca17dcb9f006a2e12152d0410ff222248d083ac84a74104601825304df1fe428a4253980609bc17d90410f0a094c2a8874d09be1f6c3fb8c371fc2218c1528c1d023639a40ae8a9d09522a341c983d92de90a9677491a500a9094e8208c030f0a1bb412987fb054a006a129c2fb04a6015444483ad173e1b245db87451cca35c46194e65a0823ba4051916118391d1682087851ce212a43a24e5b886e3bd2364c88910c6396a129d0410f0a39c4137825301ca0f441c995cd1cc9094e820826f04a6222417d83ad20520e4c1ef86c8a0530bec82087852352399425995629ccb1fec5b8875084a7094c732839284a71e1473890290732094c3a2801aa0530e3425482748ddb300c81486eca35341048d28fe19fc230ca814c889208240a48d28e5b9cb630ca8d2c8e907be45a2814c26f11120bec1d690410f0a3074364886307be2edc1c9916122ce12a40ae46ed8a7a300c44482fb075a2e1437686c9183a218c8148bb6a2ef5c1c3255029a2c2057482083231c8e304450d8f571b922a447fa8e2f186e02d45f946ed85f6015482087b30c6e1bb47f08c331bd2195c474801b244e06aca8c85388ddb410417d805511120eb437686c89fc3222472dc2fb075a21ba376c6370cae23a4814426f91120bec1d690410f0a1ecc72d853d0aa615447f08bf30dda01546c3886f1866218c5db826f1bd2195c31b88e9258240a68f2922684df03c460e82cb04de304434f97070c991bb608386ed2e3d3f8672d85510aa6222417d83ad20821e143d986c922b223ac1ec90291fc20e4272dc88905f60eb482087851cb6041c02a874d0fb61fdc078904122ee3ba43645177986e23744378c1122ae30ca72dd0410ff6413a17dd0410f660bec1ee8e5b18651d568d0904085f7092ca3487851f66) (ReplayFast.packedGroup 6 0x4b3a2e5c46d18de2a4454b93f5149a246419f833d29ce05741a984ab1ada2f2a29ac09f26c9139603a83090ffa377429a801b1eea028c25984af0b06172a00ac075002a4b1c404880d1eea0c0c3ff88bb0d3a02e443081a1023a55fc0fd888d15222a2c4d289e5067e0cf40ae84df083e2f1c09e866c83f71084216841702b9005603a801511a60454b4180b910c22304a158e110612006c3158ccb0dfe502c0ef80550d32176c2c9401580ea1f6c08a88d3017207ec1848861034200547328883095612bc08e8cd1003618ac3fe8ccb0dfe078c0c28fe3020a1a642ed85910eb22fcc0518f7523161a5c84f8b90802b01d408a88d3002a22043fb8789110e0e6c430957f0342057443192fb2cf6234c4498a91135613945848fe3173d220600a81a102ba0cfc431811d1eea028c2e5d67b259d00560d0815d10c601d446985cb2cc21fc408e967b002a3f8c139930709cb0cfc4d589a506ca03746af4015acf6005451c87b51d1507ee46988c080eb218c03a40b38f6a4ef203ac8d31616057405c8075122e318c43081a1023a22fc45e842d08da1a7496384a309ca02cc3858b1f15b62d6c6078bf103f63bc47f18a388167128c05c815d085a2694996899b146e2a444f489a70166220433488930b3a1eccadb80a2816710b446987951fc660e463780b31a3e2b8a272c0b902ba10b465b870b134a27bc54889b51a025b9c5f584e518de35640824d0182ba1c2c99689e91c7d32de58f8adb16b6303c600852f2b5619047ab81fa98c7234c192401597ea00545d0491791a62c2c48b8582961722fc45e84ad258d245e46985cb09be565c0ae4325917a5e0c963407580ea0c9240ad4ef21065e0c00d4325acc2234c45e92c720662f3203ac0752cc2234c45f88bd28461e2c5cf407584b60dd44698075224a3ffc1cf8325175901d6b308bb7102a218446988bd0d8a1b0ca1187590f061e2403a481591a622fa03ad6611cca057412d80592afe0dd408a88d300ea16c45718d5f186a36d49ca8bf280eb03e461a8b09180626bc025807480df08cc0378eca8bff076400d45358946129400d92c711a63c5226fc8d3095617fc62988bf07be1b1496386c30606410208ac863022a205446984df096212cc9638d990035137e08a96611b7e057440a865b11a6068443d8bcd0a6a0e8426f4535822a598432d8b8489bf160c23680f9196e26d44dd8bb71afa27a474686510d3a14f46cc84df094a2fcc21185348adf1c2c2978d01265904564308815022a234c2e584a11b7e195c0ae8bf3186a109c7928b0b180115a64318bac822b36fc0ae86570cb604542b4870b0ade34347409791178915be51489170d3a37747f0456982ba30045e5852f068a56ac4f18f751452377434e8916822b205423686570cb604546008b83179614bc4f189b5101e218c5da41158cb6195c6df815d1dfe4f143859029022a0d144f78dbf02ba02e4469865b0cae3bfc9e29029022a0d1448b869d0e16205423689b513f6295c2b78cf50ad22b3c5fe8b7d0d6603e44f387990716345c2a48c6301a6190a2b4ce792cd504563858bc516ee14bc2a386511c8627ec52b85690ada59ac08a881f1d55390e3858a4b13de390ca838582a0531c2c32b8a29145a292c4ff8a5b20522f1429785472cd615a440f8726a05328a46df979102b93bfe6148bcf2ca61c2c1a28ad89b7f205444184ab1cca195c32d8dbf14ba27a47f08c269b7f205425784ad0036234c96388bd0ffa12ac441846d0cb636fc5c38bcf259250726dfc6571cca205424d84ad11a64b1c45e888317e6196c23684ab0fb63bfc6138b851fc22f343b28a31074e36fc4de885d2fc93bfe32b88831805205632b865b11a620548148e65117e3bfc46097d1258e1b0c181904110c6230434e89171452343499e5041b042516a814c8150cae48a444488631f423c9460092c31615404e5da925317053ffe5648b7507562ea27fbcb8f24a62dca7f0cc03170a4afc5e64fa191a639c2792cf2518052c2e585852f1eb2224a778cc2d1de22e0a79cc0dd16fd3c960518e2a9dff234caab8efe9ce3521477f4e6591a622164488885258d38360ae81cf034137a63c58d9a9af33a1454cca9926312d7e3fe8b4da73e2302152cb9717d64f8c5d740a381462fcc1298cfb18663dd4152912728390a9667d8c3304a600c460880a317e635e461b8b0b169a2e145af82a518061974820878f1eea2f3443183df176e5bd44438a91151623a46e689a51a12307488583431646024c3508a7b0f7935e667d8c33054a300c5a68b850cba094c820878f01462fcc7ba88d12ad6221c0d08b9f07be10dc3788bcc969b028c5f9933119f643da591c47f1fed2b7e0298f470c6e19646bc859b0a320394b8f8136854b157c152875518650bc639f82f10e75206623f978686b34eac44742fb80f618d42ed91fc854b0a945e68b0b0a8e094c7ba82fb173e50ec1ac8a5685f70bec60e82a5179a2c2c2a382531eea41046ac8b851f4228a41acc8632e722eda17dcb0b0a8e028c5f982fb22ee5072152c2a503410bee353869f1c190a96585854701462fcc1528c1d05f63c9461b42fba2c20574585854701462fcc82088d109563ffc8bb42a596be2c8c15283dd20821e4458585470abe028c5f98adf1ab22e1402b927915c90a96129855f1c062e7c7ba925c8147)) (q (ReplayFast.packedGroup 6 0x2b842c7805886072f541cf823306a204240ae8c65136a35f458442cf91da046a0f9c7ab0f5e18142dc412d8d622fb208ac1f3022a18c430782fb002a21841678303025a0c8c61384dd10c2068426f8c3b17ea208460944df90c2068426f8d2b1a4a419c410c4370ef71ac477a44df89be1deca8f8bf88ef71ed47db44df905a29a468488ab0d624cac60b939517d913763ed82531a8e1d321faca9910590c0e43081a126c20374272936b060630ec5758b2f16d62e947088c2d1a4a0c6441684dd14d50c0e21b85351742084c4478d8b19a90b3e17d801510c206844318657110e0f7c08282cf0606139429a936a859f0bec32b888707be0054430886303e6045431882cf0646309c1fa900109be087c7328c3489bf18ac009801b03ae42340d8836f036a5abc42181330afa3e2a1fac01505f6195c44383df059e0c8c43081150c5618c43bd8a390536006c0eb908d0d3206240bf8419036604cc2be875304063e2a167c86109be06820f9c1150c62195c44382fb002a1ecc0f983df020a21840d087d9059e0b6c57e83f509be1dee20b8b1123da0c143a743f580621dec91041f38f66045431586310cae221c1cd82fb002a218c43081a107ea1f6416782db03e64d8406e822702ba569c19f8872844f105c25484a7003507ce43081150c560bec00a812d082e12a48b3412d9c1a309a08ac657022a04b42ef81f300aa4e0a0f9c115025a177c32b888705f600541ef88610342609c03c8ccb0d3104b632b88870e12089c2cd85dd1961045632b8887104204543838227270504564108657110e0bec00a8cb100aa4dcc09687092926045443081a103e6332e19184df82ba073c26f41f3853e400451c411590c20bec00a81050cae221c1cd8303022a1af485293a9067a13940f9961c822b045401890010d3213140bf86729963195c9c148218cae221c410859b0b2201549b9812d0e121c1c34786850c0e40c451cc01505f6309c0d086d3039e13140ae482180f6195c44382fb002a176c2e795190dfe47f409681d70d3a41a479783df0b32006c29e8861034258ec818957f186a30dc410836f05362bf40fd982e85f71e3c47486371dfe0bec03e85dd2c150bee77f82fb0cae1e3c47488871472485409693811dd128e677f86570f1e23a444382fb07be3cbc31b8861002a383c658851900623ba4800812d0e0e28e40508ccb29993bfe17d86570f1e23a4443863710c24274913812d0e121c1c3038eff1eaa23c4a66801b0fde1b0434c8079245e582a7aac78f11d218dc32b888705f6489c09687091dfe4274383860707be3cbc43080150062400451cc69d0da6027426294cd25fe1f6c51c4eff80fa177cb054a3994ee28e4aeb42fb8c6e23a43c7865700aa3ba42cd851905f614e20f9c47b03e64c9460741f388f607cc9928b9883e711ec0f98cb49ccb2f345f996ad176e481c5cf4dd5867a266a586c64b0a2219a253ec5a518150d6e07b80f318c10b9e280833700fa01e434c87030e1206dc31586d2843f094c7328dd509c20d6c10f8eff183a4bec618825314fa0b9c0d04a7d89c20d6c3ed8f5485cf02e455e873106a238bc21b8a91152a2a5c7ab89b7148a2464586839d262a29f453c82e718221fb4792c61527ad2c365e397d90c824f5c32e80530a42183c2cd4abd957a2c3277fcf251dfd3d567788bf29e4b2e7c97d8e4318612be6050809d024e2be243ccec1285237c443c84b320f6231a78acabd298539667aa836f1cb13bfe5f9835b04a613843ed8c371de32354760c8bf284622f2733c6071ea931966328bd49bab094c61b4c2789ca06821adcc3104a6375408e8c2706b605748cc81a086b71f6c1298c311baa1b2c5f98863176e38bc5488a4d086e2224abf8f75134a1d6c394835b1ccd291e50d8dc92495094e618825310c230d4ad884e10fb6291c5cf81a12afe1d349ca853d17e64f6c69b8c1c948f218461a95b109c21f6c566957f01d61d344458c110a7a2a2c35893db1a12291c60e8f6d2d513aae7d28cf3279d3a2e23f81bd29cd37666ce8d8729bd094ead88861186a2e144318bb701ba094c97b481f8d4e4a0436d881f23463762558c53d1fe9138643084e11561399600a8c369c874e540d04dd5a83230ba558cdd518623dd46018ab118693756618957f0f1230d43ca8c27173e36ac5488a4d1baa0682708d831185937e65f88611179536fe30187b09abf391c0d04d1f8fde1eaa680c5290e55334607380cc996f1fd43d54c63898221ac6c98de72af21dbc6178bd5257230f25aac78d1c312d3634f86a716a92ad635786b31269245e8f18ec11f69234e05c8bed17e61c2c5f8885d07f62fd4a028bf7002a2fbc99b869f11922fe4216888f252a418c5488a290c2a3d5c6cf864a910b1e346cd4883853650f442a48818d3e465491c480da4aa2f423ffc8cd11091a5e9638b4c8b972b8c7238bb88a6b29549ca8b9c89cb310c5fd8c3d272a2e9a26fcc3d18862fec5ea968b174d0c0e2c59852822b057490595a7039e572455a40758fc24af200ac863002a01d408a88d306061fdc406880b1f424b1c29a801a860701d40d0811d09ca4b1c45d880906063dd405181fb1d16269419f833d02ba137c5e644e5823a068400a80750fb6045446988c10612139429a801b100e332c7ba80a3037659dc2e5981d2ebe37e40ae8583085a) (q (ReplayFast.packedGroup 6 0xa54617875b247a35b4290820701624a841484295821204bc08a8f6d17f6218462181a1086e223c5488573171a1e5461b8671159a0b245ea81d7052a033c758412f822a265c08a812f302604244308c4305ce30f46ac886325722e345df86f917aa0cf41d08bfb086e486a173c863177e302c62187b505ce2e3402b8115025e2b345ea87710f16604c1d080dd0c8a286c5108c8119721cbc103828d04525a8a173c115025e1e2c60581091a6e218c5fd8bbf05ce31b20f4c109022a23a4732412f985e1c2c605875f3026042408a854703d235643c88863171a015c5df812f1ca23d9c50d820719be4a9414641e9985e302c61e90b102af1ed4715412f822a0fcc1ee8b8d18d22f52084c58f185e04540ab83f3184a0424181812f187a2ccc5b7906f09ca221c0f48c0b10c2310c47b80c7177e1c2c3ad8dab0b564eb454894c52281163e08a8109060630940978c3d0f1621846218dab1cba16165488a951eae3734522906f032d055e0ab8b8c89cb04bc61e8c25022a1e543c58c0b24c630ba181c0310f162c020abc303025e30f472388611eae36b4621412f82120454430802502ae0c0c084811510c200945fd8c431c5e2a545228a911eae042408a879116023064612864127ae148430780b10b090426097865d10c204240abd38503410426097865d171a30944318bbf1c8e286c68b8157177e04545668bd5195e042483741579b9204541f78c2f00621c2c9968c1909ca220c5f4412f99ca04542c783ef1816169443088eb0666055c621906f0b0a3a1c7ab8c2f152238dc1128893025e3872672c86100ae163c6218c0b022a08947a98c3c844b0fbc47583330f223394431829103fe0892797c131026a196402c483383c2123c317902110b2408c91988329dff010c00d4ee9a55e1eaa741c8db2caa3a0a75ec8db1002128a741c8db094650ac403801a98c32cac5738c608e732144429874f0e9a18bc31b87391e660952251c8bf117a128c96346ed91ae1bb2732c791132e221a1b7c29f06dd34a645f8d29100e0b2a716c3511ffe2e441d08b729c1f1fbc71687aa9c133cec5cb46eda8564abcb2a86ec9bab1e1c9bd4db9959a2d0a6c5c0b9162d35ee19588ef03c2123c282923329b1351e03e80790d31332e3348ea90c9532c648e891f12c2249c2e185c91ea2191a26fd2af186d08861108372821302e45df886118860c8c0848b8d01ba0e8426f4c63959a00c200fc0ef003e5c7c1c9494197f6318c62046a38d462502632c70f184f0d2c4cd4b79921a24a44b389050a1a3d4258ed68f2cf20e4a0f9c02103e52c463fa87ab053a549a586c65d032d094e129914496135eec6ef9042825b04b4c1c440b9156102c4564aef97f22e2c2c58bd3115a03e454f88dd136e305c4848dae953308c43f4847d1f3929f66dc86b114aa305a51cc7b511162a2c6848a911eae22ac4578a7b0fc6066c62f8a07147229a62e085290b3d28e67a486470176451a46fd3f911be1a846c18a55181d283e32b83e491bf304c3508c1e90e72b8c60992fd179d15fe35891de88171ac449e41978c82148436c840b0c9504565d38863177e237c08a857f216230bc10985ab032e30f22d5c8731b55065e5998aef16de30bc3b08c2500620fac5fd870b04265b445c683b71d4a03747238f6720de0d0c6e58a1b144228947ab85310a523ea42a58cdf1b9232e44c5895f032e082a1f5c213076210dc71793e30b562a443e083ea91bf2e9c4318bbf042615fc2af811515de1cc446f8bfb0762218462184370b5638bcad0834306822a4454583231b9a279460c906f161928262a88f8a91bf15fc5d38863177e084c08a8aef1666237cb688861187a310c3b987b511162a445458a4d1eae2794772872922c644a4321811b2b4247cc3868323120a306483789651412022a46fcba710c62efc1098115184a2e341db8ea51c8e042419e8a1b06462f546e48c1907b2220e7bd8d9c90e73d6c548457f834215fc1a88f9e90431e0c860476d91061eaa2bfc115174e163c2d288eb0afd16964308e5c8aff302c6128e093026161450d8a211b9232e42bf88631c6e440c5df457f985e00c42bf41e983d230ba2c7cbfb10c2310c4318bbf086e29f498344dfa302057217ec76d1af6464a08acba705fa30f447484df0b1e06841098783110e0e6c08a98131c12218c4308c4318162dbc5778b331f3e43741ef8d3701ae037c5ea8bfb067a10dc5ac8ebd135a26bc386870f1972345c48291031e0a2de22c7c115185e218c6058ba70eda1c2ca9a44e59baa2f5226fc1150cb6218c7cf42fd85fa42c2181c863177d0bf608a982485cf1694548418b83b23a0a08ac11511be23b44748c26822b068408a878f03162184272418b86a204543c78c3d09be195c4308c4305fa062c3da8cb907b22a4c0188893084210b4173815d03be367482e94de83172f5461e84df185e2e9c62193a50605045626f8c2f0cae04541f28d3704c2062c5df44df89ba195c3c488610342137c13084e489bf068426e886117aa137c47684e489bf1e245d381151a6e084c5c691b7135e345cb7944dd8f12195c17d86372da2104402a8a0f0aa2166c707961483172e3402a8bd5174e1cc40c583fb10c20c0c774853d30450c0e62183511639062e8588303174d061e69b83f103c21414280951d05a601fc0c581870e12) (ReplayFast.packedGroup 6 0x2524508891a810b0204088878b10020fcc0418ae300be19c47788de90e9e091400a80b90342218c7608877010a02a46048c23182e387c86740a990021d3c114874d0a7a029434e81411fa20cf43da846d095e006c14286e50f62105405480cf019a03c43288eb3071502a67b28b4d112902963258a29145a2a344ff8c6f0809021602982c900ba5ef454287d48107234476040818f16200402f8de90e9e08a43a6853d002a02e404180851846305c5e980811ab9021604180150f1620047788de90e9a14f43a78229017202145f68c0d165a2f1c05280a790c62ec2052c1c91fde220c34e846d1fa1021604180150f1620047788de9010a05045e18bc903921b6c51f8a8d13da19a42ce888b0f660582042c0830f162004778874f04521d3429e8015010a2fbc0408568810b020c1d3878b10021d3c04180f90e9a14f41148651146226f405281a0810700543c588011de21d3429e805f01722dec5c08b7f17161a7c431917716e9020634f8fee80bf1d347338e5880bb014c17c405b84ce2d9c135805b00622d4a02dc12304ce2d9c05480ad00b62d5c3f586dd14823d5c6af405b8102020c02e808500b6017c1358f0304ce2d9c00a8b6f0d62029c32b8e87169d029e1338b67002a2dbc0c0826716ce029c59d87590f2202aa0c0c26716ce00545b783f516d60204041805d010a016c02f826b1e06029c59d818116860f7444388e90ad50606091826716ce00545b780f925fa2db459f847b07ca2d2a091c3f516d60204041805d010a016c02f826b1e06099c5b380a716762cdc0918b6f03022d5c6ac856a8303099c5b3826b166e00c45a9812316de1ac4040808300ba021402d805f1e06029c59d80a9015a4f5c1278a41169e3d5c6e687950cba014c32084d30c95048e59b826716ce09ac0188b53014e2cec1f9808101060174042805b00be3c0c05480ad002a2d5c3f593d7049e29045a7895d1b9a218c46a88d1030102ae5b1808101060174042805b00be09ac78180ab015a048a0c0cf0f030115ae52a8b6284d7099c5b381a1014e2cec1338b671b7215ac5a583f516d609ac0538b3b04ce2d9c3c58b5b16a60c8c5a39173085a121454e8ca71b862cdc69b8b5696b715ac5a5826b014e2cec1338b670f1602a405686b125fa2cdc69b8b5727ae363c52087db1b9a3f5c7fa456b84d60fd45b5826716ce02a423d839d29ce276c4ec91731a122d1c94e856a91070e746ba43f584ce220a135c26716ce0fd45b7826716ce029c59d878b04d62c064688a798fee3b02135cb6304ce2d9c5b7801516ae1ed4135474583ae1c2234bc8d70e8a3e0c3fe8696932f0ccc1f690de931f025c03f426784ce21ba419c3d5019611346f74829879e092ca61878d22611fae34f86a71e111dae125933484cf3b545b1826716960ea45a180850106020402f805b00ba1fac0538b3b010a020c040805f00b6017472a974084cf1dac1338b3f07762cdc1d18b43014e2cec199839b010a020c040805f00b6017480f8b4f00a62d543f5cd931e05099e0538b3b06660e6c1338b37075e2d0c6c98b5b049602643c38e1928d2015a133c0a71676031c133476b9daa2d8a355c33311de28d48ac8f451065099e80f8b4e814f029c5b3808101060174042805b00be099c781876b10d5029e05383f590c22daa053c0a70341048e3ee83f4814f029c5b1808101060174042805b00be099c7818767015602b410987b51ada481441740a7814e02a43558b4b03421fac5a796d1166e0edc06e81228fd70204041805d010a016c02f82671e061c2c3b0925c8d570684040808300ba021402d805f04ce3c0c12d8351076210dc53c89dd13121d84a0b4267810a020c040805f00b60174133974084d7426c355426784ce09ac431886b16cd09ae3bb826b16cd15ae1918b5284d7218c133c82916d602ac056826716c61ed43b9882f10522dac59f826716c6084c3b987b50ad602ac0538a6d13124824882826b16960e6c1cf822916860a0c8ac839084cf263c3f58b3f10522dac2b5825b21820a6c114820304aa099c5808b4b086e265a580c82916d615ac860822904ce261c8b98b47092a537c8388b6706460f644758d9d13bf403c82e49979316277c1d88a78931f2cfc2b5882916d61084860822904ce261c546888e8fd71fbc59f882916d615ac4c789970fd6099a4cbc421015602a44c3898b22e6277c5a387d5192a11b42258b4b0762133a4c7c56b0fde2cfc4148b6b131e08a4133898722e62d1c20e8cd30f56401c0ac8fc484cf084c05580a704ce09ac1d883b9076e1de45a58b67166e5b445a7498f8ad64302414c829110721845b3482990522d8c3b9886d0772219459f48298ad6096c4308b670eee1bd447290eb16951fae11490c08deb1fbc3e287ab0f52214c4288b2505ee17e42e683350036346c03f88a502fe32ec729456b8ad63d145b3456b8eb202ac05380ad03421e0c3c4886104262d8c5a78b6b0f6a14bc8818a5114a6292c67b898f14d615ac13588290a7a37822d2c75729a20e522c7caf722950b96172831a8ae73fd460b44e58fd61b6a181c1d90dea4abcaba42e787c6123a14ac6c10d7a006a0f4c1091da23102097c2a9092e105a08ac32d00fd0426097811502123db45fd88611886068421b865703d2223c5488573171a014c5498f2b149a30f43ca89970f6a)))) (q (q (ReplayFast.packedGroup 6 0x14bc615870b2b55043668d87c510c218cc0778c2b021a2e8c3c9935481df1fbc077410d90c2067c0868c40833f1f147cc410d821a157c68d844d0b7a108402d886117ca1d841098731067e2b9c40d8889134a03144cd90b3138e43c452489a71452295c35882010e5245ac8d983690462551487380d70576193c203819f0f79080602d82330d621d8419e839f042616c44f389ef1336345c4f489eb130e26d44d38e8d097209a45ae836306ce013c16081771961058e3c9937a81df2394077410d91ca2184711870b185630cc077c7850f8a4dec37a40b1a25203f4523401180ba0424338878b10c206844318acd00be00447b682c9013e08140b1887701621f6c3a6874f0a7a15441228201052a03bc086906f07ca01f417c87b31f8a1ec488482191cf90f96a168b14821b0c8cb1380cd021a31dc33e85af0d350a5602f80110f1619c4164816310ee017443081a110c62b3410280b10fb61d342a8874f048a080403d80790fb20be2100c1d5280240ba058cf6d02120a5419182012d2e3b6c9c380b0852b3db4084906f11562a7c54e8f57044a075475880cf22850896bec97a9067a4a520b1c86100be00447b6805d040a2b3443181a102121e2c7f181630e9a1f6c100832320de44044558a9f153a3d5c5468dab2f5108060ae83a7153e2a744db91730da1058e3c5805f07de221c0088fe310c23db402e82050ce20b245668863034204242c083e50fb61d2c092828d02c6081c10083f50f5e167414a832302ba08948ba83a6852b41bc4558a9d228627b414a43f58fb61ecc3d098271afe41bc37e43e58022154429e805f1eda218402e82050f1619c4164809f159a0fbc43181a102121d3c12280ad05220cb417c87b3304e1f642e987b11afe442473e906f0433056c20c8421102208649ed91d485f31e2c3a782450022154402f8f6d10c2017433882c9013e2b3443181a10f521eac2ce91091cfa0c8c0ad906f08321084408888f15222a2c7ab89e50c860a563348f38840b004402f83ef0f161fbc8b288eb21fa0ccc2bc88588023017c431878b00221fbc47590fd06661be4052cf910bf62162008c78b00be0fbc00888ed1a6e015c02e8acd10c2218c0d081090ce202941f282f9052a081217cc2f92bfe2a021f2c0a500be1e2c0088d3700ba2b3443081a102120c8c17c8bd314222e2c7448e5085f321cc17c812325fa0c467a98b7c85f32cb45bf8bfd12ae193a052c05f07de1e2c43180111a6e015c145822900ba2b340d08109014a0c8c3588b2d178e2dfc5fe833d074214bc90f8386814b1a7402f83ef0f16218c0088d3700ae0a2c12288ed00ba2b340d08861021219c40ae8205014a200c142858e814b015c14582450036076417c87db0e9a02942ab851d15ed0be6188951d05f10c4631d870520020be6280846d22fe2a02102c28b048a5ffc102880300360764188832d0a0e517c14842058e9a5f0c2968b148023017c2608acd0342218402e81090f160be43ed874d00221a74aa788a920de551c3da832302ba53ec09e8d231cd6155a008c78b00ba0424566805f09820be43ed874d0a7a0814430805d02122b343c5805f09820be43ed874d0a7a373c45781a11a1a00440ae91732bfd004619180a926ea02ac00842f980b621840d082f9064605741d38a9f153a3d5c6e691732bfe2bac5978bd318463584aa78c091e02374432791630a26387c07e88fd18761dc42dd8fa2874f31c40a088aa85f341bc4558a9f153a2a8c7ab8dcd151a29149ba86410c8636040888105005a31ac06f8273911e10f447c4267941a167a112d5ff1a3a5cea0c0c6f90449048e7058bd2814b0494156874b0f623f143d5408589ea0a3c148824528bd017e3c5805f0e9a1f6c3a98229159a0174430886321fa29c40d08109010a020c54e8a8d0246029432e8fe300a616648e688f70de61bac71c405f90c201745668863034204243c5853d00be09cc04290c104520604191826704d7162c54042678432099c5bd92fd17d9099e19e8273086e01c44da8a8d1afa27bc9a3888c84332ddc5e380dd0d62372a042c273021229c404287db0e9e08a40c08323014a2a447ab89b71b9a04b403897d88303057453b8f7903022fe45e989a1171506068b989b516ba42aa042ca7115de4744041405f8a7a2b3402e86710f16017c042874f045206046ac8861021237f410c8beb17de14bc353891a8433068410c89b5145201c4127c1410c95086699081a08303218443181a1021229c40918a91136e06042c590b48303382c0388836824721840d080a50646057453b8f791f36016c5758b2f17f22f4c6048423073a4c345578d211d8a33b48a383130ef902966d58c1717f22f4c19e839d2639021629e886110c6068408487db0fde200c538855701062a7c54e8dcd151a2714042832302ba29dc8b98dfd21b65b1c09e8d22810b36ac2b9408388160c8c356405f87e61e2c02985510aa6017c3f780818e96086202fc05307e619743c5867105925ef47f1886310c201743a7824528023f4c09b81d103ae210c47b9053200e11943d580b11cbe499202ec78b017200544008ef11bd21d343a7853d0452091402f808102220fcc0418ae3010a068443180a500ba02b654298050f5502967bc815d0172005405497bb22e62a444da89a5014a0504a4188d28157192c8e78a288153) (ReplayFast.packedGroup 6 0x22bc53d8bdf121e283425c8dcb0c96246c51485291f5912e602d80030e161ac439a85492ee2167c4c986690f8227ac54a9772882b2ebc6048b9717d611545e2440b976a2e746fc8c2c880b075c474865b0272221c41c81b50e0d0fd6363886c870f215ca6c833486fb19649c942f785ee30aa085c39502160e4219cc7f1271e238446142f98d62270a17bcbe517ee2e8c7c78bd0858358fc5f242bb8f26164214acc4117ca30ac5e8870b143d08663c686fa823f01fc074822081330bdc6624047800629ec7d48046810f101c206817102990016437907d000900e602d80030f6a264c4458a8b13ca28e43364005818e00144328ba4800b00e406380051722021c04c8a29153a21ac3ac876f1742047c5cc80c7043207fc07a8ba70517492c1bc929c8433031c1f18373019e2f843218ba70432286a08fc0c70ede2e8405c8ba7023e222c545821980062aec78e810d0d3a1a9cba18b9a823f1dbc5d08cfb0e421c54a928b93068a56aa04cc0c702220262043c0c7010d026602d800315761b3a01cc0c70072021e6c98b9c8073031c00283e3007221945d2837304420b4404380b9174e21ac06387590ede3e2c5d0853d05ce2e6c35393db0e42246a043c05b0006031c55d811117323b545d086cf05ce28a45cd886b0eb251c47c5803f8a7a2bc201cc0c701ca21ac3ac8a0928e100160638459173e0014435400783c245f2002c7590ede51c45d087ef0c661f1c4b74003800e2cac0028afb00063514587400380062c9c0038ed51655000e0038b2b000a2bec01c8aff00062c7c6dd886f203e2c0c1d78b13160e092ca348098800b001c59580051daa2c9a002c0071656001480f8b12800b000c58f803915fe1e1c0038b2b00a621bc01f8b0f018e0ccc5818e1b000900fe0018b1f0f0e001c59583b507522c0c583824b1b2250d4a349678807300e40038777165500f681e803b8ff652c201cc00710d62caa003c0071b92415a003c003163e0a2c5898789007200ec4aa803d161e001c7b68a0f0cae34dc57f8b0304c22bec56480dd023d001e01e8b0f1436000c58f828b1626001c43188d51606391c57d83f122d1001e0038b1b10c2016c50d916316661a9c01e8a3d1516021c553803f165e19049ed8e472502223c36d85c5067100f601e803b05762c1c10c8b1b10c62c0c19e839d070e26ec4f4803b007e194c91c86a70529086615d8b07002a2ccc0d0803d00e208644dd42bb834226145458a1b00062c7c01e8039159a218457f8b2f2a3619043908c6c851700e401f828b15f614bc15d8b1b20ae28b44ff856d0ef21dc457f8d59164d0aee297803b007e190450d8dc90c9a3a4416082959b162cca145c2950736157c088805700062c7c4318b0307660edc1d08b0f15fe2c1c3c5824b05150a5601c803b0a5e2d9406e800681131e2c747400587462c1a001c03b007e0a5458b800316660aec160865514522a3400288c911aa2cbc5878e2f000f218c5814005852a2c5c01d803f05760b0432a8a291a1a0be43af876116262bfc4318fe31606391c57d400385f2000c3ae8b2a800700fc14a8b1700761ac432a8a2913da2a340448007000a000c5538861165e19a4336888b111e1f043df817115e50be614a8b17007a00ec01f886b16560b0432a8a2d14b61002160c6b10d3e042400a8b1a852b0a5415dcd9316550a563988030843327a482b4205868e5bfa100c50d20f1067e3c288f0821b016c6e4864f01fa34246b388af14f60df44b640ef8c7a12ec18490ee81ab12bc20b8419018a131406a84af02a231e43d488c111921fc47e891c081b341fc5d940d5895e106420b80c51f9a056c0a88c790f52131446088cd11921fc43ed82a300fe3f4405c8c39182a30ac6108c450e16035429985f3180d0356610851f0a7a3ad2062c2ab0546056c0a885ad00fd00763e2886111ca21945dd80ef18560354385810d114a3e6462080c500f601f406c85d10d1e176c87887a90f5e58ec61087db0fe64abc350801d0556574420c813d02b619b428f8a370a7a3734578401d97ca0ab419f801d284a0804b0040c58f8a21844328bbb01de0354086819f0f524abc06288e50f8a21844328bbb01de0354086819f0f524abc3ed87af18563e6462088a50e1643c410283310fa2443418185070a0622846fa849f07ed0816348807f184205fc350820117a20cf4a12846d090a10645f24201950e40f45f2933b1711067e077886118561f144728865177603540868f9918822294385859d033e43c4100869100fe30840bf86a10cd228dc4f589a5265a0cf49768be4840323943e2886110ca2eec07780d5021a229419887d1060618dcaba8503255e11b40db849f1bea574a0cfc8e50f8a21844328bbb01de035408688a50d1a409c588801b018b1b2406240ef91ca1f1407787ef0f52067c45285d10402406c64d86870c722bb2100c7c50fde1ea4472819f114a174443080ef17ba2e8c3d58c0710ca2eeca168757006a080c17f8b8904aa40f4adc85b30bf25c7c576949b1cf9067e07787ef0f8a1ea43d5844d1a36117c73e85ad0b52155c3ab40d590c2301c47287c5040222940cf80d50d16326c3439268833f21843e288e5180e080445288651776067c19e833f17a22f94a6f94f7092a05fc7e6883320ba2b120cfc19f180d0806430844d17ca21945dd833f033f)) (q (ReplayFast.packedGroup 6 0x321c4ef8257073206b49578d530035277e3c187ef10a503464318bb110c2305c0538c0d01122e64609939517da23b4068829b87b2367424a89df29bd03460538c0d01122e644308c1710c62ec4609939517da30440848a55181e1ed46958213178e0e7c70b80d108da3f344078a470f123e2c0fd84190aa6154414d815b0035291e431808924d5203e47681e1264503464308c1710c62ec40448b990426042460987b51a562f1c1cf8e17087a10fc0538c0d272a2fb44768a55181e2b4c0688b7f1a6e07841f887890a02016424c8db481a3084c40789b514961ca438680d093931ed418c8da08c2302245cc84dd0f062ff469b85f5806a2dfa249c08917321de43b08bfd09ba303a068c3b710ba1c3c068445597da02245cc8611178d10ae3f18670814f21a48788109014e2f1c36a80891732305c837842b1826218c3da8d2b17624f6c9f185b12842490c2fa80411b3d10ae36a906f182e04240538bc701122e644318bb108aa490c5f68b7f00825b447c28640814f0dd4434842b17fa43c4297810915a6305c24980a68857042436a906f0112218c0d08861182e046c0ae89c907b236740788e9114523434546842b2529272636a808917322b4c5f691c907d638bc32e8759127b2a4454a85859eae37345384089814e27245f6808902122d345bf85851fc62ff42978b43182e190450d8f571b922a44788815d182224f4baf49c99686305c21b808902122d345bf85851fc62ff4297864114363d5c6e48a911f823c446098c11139224f602e869d148d02265a68b7f0b0a3f8c5fe852f011230345a18c1715a619042498a1b008224166848dd68b0b241460988eb17da2d0c60b858517fa029c29791d28b0b241460988d1168623ac5f68791182e02246068b4d16fe19740d085851c5d24165a18c170f6a24f46078a55021223545f681a118da2a445268f571ada48f44828642927b0044608408990c22d345bf8d5918260054084865b182e29543da8c0f01122b344768011127a087cb614b4d969a06825a7d44b11592d364308c17169a2d3c210842d02ba446454883ef182e222c50787b30f6a304c3c8833311d64dec27f8499255d2d4e83d92d4969f218460b80dd22824c1a5a6c0dd1c6a2fb25a5c48b22452d1e0e48eec968721a487849c982ba555c5af88bc856b12ac45f860b056a36340da81b113912cde6298ddd166d2cee59d8f3e83db22fc0f687a8967f00542508d2896770dbc93b4b37a71e22f425d88c085eb028404e812683f33cfc93b849b2fe6180c303857483eb07d40fc82f4966718f44c0823a86ff337c6e4837e8267075ca008132965f346c9754b2da602006a595c69d0cf641ba25dc4bb100e2452593c9cd0f612c7e1198cb5252e11b46518108961f2c3c2cf44bbac6212ea58dc3e72a092c5e40187b0962718748dd8e628a272eb42898ba89623049c00d95d911812c3e5038670960f374c5ca4b0380ba30d257fc24521752bee7fd87ec922b12c448a4af38382242a577c7db0f562bb610f8c3295931144a634abba8ae283a55ad5951865283e051888a92070e541c98229141d1f863f08902955f0b044cd4aa79842599c34f80b918292a064c0863c94fb41cc5d18f4b17a10dfe1bf865094e329140cb40479482011a133c06b04cd291e6078e3f17f928e63728966941f11b45074a318a0a026420f46cd946e2a4454f866d0cd240e436649358d1e15a2161c52f19ba1c9c1618934945b17e42b44a2ba6ee47b2068c213151a35f497183670ada03443644a2794aa2e72507caf527b108163588a7d1825000e0018204821b000c086405b80b63182504c00300b62de24e1c00300b62ad2367c00300b61b3a1adc00300b60d6a4ddc05b1fa90fae02d800307d501d6001805b00e9268602d90588573000c15c49798006016c6e0404180060102249c05b09250af602d82bc8a17000c28545bb80b616ea4b7c00300b63d7a273c00300b6139a4b6c05b00064a324aec00300b63eb2117c05b000608ba3f6c05b00061fb213cc00300b609e24abc00300b6491a16bc00300b60b5a366c05b0d99255602d8003191524d602d89789263016c700492d8006016c670492b800632aa494c05b00063242493c003235510c602d84308f7b016c3de423580b608d2492c00300b63212107c05b041d243e02d9348921b000c982490b8006016c51349078006542a482c05b00065312480c05b00064c4247ec05b258923e6001805b2ee5188e02d80030c4523c6001805b1ef92386001928291a7000c02d8a2a9193016c6d2489580b651ba441c00300b6389a222c05b088920e602d800328b905d600181749067000c02d927a9023000c02d8f6e8fd7000c02d8c828417016c001820a8fa3000c74d47a18006016c8a4477d80b63c9a248c00300b612423a5c003228d1c8602d800321d11c56001805b23091bf60018f0c8a4f000c02d85268df7000c7cb42c780060b1a379c0031215003e001800e8dcb000c48346d180062402364c00312091a3e00188fc8ce3000c02d8c5e8c7b000c02d89348bf3016c00189308be7000c02d890e8b1f000c02d892a811f000c02d808e8b03016c486457980b624b2035c05b00d515b602d89288ad7016c493456980b624922abc05b1e3d144e8618b7489eb2d345f744d39ab25b4417d44b980b6000c8ad86b12632) (q (ReplayFast.packedGroup 6 0x3ee26d80fb1602047226dc015181202e44a480fb11a21d643c88783174a30b438596f91c7a3cdc11987db17a6333c55982b517f205741048d5c863f23443c18a7881f7302400a8c23017230ec044929f14823d5c6c040718bea1a74038801720de03ec191815d10c6004408d430b8a5e3454890407180e241bc27a84db0c220c2c468831f272a218c06c431f863e307a0bec17d20b9136e27684db04b601c4044830b20de234427a88890e16218c0c180d90f6a1d6c637843715222a4cad48a4d1e5635b468285e9041a3afc359909f134a2ccc1a1877d0e7d13b6038906f00ba17d21cec0d701be24d2038c30b09ea222405c88f702120c8c0ae839d028213b43c8803110c603648b989b500e208a486085f489db0c8c276815c873b0c8c0ae839d09db02e4bfc439d81720c2c44488f701f639542fa430b8d3a13b42fa8ddd20de36bc2fa84ed0d3a377408484f507f60e7418587db23ba583a1cec69d1bba41bc431811b1caa00c2185c4f509da1a742fa8ddd021241bc185814110c603641ce803107f6430459282291cfa2d7468f89b50f66506a26dc4db1835184626d8b9a8bfb1bcc77e44ed8bea136c27a85fd02ba13b434e8ad70c22042405c88c1117a3cfc044846d101212ec60d86af02820d144318bb321c60e744698a908c2317f427684f502ba2224a1887db21f20c2c3a793bd151633fc23a88690f42229c837869d226618423d0d54118b639f457746119b6e06822fec3230d3a41bc46088bd095e2c4440385f589b63072276c4db0f6a307a26dc6a70d3e042405c808886170c2c26d86a70211136e18580b90d3e0222185c4f50d3a0c2c26d84ed0a8b230445e84af0ffa2c42276c32320dd136e4448c1f09b64fe434e88c1117a12bc58888071839136e3c58e4317350c2e34e815d09b641bc185878b2ff1136e27a815d084e136c2768863208a60fa276c70b1835136e3ac869d0f061e2c60f8b9b063239e477c4493918222f43fe8ec2814b0ccc3c380a50e9912463cc8a5708ab0dec2004405894a0ffa1c3cbf507522f3a17eca730ae107460299017026e074408742d18f2618cc2cd425984b2323c65b42a78aa618b42cc41a5834a06b409c419f851a0b44147412f8f262b7a068c7850fee067ca664089a12a068401780d1025e304c0448b99054e057459090a7073e2dfc22e8bc6854f304401780d1002e23540978c1301122e641fd86cb1002303c59f8491178d03460688bed025e304c3da8a9118da0682068cbed025e304c3da80d101122e6490481a082ab0ef465981552406471421c856b05e61f420aacad5111904be60880891732218c5d8812f17da0ec41098861182e00bc46887f11bba22fcc0d815d1f0648d425585fd178e533419e8b590f06269c6078c81163d04be4318bb110c2305c01788d1103613040978b7f18223cd42b287f102ba22fc8b9846d1eb904beb688bfd005e14bc0448b9910c62ec410980d11ece1c2c0aa8c0f0f063bc2068c0891a56304c0178b9911a21d643b08a79181d00be04480a7181a00bc6958493182500be068815d01122e6443490f1182e00bc5f6886330362ec2017c1a1025e304c0538c0d005e1844607402f81a20574434812f21e2305c216833f01122e6410984c11826029c60681090e1617d45e383d9005e60345fe412f90c604bc5d841f38fca0a9a097c0d102ba0424044881b039d03460538c0d01122e644308c171822218c5d880d1025e2fb422a9395182623a424993e30f6607cc25484a7255e006c3179019070d07ce0978bed014e30344308c1710c62ec40448b99272a304c24993e30f6623a422a80d12062304420289df05fa01fc151920d192a07cc82e87f515890bf64308c17021204bc5f68c1101122e640538c0d10c62ec49ca8c1311d2124c9f187b301a2115420289df181e2a643df87c105f62ff41d8821315a605ac0be856b2d5e486412b839107be2dfc02587a113ba3a2c33885450a5e0bf2202c2d3300e11ac0be9218825f034421080891732218c5d8821310c2305c0538c0d11da11240978c131a561ed470b839b076e0e7c5bf8bc728f61254a4f9096825f03442259481014e303447684c10842218c5d88c1110c2305c08480891732206c09784db09da101477790550f06303c2fa832b04ae51ec5e345f584260cf41cf8363151e35f43e082b8880b0224017805917fa2e6495784050be9136e3e38635092623b40448b991762084caba89df10b64abc3c781d91e2614141f8883a825f52043e38499092e136c957818a81a3218c5d88861182e029c6068089173203445238bc708aa04bc3d9884508da26cc607878309ba34dc927484590c2305c4318bb1148e115406880a7181a23a4608812f200e077c92d8089272e140c186884514e24304607412f90c2305c4318bb1148e11546088b4d025e2d0a5a6c861182e218c5d88a4708aa029c60680d111d2304495787ef093207646078503061a29c25a1c08910c603444308c171762291c22a80a7181a23a40c5830d14e2303c3c1873894e3218c5d880891732291c5e3839f067a029c60680d10926084c385823304d227bc4c3418baaea18bc31a818b0035291e0538c0d01a2124c47480891732218c5d88c1110c2305c14d8bed27c61ecc52384a9094e4abc00d862f14060e1a523c8e91f9a105c20c82a30552) (ReplayFast.packedGroup 6 0x308c6c1802f185a1c2c01a800b0f1e310c1a88353174a57dc3b08f670a5208bcb688bf9246e056c0378bd316d201841ef8db2845f2bac5c5935f01ba24dc50d8dcb19be37242a593cf045d0d4e12d803101f6308c6c1802f185a1c2c01a800b0f1e206c2af8c4302b601bc5b4806101e20d4c5e992371d1a51b21a9c46d1ab50c766be90b306d62f9c210829a8017002c19180fb037a218cad341bd81d600c20c0c32318c63832037caa3148a2a7c01a82070db619748d18b8a801703ec6218c3b006a00bc6f9800b00de1e547b68c23090230b45668bd302b615cc746853d17163f3c32e82071155056e5148dcd1a1a2a7c32086430a522572037c00b01f6310c6f9802f18762e944318d25177a056c5c580dd076e06046168e1100de2f4c1ec890301e2492c5148a4b1a1a35f4772883280df0edc07c833d00dd060601a80fb10c62ef40ad8b8b01ba310c6f98dcb0a7a1e247e780fb188637cc8a188aa82b700d407d800b188637cc01783f10cba056c0c081bd0f1234dc6118e0d040e4c6445787db043e3f3c236906524da154c58e8254840f2a7c2c28aa2837b30ec07d81bd188506060ad80fb1876310c6f9802f030206f648b8c2c830303ec62180350f121d4c3a7853d0fb638c20adc00b07e200d407d8863005e310c61d822902b623b4ad38c2328f612045e98c2d0f121d4c3a7853d0fb637441c088dc82b708a401a800b07e203ec4318bbd174a310c6f99169185a3844385823317a60e44a3d846d29d20572005c0fb188637cc0058bf901f600bc62180351ba643b498c88af17a62f9c3ed8e11043e11b489e878910c63f3ca14855107ca37c4818805f82b61062005cbf9187603ec6218a9f15423734795857300161f8c2a585e7185a30d402f8ba51a4a434a005c0fb005e2a7c7ab9091188637cc0c38dcd0ae614f45518a4515423cac5268bf9187600d42af8aeb030215ac3dc8317037a30b43c4800b0a9a27c45098fcf1f6220ac5d2861f0daa1b6c47b8fe313ad002e07d8c431b9a15cc7ab8aeb00160034294870d040e142a0c0c0fb005e2a7c7ab9091188637cc0c38dcd0ae62a847958a4d187600d42af89f303021ee40de854d0a521c3432282078e5a35720decc3b18862bacc1882bd122d061e54e89ed153e3d5c321816f0cd906064f980fb005e310c54f8dcd249603c42b98aa512322a845fc8df318762bac2b48187171606045e9858b01fa03fc470890b143e269491b844506ee13420c3c5691eae3aac079890b0ce223843f2847d134a07d44ab8645022e044c26b4181949a03ec61d80350abe0f7c0c08c2d0a9a2b3443185290e1a57dc692872a830330ec62198310eb6240a01ac863006902fe5ef8a7b0ce102a63208a1b1a1237244f28bdf14f6492c33680bf0f7900d65de81812bee00d461a81871422302407d8c431be63a1c48d8c2d0a7a416a01acc09174a1de402c80a9006a0f7c07d8187005e28446218aeb187610a432d81bd1dca1cac292905f0e1e0e7486e86450762286c5fc8dc903c23b8492541bd9492156c5284181815203ec0c3802f1812310c5668c2d0e161d7c0c08e11145d060601a8187181203ec6ac8c231b063a1a01ac0fb015228446048c4315d62e2c02b8863177a552c01a80dd0c8a286c5108a2519be32e448c8acd185a1abca20870b0ebe15bc1a08343040e08541ab835317ce18441148fb508021cf461d85410fd2060436884e717f2267c0de847f063a133a308c3dd07220a1ca3d846d061a13445fc455b9b92345c9258a330c89061e61a8c0901f602a46318ba50ef2218cafb832302ba2ef419f80311422310c0c38bf92bf60ec42118b0526c626b44e389dd1972101c87f9103052630ec126c7b31a3d061e2ad861110f600c42ad86110f0623b405483d918c6016443183232a960784126903d030e04e434294d12f864562308c0a918c6218c69b954a8ab703ec0548c6310c60b3e19191348153218c054832302ba0b3c308865b0ab603ec08d40a9859e184432d80fb2a9e30240548e870a7a30b42148783193110a62148c3a8ab71d1c2ad8a110f4203ac60b47a197162f4c07c80fb1886492c5148d0d10c658d23a3c55b17162f4c50887a08ab70b3c60480fb0cb6553c3598e8718590b3e40482cf0d662e92167c80901f6310c5e98a1118122bac3bc8d5d059e0c8c017855b17f241ac6118c350e8e30ec6f989548e8f23a43c190c10452084c1cf833d01f6310c94b89b51372292c4c59103186a09a43d9830d13bd156e404861107e2156c4758783110d156e167832317a618446ae839f187603ec604842907e2096c02c874718110b3e6ae825b1012184407d8c4317a605742ad8bf907e205741a882cf1476221a2adc213073e30243bc80fb188628442118b0526c6269c61a89dd190243fc5ae8c3b04522082214c55b085120265e981a1185a3024403c33d2e251e866ae80dd067a1aba075c01101d518465e98b8b142218440d080dd067a1abc359c01118691abe616870b12b118466048863174a424c5de45f5939617e4bad406f985a3844385806e8bd34ac426dc61f00d6286208ecbf901f6047462144299846360c764411d864610a40ae40fb823a2c0c07d84db186a200443c8545817220043a7874d0aa6154491d84ed85fe31d215ac015056a151226dc0fb0f12047200bcb3f002d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c464403584d6000c08e80fb027e206c084803101121a842af803515222a2c54a8d0913ca291445588af14f619a433696b10be2066c3858671134a258c061814b00ce05b42fa86dc806b09ac001811d01f604fc3c7810900620224350888f006a1974103881b021222bcb588225034100d6001810904d600d4431851284d703ec0188003023a04fc3c7810901121a84260886311d65b4408d815d04d622ac45787db08da49fc198832b063a223c21082b8863b1a8453d8a91152a3d5c5228f312fb234e485c870b1ff2243431e42b991161ecc42886330c5a01fc65f801a84d71a8454f8a9d030e3d5c5468d390c86222c44792e3112a037436742538db60724367422f9a12279496b42258e1610dc21e8bc3172a0cf41cf821313de0ae209fc10900620224350888910c64ea409f8105037f289c52a8adb007104fe44490a5067a4d8471680dd126e3a9438e92f681f704fc3c4811d021201c40df82251c1a0c8c11785530aa203ec455913d0fb61d3c91d82a904a903ee00181bf00e21e2407d865d040d08be7c5874d0ea6080c3ed880321ae37ac89d41bf827e1e2408e80030212218cb68811b02ba0c8c0df90fd141e07469a68a90837f14f42a9855127b61ecc051801321821fbc12a8203247504fe3c487310abe000c084888900e204fc58488630646060c0448dab0f6a2a444c9927327b64bdc8f9802901ae144209fc731021221a4431889d064602240ad8ff5247214f448990fd0146283c4c9927325ee2a4406b91f30a210476001810911121e540d08351023a0c8c044813f037e00d432e83f300a63f8c00888f71d3a283c1538a8b003634244f281a52f7a4b5c9068dff1086074423541bf827e04240df8011044b2224129413f8006042408e832301121a840d08795111204fc26081bf214a0cf497e804114c619740ad9295147e065a0dfc0030212047419180890d4206841a8879511120ccc47596d124fe1f6c4558a9f153a3d5c112413f8006042408e832301121a840d083510f2a00d432e83f300a62aec09f8021227a0aac8e68a9d0aba1c4c20d413f9e32517cc028a85145504760ae8003034204247888a911eae45cc54e8a3f14520d443ca807120722c34bec40fb953e2a746e68a8d1b5642da01ac3510212000c03891d71c5e52d44828a8a8007218c07d80030f1200c40448c1b0e16047444493f90f2a2e6c3ac8c1f0f6a2ecc09f85b11791000e08e8c1f0f6a03ec44480350062306c9fc870b0eb606fc5e4800310c623545d985b102f62e6c7f18e471701000e08e8c1f0eb61c2c3da80fb0abe2b5c5f7888b275a4fd45488a930a5214c41a383490006293475f8f2b0d1e285c3ef89750c3e1ccc4178317153506fe0448863027f2ecc08e8c1f0eb61c2c3da8ad700e205ec7238b8108ba2fbc637843727ea4eb46938a91151656a41a083430a52295c5358a4d13ca1b2448087df0cda04fc31e417b8e161ed450d8a211eae266c65c8a9117c500d608e8c1f0f6a03ec01a865d1702218cbc58bb2806b05ec044811d183e2b5c03881bf021200e401a41bf823a307c07d81bf10c62af45d98b9b272a2fbc1ec88d5110d06fe07d8c1d030301742a2417b823a02e40848323183e1ed4038818123362a74546886321c5047607d878f00e2047460d817b184a234443181a10e1606fc32e96d11fc6221c5f78b9b07be10dc3788bc8837f306c38588d1170247547238bc91a2e0ad4996815c82f7047460d807101f6218c0d0870b037e5b440bd8bef0fb6396a0dfc071170247547238bc914363d5c6e4899b1522193c8228e2f01e242845f7417b823a306c38581a10062022403880fb15ae5b445f791df086e4c9471792371dea0574236847f08fa2a445e48c1d0fce47cc4d283df20ca18f41a183932e3e1424364411d81f61e3c08e8b011849047608e8bef037e01c44318bb3266205ea08ec1bf011201c407d96d110c6330c8ea86431792286c9488dc902123fd408e924a837f01c407d80b906460424431815d176645cc5148a9d037e193c325811d81e214f408e41bfa1da2fba08ed6d117023a345e483d9209e0e4c24f87fa81f703ec6358c1d17fe01c408e87832722246a07dcc6b183a2ffc60f87710f6a03ec61281a1023a190402e8a2124ea2e6a08ec11d183505ee21b8ad7011238d499286cf1dea035c23f847b08fa28a48ae87bd249504760388e8681f7218c453881b17fe22245d993f90efe00d65cd8011183900beb898b7c801721840054025a64e2e5a005c0fb188600d4005802510c605ec01784d309ba2b340de826a805f009408e86b3005d047607d954e805f00d408e8b8b0cba05ec07d8c4318462fe4005802510c62ef4398878f037e2f9c191802f0abe056c103931914f63c746e9915d04f104760bd80fb18462fe44318bbd023a360c92f417b81f6002c0128863177a00d43c796d111d62e2c06e806f1846553c0bd8ba52bee0edc9218bd307b208bc42e833f17ce0c8c6ce831d01e228a45b4422f86ce269c6e48c9f0c9505ee01a8025001603ec037954f2da22e2c4318bbd159a490c5e9406f9eda1372012c03500161e3c616870b00de134c31b86571716218c0d080dd045e00941308411174a57dc5e9853d02f508be037800b006a23a443186570f1e221c26980fb0062310c17d83dd04d501be6ae803101f6) (ReplayFast.packedGroup 6 0x48e431811d00e2005c01a80b90112000c3c18789220223fc188405d90c600d402e80a3023a0744445411d80e2000c01a811d0f12197400b8181027d04760c18017006a02e40448003034201c4091810501561d6443a92771dbe0472091c8d11a7d02ae44480ab024614f419e874d1002028c507899327ea2a442f68f571b3d060e01a80710306234445b8875020a1d3429e80aa8307060c03881a1006a000c0cb878b00ba0dbc81a889102ba43448314197830601c40d08017006a000c02c819b0f0621f443d97bd16224e2440581bb231a3bb40ae84370d96065a0cdc86306de3b0481a8f3f0fb633640828e050146129458982a48307005c01a80030f1219740c08071027f028c49e888a823b028c08e41218b82476a00bc035002e048409f8183033612ac45c883f1d821e0c270419b827e04841ef8017033621d414f8b1c833700d409083df03c9060e1ef88b51176079209fc01702420f7c01a813f101605d648a8b1c827f005c01a8175122a366401a817509424b6400b948b11a22b34bdd8a95148a048401a88d1020a000c00b80711d9212cc250846d06762fac5cb86bf027d05d64638034824332f401a8017208e04840ba80b9111236ac0c1417591161ecc1e94121806a411c0018071152a291400b803502420c7c0cd412180062a5452280710db2183c36d80351522005c30e8f570c8214846e691a30c962df429e8789157a464200bc12110ee005c43f8120802f00d400b904702ea12ac0ae8863034259ec19f93071eae26943858f3082eb079401a4017806a05d4090865d04a60ae45f588d5002e300a15cc863086e2eba129c1210cba05d4600811100e20dd401a80b90112000c4478eed15222a2c7ab8dcd22822794320864f0d4a461c33485c103260404100894c82eb00d47408f57152236ac08281751d9a05720cdcae319662fd20aac64b1a7245ec75441218242222401a904700e202e4044800310c606840c1815504a6066c4478a8b19fe2794334859d057211b425588b702ba4074b8e92131ee90ae61c980f10571066e21b8bf103361ed4385835727e90ae644782b5952209ae6e6923884a7055401a825303c905564318035208e04841ef83dd02a9094e01a81a10242411c23684ab122a12c40ae901d269e3dd41498b37097636fa0f2c8c120f63e22090c03511a2094c25083d9024211740f28f731181094e01a817502ba234443188890342094c3c7888707360f7c1ee8ff7202608247904253806a59ec4688d8526ea3a04ab5928e83372fd42d58bf082ab05545fa8bf1175a2e5410985aa82ab3e04001819b15222a4c54a8a971eae3cac52289190b963cc40aa84371c8e081e2bd8b7282ab2dd45c78abf03921d9c18c87b521221b840aa88268337222c71793f0832f20dc5fa417591a20ad20b7ca9f153a2a8c7ab8a451a72094a05dca9115162a547ab89e5148a190c3368cb319fa02ec070403582de00d41ba8003021206840ba815d06460224350820704d6066c3c18191143628f49ae8e8117d619740cb41919a1227944578191115509ae3508e2f086e2a445458ef51eae34244f28a7b17be19a433685f10ce2258c50380a714d2191a0cdc10902ba0c8c04486a103420dd45f8819b143628f49ae8e8117d619743c7819782b6065a0cdc6a11a1227944578a7b012619b40cd8978840f0574191808906ea1304475829b0842223c77a8a8b1a122794457819194f619a4336819b0be225e20bac1a102de206c01a800322e63c4454e8a8b03420cfc4318109023612244cd8c6301121a84385888282df000c0d0803502ea2a447ab8e4715c606440ae842d15162794084888910c605bc89b811b09122b3463188df011222ac87691a70fc61bf47764191800600d40ba8a8b13ca2a447ab81091112218c0b7837507f60c8c04485cb0d4219a4336859d032203ec45788ab14f6066c3ed87e3162a25e426090308323042419192d7011105d60848863034205bc4478f110842057419180891b56172c84392d682df2a7c54e8f57151a36ac2e5411d9626300a075cbaf01ba2df2053c0bb02de052a01ac0350006042405380eb01121a8408e817515862f145e582070e1638ac3af8a1b1eae3ea47a187bf0f8234244f2856b115e29ec336819b0ce105d600181090d4213040ba8a9f153a3d5c54689ed1116223c334866d0b8605c41628e81159e30042bc870b139e269450f833d088105d600181090d4222ac3ed817514363d5c4f28a910cd2222c71d8a0e82eb042400186a111561f6c0ba8191146e2a4474f41919d02300438589a5067a06820bace8118050476001810901d6022435080a7006a1cc408e881b02ea2a445458f571a120644103ce81178905d647587831116283c3d980110fde430442889d518fa095410187ac823b1cc408486a1023a05d46d591f1179e286c0c8cff9110505d608486a101f62a4454a8f57148a47c47648acf007200445cb411d953e2a747ab8a8d1b5647c207dc21f1de6283a075c863006203ac16740a7806a000c08480fb023a029c1918a7700c104fe4318bae823b03ec08486a1023a3a0450d8d0d1eae279451f8a910cda1b6c445888f03220b144578a7b098e2b2c0ba411d978a4f745f540fb953a2a344478a9f1eae3a045f58437034100d6001810901f600c404486a104d600d47d591df17e2)) (q (ReplayFast.packedGroup 6 0x1054385852f044a47d4983401f803e0044082802f004a0164001865b002a00d40bd8db511da07841f897bd034a28c200fc03300220414017802500b2000c00a810907be38340bd947b092a203c57082510896007a019c011020a00940d0802f1112000c00a8109144e1dfc9004025800600440178889002a04246ac8105004a3d4c9004025800600540088d59020a1ed44458a8b1a121e2c69b818280230094019805d25ee068401780030f6a00445488f5713563cec3238c050e4a1be466a8bea8023028c00887b5034200bc001888f1c5e01bc2978beb0df23012037c0710df22fac0378bf080e33014614806f8ebe1c2c7b383572e2501760198025034200bc00186770c8e3d5c5488e2f11162dec3da86f9170d00ce01281a1005e03ac06e852f0066222c548872d0e162e140088b82806700bc075852f0342035c06e80df0052009400180a30f6a1f043df8011170e15a45c186f911c21d7c5bd91f515c900960d0802f0006005408480710112009451b8a911ffa47bc788888b141e1ecc3da87bf191223a40378e2d25120cf46668ab716e615a410989610066035c7a888e10b3a496402e403386ce269c4d7899b1a2e1c6c3234025949a3d5c4d58d39004a084c04880dd076e191c55c836b1ed600cc21e89568123084c69c8b7d0cee1de4881864719ba14940564071834200bc191815d067e10b40488a91149a26ac0388ab716fa2dcc33b87790426440c66e852506d202b63e087bf0e1e0e72038c09100e22a42048c32302ba00c40d08003002a04247cd80912cde1ecc05188e90f06383a038c1a101ba0c8c0ae842d067e00bc7ab89ab23663822037c02f1e2238bc447815d08420a6c791405d9ffa4a2419e89a51336266442f8a9f1492286c52d89bd25ca00947018ad11a0a1c84765402f8006195c00a8109005e057403784d311d21e3c44381a122e628a402e82fb07ba41240de8089264a04b2037c1a11112000c00a802f00de04240ae9173006a2a740c18031040a447a037c003002a00bc7b680359c1a0422017c00311120fec191806f00e213047b680ad034203ec7b688ed0cae09840178789006903ee0018015011204244398dad1eae34e435887b511162a2c01c819125fa2dca056c00300e23db4444801500de0c8c04481091a6e04143c48205037d01c64448003002a01bc431832301120424038879502aa36ac5488a8b1eae373468489e5034206041f9805303060814b8780fb227a19a42ac859d1da602b43d482230521060e0848acd0022087c0414181800600540848089111206040968acd26d50606001801502121ac47238dd314c62b345bb4155977204145c3933117e901c6001801502122224037886302aa4ea49b58535020a01c20aac003111201bc431815502f601c67c08bb900e22fd20bdc003002a04241918089111236ac5458d0913ca1ac494e931901f619a4336846d0fb6167409e87a908325d1c720415580060054084888900de0c8c04481051b562a2c684815507be1e24444800300de0c8c044801502121ac494e931901f611b43ed926d163a027c16441559b562a447ab8d39151634243588039160e2e42038ce2f086e2a447ab8e47040e2b8a037c3230cae134c31b88e910c6017403786ff0e0e078c6a3973d030a06a4981406f8cae134c474878f110e01bc4318323002a1b4c26281ab2062400490a406f8c6e027c0f19023129e41a202ec78f0c6e01bc9d884110c0e4b3201ac3d9092a0a6c1c9839108964174b57921904ad00be1ec849505360e4c1c884490896417420f82ff1e0d000e4318002802f2794336400380ba005c01a80b90112000c038802f02aa2ea45da8abf2faa36ac3da875b15222a4c54589931b9a243480a837f0bda1aa431e41559b562a445458a951eae37344f28a451a72190c3209129247219a43368ec90db64ccc0918193134a407405383411471048e32591291d5100be091802f020a005c02e8071006a02e4044800303420554743888917962fc419e8e810a5e286c7ab95ab13ca2a447ba86690fe215942ce87a925864a9a0aac15518025b445f8415591a205547f196d1172a2f0c56580aa82ab23445e28acf17d602ac5cb8791066610142499023209902ae1cf80aa824706840018071006a02e40448e2f086e38d48bb8a9115162a547768f571b9a279452281c10c8219a433693d71f0e4ecc2f681550c4240745098961014d04765488fa904e500be0d0802f002e017403880350172022400180dd1c8e286c5128f5719be37244f2895f152244bc3368e2f3072235408e8e2d24a6460c0ae86cb2ebe1f6c96a818f1d1a372c352917b172215242ab876127b1047601a802f1c8e286c6e48071002e3d5c5488e2f30720fbc46a805d225e1c2c0bd893722023de419984930d96126c7f892d4805f005c02e8071006a2ddc5c18b75067a0474017870b0f2a27bc4d28a29152236ac71791013072234419983ef1bf6124c7618ff1024d04765ba8ab700ba2e0c00b8b7700e2000c5b98e2d01570cf4530870b25a2084c4f7899910be266cad5854b130e28a452b8cb91362286c29886a91ed6458c105405d8156048c00b80350302028c02e811d00e202e4001888b15222a547ab8dcd148a190436c85210c1e464429e921c8157048c4318071023a005c01a80b901122c0488080ab0341) (q (ReplayFast.packedGroup 6 0x1d64a3886d90666532a17bc8d903021fc45218da72932049a0d0c86b0302364c5f880b917de2fe43f880890eb21d3429e84f515e204b451441818fe2235c45f869703021bb446b81a10fe2567c17182f717e10c06386870f12590bde00181810fe2235c37681a12b3e0b8c6158bcb0752000c0c0886f18550b8e05c8f3f036e4b1c5b883011d321d2428e923a8303000c23686ed11ae06843988339238e32940c0863705c62f441608bf717ca1c2c4f782f7136a242415b8b8885c71d740d086ed0672471c1718bc128aa2f5a171c1a111ae1bb42368339238e32940c086370e620b8c1a294550e1627bc4da83670cb20f4cb118cb517290f4e3c9940885c718dc5e1886d07ea0b7c15bc79300a619649bf4181800602e4044818102221b541e983dd1ae62b9c1608c0717ee2f9461f875f084e1c2c83682e313de266c4d28239046e03fc07e89db1492271c4e884070812050c1ef89690ad2073415b84ce87bf264434781ef0a490f760018d7317a10f4e00183d317a2378c5e243d387a61d741d48bd717d60d14385854713de12421e9c003188e02e40448ae70582301c5fb8be5187e151c3af8427074a1c2c4f7899b134a295c52489c708022744204823702860b0a0c0c18105bf000ca488bd105be2fda0c0c18100061c2c66482c1273a2e221b6c00317a22f9449f8b8886731fc498942ff800638ac603429b800602e40448aa70cd1068646b833882fb000c43380b909560f740be83dd095602e4050829b05fe2cf41b6838082fb06840be8b3d06db0f441b686e2834337fc1e981a087bb12ac1c9839b10de0daa1ecc0b5300e21521e9cdff055e01e482e426184c21eaa0dec003117e06f4463439f800649dc0de8fd08707000c4378c3e8703000c433437f87822e320c2c0530f2602e431b8659258e1c1c37f859b030a176c34c436b800630ca1b3c00319922fda1abc86f02110b8e1a2922284bb0974171435394c21c2c18f89ef13ce56ac07f8a5713d614c40b48b0f0cd1079625081e4867702e40444323838e2bca090c50d02410c7e56c864e82fb080c0be8fd8805f00bc94e431da00601fa188d0c9017d05760ae8be4821304246204305a6ee1ebc3d591ed0c0a089a17dc42128fe13642de81c70ad10b262b593ae832b1df41a189ee811302240ca8bb083f74d5c3d441bf86861b22044c089182a06fc6f68bec83a3126c7e841bf83a2303c0448c15032a2ec416481bf07722e64125886b1c924564862946903f50b260448c15032a0b245d842cf919e4d6c6cc8562859340ec5e342c7889a233c24d975f117e4b540d88ca880ef17e403b862281a318dc46b80d0858b17cc7ed42b984262c62152c8530dd6215214dc22702fb05f420f427391de402459742618f52031615482a3018a006c2d49367131d095e2ec8f60822b239c68d8db109fe077c08a425391ce229438281df18f1082e24b9106832b0654105422586660f8427f42238f7e15aa10fc8db19ce50ac251880b0035082e4328c16832b022460a819510dd081e89b85f9086107ee80f8bfc832b022460a819520fa2e620cac1fb0736022460a82070eb21dd43ae8bfd181e082c5e394c3032a3642105c089182a0ea41d78bed018e2dfa103c08910d630520fdc1fb176108161ae888c83f7022460a83a3178e0ee45cc83b517da07ec60681d1181e457c5ed9173153a21ac3ac8e4b1b363b6460c41fb811230541dd8b7f07462f1c1dc8b99076a2fb41cd81fb218a21aa0fdc0890d5630520f1c333091d07460448d93182906fe044886f182906f696388fa834b299c1a3838282ef05dc47e41a182fa105a0cdc4f309f20dca0cbcc2f0172303a0cac38f2261064e3f7885483230aa400d418183022032005c70b08020bc459940038006002a0c1c70b0fba1dcc54f8aa1149a262475f8f2b0e5609c4544882d0a4201247e1418190d2000c6a5417b9b262f2a0aaca4115222a7c7d486d91116223c16385c7112904ee61f8bd312762e2a096ca8d13da3a7a082ce81180d040e6b787f71a7e1d44303891481f70f9c7bd8fdc81d75cc449c40ad847211dc1c1409189a2065426c402b8c5e18d4477883108b233e40d481df16e2040a013c027005609c2041c1e107a2111c24a850111de1f3a037c69f0db500e604789a2806b0fb48124033879a18d43179159215900c64308f77186500be6798ff4804b12149ce401f850a14b2001c8630005005635880388023379494e4003805e222400180150342004432d802500b2007c474803500621e0c443839b07be01bc39c874f0e9a00cc3d98229060a0bfc48881fb0a3a22343d88a91245e26ac4db8e41082e2bf40ae858307062cc2037c003002a004400f88e90cb600c43c1888707be00bc0128059006a04243ed87ef0106028c6f240338e9e1d3412a8021122100c6001802f0022009402c801f006a23a440d865b0342222400a8109006200cc1ef888700ba12dc03792af014218bc038900703ba04ec0c4870880e31eaca1e885680df0174369801b00de07743fa90072aee5b7c3d5406f8276212c3838d4703125cca02ec1d7020e04e201ac8e90cb634dc0f083f1027200d402e97bd036a1414426848280bb0fc40f088e9165a36d201ac65b03c20fc409c8ae111d2027c3178db509061c2430186070a76062428f80af2e3d00ce70188890816) (ReplayFast.packedGroup 6 0x134e33c8088899b19ec04444c7a0ea12441cd8bad07822dd426684c7203e2ebc029949d099f1e3469d84b92d563502266d0750922092ca4e44c7a93a12441da83c116ea041c83a839b1a7512ee3418088872f090c1cb44b984962d540cf93091f6506163c9943511ae061225bc27b06ce05bc95d81aa894b364c437817b82f60ebc5c144a3884643ea09dd1752071000e001813a8927000c55a449180064f92241c00314f911ae0018e2488bb000c553444980062aba0fcc00303f1111600189408583000c160405b8006016a14ac00305291106001916e886f000c6fb443180063bda216c0031b5110a60018ce28837000c68c441580064702208c0032ee9102e00194a88813000cbf9440580065a821fcc00320550fde0018c4687eb000cab943f3800656b21f8c00318a90a06001828087df000c8f443eb8006388a1f2c0030cbd0f7e00183f887bb000c47943d980062e8a1b3c00318410ce60018ae685ef000c5fb42d18006198a164c00307ed09f60018bd084f7000c61c4267800623d2127c003187d07b600188fa8357000c60341a1800619920c0c003171105be0018c2a820b000c3cb40fb80061e7a039c003188901be0018c21187e00fc0848ae710362a9c0d591df02ba01bc04480b7087201cc03d85bd0b5e15a462b8c2b22b6232405ccb2314f617e205bc88f1dda2a4454581c903823d5c6e68d091ace190c32791871ba6022e53d87bc80e7000c57384c12e0210e4baa846d115e374454f8aa31eae291432093b30db215842f382c880df00fc084881b02de2c8c457806f11062a2c51e8edd111d01be001803f021205bc57384b8807f000c40d80b901121fc40c081ed034201bc039808b01762b9c6108c3f18562a9c01f8e870356041429080b70c8102ee05c80891b2a34b4889869f1bda35143678a3f0db61b6443784cd111e2a4454580bb1eae27944a186410cd228149d9850d1b1100fe00180b90112206c5738c21187e30ac553810503563a1c6038793016e1904294803f148228fc6e68a8d13da33c49188267053500fe0018ae70db232cc3078b890d9e014c514803f0b2902de50d8d0d1eae372451f8a9119e21b6491882c88117000c05c808923122b9c6108c3f18562a9c07d8ba3020a1c2c0d58e870ec20facbb685690ada34f44b08a05128e05745a080b70116286c6868cdf1b9228fc67a83388117000c5538c210c86190407085291966453c04540fb80061ea42d9859d004230fc14d80fb13d609848e38a95259506ae21d81c71dd904163df91af132628fc2df86d88183193c060917b13ce27ac33640f5a03e2f12039c00300de1fc40398b4104c2004c0b0859d03da060407a801f23ce1e1c74c8255126610840828c3f053629fc44741058fe201bc0b080f51e8a007a07ac00300de01cc00987f1168205840d084c103da060405c851501ea1e148278c8d0aa2471c28d942d00be231c7b190310b9a0f6496081ab04fa09ec168866301ca3f7200fc01f0e9901ce03781610b3a1fc43d581ed0302068405c80731cfa01f4a1690fd0eb221ac07dc003187e2f9414d8a7f1a9901ce00181ed034203d4860875910d630fc5f28c072f363532037c1a10982060405c87c901f601bc99b88411f8a430473e8cd280df03ec0f68181034201bc08280731a8a04866c98b8280e7000c61f8be517122a9c2138b4680df000c05c8089030207b40d087b301f604841ba9007022201bc5738c21187e2f946158aa71116109c38591af1dda2a4454589a518ca28a40e0834d0c96193c08085490dca2542037cd2d11162a4454a8dcd148a21ac437947109821d741cd8c1b2f12407c91c80e900de3004078807282432ce40018c3f18560b046e341058006308460d8b810eba3a5a07dc0fb0342041459c810501f61ecc3f892d909561a74090888b15223734437839b221d04860f68d2d01f5041607d81810f8e1ecc0f681a109821fc457c81050e9a14f409091c728ca231c0d8869d049e24cc72a845120ed093e3258a29151a222c3b141218fe2060457c81050e9a14f407d87b303da0684303851525b2048480f8c088243222c5488dcd1bce093a082c7f10f0e210478588bd246a22fc0db860319ae455207dc00307f6401c0b587b303da06040d080b90112308461f888b15222a2c54a8dcd13ca291407d870b0e1a30ac553829b0cda04143c28c0722f6185c8ed410580061fc40c08aa722a503ee00181ed187e1ecc0c081a101724fd40448c2111162a545228a8b13ca2a446e683fb200e05ac3e387f1154e0a6c336813d018603ec7858933108211440828c2b0db2192c2df854923b504160018bbb154e30fc3a6853d22ed03ee00181ed187e1ecc0c081a101724fd40448c2111162a2c4f28aa70cda030c09e829b152a29145488dcd1eae29341fd900702d61f1c5e88693067a2e245dd80e908a2106425780fb1856518c08240fb800630845e8869317122a9c71f8c0702421d845d1923f01f5048609087268343000c0f687f103422fdc61f8ab305ee30ac38583670f66159400182c127e90d9e1b3800303da06842b28bf686cf000c0f681a117ee0bdc615870b0fe22acc0c082c113ce27ac870829a83db1f1446581810fe207b4663433985921b620d0c18103420bdc88981a105ee02e40448d2d0d3e0bdc3f888d901720224096886b147e)))) (q (q (ReplayFast.packedGroup 6 0x260436e835d041a0854446823d05ca2a447dd89a50e9603f41c588a90c9d1b7613d8d650bf22674338824f085a06ac19c87b308520b74397843d087e292c172856b14d6186441746d794922a2c446835d22411b4e19e865d8d62093c13d888b28424fd44c98a8b0fb61f943f1870d0b3a342458a8fa70b7a2c3a17fc68d010a1ecc24882ff0fa618567418409849e06ac13d836708ba187490b42ff8922233c042868d0f660dac0fc82ff02dd06367418366810b021424941238c9e190c0788e74810b1a341cd8491090602140c6833b0d121bdc19e827b0246233c63c806d03f2076c280816f0812178c22e835282471a341cd8491090602140c6855f0d121bdc19e827b06721ecc1278dab15222a2c7ab8dcd13ca0a6c22e812327e90b6e385816e831b014c0f088db0cb20b6c1bc98270271021624180530d1a12441cd818d0cb20de404283f486f30784473889f02710636249865d0922120c344868d09c2063437b87b3073631e403687cd06f216c430a437986ce157c19e83390d420de4058815b13da332c4f746cb8e161f7485f461583b6014c13d80e302ba0d9c19c845d1b860a5450f8a9f15421e346e68f2b27be3a44354830d01fa20bc413874b0c2a1f94338465d8d1a1972363c1db0d8316c4071465d86ce138434486f7067a0de4686908113dd0de65148a9d00c20de4748418d86ce117413d824f14aa157c3d9818d235e28a454e8d651ff201849c6863d06f227d48ce8654831b093c37b833d0f664fd2042c05303c2196473b93892f7a06d404292332f62609a042c78d0e061c0404286312f621f62071c159233e06340718573011118ee32e801a8bb3176431d42db865a0b6ca8846bf8af6134a35ec46100691ace236848509fa52040ae46af8af2134a355c01f15ee19dc26946a58cee1a662bd85a709a51a562b784d284e723bc68d8461089a355498f86352b8653649168272827304e489f87028d131a24273901f04f91a2613e86890d1b3b547b8468b8af61ea2344c491090609f476b830707361e4c02983330d124f7a183c9970f260ccc18383710ff204a2344c0530f264bc431681291796364c13e44e98f260ccc050862d09d20dc2343c8e70d221c22342c15901110ee61a883b908251a0e10584188d0351fc20c40178286005c320467d8b16134a19ac0ed0b6d0c9646083250ffa2452169c63710ae21441698793066906b60d683988cf7309c483467980fa01e42e446778b0a164403f46098b3218249bf467583b21fea335c15f0b5216da333c62f0b4e1c121d0c3a10301147628e8d968ccb44ac2db46638cd2453c36d408b88ba022c327465f8d42055200bc017143515de24a841728f654f427f8fd90aed05960b285bf01c90f7e1ef83908cbb057c20c44a391ca5cfa0e3c27d090a0fec17b84a32085059e0d881668383071c0e08a2c8c031bdc1fb83ef23420f622a2c14708a7050c516438d8a9214a448d4383814653f217ac8d711850a164668e7082c318444328161014630d20b0c611007e20040b094291cde12c4b47938f0eb20bd41cd88cd070621b43da827a82c31ecc0b08801007e0a142a28f0b09560984229838c8a8b20040b0803f107e21941c6c1ed081634cc6a842858f6620043d58161007e087c17194ff258e0e7c00d92d9050a18042d98fc92886397c3ac8757059a0e341b980e50a8a1ed45c38bf51d2e09ea308cc510c21196e726839e85c7200446694ef05c649da32bc4ed04aa1eac3d880210f96180c2dc45e78bce15344f989f7140e254c080917b211619aa100c5c503821b5c33882010cd1188e76b8a35090518465dc803f176d0e96363827d074a0f622e3c7851f71164e1288fb88643209c2e3882c83bb07742c8870080131cfc1788b3300121ef2113c65900a6164c318862b1fca51fc11342bd8d4e0af20adc6b102b50b96172832080c7019403145638a12158a130cb4104c1040e46581028c0b0f4445845cb8cce1b4a2e4c6670d31170e33386948b7f199c62741658cce05922dcc6670b71059e333816681131a0404445b78cfa02222dad627011103b607680888b631a3404445af8cea02220a9c153011105660ac808882bf057c04445ab8d1602222d4c6c10111169e35e80888b231a24044458b8d0e02222c2c685011115ee2da80888af3169c04445738b6e02222b7c5af01110c0642e830081531ac405440298052282215ec7dd1249083e353924280c7018c15e4027804e083a2b2c929227113c6696824e810b13c4042456391ae1d02016c02d12d901163c68044807b1e1401e456187ae3e522aecd9506710e76014839c86fb1724100435b86fa1642000c00106b504be1e8812e8ab700a44d041a788d2069a2acc8e7109104a63c681288aaf00b44ab454590d6093a24ec49d26dd0a9e3c282a68a771e3478a41b98f1a06e229ac3cd2e6914b61e78f4685ab48cc16a45258b9e3162234c8d908d1146e1f090368a2b1e4ca1a40c5855603121c3c38704f5144e46688148a173ae413e45099196463a218c03f086113e6bf0836a89cf5c8c0d544e1ab32042226ed48f06d5133e969824e8827104c1ec44c78de64df21ddc0530cb201741258053099d0ed683a84910736131c1da83bb16f6364c5f884dd17ea12e47738bea8973014c3c684b889bb124483a84c7076a364c5f88e5517e5) (ReplayFast.packedGroup 6 0x2760f088e705fe4c7c68d844d08be118437481670bc2180c2d685cb013a06dc0da850505120ab40668835019e1f6c3228c9d11650a26057964b15fd06c611e804d09220784473848305fe4c7c68d844d08be11841cd87030d0e173431384932c76511c00d80af036a04d200cc491090608f402682ff089a117c68d931f01b20dac1d0856f288e022426981b10031072e0fc84e101b209ec024803903561a2410281cb09261244241868901b206ac10285b10b5601fc1968d1b009a08f41cd83a104fe0574144829d0036075444c8506851303640d5861d0d121bdc19e88350fb6106c6388fa325262a7213fc2a32bde082c2d792b2840b1a847648a41147e28f47ab89ed1a12190433488ab09ce14ac29185f120f1072e06c86d5009207e42708039009a08f4344848309220e6c24981250742072c31f88a51a3615bc04484d30bc206c4ac241cb8daa04940ae848511360e841028429039508161938805189658a4b1d84fd0ade076c03f41cb803607540a485b70d3a06d445783e5153e04d47ab8a4e829306c40a981af09a65ec40e54125889a041627480131006082c31d404983f2138401c80d9035609ec248816f0092239c81f8366809303640b781f909c200e40d58689009a08f424880490842346c226815d090a041498f827b02de1f740d581250b9a189cb44836a824b0784382869d2d0a22ca082c5bd04f61f743b2833906ce18748798a9f153a2a841b58ebf138a3cac7d79651027a05242d5856f011101260fc84e101b209ec0b78689009205748798a9d0852278a024c0d904f606ac2488483047a013401c82ff06ce18740fc84e102de1f743b2839b020a10a41b582050416493464782ab150a0a24092830d00920bf425b420584f606ac1b3861d0a0213fc0dd830d0dc229bc25b41f9807203640fc820502dd07e624888cf01b207e4249420581b206ac34488070ded00e601c80d9049e09ec24887b50c2a124a0a4c765028e050c0a4856b0ada01d44e986c90e22150439d403981b209ec34486f7009a08f4241849109c20e8c0f080390fb62bb43ee816f040a093c13d87b50f520e6c8f386d30eae13a42b7827f0f56057435982930629081600f87a8807310b424884e101b2093c0d5827b0d121bdc241825b09821ed401c8feb104a0d745368a4d224100e612787b503560ce43098619087a00e421f856b05ca10a410242e5969622ac3e888ac807322347dd8a8b1a122d2c45682e5091a00e221ec24f0f6a10f410a842905b9143e12297568747138406c824f0d121bdc11e84910982120c1d1836689d3004c5a087a90af615cc2b7820b0036520402f442b8fca10aa273cb4b1ff210ac45543a384f606ac19c811104b61a9c1d18ec9147e28f45468d091cd2207444543a38d4e139c30e83a30dbe28fc51e8a8d1a124e2c84292df1696023c33889a30ad60b943dd8aa889cf3b247758ffc87471a9c1d18a3d1d910e8e684938b210a2d2c37e43a190061a2a1a2c69d09a509860e587a881b31a3413084910d1208f41d1848301b21084199804d0f0e0d1433086e71e510d163fc902d10a904a6094809f09d10bfe4739511114a0cb434842618d120e8c7a6425d8f52280c0e5c56f00fd05b60af92af04c1036634684830d120e8c3088bbf009a08f4088849109820e6c19980d9091e2ecc12e8bbd111e2a2c54a8d09148a21ac85c875902da2eac0e584fd1e5206ec370860f10aa0c1c3fd84e71bc62ed20e5c4830d120e8c3088bbf09220ccc026823d08da082c24c8dbd09d21f6c27388551bc617eca09416d911e2a2c6848ff9152a291467f8485068a38847d784070fb60bb442a85f90c1e25a4370816d039509763738dee81b31a241d1849101b22ef468d8f450922239424183330f860bfa06cc689074609745d984830c222efc2488333009a223c5458a951a122914435875901b20b66455930f0db1097634483a309221b9c311404d847a120c248839b009a0ccc12e82d905ff407c27342d985fe1244241823d009a0b64127838b8f663d3a18dc48b091a1c5217fc39b090608f402684910666097421442d98666355447286bc857f00fc1b5425d80a61e4c9ef82d9052108f63448ed707421bda102ca9f153a293454682050e5d04562a180850c9e492c34e850f09a5021607f80fd00b50136248868d05fe1384260848304b61a2437b80850dae10b40d5833d04f60ce43d981150dc6013424686bb1f4e03fc54f8aa1149a26ac4db8dcd1d7e3cac1c58a670dca1f7411e897f12fa1b744ce882f0636097415f872906d2461c3a546e58922120c344868d04f602140d5842d05fe1384260825b0dee1b5c08a87b32cd6209411e86dd12fd1b8e30987e31df6359208ac7b30fca2d2c5508f2b1cc6209c1b3830d11ce5444036836a809b124434682ff09c21304241825b0d121bdc04286d7085a0cf413d87b3073617e4338899d0dba01344cc89a519723cac54f8729105e0854172404d8222096c2fc891d009a18f44c08671085a06ac19c84c106d61d2c9428c790f9603f40b586fd0dc60454214846d14020e2a371c36708ba32b436f46dd8d1a021421681ab0d121bdc19e827b06721ecc30c842923ee0dac3a58c7901ae05ac18582150ad51b5e21681ab067a09ec19c87b3049e295436b8d09190237247d38d65169617e431e8671133a)) (q (ReplayFast.packedGroup 6 0x59e1c98395096629640f382770261053e235853b00e505267e48b1682832fec1df8ba68217090c08540f581ea407c5f5413b88ba13d41d4814081eb0ea407a4139874a588c17b41298346265208ec2510215041613e815d0582509a06cc62f20aa335c15581790896180c90887048043008482a8cd700f616e204ec5850cee116419887c90606141a026c3eb0f5501262b787ae808b111c08240358fb609ec57687dd09d205ba00cc0d90906124400c8333009a08f4094804501b2027422e80470676138400c8689035600d43ed84930fde05bc455854700922a7a01ac035092501266e68ebf023a194a01ac01901b20134241849102720274023833b01b2124400c801d049e06ac022845d06ce138437b8339009a08f434484830a8e00d43ac8049027629045488a9f1f5247bc18d80608277373475f84550ca5011606c8019009a08f42418491008a006406c804d090612441b5870b07d604e60b7812b97ba1ea204ec04701b2006434486f7067a013411e848309220e6c45081e3013a19dc2c882cd085256ac1b583eb1929027606c849100320e6c241823d03c60784023833b146a09cc12786f7013a52040ae917314ae28a44fd804d114206ac47786d509c2206c088868904b604ac6ea92e102de1d642a384010e160bc41bd8d0700ee1aec329412b81b2124400c839b090608f40f181e1008e0cec51a8273049e1bdc04e948102ba45cc54e95c308da13843ed83091166006c34e81af0b6d04761bd8742813b23bc2c2951d0cce082a023c0d909220064023824f003a124a023c49100321a2406c86f7047a044426082bf09c204740ae809d008d04a60948793132e0dc4120825906d5011e1b386b10672011c6e686a905162a745518a8d235e29147fe91ef0f7e446a04ec01901b2013411e848309220e6c0f18a35081e02741054047953e1ac41b38ff9008d047606c86890dee006415f84e10d6204ea087c5730f51038e24587e904722d3a024d2e318ba274201ac33310aa007412783330dee31f4024807b0c52038c0ae80350fb6414a071c3330416414c957883d07fd012663e911d107a1ea2022c129060e265c64787ab06d500d68b98a74803300d41cd8491090608f400c80d9008a04240248367049e09ec37b83390222130422e80e30c860d7c4478eed151a06ec514812281c7286c6868f571b9228fc08e40498676014c0f0865911b6405c09c938903121724362863128150116249804501b200d4127827b00321bdc19c823d0d12120c12d849107361ed4445845d15161ac435c86bb03c2196473b8d09202e03c45a580cf0ce218f44c0896311162a444db89ab1eae2a2c19e93f50c8e1d2c942871f125e46b41b48171029d011606c8035049e09ec3da80d9006a093c13d86890dee0cf402684911116508454587db0fba34240b7903902ba19742744035847a120c00c805301b209ec344804d09220e6c01c83670092346c01a88a5119e1384249845d008a043c0e5829501c601fcbd882a3249a082a087c03906ce014c3c68219024a07540ae8149090a02246e8853d09c501161cd848102b605bc1458219153e07547ab8122806b01242488483047a013400c80d9073600d402284e0806b346c01c833b119e170c01a807903b60624193812b0a023f7400d849b021e0ab404ed24d06d50116248804901b2120c11e804d003200e41cd809d0922120c02485b100fe0cb44538d1b047a013400c803900a603641cd845d09260a840228295036202be926827e808b014c3c690c707424dc400d80451e5102761b385c303b606247ee80f102b648e2024c23d01b2006424180af0922013401c845d0f1a027446784e100fa014c344839b27be13ec249804902b6048c64e828a809301f4092856f009102be0578491013a233c27080d9090608f4026801900720d9c0b3869d0d42134c2b784928397124446780d909060e6c27584fb03624adc14a41b1991e5d720b3c0d902de124404e88cf09c209ec34486f7067a1b2a057c899013b03642488483047a013400c803906ce014c344839b013a175c2ed80af0f1a431c2ca8fe708ba14f400d8dcb03aa033c7ee81b305961404167844d09c205742428dd0815f02742d580d90922120c11e804d003200e413d86890dee0cf40b7845d25a2152c1a9409d89220134452844d00fa01ec241823d0032014c1cd809d0b9e059c24988170f5e511c64780af051a0a1c2c484f3202d059e06c8483047a0134029839b0f1a01241b5409d813a0364248804d090608f400c803900a617842ce81670f1a165422e853d0c9628a44f684930cd215ba0b3c04d013a178406c8491114a11340ae8483047a006401c86f702de124c2ce856f0e164cb44f5845d0cd102762488483047a013400c8039265e189404e81d5003658ec249409d80321244241823d009a00e4997807d0736027424988a5089a01f403d8053102e1ebca238c8f015e1634146409d8922120c11e804d003200e499788a5089a014c1cd878d0926012640b87af1cfa0a3201cc8e705fe4c7c97a86311a35006606c804d047a120c248803903f201240e5836705fe346c22680190926149429b401989c203642488483047a013417f844d02ba00640d886b103c2239c98f8d1b0d12121421086f7067a0e6c2498429013a1c142e682570f5e1f6c14990fb1165) (q (ReplayFast.packedGroup 6 0xce4160827d06c226941e38e7b03ee1c2c38680fd0e96247c4b5804f044e17f43b983191d0a1c7413842278626595c958844280a3025c13d808d005e1f6c3ee87e30fca05bc0288a9f044e09cc0cac9b7058209f44d283c70e1e0652028c27b0fba05bc3ed802f00a2089e18681cd90ca1bda05fc2df2efe0e92028c27b0fca1f8c17b8fa50bf225a431e892102ba10ac23a87dd0fb60ce4017855f0daa0a2413e8227017e27643b9882309ae4ac44958051039a14c4847874b26f10a260b7802f04e7221411f40bf84f61f943f182f71f4a17e421580bf04b608fe43283f2844f09f4160815d190231944cd83c7032b1c3404240bf82ba11d419c80bf1492286c4ec818392ee4aac2dd892b00d214c439386450e5e1c3c3a580d7042d02fe13e82c1059a266a04bc02f082a21ac235876f04e5023612b802f0abe1b54178833905ee09ec05f88650dee0a8454f8a9d15422a9452689b71d7e3cac48c808d00e605bc38589a91f6a57a4aa2853d0452243c13e8195062a025c78089a5060e0d0c32c86d112fe08ec18c82130305065637b82f707360ecc1f7818107b2014c1138fe50a42119439387b30f5d025e17b86f704f6157c36a83391d7e05bc3859545062a57a44db890f1f6a29346338f01032a269423f83430da225fc11d831905f9023617880bf10ca0a8454f8d09153a1bdc17b8257005e1b5412c8f01051a0c1c046846b005a068c42e8717080a025a046c2f7153a3c04146830702221ac43988a9f136e262413d855f0512023411c837503460f6418c8213163209c411f804f1246260a183c6b1153e37344d58f570302492c0c380dd1ca203cc727855684730bdc19c840504fa395c9a08955246e03f411c428d85ee0ecc1fb83ef060e0602144caa512322a847958a9f1b9a26dc13d82f70672157c146847f262a2ba413e818103460f6418c8d7925620a22146c55f06720bdc13d86b105190c5623e83132562209c144c7b905110a365508f2b153e3d5c848818705190a8637b827b05ee0ce412b802f26320964039816f0e160a841cd83b307ee0fbc0c083d90cb2014c02e83150bc61ae4aa2854b0822006c52e884f13d23a5218ac02f04ae4c641cd83f704b201cc2c5831514ae26a47da853d0452089c232867d0d0a169c63c9688862b4a2c98c8fbf03290a8698c825902de0ce4150428986420a22181c6710bf215ac2dd853124790a86385928b26323efc6b285f90c7a065452b8a6b2bd206fc4cd8a1b134e444415041958ce2281c31e870b14963c044f78195037e14a456e8970817f0bc413d82f706720fec12b802f0daa1f6c3ee87e30fca05bc12c86b1017e2a7c4d588650dee47cc186830308d61dcc016888510ba1c3438c827d1d8a3dac2fe430d87ee0fbc44283d886072a7c37b91f3154a24646e689b71312293413d87dd02de1f943ed82f70abe0c0c23f931515d209f444283d90632084c77292b11632009c4be823e86072a847958a9d13da2a7c7ab86b104f60bdc19c855f030e0c0a183c1a307b10c0e3f287e3085617e44b181790a6219b40538646817f1ac40b7827b05ee157c5ef929d1ba602fc04785f908da10144c1891d10ca221437b846b07b20c6410983b10606261c86a8b19009e08a408883de86070ce45258d7d1e023dac3a58d0100b50bf641683210bd10bc643283b510dd09ce139886e85cb0d2c1a684c684e72fd41cd838707820eec5c34257a6520daa016c2f71eae26ac4d2833d04fa068c0c080dd07663944391802c82f3284c13940978e1a1c3c50d89d9134e191484892dd073900be04d8429085a09ec08481ab05ee0ce412b802f08da101423f847508fa057443286f7012e05bc3ee870b2cd6295c5258d0d12f627ba04bc42d04b21ac467685f9012e0b9498c87db0f52479c0bc801e85cb2a7c0c38a4d1eae42444dd409798f2325c7e68419082e054404b87a30552006c2aa874d02f30a047d980fa805f026c0d5842904f60424017816f0fba3b3cb35402f8136095c0d5810904f610b4214802f02ba219437b83f304ca05e40d58109005e057437b833f2b5606ac084802f05c905e617b839b07660fdc69d8fb302f20602172c15d05ee1bdc211833f0356042490d818105ca092c1ed8d3b02f20e42172cced04fa4f1c166c70d0e1e05746848c811f4a3efc31e808513024a148d6402f8672219437b8259253a1ac40178a9f030e14fc5268f571b9a47cc3229091230e1a3c4dd42598b160962143c94b0bf211dc0804259850e414412c82610b52169c22b81590ce50a1e4028803053a0a1a165c90b0b76209a150c5bb124d0a762d4801a851b249c48587b90513136c41642598b160a1c8288258850f2014401827f8036057c2db42738b76187c485882e84c331e413042598b1619f42b7857328fe01fc19a8159233d095e1b58c311dce300a121d3cf030109064da8d731a9d06fe1a081be80eb05bc3858423067e0d9c19c845d13de279c4cc89db14ae27ac65c9115047a469c63386fb04821edc2dd856b0bf201d42a589a884831c2c4f389eb13de29ac52b91f70fbe20bc48585c10cd108f623885a284731c342fe41699d32200412280fb0e9902b60b48cc10159011e308833b0736011c1d883f1167907e60ac841883cf1dd45ff41cb97de374c5e441b18ade05b404441a387b612e20bcc10701dd) (ReplayFast.packedGroup 6 0x2334a788b0b258e47ac9ab41c983823dd4432802d076a23340e486970b0627bc12088710eb251c462480530cb218dc7bf860907a60bd404f84b483930ed40e3c07310e1070601682e30ffe21941da93290ac603448548870836300fc13d81ab085210b4740861d1cc228846868f5713fe28fc75685710dc214f48da85750f6e16744b941878d864b1c48a94b2824f131409341798c82190c34f8af124724f5c44093331d42179a048c5290aae1a3c18b8425012205e20a7c75d17e102e6289828510162452038c09b009b053c435402d805a01c411f804d0362219417882f702121bdc1b383391036070405c815d023611e419f8e55153a0b6c4f740b98d420fec05c8a9d154607a40c340b987f61a845ef8a7b115e061c4ed8a3f21721b6c36c80b9099617d40349091143608bc26482fa830f3434894818683831a847408a1b144234346848cb9147e2f7c53d90b90db6185c44181c10e161d7c10a8cdc830f343432085291e0228e40a640a78d42029c23a84791d2621ac0c38a9d0b8a159c4f686690a1a17942cf8c7f0c41029e35081c7153e2a745518f5713da29141f486430c8219a433686a30db2143450580a6838f1a845ef8d3114f622ac0e484c9058a17c433141b1809a01c411f87c5005a219404b82f706ce042413e86f727ba1a8454e923713da0fac8708668809b08fc038802d05e20bdc02688650dee07340fb815d067e042423a81b102de328445741b183ee07e40ae404d85e2042417b8071047e1f14202827d10ca1bdc00c833d039a06c40ae8423115e071c54f8a9d154a0a4c4d589c5123201345a8911125ba3ebc53282e0836301c411f87c5036208fc03887c502da080434095771ad508063e2816d28fe579c0fa41f99caa58120fbc7c502da07dc0d8c5ab036107de90c947f0832107425482a3003601fc2bd85b10d0907d605485b70b6201fa0f4ca450d4507263508d3106222f7c4b1814d147e1b6c264886e829b34340a641879d7634c20a6c9ed0c86029c33640a98b561a52038c2f100e205bc3858073015209ec016836705ee0ce4222845d1e6e21942a486f7268a0af45268f5718ce42442b681bf0d9501c60fc82f10e6202a413d802d05ee11140c381cd03f22a9448c8aa3148a2a7c6e689b713562a7417888650dee09ec016836705ee095c2228cfd1d224cfc8f98071029a101423a81e902b9053688b818f138a1bdc19c81c903d20574ad290b322f605343868a3883d3445c401815f082207d20e4c6f7067209f400c833d246e4b74180407184ae0bc417b844500e211b423a81e902b901c6016825705e221943988071039a07e45528919153e1bdc13d836705ee11140fb831309a2135c2108423037607240ae818120a21b0413041f9815211140e688aa83eb106420f947f0f4e16ac04441cd805a0bc422e418786ce1a8454e89ed0cd219b454f8f571d022a8c5228dcd15420ce40c390910d464f5c7fa86db0c823c948bd890b1d52080428889a508fa07d2054c2f104f600b417b8257088a1f6c3ee87e30fca219437b807108ba073454f81f908da11d423f847b015107e6016844505e21bdc13d836703ef26dc4c4816f05ee37448f9853d04721d5c11482b907e101c637b816f04f60d9c00c828d07de01c40d5842907e218743ab853d08ba43d20e6c02d05e21bdc22e825705e209ec01684450fba1f943f187db05ee374c0e6846d08ea11fc054c15d03d20d9c92f815b04f214bc05441e9a0a2098422b81f8839b22bc2224183873602fa038c7591b3611aa016c02d05e20bdc084823f00e2060c43286f702ba108c19f847502de1c2c3e288e3134a271c54f90b30412101c51483d9052607dc10e81cc830700b41788109047e060c016823f0f8a08ea0c1c7c529ee060c038816f10ca1bdc17b88e3114a1084a3f863503d20b4c3ed92af031e09cc32c874484e71c2c0c08d49030203741d986b106720d0c1a08307116611f43be8dca83d31ac474381aa80e3219437b82f70fde01c4300815d08ea0cfc0f4423f85e20daa11dc69111460a8c18242278a521b2447889c30cd908762d48ee883ef1ac499c88b303561f6c31b879310a107a643286f70f8a0bdc47187ef00e21eac0ae82931ca6108c20387590f0a1e1c4e384292dd20f620e6c7c511c6162c452866512b5060e3e288e30b1606c42c340718fde1f14471801314061a44452947f0c6a3bbc3c3807081e7219404bc01910dd02361d48bd481030ea4028c775178900be35a85ed0cd100b60f48257005e1b54046809705ee05740288ea3153e00b41cd8081047e0dd413d8ea315423cac54f8ebf149a2a7419c855f04b602fc039816f0e163ed4af480632a8a27bc859834b069a1a3c37989751426260c10b823b19b60c4c50a40bf8f1a358a040c39b05ee0b0400c82df074a269405f865900a61c2c63c816f0f1a03cc3d587af08ca165c926808081e72a0c1478291043a39f2016c09704f60bdc046815d00a23a8c5528919005e157c36a81f7047e00b411e8423039900b61ba827b05ee3a8c5528919153e3afc54e833904b600b4039816f0e163ed4af482e513dd00b612d8dcd1eae293417b847504f60ce43c6824b03461d4c0c082430a7a192c32886b901e203cc33885f91b221d2c0c1802d0ded07de17b815d1d462a9448c8aa11e562a7c4db898908ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1874216845d0672096c2148047040a03f4027815d1b86287c54f88e113fa2474b75406d802e05a405c827d035604240c080f9008f02e41b3827b040a3a440278dcd1b46057200bc027002e06e405c8017008e0dac013824b07aa087c08484291c2a40f48ac85a501aa14f4358891a808f02e400b836b0302092c013821f0212219437b84291ca23854a708a1b22b203c46e4924b01a9005e06e80170073196401c401781720dac216802701ba0fb40f088e7017210a400b858b01aa011c00d83270a0e14140369576802f02e40d5802710ca1bdc13e833d043e042413d86b1002e26644cd91f71d5e32e450d87b70f7214fc66e8645041a0e7200bc0b9004e087c08486b103560fb40f088650dee09f419e801911ce09ec387870d002e1134080850105fe178c401846d0f96227c6ed8a9f11661f9408a808519d5005e05c81090d62009c1f681e104fa239c19c827b02ba121400b81f92a22140417f83272b86176444f9099097d07e6386870f067a009c2108d1b1a42288c2de88e1073a26ec10a8a53136247fa06ec0b904fa219400c86f703f20dac0c088650dee09f400c8027043e042406e8219013e04040ae929b1a1d07e605c818103f20daa0fdc6b1063d07e607c8027043e04242148e51143632046e48d0f249609640ae41f7804e11342bb41f5804e1f1419988e507aa12740f792af003618bcac641ef83b2127c28241eb81720daa06bca4b1a1a27bc848916301ad07a601382cf26b6233c19d88012106195cb5e801a83cb384c0e6c027119e0f540f241c99d06009a0b4c027059e4d6c10f88cf10022cec16390830f1a006c30381691d4d019e85c86d90db617d403386fc8173219476a8bb901722e841dc8d708173009c07981c9082a0f5c05c41c990ca3b545c38dbb177105260a481c7a2b22c720a4c9cd249a05248a641c1804e125495b41bf915e11b47878d428363009c24a8a87200a4adc15480c502be056400d8c7900fe1ea430580a8824b31e409280268323009c22686c6809f009c226804e82a73fe42738963029904366848ff9021902be4358ed510de432c28540798ae612ea027c0af009e4ddc0a984c525aa01e4828826082a71afc13f4127acba204a03cc027089a01e40ac868503ea15ec093404f815e009c44b8c792c12013c342857b003502be01385b10b5631e403f82a3015d05463a58726807300e40134123ae36104a081c0270202200c31590510d0d040601388e70416401495b8691020100e6029803907da0de206bc0d70c89017e01388e7089a125406592b7114a0f5404c805e8203013c0c840df84ca49f45ae40d79376035c47040d58b161a6205cc0bf013502b61ba84c10d623c7494e8a7b08da25e472481ce80bf3fa463c4047808e009a027c027089a1264452841902a231e2023c5a9015216dc597815318f100b607e924a804f0bc401682bf05e2009c016833b01720bdc432861104f601cc023839b07de0ecc2098181009e28a451f8a5706ce3c94351816f00ea1c2c19c845d1c7e0e349a286db035606ec0918a211972319c0608234809f0bc401688650c22011c013816f0e163434321835513dd011e016833b10ca184417882f701720d9c013827b00e6011c0278987145228fc02f40758f6e14c450e909080bf0d9c19d8f250d460ce422e807524be4d1491c93d702ba0604078861b09560e4c1cc890b07b608a413683d8809f00b419d88650c220bc417b80b906ce009c13d8073008e05bc19c8a4b1a1a35f46339163212244a4320856d12de1fac29481bf0f660dac1b184210846057449991fb01aa03140fd404782de0ce413e8019067a02b406f8047147e1a8c79285f9009e15a41818d132121013e6338d0b0381011e19e80df015a1c2c19c8a4b1a1a15944b78c672252190421185bb0aae1fac4c882370531009e01682f101720d9c17b88650c221cc4013804700320fbc1d984130302040c0d181b106d5009e01680b905e221943088027005a0bc415f402786760d9c17b827b00be261c4da89db145228fc535810108ba4d1494f925f004e06ac0c081a308d5009e1b3827b1e4a0bdc351833908ba4a7c92f93d70db606ac0c0861b0646068c1ec821304e2009c134804f0bf22aac48f84330ad5040613d833b05ee09f419e80df02021d6420d846b06ce09f419e80df0d460ce422e8e8d27ae192c0c0860f0c3614f402985950a42190451289b103820c04ad540df81be10d489c410184fa0cf41b3827b06763c9435187310672229c22e8e8d27ae48e4325861b01fa14f41b58e9915f608a416582872681017e13d873106760d9c17b83391a1a35f48b190911c8e3a048948641030206ac3f5852900be0dd40d183d908d60c6441c891f129a27cc027845d04e226144c68dc9148a1a8c79281010a9a193202fc7eb1afa292c13e833d03822d442ab8421084607ac387815d038e1ca43ac846b06d6200410c874d095e154402f41c78f660dac40087ab052607f4114822b0e9e1e341ec40b9805a02e40e38f3d06d5071e01680b905ee0ce4432861104fa006419e81c7007e0b8c0e6827b00e605bc0ae80ad0e16266c4d2846f084629244d389c706ca3da4203911101ae07bc48089910b75071e05c836a838308542198b50817300b443283b50382142405c81c683830704432802d076a072401f81c6839b) (ReplayFast.packedGroup 6 0x5bf2136ca0f04d300c43c283cd0b2643f4137803b0aa2010c29a4267971a2e046e18b7684cb2fd46a28b8684c3235c31b87930cb200dc02990890b36146496391e4830f061c46b832484b311cc9da4257813e169c7a084cc84a700c447783cd00f6077c2c890ad0cce4562127c2370cbd05de11b888f02ee190a120c81905ad08fe018803311de0f340f787b301464abc42b423b8af6183211cc75d185d08de1a88030837b49b40de42358e164914059422ba4e20b52111c56b0855087693687d5042b084c1518676842719ac34c801a841f40f4957420d84924fea104c637056d0816477866722b21412101c15f1aed080617b806f06d507f601a84bb0af61a0a0fcca030639062e05087f3031507de0ce8668802f005c33c41f5802e10220c2c017030907b600b865a83d7005c2e4406f802e01ba05dc017017507a600b84f082fb005c0be41bd802e06f20f2c017073d000e00b8002839f005cba341cd802e0eb20e4c01726c1071600b936a8383005c22041bf802e42ba0d8c017081506b600b8c5a8323005c1fa416d802e133a0b4c017245d058e00b83dc82a7005c1334125802e2f4a091c017049d046e00b8bf8822b005c0f64103802e2e2a080c017185903fe00b8c0881e7005c34d40df802e119a06ec0170fad035e00b87d881ab005c5d240cb8f82088a062c0170f1a0864257865a817f1fdc46c8dd481730ca415240b78ae61ec202fc7b300be028a058cdc91a121ac498c8d671e3a29ec16240ad8f0e1ecc05187ef25c102ae3f786370f0a1db2054c6370f0a2142052c017049e221404bcf530355021e338842b1396381a03ac42b104d01b600b810906ce093c22e80b680c71fdc46c80a480bf1fbc274404f80464abc1b540478fd20bba01ac159200e05b2018c0170701009e26985730669007647787ef0f0a18dc7de8eef164a0cac03f867703be45e4333829c803330d400bc865003200d400e80b9008e057408080170d22227c151924c802f009c22680b90392042437b801707b211ac13d88e700be229413e8c790f9a0cf401881df066e05bc164804f0cb2040a027c1011006009c473844d114a31e40ef80170f9a0cdc07d8281053e17ec1294047803a02e400c80350392042437b8017039d00d60f5801d804e00644738035009e1bb400e804710d9013e013801d002e1d6437a9470808f005c1dc8047177d00d601a836a808f005c013839b0772100a01ac017006a2e7a01cc20b003607642804035806a1ddc1ba801721c900d600c8027006a078400b8bb7179a0ee41eb8559000e4b6c6014035802e2e7c00b81231ae10066432801880631f743858ec6803300c437b8367002e0f6400c827d067200d401c81e902de1174055403580621bdc1b3801707b2006413e8339004e042401c801d04f611ac22e83f3041e0604023819118f2049401a816f046651247da879b0916123452b854b126219c2023c33d040a056c05880dd0c9500e61b580318032025a012cbcd0d4e043200cc865004e009447280310032113424a8a87038207dc1eb8d871f960e6492d850304060cc4157401980620064013802511ca005c01c84a10c2234fc1dc946a8073005cab140318032009c0128017007e1f14018844d092a2a1c0e084a31f9a03140bf926118ae4abc68181ac8063005c08d8bab077221ba00cc0270032009605c801707b2009443286f704260dac0138f1b119e128445f860b002e0f649c78561058e06040ae83b7067e3a92012c86501720dac05c801707e606c40848027150e04f422686f706ce09ec012816f045e056c6ab8a3d13da3c9454e80ac804b12040d84017802e03cc01240178072005c01894db004d00e600b802707aa0ccc4728039255e127cbd78504807307d43e280270666239442b816318fa4982012c027002e006600e836a802f02e40138019002e0794084401781720dac05c827b002e05bc3ee870b00e60ce40138047004a0d9c22e84811e6e013c2a4815d217a22ac36586f7153e2a84551834d0696031c5268f571d7e3cac52286c9030242449ec8063038a15b2012c0b904f6005c0b787dd004e00641ea870b00e6239c43280cb0dee05748598a57153a4f641148e1508da456445986b101a9006605c836b017209f400b816f0e1601cc19c827b004e011c00c810903920b1c22e815d058201d4a87838d06da11244f7831f0a96031c5248a1b14ae03fc07e86f718ce458c11a4019914e02e400b816f04f600641b3845d0902013c14a40198172005c039804704fa05bc3858865003200e443286f7067a060407c81fb01aa0404012815c808f02e40b7827b0356011c08481c906ce117493140478a8e1c2c01387dd207e500c79b8a2f06ce1ecc34e858b01522cba00bc017008e009c1ea80bf085a02e40e6810922be057422e833904f610a403688650dee0cfc06b406d94522a740df404781720dac00b816901720424023855f04fa11741b387310672009c0368e911d1a192c07e8181018e1bdc00c833d01ba013c0ae8dc3090a287c54f8a9d0e1e1c343a589b7138a1b244bf8b5d12ca037c174808681bb02e419c827b004e03744d28a1f146e2a7c0ae844d25ad0376754874b0cd24db4273406d817211741b3827b1452373454f8dc302ba054c027404781720dac05c827d002e05a4084806d022202e41b3827b0356)) (q (ReplayFast.packedGroup 6 0x1a94079c8030af62bda06ec02501ba039e235886a81bb009407380dd015d039e05680250372026a06ec031004a0152056c02508290156063809a804b21bc012805501ba02b4b1182df01aa03d2040c0810511035601887872efe04cc8038188815b21bc02a8025011a037407a803110de588c3c3823f05be0e6c029813b041a50bc98b9043055a2a74546888b049a3e4a012c03100aa21bc012906101430014a9640258062015406e886f07361e1c199802511de01f486c81210142015c015885910b61fec07985df03b2068479640a1806202b413888a10046108422c85df0fb61fec44680e704e501f601888ef06661e1c0638a3503c6116431a8ff32f661fec0db83f8804b037402a802501fe01f40508a0f11161ecc09540a190de43645488a8b1b9a3424093901f04ce0ebc5e2407d80aa037401280ff066621bc1cd83e503a6028c61b807d0fb61fecb61846d1e5210844478a8b1a1221ac1d3828680fb028406e802510de0e6c02a83e503a630dc03e85d309de06fc01880a101ba0094437839b00aa0f940e980ff014630dc03e85df0ba60ccc3c38ff301aa039409280f12a420224445886b152209ac0f34125806204d409b84f706e609dc3a7407d81420ccc06e878710aa17542eb8125004a2f74437839b01aa01541f281d300fa0ac403d80ff0146076c0ea8205037f03fc051851f0a7a06fa102c03101ca500409a41db8f0e006c12492a304ea11b4a578a5f1656465a050c03101ba015401280ff10de0e6c1f281d3014603543c380a102d2146c06792f6814300c422c833310aa18e405095c3056633a40ed85f700fd074e01883330f0e04ac80380e903b6118c09a8e4d1cd903fe80f80fe81cf377c98c40258062037402a886f0736001416880250fde039a012c86f00aa0a6409090d9141e2a445458f571a720092073c78703a6039c2a890fc81cf00c419987871ec6116406a904f218215f413b885506e6039c80341d380620ccc3c38f6308b2544c1069317054e39f400d807f03a633e410285510f5614e4423859a840b16644238d1e8283334401841258ff218a442a4121824a0ebc08140d5806209142a7405590de01541cd80dd166a0354075822102820484a9641cd8b4e0a42090c03107361e1432c826f0076164c58e81d7020e11b409a80e50aa21d3487e87db039a5b0a06ac86f00aa0e6c06e8b350442050483e820480ab0374437839b01aa536c12b811d00aa54b4018826904fe027c24f8535215a010c2998551250d035606e886f29b60354090803d043e21aa06ac0dd29b60a7483e80d4853b0374a6d886f04ae0a3c16880552a5a00c413682a7152214d46e680f11d21095e06e94db007a54b20f5c0d50786040a06ec0dd03d6313211fc11b07520492046c08d17f507ae0f5918883bb1a740ee400994b600220f5c0dd10de07ac6c9822483d700c40f5812f22d908ae1bf8bfa844b2e0c1e08bf08443046c1df80d4840b2e542618b9a83d7040406e886b04721d7460d84c317e107a6957900710ad04066c9810081bb07a406e9188835b00c422c90ad03d64564074924d139a0dca098c03106560cc408586770262402c1fc417f806204fc12988ef06560cc4085867700fe10dc13984f3003615e426682570192088209fc031006623bc0f0930102161c142c2867708b20cc4173410b8b4e0a7206ec86f01ba0a7c6c9817a81e700c422c88312dfa570c18485fe81bb0ccc06e88ef10de0e6c11f81ef01e604fc6178e2b0216302a09fc333047e21ac3ac8c491f7a1f6c358942081e70374079926e8217137c01140f390de0e6c199823f22da23bc01188a10fb608ac01880230fb6228409f88ef01e6174c0bf822522b2169c085417f884222345458d09068a22aa079c03104a620c407985a722b104fe018833303c2078c102858508b104865d383c31719042e12986af01e700c428d80c90b6d037601880dd094a00148b640dda31249bc11b80dd053e130443791130d3e15740aa81211eae373492581170c8503768c4911324de45b414f886f07360b443c980dd021615bc079410b8d4e04fa079c07d0f8e042ca2340dd80621e4c14f886f07360b441998459054a283c5458a951a12291406e851d08ca0aec307862d22b20a8427e40dd86660adc0d680f302fe037425d869d05b10ade018808909a6361c34e8b60854b0a942b9857b006212740858eff0a690a96018810b054a02242698d871d4e14d2152c49d035a03cc0bf82ad09762d4c3d842a183761a9c36f429f8062031c8b6429997920ebc5c042918af612ec35f817f20a50a3e5cd83c317010a3654691d8843f2e9c3c08c0a80c7087c03142898eea2faa098c03111de0f8c17381e106560cc43338501003606cc2d4813107f203a4b9942878eea2f62142c7ef0f0e1aaa095c7ef02550a0601883cd00f20e840e341b5905200c203cc031079a0e848ac85352ef65a3c6c382510036010c0da8078831300c431b865907ce014c98b859b0bba0372099c0310c6e1e1432c83e700a600dca1782a70aa2062407281328327064c19787ef0f5639f486041898ff6528400d40cd8f0a4304128803b21fa1544021824b0b5216d405585b7019a0624803424b8062092c1e785c684ff1e143fd912d1f7a05a4195833100fe006c2ee8fe684e723bc0ec85a9086d09c601880230cea) (q (ReplayFast.packedGroup 6 0x56601280ff22be0264002827102b2057c507886f15164364117829882bf03fc002802507f610c44378299045e1a8450d8a8b147a1b6c1f48643111e156c4454159804a03fc1378e9d0416006c0af80ac825b21ac002877516f903fe09680ff10dd04b60028133094903fe43580050eba0892079c0ff0832105c0ac9750813749b40f2405583864aa426c403b8076026c02a403181ce00c410991510cee03cc10540d991de039c04c80890259008606c80208267009404c8005017e3762046c08d0a1d04b606f83330072077c803818a81cf125c1548166808b1adc24688ae803305f4255812d26ae06f2002c045000a00646884045808a00640734045808a001400c8132808b006420a4031808a00c204ec09d0061058611b816082eb066c018402b805600c20aac23702a900ce01980308107020c018416b846e1b320b4cb1b0061059e95a803082cb08dc161411f823e00c20a9c2e70061053e8568030828314d4018412f825e00c209dcd35006103960728030818f031c01841378c0a00c2096cfc7006104ae98b8030824f5dfc0184125a96600c2090d42f0061043622c80308203530c01840ff88a200c2074c237069d03866a8803081bf33e401840dd9a5e00c205fc3cd006102f622d8030817703a401840ad98e600c2053c237042d028e11b83c881430dcc018409b889e00c204cc4470061023610d803081130f840184081879e00c2031c3d1006101261f38030806f0f8c0184019806e009434b8037007e00640028025006e00fc0be833b014601243fb8af9111621ac04c886f15161d64b11813b13ca19fc336813d0dde37c2024c037007e0014012817d189900ee33b8048806f00ec01b952c807700dc01d80052c4621ba01dc037004a00ec8c44049809200c202fc7b30156028a02ac035298e085420e4049806a022201dc0310f0a00ec2548fc6806f012401b800510d6017c0404037806e21ac01880d5025e001402a403780c600dc002809880c700dc046916c806f00dc002809b00c60014088886b00aa029c928881b0fde0282053cad717de2f2436786b1153a374a050c6a110de04b40538a29153a0a2c5e1409b806e157c0888375011a157443586cf14522a7411c929d26321ac478e915d05e61d7413c4037806e01260028049047e21ba024c08d020100de0248037004a1d54018879d006a19dc044c089042615bc5644037806201241f380530f26035432c8637006e4c5c2cd85190cee119482584d2811b00c41f3901080930014024808d013321ac040c08110dd0236024886b00bf00c41f387591ac63122024c00500be0124031c08d06ad0126018805f0f260f9c0299317000a054c01283fb10d6012402a820d285e0abc8f68421111e21bc5488a8b02763d5c6e68d09039622bc53d8d39021a359c78e84c312f1015659c814e809300c401280350092009401a8055083a531c20c8d6b097a12ec0d987a70ae61e940a0825c80930aac8cf84510f8e012202fc0050f26092c28a886b00be1d740cb405f82a6017c60e84c317e5017e012803500aa106423684a900364abc316857b10a212ec3d9869d232d01560188025084211443198025006a1f1c2b7885109761f6c34e8ef4809b00c41f18447067634d424d92b5139a02641b984fd01d207540b24005800a039c0188055000b0134a968031009a001401e9188809b00c406380ff0062009422383e303c60134063886b03ce312402f8063141e30dc1178a8a80c700c40128447086204ac11787b31516222a02fc031004a111c06383e303c601344358c4922be079c3ac805f11162a445458f571a72018c61b8775178a38cc08640638062111c01a81fd06de31ca026c0310666111c69a849b11b2590a012c063009a009476a8264804b009401f886f00c6013426e407184de05d2026c03100c60094437804d2c4601c4026952d10de018c02680252c460e6c435875928e200ec13784b316390136050809b10de01340318025007e13e2050c86f00c6013409b855f10de018c026823f004a0cec01f82610146222c5488a8b152a3d5c6e689e5148a0284398813b1a7219b4056899b22f6332a056c025067621bc031813b0cda193c1bb819902f22f22050c06310de08fc0518f7516724fd4a9d8bd6809b028404d8031009a061c01240a18062009402681850a761052026c04d01360134012876b22d901360188025009a00c4012853b020200c4029886f07361e4c98b852d004a00fc28a80631f262a447ab8643019e028401880df00fe0dcc0b38107085e5c7a050c031046e009401f80631f262a447ab853b07063dd49fa8643017a0dd412d811110de05ac0708945138202ec1e24063804a018c43780a120c202b423480e6815b21bc03180a1004a41840f5828f015a3b5409240ad80620cec6a880f1007e0ad450740a18062018c0508031004a01c401292912312018e018886f00c602b401281211daa433401f88d90666283c4358a910eb21d747ab817b0c8602fc3fb80cf02d23fcc28d40638062031c04d8031018e0094031916c815b00c405680251c96069c20a40ad8062009472580c71c8a1da44354025804a039c093886f01ba02b416f8025030608ac0e283c1039102b643780dd015a009409bc86b0ede0e1a056c0dd004a02b4099c1a30135049e012809a824b2e1c1e18ba081eb) (ReplayFast.packedGroup 6 0x11740aa80411b9a190c32580cf0a7a005c04c80a10ea607fc7c540178006001413e815d0582370c94a8a9c801b000c00080bf001a23bc03b82530066536c0bf81ef01390036001800500020034214801706d60e2c03c4017800602fc00094db06d60a048038149017602f4050400d800a000c1b3800104da00f45488a950302291422e94368003000c15f80008013000c22e836719660602000c003000a0094084816f0e16000417b800907f6005c358803907b21d84bb68a992ee200bc0068a9f153a373454689ed111633bc3368669019601ac3388a0d0332167c2a48654801b001401280030d6205bc6e98fa5253a0c4431e88f9140e2a4454589a513ca19b4006866880730014012800300020bdc08480170d62024c037816f1d0e06ac31b800907f61c2c3c980390ef64c64a108421087210ec54f8a9d0f661efc2c08dcd134a27b4a5189670cda04f406184190296063c121812f097900e600180050002042400b86b100120fec17b816f0e161f6c3f387e9009e0604755815b071a163c2f98ff512ce283439a814d2ee22a742cf929d13261f0401c404f8006042400b86b102de3a1c0d5800105ee024c03780090412049c80381f8801b030c074800d0b3d00be86487e7153e2a7475f89ed005e1cea01cc025000a11fc47c867115222a2c0658f5713ca036c323837d0cd100d6002843b0069005e00b8009000602d2005c0052a864ef2004c003000a00241ec815d00020bdc084857f000a0094001816f0ec21c2c084977105ee2a640ae81c123be35343f386bb15222a4c54585f3134a3194506834d0efa016c2d085290a2d0026001815d00020bdc0b7870b021200240c0800b26f209f2005c003000a05bc00080090016005c17b815d012600e434e804f08523d646a6404f800618dc3c9804f0cee07043e4832f1cfd013e040869909a616dc2b98d87009e006c1238394809f02040d783970b6900e6002800323be0422005c0050006042417b815d084e1c2caee888f069a0d2c0e091df15221f9c3f486b71eae4e6c02d40098006001401280170212000417b815d08ea109c0b7870b00120b042248295134a2a2c35d86b9138e2a7c9de8cef080e1ab406582ed0ce1002600180050222096c3858375025e06ac3af85472ee2456c01c86bb00120d2c005804f051a295a004c70b133200243cc404f804a1d7c38581651b8a002a01cd68521d900d60e18358802f000c1008001800604240b7803500a20004027836b00061ac474381ab11de020c13e80170302056c746401781ce18dc04c88ef006e4bd4ba18039002e182c301802120a601ec08f4083813202fc24a80832e6e537c27f8501139a03240ba404f800603641b54001800600140128051006a05bc385810902ba013c1ec87610d623a1c0d58093000203141608449020a269452487e70fd228dc1e597450a8a19b2000c00302121ac40b787610e1606041c680eb1e6e152c07b80e3133207ec52d822d000103de2438af5046103ae0018005004a05bc08486b1071a1c2c3f387e901c626944cd81fb2b5628dc52480f70a6219b41e5845281c7000c358834d0696000402d924b028e28a44f6866c818b18dc47792f52e86083c05f88ef018a401c16a9233017645640508603164d031605f81ad0ba21ea2027c003006a0144477816f0212022419986b11d0e03140d581ef009d03160018005004a1c2c16089a5146e0574082866d0fb61f9c3f48143028e008c33881ab01961d7c8fc409d83d20daa028c005004a000c01a84c102120d9c02883fb013208bc50d8a8b11164b8c3e08176808f00140128e811eae093a01ac003006a02d402340778076026447780bf0aed011e001803511de05bc385810902ba031413e82c1090a011c1ec8761046627bc8368a5706d60e6c1d5873f013a06042a380070355011e001836b0006022406282c104fa00d447786d502de1c2c084881b013a269454f844913de27e45148a57008e060413980f9255e1e6401185470355011e001825b0222031c0d5875f0a8e150c0238fa700ed0316001803506d602fc09f803304a623bc04e827303d20ccc0bf40b580760daa01ac02500060014084816f06ce01444648093006a3adc056409380060daa028c003000a00941b3816f0212206c0ae805104fa0b04062809307b21d8446480b4818b000cb8981aa8127000c1b3870b0abe031c0c080c5214612142448093115a1fa439b85f30bf228640718a91152a3d5c4db8a4516ba46b408b81190c9214c427240e3800a4b8c04540c58e16428c05ac0050e165dc40718489012617e4922808b800a00948ec91cb0ad101460028025000605741b384c102de1c2c084837500a20f648de845d119205544d2915b091229ec7ab8dcd069a0d2c2938fdf01150146001815d02de01440d5845d1d0d01460018025000a0d9c260816f0e160424063818108ba23240aa89a5115e468c1fe8eec804b000c19c40058246000e0288003023600146a281028007009407f805110d600140b6915f000501460288005016a03ac43740b580a20014099906110dd02be0628219013213140e8405180a221ac21680ff000a06d4057405181fe00140128051016a00fc0be925480a303fc435805102be092c1448d450259057e002925482b30d1c77e405181fe00948af815910de04b443583af00a1)))) (q (q (ReplayFast.packedGroup 6 0xd9a011c0030012003c0da827d018e060407c855f04b60574160802318e22a7c54e8f571b9a26945468aad0ca246744f890910115008e0038003030203e43f287e3003a26dc6e689a5235a090c5409284803b001c002802515222a7c7d382068033001c3da8004801f1cc4004c001004a000c0028007001209f40b7819100e61ed4385833b27ea4eb44458349068e14a42988a9115262a2c0078ebf1e5640544f28a0d0fbe016c2cf81f70cdd0026000800300e605bc38580090017000c002800708524eb2004c00100060014012800703220cec0b7870b0f6a01cc00e82f700120f6418c800b03020ef4445976d15222a4c54b8a4d1eae373475f9015123201545748cf50605002e0008005000e00940018191067600241ec816f0e161ed4039801d05ee00640ae80b3084e002c11a8a9115262a2cad4834d0696293479589e5079631ec2e282268013000400280070006064419d816f0e161ed4039800903024fd444593ad15222a4c2948a4d1eae373475f901519b6190c5748cf503e2034c02d4009800200140018007004a064419d800900461b54040825b0abe05bc38587b500e60dd400e82f702220064029865902ba222c02e8427001608d45498a8b152e006cad485290a620d341a58f2b13ca19ec48c85e3044e26fc03280a30121008e2588124801300040028003000e064419d816f0e161ed40398375003a0bdc1b38dab15222a4c54a8dcd1d7e3cac52287e108ba00243ef92391c52030408887bc803b000c00e836a80430004001827d06760d9c0fa802d0046031c0c0401d800605bc010802b003a1c2c741802d800e001400180010f6a09f419d836700464fd40c0804d058100ae0038005000605bc010801d0056055c0d5402b800609f419d80c703020634011c007000a36ac7f686928043001c0028003003a0cec59483671b562a446e68f7b01c1007600080030321001e000800304f5000600182bf00060014012800105ee007413e8007021210149338b6d153a03e43674001800600cc0028003006a0074017827d000e1ac400081ab0852190448d8a1b1eae14fc6e489e515223a34327802d0cda224c0c080f1084205c401b81e10056123c79783d90662033c05d8779061601fc2de88108003000c1b5800300021e1400386b1006a23bc00e827d0fde008c7de83d9065600e40c08e8d05f228a40ae89ed004219b412a813d28d2082c056403991de00043f787851dde00dcba1836f029d00d600182bf0006001422e8367003a00bc260827d000e206c0848011008e056c8d7812909163a3451f8a9d00cd00ae47780010f0e022419981e301be015c0ec802b0ff62162017c003004a0014000836b0fde1ecc260802f11de02a4214803f0212007413e80070d6219047ab816a805f000c0028025003a0dac01f81090f7e1f0413e800700021cc440d83670d4205ac7ab801701620fec5458176803b0014001801d005e10a47a7402f803a00bc003800500060004125878505ee222c5488a8b152a3d5c6e68d09148a190429080350c6e03441ad8ab1021100d60008009001a018c038401d800a000c01782f7000e0004398881b06d6058472a806f0212017c214801c80670afc084402f800a00bc4458a9100063d5c1b58003000209a42148640805f000c000836b04d210a40b08109000e1cc440d801d8c8202c450d400780060cec00382f7003a00bc0c08033080a00d4214836b000606ac36a833b021200ec01e803907b100d6001802f030200cc13e800705be0cec17b8109003a00d402080b502b901060028f171a1d00d60018005003a18dc0008785000e1ecc1b5805f0076064a019c00306d6000c0178181000e0bdc00e8001019a10a400181ab0006001401286d5067604240008e5500760f640ae83bd0ef2109c23a8033277a0b745488a8b152e08447ab8d0912323c146b48240806700140128779077a206c3df888f006a2a4406589fd158100be0018005003a0cec00382f702120004398881b005e00cc13e840501261fbc01d803d02ba0f6409c804105261eac3d994f9283e50c40ce86b905da0b12020c00500060bdc0ae8427058209f41758407061e271c4e28195153a35a201ec003000a09f419d810900021cc440d803b02ba0b04213803d0f6653e49de941f2862067454586b9058a33fc1768406807b00043f78787050a02e40854033800600bc00e800706d60004031833b0fde395401d81cd00b22c74077810703ae04dc7978395200e094408780e4805f0014001801d000e000406a805f06d6000c002800101aa196431b82f70676042401d80ab02ba401c0ee941e803b000c0038200801b000c1b3810908ba01b476e8060800f000c19d8109001a00bc36a8007030200740d5842900ae00cc1ec80b50073000c012827d0756012c84787791036057416084851a1e4e744da89b911c234344ff8a131e0a2782019c8ef00021e1c0448333005604ac42c867704e61fea00ec003005e000400e836a800f000c01788ef000200dc03e800700b204c40a980bd021a18d42c283f90b520272003c0370c6e5d0c0038d7b021500be0018005004a0cec260810906ce00bc214845d0c823d5c0aa402f8006001401283670676003413e84c1021200bc0c0845d1d1a37340aa402f8006009400280010f0a0d9c19d827d098204240888037018e) (ReplayFast.packedGroup 5 0x129c208810b0aa6200c315823a803300040018009000e001400583d9063211ac10e87db222e080c77c400d800a000c003801705ee1ed44458a8b152a3424522800c802f00240018007000a004408487b5098200c41b3888b15222a2c54a845d1eae37346848a451e3a29ec455864321721b6c2fc881f02e625a48064011800e000c00280970006001c01280050212002c1ec8017002a004200bc001000e000c002815d02121ed4005846b07b20bdc0b184750166109c18c8a93152e27247958919077a31ec26a81810c1e06ec036941f0cb22b1a008c0010006001401280070abe057408487b5001611ac1ec81f3002209f41608485002e1b5400c8a9f153a2a844db89a5151a2714795870d0e1e231404591d923962644347856b052e03f420691ad070a051413180748033000400280250006001c242800b08d61ed41ec81f31f4e35942fc8207003a284c5498a8b149a26dc4d28f2b18ca1c3404291ad070a098c12f882f0e5e14c430f40178006005c1b34011800a001c001800100120574005846b0f6a0f640f984c106ea02fc00880f522b2071c0a0968f023a361c085801b097615cc0214011800e000c0028025001e1ed41b3845d111605545458a951eae37346848d67148a190c7488f1d0db6044c13c400b800a001c00180970012000400580af000a001c001801902ba222c54889b7012e001c00480010006002c40080a504fa1e3410c8b3b0e9e027c114801105ee07b408a89091f1a06a40c0839b00a61964bdf40118006001c002800b06763a0c063836711fe0602005c0010006001c01280050212006412d8023002209f44458a9115262a2c5268f571e5634244f28b4b008a00ac0d5842d0852448400580870c8e1c3c4bb8a0702a2029c03485ee805700140018109004600644458a8b1a12004413e802b24ce0bda015c005000600644458a911b9a004413e80c703021ac474640118012001400c810108da0042011c007000a000c04b80050012000c0848019036a008c20296c30012001c001800f036a0424011840500560bdc13e825b0fca1f8c01689b71b9a00bc121818105be023c07c8e7b02b20e22017c009000606d404682f704fa1e340848053009200bc5458a951a1229146e9800d0d3a196401385850cee03cc0cf97bd2a4500be0028019111500b60028025000e2a4454f8cef246223147d382228057001c00280030012000401182f7036a09f43c6801902ba0b0405984272862507c5488a8b0fb611744db8cff1cf6101c0c0829300a6012409387b1016e32543d581210ade03940b480d6804700240018005036a09f400c80c7030203e401180312482)) (q (ReplayFast.packedGroup 4 0x1eac20e81cf0b7d004e0008009001a004475e800f1002026a008c0010012000c00380050f6a003419d800f11162a5c48c8a95148a2a2c4f28a931e562a446e689b71eae29341fd8801001611ac1ec8367002209f400982f7022a04e418c8c7b24ee11743218ee30c3611b43208cfd230e069421c802880270024007800d00160264073849b03a213147e691548023000c000836706763c2c08a8d57027a04ea007c00100120034400800b001e03ec3a7801f292d003e0008009000a000c003800f02ba003445387b5001611ac1ec80111d7a0bdc0598427297e2a4c54b8f2b123231ec04a860f0bd609f40098181077a096411e87ec8027001c001800100122004a7f800b07b23af417b83190cb2018ca5681e5258e006c23685530c1a16cc26a8e991ce606ec1c780e5026900460038003000a00942af815d001a0cec3da800b07b236ac5488a8b1eae37344f2801104fa2d2417b845d0042190c8c38cca8023000c0008009100206c441f8b45053622e408a859d01ba4b042ba400d8006001c00280970006001c0128005001a0424005801507b100360018007000a004400583d9002e0bdc006801908da007409c89c90842004c08591ed05460aac33b80268027002440280090002004c15494c7016e1ec4076856f1926035a00ec0030012) (q (ReplayFast.packedGroup 1 0x4c8e380031d320a0c2a980fa8007001400380090006000400680111d7a0bdc00583d9002611b400784ab0272272421084af095a200419d84ed04aa) (ReplayFast.packedGroup 0 0x9300120004005800d001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h43 h44 h46 h50 h53 h58 h59 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2843,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3658,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1434,Z4107,Z1434,Z1434⟩,(R u71 Z1997 71)⟩,⟨⟨(R u7 Z285 7),Z3095,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z3841,Z986,Z986⟩,Z1545,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z495,Z3319,Z495,Z495⟩,⟨(R u71 Z1150 71),Z3946,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1636,Z2483⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1339,Z4024,Z1339,Z1339⟩,Z1834,Z2667⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z894 u114 114),Z3712,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1481,Z4144,Z1481,Z1481⟩,Z2034⟩,⟨⟨(R u71 Z313 71),(R u122 Z3202 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3884,Z1037,Z1037⟩,Z1567,Z2385⟩,⟨⟨(R Z552 u44 44),Z3353,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1189,Z3968,Z1189,Z1189⟩,Z1693,(R u50 Z2553 50)⟩,⟨⟨(R u7 Z704 7),Z3547,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1378,Z4044,Z1378,Z1378⟩,(R (R Z1876 u5 5) u53 53),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3760,Z925,Z925⟩,⟨Z1502,Z4166,Z1502,Z1502⟩,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u1 Z382 1),(R (R Z3260 u123 123) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z3908,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1587,Z2412⟩,⟨⟨Z586,Z3410,Z586,Z586⟩,⟨(R u57 Z1225 57),Z3984,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1749,(R Z2619 u59 59)⟩,⟨⟨Z749,Z3582,Z749,Z749⟩,⟨Z1394,Z4063,Z1394,Z1394⟩,(R u6 Z1912 6),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,Z3817,Z954,Z954⟩,Z1523,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z442,Z3303,Z442,Z442⟩,⟨(R u7 Z1113 7),(R Z3930 u53 53),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1618,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨Z1283,(R Z4006 u53 53),Z1283,Z1283⟩,Z1800,(R u50 Z2651 50)⟩,⟨⟨Z784,Z3618,Z784,Z784⟩,⟨Z1412,(R Z4085 u53 53),Z1412,Z1412⟩,Z1952,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2847,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3665,Z847,Z847⟩,⟨(R Z1451 u61 61),Z4111,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u71 Z2003 71)⟩,⟨⟨(R u7 Z294 7),Z3158,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z999,Z3868,Z999,Z999⟩,Z1550,Z2359⟩,⟨⟨Z512,Z3324,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3950,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1640,Z2487⟩,⟨⟨(R u70 Z677 70),Z3510,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1347 u59 59),Z4029,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1839,Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2882,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3718,Z898,Z898⟩,⟨Z1486,Z4154,Z1486,Z1486⟩,Z2040⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3231,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3896,Z1045,Z1045⟩,Z1572,(R u43 Z2389 43)⟩,⟨⟨Z560,Z3375,Z560,Z560⟩,⟨Z1196,Z3972,Z1196,Z1196⟩,(R u50 (R u42 Z1701 42) 50),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u71 Z720 71),Z3564,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1382,Z4048,Z1382,Z1382⟩,Z1881,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z2901,Z141,Z141⟩,⟨Z931,Z3775,Z931,Z931⟩,Z1509,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3291,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z3912,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1593,Z2424⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨(R u57 Z1232 57),Z3988,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u43 Z1760 43),Z2630⟩,⟨⟨Z758,Z3596,Z758,Z758⟩,⟨Z1399,Z4069,Z1399,Z1399⟩,(R u6 Z1924 6),Z2783⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3052,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z973,Z3826,Z973,Z973⟩,Z1532,(R (R (R Z2297 u41 41) u46 46) u61 61)⟩,⟨⟨Z459,Z3307,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3934,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1622,Z2466⟩,⟨⟨(R Z631 u69 69),Z3469,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1294 u58 58),Z4010,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1820 u44 44),Z2655⟩,⟨⟨Z790,Z3623,Z790,Z790⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,(R u7 Z1967 7),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z858 50),Z3677,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1457,(R Z4135 u53 53),Z1457,Z1457⟩,Z2016⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z3876,Z1003,Z1003⟩,Z1558,Z2371⟩,⟨⟨Z527,Z3331,Z527,Z527⟩,⟨Z1170,Z3954,Z1170,Z1170⟩,(R u1 Z1653 1),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4033,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1846,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3724,Z905,Z905⟩,⟨Z1491,(R Z4158 u53 53),Z1491,Z1491⟩,Z2048⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z3900,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1578,(R u43 Z2394 43)⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,⟨Z1204,Z3976,Z1204,Z1204⟩,(R u50 (R u42 Z1710 42) 50),Z2594⟩,⟨⟨(R u71 Z727 71),Z3570,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1386,Z4054,Z1386,Z1386⟩,Z1889,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,Z2906,Z164,Z164⟩,⟨Z939,Z3782,Z939,Z939⟩,Z1513,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59)⟩,⟨⟨Z424,Z3295,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3916,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1609 u64 64),(R Z2433 u107 107)⟩,⟨⟨Z609,Z3427,Z609,Z609⟩,⟨Z1269,Z3992,Z1269,Z1269⟩,Z1775,(R Z2643 u113 113)⟩,⟨⟨Z766,Z3606,Z766,Z766⟩,⟨Z1404,Z4074,Z1404,Z1404⟩,(R u70 Z1940 70),Z2794⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z3830,Z977,Z977⟩,Z1536,Z2304⟩,⟨⟨Z474,Z3311,Z474,Z474⟩,⟨(R u7 Z1129 7),Z3938,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1626,Z2473⟩,⟨⟨(R u6 Z641 6),Z3479,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u122 Z1315 122),Z4014,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R Z1825 u44 44),(R u50 Z2659 50)⟩,⟨⟨(R u1 Z800 1),Z3642,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1420,Z4096,Z1420,Z1420⟩,(R u7 Z1974 7),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3696,Z872,Z872⟩,⟨(R (R Z1477 u89 89) u125 125),Z4139,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2023⟩,⟨⟨(R u71 Z309 71),(R u122 Z3196 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3880,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1563,(R Z2380 u106 106)⟩,⟨⟨Z533,Z3339,Z533,Z533⟩,⟨Z1181,Z3962,Z1181,Z1181⟩,(R u65 Z1670 65),(R u50 Z2545 50)⟩,⟨⟨(R u7 Z697 7),Z3531,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4039,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1850,(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2891,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3739,Z916,Z916⟩,⟨Z1496,Z4162,Z1496,Z1496⟩,Z2059⟩,⟨⟨(R u1 Z370 1),Z3247,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3904,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1583,(R u43 Z2399 43)⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,⟨Z1213,Z3980,Z1213,Z1213⟩,(R (R Z1744 u106 106) u114 114),Z2607⟩,⟨⟨Z735,Z3577,Z735,Z735⟩,⟨Z1390,Z4059,Z1390,Z1390⟩,(R Z1900 u69 69),(R u50 Z2766 50)⟩⟩,⟨⟨⟨Z190,Z2910,Z190,Z190⟩,⟨Z950,Z3787,Z950,Z950⟩,Z1518,Z2267⟩,⟨⟨Z433,Z3299,Z433,Z433⟩,⟨(R u70 Z1102 70),Z3924,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1613 u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨Z1275,Z4000,Z1275,Z1275⟩,(R Z1796 u107 107),Z2647⟩,⟨⟨Z775,Z3614,Z775,Z775⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u70 Z1947 70),(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3091 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3835,Z981,Z981⟩,Z1540,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u43 Z484 43),Z3315,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1142 71),Z3942,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1630,Z2479⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1328,Z4018,Z1328,Z1328⟩,Z1830,(R u50 Z2663 50)⟩,⟨⟨(R u1 Z809 1),Z3652,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1427,Z4100,Z1427,Z1427⟩,(R u71 Z1988 71),Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2844,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3660,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1440,(R Z4108 u53 53),Z1440,Z1440⟩,(R u71 Z1999 71)⟩,⟨⟨(R u7 Z286 7),Z3096,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z3854,Z994,Z994⟩,Z1546,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨(R u71 Z1152 71),Z3947,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1637,Z2484⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1344 u59 59),Z4026,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1835,Z2678⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z895 u114 114),Z3713,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1482,Z4145,Z1482,Z1482⟩,Z2035⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3203 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3885,Z1039,Z1039⟩,Z1569,Z2386⟩,⟨⟨(R Z553 u44 44),Z3357,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1190,(R Z3969 u53 53),Z1190,Z1190⟩,(R u42 Z1695 42),(R u50 Z2557 50)⟩,⟨⟨(R u7 Z706 7),Z3550,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1379,Z4045,Z1379,Z1379⟩,(R (R Z1878 u5 5) u53 53),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3761,Z926,Z926⟩,⟨Z1505,Z4167,Z1505,Z1505⟩,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u1 Z385 1),(R Z3261 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),Z3909,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1588,Z2416⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨(R u57 Z1226 57),Z3985,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u43 Z1751 43),(R Z2620 u59 59)⟩,⟨⟨Z751,Z3589,Z751,Z751⟩,⟨Z1395,Z4064,Z1395,Z1395⟩,(R u6 Z1915 6),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z956,Z3823,Z956,Z956⟩,Z1529,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z448,Z3304,Z448,Z448⟩,⟨(R u7 Z1116 7),Z3931,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1619,Z2462⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z4007,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1802,Z2652⟩,⟨⟨Z786,Z3619,Z786,Z786⟩,⟨Z1413,Z4086,Z1413,Z1413⟩,Z1958,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2849,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z849 50),Z3666,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R Z1453 u61 61),Z4112,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u71 Z2004 71)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z3873,Z1000,Z1000⟩,Z1552,Z2363⟩,⟨⟨(R Z522 u107 107),Z3325,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1158,Z3951,Z1158,Z1158⟩,(R u1 Z1644 1),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u70 Z679 70),Z3512,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1348 u59 59),Z4030,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1841,Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3719,Z900,Z900⟩,⟨Z1487,Z4155,Z1487,Z1487⟩,Z2042⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3897,Z1048,Z1048⟩,Z1573,Z2390⟩,⟨⟨Z566,Z3376,Z566,Z566⟩,⟨Z1198,Z3973,Z1198,Z1198⟩,(R u42 Z1704 42),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z721 71),Z3566,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,Z4049,Z1383,Z1383⟩,Z1883,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z933,Z3776,Z933,Z933⟩,Z1510,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3292,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z3913,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1595,(R Z2429 u107 107)⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z3989,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u43 Z1763 43),Z2639⟩,⟨⟨Z760,Z3598,Z760,Z760⟩,⟨Z1400,Z4071,Z1400,Z1400⟩,(R Z1926 u46 46),Z2787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z974,Z3827,Z974,Z974⟩,Z1533,(R (R Z2298 u41 41) u46 46)⟩,⟨⟨(R Z469 u106 106),Z3308,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1124 7),Z3935,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1623,Z2469⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨(R Z1295 u58 58),Z4011,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1822,Z2656⟩,⟨⟨Z792,Z3625,Z792,Z792⟩,⟨Z1417,Z4090,Z1417,Z1417⟩,(R u7 Z1968 7),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2855,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z860 50),Z3689,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1462,Z4136,Z1462,Z1462⟩,Z2017⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3877,Z1004,Z1004⟩,Z1559,(R Z2376 u106 106)⟩,⟨⟨Z528,Z3333,Z528,Z528⟩,⟨Z1172,Z3955,Z1172,Z1172⟩,(R u1 Z1656 1),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3519,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4034,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1847,Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2887,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3733,Z907,Z907⟩,⟨Z1492,(R Z4159 u53 53),Z1492,Z1492⟩,Z2049⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),Z3901,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1579,(R u43 Z2395 43)⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,⟨Z1207,Z3977,Z1207,Z1207⟩,Z1720,Z2597⟩,⟨⟨(R u71 Z729 71),Z3572,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1387,Z4055,Z1387,Z1387⟩,Z1890,Z2753⟩⟩,⟨⟨⟨Z187,Z2907,Z187,Z187⟩,⟨Z942,Z3783,Z942,Z942⟩,Z1514,(R (R (R u43 Z2195 43) u44 44) u59 59)⟩,⟨⟨(R u42 Z425 42),Z3296,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1097 70),Z3921,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1610 u64 64),(R Z2434 u107 107)⟩,⟨⟨Z610,Z3430,Z610,Z610⟩,⟨Z1271,Z3997,Z1271,Z1271⟩,Z1778,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z768,Z3610,Z768,Z768⟩,⟨Z1405,Z4075,Z1405,Z1405⟩,(R u70 Z1941 70),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z3831,Z978,Z978⟩,Z1537,Z2306⟩,⟨⟨(R u43 Z478 43),Z3312,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u7 Z1130 7),Z3939,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1627,Z2475⟩,⟨⟨(R u6 Z644 6),Z3486,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1316 u89 89),Z4015,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1827,(R u50 Z2660 50)⟩,⟨⟨(R u1 Z802 1),Z3644,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1421,(R Z4097 u53 53),Z1421,Z1421⟩,(R u7 Z1976 7),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3707,Z873,Z873⟩,⟨(R Z1478 u125 125),Z4141,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2025⟩,⟨⟨(R u71 Z310 71),(R u122 Z3197 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3881,Z1032,Z1032⟩,Z1564,(R Z2381 u106 106)⟩,⟨⟨Z539,Z3341,Z539,Z539⟩,⟨Z1184,Z3963,Z1184,Z1184⟩,(R u65 Z1673 65),(R u50 Z2547 50)⟩,⟨⟨(R u7 Z700 7),Z3540,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z4040,Z1375,Z1375⟩,Z1851,(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2892,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3756,Z919,Z919⟩,⟨Z1497,Z4163,Z1497,Z1497⟩,Z2060⟩,⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3905,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1584,(R u43 Z2401 43)⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,⟨Z1214,Z3981,Z1214,Z1214⟩,(R (R Z1745 u106 106) u114 114),(R Z2615 u59 59)⟩,⟨⟨Z739,Z3578,Z739,Z739⟩,⟨Z1391,Z4060,Z1391,Z1391⟩,(R Z1901 u69 69),Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2911,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3789,Z951,Z951⟩,Z1519,Z2268⟩,⟨⟨(R u42 Z434 42),Z3300,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1103 70),Z3927,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1615,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z618,Z3436,Z618,Z618⟩,⟨Z1277,Z4003,Z1277,Z1277⟩,(R Z1797 u107 107),(R u50 Z2648 50)⟩,⟨⟨Z777,Z3615,Z777,Z777⟩,⟨Z1409,Z4081,Z1409,Z1409⟩,(R u70 Z1949 70),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3092 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3837,Z982,Z982⟩,Z1541,(R Z2324 u105 105)⟩,⟨⟨(R u43 Z487 43),Z3316,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1144 71),Z3943,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1633,Z2480⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1330,Z4019,Z1330,Z1330⟩,Z1831,Z2664⟩,⟨⟨(R u1 Z811 1),Z3653,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1428,Z4101,Z1428,Z1428⟩,(R u71 Z1991 71),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2845,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3661,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1449,Z4109,Z1449,Z1449⟩,(R u71 Z2000 71)⟩,⟨⟨(R u7 Z287 7),Z3097,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z3861,Z996,Z996⟩,Z1547,Z2357⟩,⟨⟨Z503,Z3321,Z503,Z503⟩,⟨(R u71 Z1153 71),Z3948,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1638,Z2485⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1345 u59 59),(R Z4027 u53 53),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1836,Z2679⟩⟩,⟨⟨⟨Z35,(R Z2880 u64 64),Z35,Z35⟩,⟨(R Z896 u114 114),Z3715,(R Z896 u114 114),(R Z896 u114 114)⟩,⟨Z1483,Z4146,Z1483,Z1483⟩,Z2038⟩,⟨⟨Z315,(R Z3208 u125 125),Z315,Z315⟩,⟨Z1041,Z3886,Z1041,Z1041⟩,Z1570,(R u43 Z2387 43)⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1191,(R Z3970 u53 53),Z1191,Z1191⟩,(R u50 Z1696 50),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z714 71),Z3557,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1380,Z4046,Z1380,Z1380⟩,Z1879,Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3762,Z928,Z928⟩,Z1506,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58)⟩,⟨⟨(R Z391 u41 41),(R Z3262 u123 123),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1077 6),Z3910,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1589,Z2418⟩,⟨⟨Z592,Z3413,Z592,Z592⟩,⟨(R u57 Z1229 57),Z3986,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1752,Z2626⟩,⟨⟨Z752,Z3591,Z752,Z752⟩,⟨Z1396,Z4065,Z1396,Z1396⟩,(R u6 Z1918 6),Z2781⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 (R u121 Z2979 121) 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z969,Z3824,Z969,Z969⟩,Z1530,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z450,Z3305,Z450,Z450⟩,⟨(R u7 Z1118 7),Z3932,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1620,Z2464⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z4008,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1803,Z2653⟩,⟨⟨Z787,Z3620,Z787,Z787⟩,⟨Z1414,Z4087,Z1414,Z1414⟩,(R u7 Z1962 7),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2850,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u50 Z854 50),Z3670,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨(R Z1454 u61 61),Z4132,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2005⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z3874,Z1001,Z1001⟩,Z1553,Z2365⟩,⟨⟨(R Z525 u107 107),Z3327,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1163,Z3952,Z1163,Z1163⟩,(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z682,Z3514,Z682,Z682⟩,⟨Z1353,Z4031,Z1353,Z1353⟩,Z1842,Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3721,Z902,Z902⟩,⟨Z1488,Z4156,Z1488,Z1488⟩,Z2043⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3898,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1575,Z2392⟩,⟨⟨Z570,Z3378,Z570,Z570⟩,⟨Z1200,Z3974,Z1200,Z1200⟩,(R u50 Z1705 50),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z723 71),Z3568,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1384,Z4050,Z1384,Z1384⟩,Z1884,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z162,Z2904,Z162,Z162⟩,⟨Z935,Z3778,Z935,Z935⟩,Z1511,(R (R u43 (R Z2192 u41 41) 43) u44 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3293,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z3914,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1599,(R Z2430 u107 107)⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z3990,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1769,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z761,Z3602,Z761,Z761⟩,⟨Z1402,(R Z4072 u53 53),Z1402,Z1402⟩,(R u70 Z1935 70),Z2788⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z3828,Z975,Z975⟩,Z1534,(R (R (R Z2299 u41 41) u46 46) u61 61)⟩,⟨⟨(R Z472 u106 106),Z3309,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1126 7),Z3936,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1624,Z2470⟩,⟨⟨(R u6 Z635 6),Z3472,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u122 Z1308 122),Z4012,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1823 u44 44),Z2657⟩,⟨⟨(R u1 Z795 1),Z3627,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1418,Z4093,Z1418,Z1418⟩,(R u7 Z1971 7),(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2856,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z863 50),Z3690,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,Z2019⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z3878,Z1009,Z1009⟩,Z1561,(R Z2377 u106 106)⟩,⟨⟨Z529,Z3335,Z529,Z529⟩,⟨Z1176,Z3956,Z1176,Z1176⟩,(R u1 Z1659 1),(R u50 Z2542 50)⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4035,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1848,Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2888,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3735,Z911,Z911⟩,⟨Z1493,(R Z4160 u53 53),Z1493,Z1493⟩,Z2051⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3245,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3902,Z1057,Z1057⟩,Z1581,Z2396⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,⟨Z1210,Z3978,Z1210,Z1210⟩,(R Z1742 u114 114),Z2600⟩,⟨⟨(R u71 Z730 71),Z3574,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1388,Z4057,Z1388,Z1388⟩,Z1892,(R u50 Z2764 50)⟩⟩,⟨⟨⟨Z188,Z2908,Z188,Z188⟩,⟨Z945,Z3784,Z945,Z945⟩,Z1516,(R (R u43 (R Z2196 u41 41) 43) u59 59)⟩,⟨⟨(R u42 Z428 42),Z3297,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1099 70),Z3922,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1611 u64 64),Z2435⟩,⟨⟨Z612,Z3432,Z612,Z612⟩,⟨Z1272,Z3998,Z1272,Z1272⟩,Z1784,(R Z2645 u123 123)⟩,⟨⟨Z771,Z3611,Z771,Z771⟩,⟨Z1406,Z4076,Z1406,Z1406⟩,(R u70 Z1944 70),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3089 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3832,Z979,Z979⟩,Z1538,Z2311⟩,⟨⟨Z480,Z3313,Z480,Z480⟩,⟨Z1132,Z3940,Z1132,Z1132⟩,Z1628,Z2476⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4016,Z1322,Z1322⟩,Z1828,(R u50 Z2661 50)⟩,⟨⟨(R u1 Z806 1),Z3645,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1422,Z4098,Z1422,Z1422⟩,(R u7 Z1977 7),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3708,Z882,Z882⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4142 u53 53),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2028⟩,⟨⟨(R u71 Z311 71),Z3198,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3882,Z1034,Z1034⟩,Z1565,Z2382⟩,⟨⟨(R Z550 u44 44),Z3351,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1186,Z3964,Z1186,Z1186⟩,(R u65 Z1679 65),(R u50 Z2548 50)⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1376,Z4042,Z1376,Z1376⟩,Z1852,(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2893,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3758,Z921,Z921⟩,⟨Z1499,Z4164,Z1499,Z1499⟩,Z2061⟩,⟨⟨(R u1 Z376 1),(R (R Z3258 u123 123) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z3906,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1585,Z2410⟩,⟨⟨Z580,Z3401,Z580,Z580⟩,⟨(R u57 Z1220 57),Z3982,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1746,(R Z2616 u59 59)⟩,⟨⟨Z745,Z3579,Z745,Z745⟩,⟨Z1392,Z4061,Z1392,Z1392⟩,Z1905,Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2927 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3791,Z952,Z952⟩,Z1520,Z2269⟩,⟨⟨(R u42 Z437 42),Z3301,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1105,Z3928,Z1105,Z1105⟩,Z1616,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨Z1280,Z4004,Z1280,Z1280⟩,(R Z1798 u107 107),(R u50 Z2649 50)⟩,⟨⟨Z778,Z3616,Z778,Z778⟩,⟨Z1410,Z4082,Z1410,Z1410⟩,(R u70 Z1950 70),Z2811⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3093 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3839,Z983,Z983⟩,Z1543,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u43 Z490 43),Z3317,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1146 71),Z3944,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1634,Z2481⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1334,Z4020,Z1334,Z1334⟩,Z1832,Z2665⟩,⟨⟨Z814,Z3654,Z814,Z814⟩,⟨Z1429,Z4104,Z1429,Z1429⟩,(R u71 Z1993 71),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2846,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3663,Z845,Z845⟩,⟨(R Z1450 u61 61),Z4110,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2002 71)⟩,⟨⟨(R u7 Z292 7),(R Z3103 u123 123),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3866,Z998,Z998⟩,Z1549,Z2358⟩,⟨⟨Z506,Z3323,Z506,Z506⟩,⟨(R u71 Z1155 71),Z3949,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1639,Z2486⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1346 u59 59),Z4028,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1837,Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2881 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z897 u114 114),Z3716,(R Z897 u114 114),(R Z897 u114 114)⟩,⟨Z1485,(R Z4153 u53 53),Z1485,Z1485⟩,Z2039⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3895,Z1043,Z1043⟩,Z1571,(R u43 Z2388 43)⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨Z1194,Z3971,Z1194,Z1194⟩,(R u42 Z1698 42),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3563,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1381,Z4047,Z1381,Z1381⟩,Z1880,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z3763,Z929,Z929⟩,Z1508,(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58)⟩,⟨⟨(R u65 Z396 65),(R (R Z3263 u123 123) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1079,Z3911,Z1079,Z1079⟩,Z1590,Z2422⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨(R u57 Z1231 57),Z3987,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u43 Z1754 43),Z2627⟩,⟨⟨Z755,Z3593,Z755,Z755⟩,⟨Z1398,Z4068,Z1398,Z1398⟩,(R u6 Z1921 6),Z2782⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z972,Z3825,Z972,Z972⟩,Z1531,Z2276⟩,⟨⟨Z453,Z3306,Z453,Z453⟩,⟨(R u7 Z1120 7),Z3933,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1621,Z2465⟩,⟨⟨(R Z630 u69 69),Z3446,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1293 u58 58),Z4009,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1811,Z2654⟩,⟨⟨Z789,Z3621,Z789,Z789⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,(R u7 Z1965 7),Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2853,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3674,Z856,Z856⟩,⟨Z1456,Z4134,Z1456,Z1456⟩,Z2011⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z3875,Z1002,Z1002⟩,Z1555,Z2369⟩,⟨⟨(R Z526 u107 107),Z3328,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1168,Z3953,Z1168,Z1168⟩,(R u1 Z1650 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z686,Z3515,Z686,Z686⟩,⟨Z1365,Z4032,Z1365,Z1365⟩,Z1844,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2885 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3722,Z903,Z903⟩,⟨Z1490,Z4157,Z1490,Z1490⟩,Z2045⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3899,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1576,(R u43 Z2393 43)⟩,⟨⟨Z571,Z3380,Z571,Z571⟩,⟨Z1202,Z3975,Z1202,Z1202⟩,(R u50 (R u42 Z1707 42) 50),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3569,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1385,Z4051,Z1385,Z1385⟩,Z1886,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,Z2905,Z163,Z163⟩,⟨Z937,Z3780,Z937,Z937⟩,Z1512,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59)⟩,⟨⟨Z421,Z3294,Z421,Z421⟩,⟨(R u70 Z1093 70),Z3915,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1608,(R Z2431 u107 107)⟩,⟨⟨(R Z604 u5 5),Z3425,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1237,Z3991,Z1237,Z1237⟩,Z1773,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z763,Z3603,Z763,Z763⟩,⟨Z1403,Z4073,Z1403,Z1403⟩,(R u70 Z1938 70),Z2793⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z3829,Z976,Z976⟩,Z1535,(R (R (R Z2301 u41 41) u46 46) u61 61)⟩,⟨⟨(R Z473 u106 106),Z3310,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1127 7),Z3937,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1625,Z2471⟩,⟨⟨(R u6 Z638 6),Z3473,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4013,Z1312,Z1312⟩,(R Z1824 u44 44),(R u50 Z2658 50)⟩,⟨⟨(R u1 Z798 1),Z3629,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1419,Z4094,Z1419,Z1419⟩,(R u7 Z1973 7),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3691,Z866,Z866⟩,⟨(R (R Z1476 u89 89) u125 125),Z4138,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2022⟩,⟨⟨(R u71 Z308 71),(R u122 Z3195 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3879,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1562,(R Z2378 u106 106)⟩,⟨⟨Z530,Z3337,Z530,Z530⟩,⟨Z1178,Z3961,Z1178,Z1178⟩,(R Z1661 u41 41),(R u50 Z2544 50)⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1373 u123 123),Z4036,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1849,(R Z2694 u114 114)⟩⟩,⟨⟨⟨Z88,Z2890,Z88,Z88⟩,⟨Z913,Z3737,Z913,Z913⟩,⟨Z1494,(R Z4161 u53 53),Z1494,Z1494⟩,Z2054⟩,⟨⟨Z368,Z3246,Z368,Z368⟩,⟨(R u6 Z1060 6),Z3903,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1582,Z2398⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,⟨Z1212,Z3979,Z1212,Z1212⟩,(R (R Z1743 u106 106) u114 114),Z2601⟩,⟨⟨(R u71 Z732 71),Z3575,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,(R Z4058 u53 53),Z1389,Z1389⟩,Z1895,(R u50 Z2765 50)⟩⟩,⟨⟨⟨Z189,Z2909,Z189,Z189⟩,⟨Z947,Z3786,Z947,Z947⟩,Z1517,Z2266⟩,⟨⟨(R u42 Z431 42),Z3298,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1100 70),Z3923,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1612 u64 64),Z2444⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨Z1274,Z3999,Z1274,Z1274⟩,(R Z1794 u107 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,⟨Z1407,Z4077,Z1407,Z1407⟩,(R u70 Z1946 70),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3090 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z3833,Z980,Z980⟩,Z1539,Z2317⟩,⟨⟨(R u43 Z481 43),Z3314,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1139 71),Z3941,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1629,Z2477⟩,⟨⟨(R u6 Z650 6),Z3489,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1325,Z4017,Z1325,Z1325⟩,Z1829,(R u50 Z2662 50)⟩,⟨⟨(R u1 Z808 1),Z3651,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1425,Z4099,Z1425,Z1425⟩,(R u7 Z1978 7),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3710,Z892,Z892⟩,⟨(R (R Z1480 u89 89) u125 125),Z4143,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2033⟩,⟨⟨(R u71 Z312 71),(R u122 Z3201 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3883,Z1035,Z1035⟩,Z1566,(R u43 Z2383 43)⟩,⟨⟨(R Z551 u44 44),Z3352,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1187,Z3967,Z1187,Z1187⟩,(R (R Z1687 u105 105) u113 113),(R u50 Z2551 50)⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,(R Z4043 u53 53),Z1377,Z1377⟩,(R (R Z1875 u5 5) u53 53),(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2894,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z3759,Z924,Z924⟩,⟨Z1500,Z4165,Z1500,Z1500⟩,Z2062⟩,⟨⟨(R u1 Z379 1),(R (R Z3259 u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3907,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1586,Z2411⟩,⟨⟨Z584,Z3403,Z584,Z584⟩,⟨(R u57 Z1223 57),Z3983,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u43 Z1748 43),(R Z2618 u59 59)⟩,⟨⟨Z746,Z3581,Z746,Z746⟩,⟨Z1393,Z4062,Z1393,Z1393⟩,(R u6 Z1909 6),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,Z3792,Z953,Z953⟩,Z1522,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨(R u42 Z440 42),Z3302,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1110,(R Z3929 u53 53),Z1110,Z1110⟩,Z1617,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨Z1281,(R Z4005 u53 53),Z1281,Z1281⟩,Z1799,(R u50 Z2650 50)⟩,⟨⟨Z781,Z3617,Z781,Z781⟩,⟨Z1411,Z4084,Z1411,Z1411⟩,(R u70 Z1951 70),Z2812⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3094 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z984,Z3840,Z984,Z984⟩,Z1544,(R Z2326 u125 125)⟩,⟨⟨(R u43 Z493 43),Z3318,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u71 Z1148 71),Z3945,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1635,Z2482⟩,⟨⟨(R u70 Z668 70),Z3500,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1336,Z4023,Z1336,Z1336⟩,Z1833,Z2666⟩,⟨⟨(R u65 Z821 65),Z3656,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1431,Z4105,Z1431,Z1431⟩,(R u71 Z1994 71),Z2841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
