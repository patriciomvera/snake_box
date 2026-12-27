import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2469673 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 1581121) (lf 59930430971941)) (node (node (lf 1433745) (lf 12885426181) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 127007083520195) (lf 132506789388457)) (node (node (lf 1253401) (lf 12886089792) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 14027448523) (lf 62129856946225)) (node (node (lf 12819095707) (lf 125356540198966) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 136904298930391) (lf 140754603065566))) (node (node (node (lf 73733) (lf 3309887) (lf 73733) (lf 73733)) (lf 8486322024707295297670) (lf 141300197744817) (lf 56631493189671)) (node (node (lf 1450129) (lf 16643981317) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 48933703852041) (lf 15973843114)) (node (node (lf 119307817394327) (lf 16644186232) (lf 119307817394327) (lf 119307817394327)) (lf 252231819058266134) (lf 114912858317001) (lf 132507057856689)) (node (node (lf 123705863938201) (lf 117660629778496) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 122060489179290) (lf 1157564758855909568))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 3615931174303144902723) (lf 1908841)) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 8560226109437932765320) (lf 132507057823917)) (node (node (lf 102814874558611) (lf 139648178307096) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 5839151123) (lf 811059)) (node (node (lf 6644129827) (lf 14631485526) (lf 6644129827) (lf 6644129827)) (lf 69823350956063) (lf 140202833862815) (lf 3178765))) (node (node (node (lf 1417349) (lf 1089543) (lf 1417349) (lf 1417349)) (lf 8560118009301034107016) (lf 1026930679425286276) (lf 57731139051561)) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91882494582086001678942224) (lf 981897982156300482) (lf 16175194287)) (node (node (lf 846764701413228692) (lf 12886376512) (lf 846764701413228692) (lf 846764701413228692)) (lf 101717107875993) (lf 122060287959190) (lf 8523833403)) (node (node (lf 99517413531813) (lf 16644833400) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117047) (lf 123709622460577) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 35738221944865) (lf 468429893160960036)) (node (node (lf 1695879) (lf 14362001413) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 118211393151171) (lf 132506789159081)) (node (node (lf 18143619768329) (lf 14362484822) (lf 18143619768329) (lf 18143619768329)) (lf 12685090997) (lf 13893198023) (lf 508967238280806448)) (node (node (lf 14966841503) (lf 139650191573046) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 136903762043033) (lf 1153061708313116862))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 106115288670369) (lf 468430992672604198)) (node (node (lf 3422724115) (lf 139271) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 3837319128084159971336) (lf 1941613)) (node (node (lf 119309428007061) (lf 12080840728) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 123709085556937) (lf 141303419314385)) (node (node (lf 8264866511433774596240) (lf 126456722931776) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864795044787683484) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160359) (lf 111063963566275) (lf 57731273498665)) (node (node (lf 702645114753925252) (lf 13422362631) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040452263) (lf 1663051) (lf 62129856897103)) (node (node (lf 120407194820755) (lf 105564391079976) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 48384015106068) (lf 2039989)) (node (node (lf 93469629776035) (lf 131955757547606) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 140202699612367) (lf 3293453))) (node (node (node (lf 1679533) (lf 1089553) (lf 1679533) (lf 1679533)) (lf 11745468587) (lf 47833655337027) (lf 132506789404901)) (node (node (lf 118207768879251) (lf 17046757502) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 14027432133) (lf 140203907735759)) (node (node (lf 4228128799) (lf 1835188) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 1777753) (lf 892989)) (node (node (lf 8412526040113556504708) (lf 136354743648356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309471) (lf 1153045214564843680) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 292768064398032928) (lf 130307766132933)) (node (node (lf 927837191354318982) (lf 1835013) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 7896134315035445444742) (lf 9150634525732254580904)) (node (node (lf 3246879172297385738248) (lf 1835153) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 846777897163456660) (lf 16040714439) (lf 141303419363565)) (node (node (lf 1297071879269629968) (lf 14631256122) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 4362575931) (lf 136903761928345) (lf 141304358969537))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 9445602264933595545776) (lf 128108608413863)) (node (node (lf 3025491222364862709779) (lf 10200743943) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 128107132035271) (lf 7315693613)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168998) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 2617548835) (lf 117661166649416) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 123710025195735) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160357) (lf 6778560579) (lf 66527500755017)) (node (node (lf 30238247673875) (lf 1785863) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 13893214411) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 15033761832) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511056563710617518104) (lf 52232641372183) (lf 17249018089)) (node (node (lf 55528357437477) (lf 15302606948) (lf 55528357437477) (lf 55528357437477)) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 3244303))) (node (node (node (lf 647185) (lf 11274616837) (lf 647185) (lf 647185)) (lf 11745452195) (lf 56630687899719) (lf 136905372803303)) (node (node (lf 100615985488019) (lf 11275477032) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 1695823) (lf 16040911023)) (node (node (lf 4228112407) (lf 16644472952) (lf 4228112407) (lf 4228112407)) (lf 9150449853405433495704) (lf 66526426882121) (lf 69827176546398)) (node (node (lf 30239321546787) (lf 139653412798566) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 6778806339) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3178813) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 106115691421857) (lf 15369543845)) (node (node (lf 401425) (lf 15435874309) (lf 401425) (lf 401425)) (lf 15906250925) (lf 8486466157489704943750) (lf 16040960171)) (node (node (lf 84122774184073) (lf 15436226662) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 62127843434569) (lf 132507192074417)) (node (node (lf 106113677910169) (lf 131953878499386) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 1117015867454455960) (lf 141303956250849))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 3837174991453258285064) (lf 9445602263833815416992) (lf 1071984270166769830)) (node (node (lf 84672462880915) (lf 1474567) (lf 84672462880915) (lf 84672462880915)) (lf 11879702699) (lf 128107668906181) (lf 16175177901)) (node (node (lf 32437673615379) (lf 125354526933016) (lf 32437673615379) (lf 32437673615379)) (lf 104465886920854) (lf 712787) (lf 1007715)) (node (node (lf 2886000675) (lf 126457259802696) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 123710025162959) (lf 3178761))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 8560118009301034123428) (lf 125907571876035) (lf 62129454227529)) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 120410416439491) (lf 13503584176538181550126)) (node (node (lf 12684861595) (lf 136350717116456) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 423386749323493398) (lf 16711884985)) (node (node (lf 99517145063587) (lf 17047437438) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 141302345490641) (lf 3178773))) (node (node (node (lf 647199) (lf 12214255621) (lf 647199) (lf 647199)) (lf 1417261) (lf 98530627489893313900199942) (lf 136904835915945)) (node (node (lf 6715326495144419672198) (lf 12215001142) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8855301943827497320592) (lf 7449731147) (lf 140203773452463)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230938) (lf 5973286937) (lf 141304358887647)) (node (lf 56628540153895) (lf 9371810785588751548574) (lf 1876069) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (lf 88859811084653856798556166) (lf 35738356260913) (lf 59930162274341)) (node (node (lf 1695889) (lf 12885991488) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 118211393167559) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 13422362641) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 14027448519) (lf 62129722695729)) (node (node (lf 14966579355) (lf 126456051843126) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 123709622509721) (lf 140754603065534))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (lf 1384489) (lf 141300197728441) (lf 61029808136231)) (node (node (lf 1712273) (lf 16644087928) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 3837319128084159971396) (lf 130857723052202)) (node (node (lf 88520954912905) (lf 17046683665) (lf 88520954912905) (lf 88520954912905)) (lf 279253966913847318) (lf 123709085573321) (lf 141303419347153)) (node (node (lf 123708011454621) (lf 14631305280) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 14698496154) (lf 1157564758855778496))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (lf 128104447402149) (lf 13356277955) (lf 62129454243941)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 8560262138234951729288) (lf 1080994217999302828)) (node (node (lf 120407060603027) (lf 12080971816) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 680005) (lf 679987)) (node (node (lf 11208532131) (lf 15034138710) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 122610245099727) (lf 3195149))) (node (node (node (lf 1679493) (lf 1106053) (lf 1679493) (lf 1679493)) (lf 1400875) (lf 1026932878448541828) (lf 66528037642313)) (node (node (lf 84023517546408279781031942) (lf 16643981319) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494649641645491191824) (lf 14027432139) (lf 140203907735783)) (node (node (lf 1302559) (lf 13423247432) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 118761685827734) (lf 1007725)) (node (node (lf 125906229469349) (lf 17047486590) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 1153045214564909264) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 292768064666533936) (lf 486444291670442020)) (node (node (lf 1433759) (lf 14362386518) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 127007486173379) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 1785873) (lf 18143619751945) (lf 18143619751945)) (lf 12416622757) (lf 14966972619) (lf 508967238012370992)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 136904298930377) (lf 140203706269886))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (lf 57727649128487) (lf 141300197695649) (lf 495453140528185382)) (node (node (lf 1812127763) (lf 1187847) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 3837319128084159954952) (lf 7584194661)) (node (node (lf 6789122479188201341064) (lf 100065759117336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 132505178579145) (lf 141303419314353)) (node (node (lf 8265006124671624773776) (lf 131954281152576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 864795044787617948) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402121) (lf 1613893) (lf 66528037642343)) (node (node (lf 810733704834072708) (lf 13422878792) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040583343) (lf 22146564171) (lf 62129856897071)) (node (node (lf 120409073901723) (lf 109962437656616) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 1761367) (lf 1876149)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 140202699612319) (lf 3326221))) (node (node (node (lf 918828892453732484) (lf 1187973) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234467) (lf 56629748359235) (lf 136904835916005)) (node (node (lf 100615985504407) (lf 10200743953) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 15906513101) (lf 140203907735727)) (node (node (lf 6375612447) (lf 15302295652) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 5973401673) (lf 8188166204)) (node (node (lf 8412526040113757855876) (lf 139653278580836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866551) (lf 9445746397715736690848) (lf 3178785)))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 1335431) (lf 1335431)) (lf 100617059360931) (lf 292766964886405152) (lf 15638241477)) (node (node (lf 1187857) (lf 1835141) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 8486430125394151096454) (lf 9150666052579047833768)) (node (node (lf 3246879176145877778440) (lf 15301640209) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1499191) (lf 16040845519) (lf 132507192107217)) (node (node (lf 88521357631641) (lf 15033909306) (lf 88521357631641) (lf 88521357631641)) (lf 4094124077) (lf 1117015867454570696) (lf 141304358904033))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (lf 57727649128457) (lf 9445602264933595545760) (lf 131407143297191)) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 114912455614601) (lf 1639371844329701420)) (node (node (lf 7969822190145161576584) (lf 117657945423896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168982) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 2885984291) (lf 14631370824) (lf 2885984291) (lf 2885984291)) (lf 35738356244535) (lf 123710025195727) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 3309935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447385737) (lf 6778593349) (lf 66527500754985)) (node (node (lf 47830433718291) (lf 1785991) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 120410282221763) (lf 69826438291503)) (node (node (lf 981886983952629915) (lf 125355600674856) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 423386749323591750) (lf 17249018073)) (node (node (lf 10773096719422698307588) (lf 15436824678) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 96114251522628260181950494) (lf 9371954918370892693662) (lf 3260687))) (node (node (node (lf 253959) (lf 11275378728) (lf 253959) (lf 253959)) (lf 12550791339) (lf 56630151012419) (lf 132506789404873)) (node (node (lf 118208171532435) (lf 1474577) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607913) (lf 5436465223) (lf 17114718415)) (node (node (lf 6375596055) (lf 17047126142) (lf 6375596055) (lf 6375596055)) (lf 9150449853405299277976) (lf 48934106505241) (lf 69827176546366)) (node (node (lf 56627600613411) (lf 136355548954736) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833759) (lf 6778806307) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 141300197744829) (lf 1892455)) (node (node (lf 663569) (lf 15436128358) (lf 663569) (lf 663569)) (lf 12684992677) (lf 1646665) (lf 15906463915)) (node (node (lf 101715094462613) (lf 16107044881) (lf 101715094462613) (lf 101715094462613)) (lf 34638307581975) (lf 1513254010252492816) (lf 132507191877809)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187757) (lf 122610245001371) (lf 141303956119745))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 3837174995301750325256) (lf 1597507) (lf 127558852591782)) (node (node (lf 1220629) (lf 1474695) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 128107668971721) (lf 15906676941)) (node (node (lf 155033153003538) (lf 126454038577176) (lf 155033153003538) (lf 155033153003538)) (lf 1515577) (lf 680003) (lf 1007699)) (node (node (lf 3422871587) (lf 131954818023496) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 140202833862871) (lf 3211529))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 8560081976655523119240) (lf 125907840311491) (lf 62129454227497)) (node (node (lf 47832446984211) (lf 15435874311) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446957) (lf 13893198019) (lf 16175194343)) (node (node (lf 10805813397) (lf 139649252048936) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 119311441649815) (lf 1153058409375531192)) (node (node (lf 125905424130211) (lf 15302656100) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 123710025113761) (lf 3227925))) (node (node (node (lf 647215) (lf 12214902838) (lf 647215) (lf 647215)) (lf 3020251173) (lf 98531217785703672605851654) (lf 128108608430249)) (node (node (lf 7895918115861830975622) (lf 12482723857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8855301943827497287824) (lf 6375989319) (lf 9372026984762097385646)) (node (node (lf 12819112095) (lf 117659958689846) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336165402) (lf 8120901657) (lf 141304358887615)) (node (lf 56628003266595) (lf 9371810785588751483038) (lf 59930162520133) (lf 3162407))))) (node (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (lf 88859811120685952352403462) (lf 35738356162593) (lf 486445941139456068)) (node (node (lf 1302663) (lf 13422362629) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 127007486189767) (lf 136905372803273)) (node (node (lf 13745439023113) (lf 13422960712) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 14966989007) (lf 508967238281003088)) (node (node (lf 12819095703) (lf 131953610063926) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 136903762043081) (lf 140754602934462))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 106115557105825) (lf 495453140528414790)) (node (node (lf 1204243) (lf 17046683653) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 3246987285079943315464) (lf 15839346858)) (node (node (lf 119307817394325) (lf 17046839422) (lf 119307817394325) (lf 119307817394325)) (lf 279253416822489110) (lf 132505178595529) (lf 141303419347121)) (node (node (lf 123708011454617) (lf 15033958464) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 122060489179290) (lf 1157561459784024256))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 13624713411) (lf 66527500755045)) (node (node (lf 99516339626131) (lf 12885426183) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 679957) (lf 67076786634802)) (node (node (lf 11476967587) (lf 125358687682646) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 140202699612375) (lf 3244301))) (node (node (node (lf 1417373) (lf 139269) (lf 1417373) (lf 1417373)) (lf 1342097980676988962) (lf 1026932878649892996) (lf 66528037642281)) (node (node (lf 87421443301523) (lf 16644104312) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 13758980293) (lf 132507192058063)) (node (node (lf 2214846491) (lf 14362771542) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 999917878962077846) (lf 8255283261)) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 1013431976446263456) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 292768064666533920) (lf 486445941139210276)) (node (node (lf 1695903) (lf 1785861) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 127008023044291) (lf 9150666052579048063176)) (node (node (lf 31337759285257) (lf 1786001) (lf 31337759285257) (lf 31337759285257)) (lf 103915996881045) (lf 16040714443) (lf 508966138500743216)) (node (node (lf 35736342749209) (lf 109963645616186) (lf 35736342749209) (lf 35736342749209)) (lf 104466155389082) (lf 123709622395033) (lf 141304358969585))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (lf 31338833174537) (lf 141300197630113) (lf 131407277777095)) (node (node (lf 3422740499) (lf 1105937) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 128106595147973) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 8265006124671624741008) (lf 136352327729216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 851282596235411612) (lf 1576312102153994270) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 3162479) (lf 110512261243017) (lf 110512261243017)) (lf 97318121808009) (lf 4899512387) (lf 62129454243913)) (node (node (lf 810733705035423876) (lf 14362001415) (lf 810733705035423876) (lf 810733705035423876)) (lf 8781505959783715651750) (lf 113813212455107) (lf 69826572574799)) (node (node (lf 120409073868947) (lf 117659019165736) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 52232641470487) (lf 16644866228)) (node (node (lf 55528088969251) (lf 139652339056726) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 140202699579599) (lf 3162383))) (node (node (node (lf 253969) (lf 10200743941) (lf 253969) (lf 253969)) (lf 12550774955) (lf 47834058006599) (lf 128108608659657)) (node (node (lf 118208171548823) (lf 10201735192) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 15906480325) (lf 17114718439)) (node (node (lf 2080595991) (lf 15436513382) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 8120901719) (lf 2089087)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 1153045214162190496) (lf 3211553)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (lf 127005338427555) (lf 106115691421881) (lf 15638241445)) (node (node (lf 139273) (lf 15301640197) (lf 139273) (lf 139273)) (lf 11879686309) (lf 8486466154191170060422) (lf 9150666052578913616040)) (node (node (lf 3246879176145877762056) (lf 15302008932) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 34638307680295) (lf 8781650092566125297862) (lf 141303419363561)) (node (node (lf 106113677910173) (lf 125356808634426) (lf 106113677910173) (lf 106113677910173)) (lf 4362575917) (lf 1117015867454570648) (lf 141304358904001))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (lf 2066251531580122365960) (lf 9445602264933595480224) (lf 130857454854342)) (node (node (lf 10403094675) (lf 11274616839) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 128107668906183) (lf 16175177957)) (node (node (lf 7969822190145161560200) (lf 14630977560) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352037526) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 3422855203) (lf 15034024008) (lf 3422855203) (lf 3422855203)) (lf 35738356244511) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 368657) (lf 3342703) (lf 368657) (lf 368657)) (lf 128104984289417) (lf 11953940559313576148996) (lf 57731273269289)) (node (node (lf 30238650343447) (lf 1835143) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446959) (lf 13758980291) (lf 13503521126143398363182)) (node (node (lf 10805813403) (lf 126455112319016) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 423386749323591702) (lf 16712016089)) (node (node (lf 10773348923200854310916) (lf 16107913328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115691405495) (lf 9371950412022486253726) (lf 3293455))) (node (node (node (lf 647175) (lf 1474565) (lf 647175) (lf 647175)) (lf 12550758563) (lf 56630687883331) (lf 132506789404841)) (node (node (lf 118209782145171) (lf 1474705) (lf 118209782145171) (lf 118209782145171)) (lf 7084346957107568115856) (lf 6376005711) (lf 17114718383)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 66526426882073) (lf 69827176415294)) (node (node (lf 30239724216359) (lf 139654083887216) (lf 30239724216359) (lf 30239724216359)) (lf 7084410014100092207262) (lf 6913024067) (lf 3195173)))) (node (node (node (node (lf 873787397950718084) (lf 3162431) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 141300197744825) (lf 61029808365639)) (node (node (lf 1187977) (lf 16107044869) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 44535120453701) (lf 16040681643)) (node (node (lf 119307280507029) (lf 16107315312) (lf 119307280507029) (lf 119307280507029)) (lf 279253966913945638) (lf 1513271052884099088) (lf 141303419347177)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 14899962058) (lf 141303419248833))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (lf 3837174995301750308872) (lf 5570601027) (lf 1071984270166769830)) (node (node (lf 1677893651) (lf 12214255623) (lf 1677893651) (lf 1677893651)) (lf 12819243183) (lf 8560262142083443769540) (lf 15906676909)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 679955) (lf 1007667)) (node (node (lf 6644097059) (lf 136352864600136) (lf 6644097059) (lf 6644097059)) (lf 69823350956087) (lf 123710025162911) (lf 3227913))) (node (node (node (lf 1679505) (lf 57349) (lf 1679505) (lf 1679505)) (lf 8560118005452542083208) (lf 125907840344261) (lf 66527500738633)) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446953) (lf 14698537163) (lf 17114734831)) (node (node (lf 12684894365) (lf 12215287862) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 122609976533143) (lf 1040507)) (node (node (lf 99517413499043) (lf 15436873830) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 141302345490593) (lf 3277077))) (node (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009387) (lf 113812943986883) (lf 136905372803301)) (node (node (lf 7896026205551489900678) (lf 12483436602) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959873587) (lf 7449731143) (lf 1974385)) (node (node (lf 14966595743) (lf 14631223350) (lf 14966595743) (lf 14966595743)) (lf 4501275802401721630746) (lf 66526426767385) (lf 141304358756543)) (node (lf 56628540137507) (lf 9371810785588483047582) (lf 59930162520101) (lf 3211559))))) (node (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (lf 96218610196643) (lf 35738222010417) (lf 486445941139456036)) (node (node (lf 1433735) (lf 13422862408) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 127008023060679) (lf 136905372803241)) (node (node (lf 31337759301653) (lf 14362001425) (lf 31337759301653) (lf 31337759301653)) (lf 11289668611578869858322) (lf 16040730831) (lf 508967238281003056)) (node (node (lf 14966579351) (lf 136351656640566) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 119311441666201) (lf 1153061708313116862))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (lf 22542605918217) (lf 141300197728433) (lf 495453140528414758)) (node (node (lf 1543675923) (lf 17046741118) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 3837319124235667931144) (lf 15973564586)) (node (node (lf 119307280490633) (lf 92369177608216) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091751) (lf 132506252353743) (lf 132507057660081)) (node (node (lf 7084274890716363292816) (lf 125357211287616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864795044787683500) (lf 1826911) (lf 3162371))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289447) (lf 13624729795) (lf 57731273498697)) (node (node (lf 99516339658901) (lf 12886007872) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 8560262142083443753096) (lf 69826572574823)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 565269) (lf 2040037)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 122610245099679) (lf 3260685))) (node (node (node (lf 1679517) (lf 1187845) (lf 1679517) (lf 1679517)) (lf 102816082665643) (lf 1630279) (lf 66527500509225)) (node (node (lf 100615582834835) (lf 17046683655) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 15906480331) (lf 132507192058031)) (node (node (lf 2214846487) (lf 1786036) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 122060220711062) (lf 1007677)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309487) (lf 1153045214564909216) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 292768064666468384) (lf 15906709733)) (node (node (lf 1695919) (lf 1785989) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 127008023109831) (lf 9150666052579048063144)) (node (node (lf 3246879176145877778452) (lf 1835025) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12148056213) (lf 14966972615) (lf 132507192107241)) (node (node (lf 1297054836638023696) (lf 117660227125306) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 1548349) (lf 136904298930329) (lf 141304358969569))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (lf 31339370061861) (lf 7121298999747529801888) (lf 131407277777063)) (node (node (lf 5570224147) (lf 1187975) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 119311039013063) (lf 7584194605)) (node (node (lf 7969822190145161576596) (lf 105563317338136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 132506252353737) (lf 9445818464107210014896)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 864795044384964764) (lf 1576329145188204574) (lf 3227907))) (node (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289445) (lf 55530236715075) (lf 62129454243881)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 120410416455883) (lf 69826572574767)) (node (node (lf 837756402579759250) (lf 14631108648) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 47834326425623) (lf 2039929)) (node (node (lf 55528357404707) (lf 1835226) (lf 55528357404707) (lf 55528357404707)) (lf 69823216672799) (lf 140202699579551) (lf 3211535))) (node (node (node (lf 385041) (lf 10201636888) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 56630151028807) (lf 128108608659625)) (node (node (lf 118209782161559) (lf 11274616849) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833321) (lf 1062963875027697860) (lf 16040911055)) (node (node (lf 6375596059) (lf 16107602032) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 5973401625) (lf 69826438225983)) (node (node (lf 25841275035683) (lf 136354877866086) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866527) (lf 6913040483) (lf 3244321)))) (node (node (node (node (lf 1335443) (lf 3309881) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 106115691421873) (lf 15906676901)) (node (node (lf 270353) (lf 15301910628) (lf 270353) (lf 270353)) (lf 12685025453) (lf 8486466157489772093574) (lf 16040960203)) (node (node (lf 88520954929301) (lf 15435874321) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680279) (lf 1712209) (lf 132507192074449)) (node (node (lf 123705863954589) (lf 126456320278586) (lf 123705863954589) (lf 123705863954589)) (lf 1423172670715281452) (lf 1117012018962432152) (lf 141304358772929))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (lf 3837174995301750325284) (lf 9445602264933327044768) (lf 130857454854310)) (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 4058562945784431853606) (lf 128107132035269) (lf 16175177933)) (node (node (lf 1269787) (lf 15033630744) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 8855446076609906933904) (lf 9445818463007429755056)) (node (node (lf 6644080675) (lf 125357748158536) (lf 6644080675) (lf 6644080675)) (lf 69823350956091) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 147337511043076) (lf 3252619) (lf 147337511043076) (lf 147337511043076)) (lf 6789194545579406164104) (lf 112713432342723) (lf 66528037642341)) (node (node (lf 47830836387863) (lf 15301640199) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 14698520779) (lf 13503584177088541343790)) (node (node (lf 10537361557) (lf 131952670539816) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 396364601467912214) (lf 16712016057)) (node (node (lf 95119098552483) (lf 16644784248) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 141302345490649) (lf 3326223))) (node (node (node (lf 385055) (lf 1474693) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 56630687948871) (lf 136904835915977)) (node (node (lf 118209782210711) (lf 12214255633) (lf 118209782210711) (lf 118209782210711)) (lf 8855234388183685070992) (lf 7449747535) (lf 140203773452495)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 4501284810151336230954) (lf 8120901705) (lf 69826371108926)) (node (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 6913024035) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (lf 8486322024707362447494) (lf 106115691323553) (lf 61029808365607)) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 44535120453641) (lf 15973843146)) (node (node (lf 88520954929289) (lf 16643981329) (lf 88520954929289) (lf 88520954929289)) (lf 279253966913945622) (lf 1513271052884049936) (lf 132507057856721)) (node (node (lf 106113677893785) (lf 109964048269376) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 14899962010) (lf 1157564758855909600))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 6644342851) (lf 130857387475110)) (node (node (lf 1243006692703223812) (lf 12214919222) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 16040468655) (lf 7969930299079227113608) (lf 132507057823949)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 5839151171) (lf 811091)) (node (node (lf 3422904355) (lf 139651399532616) (lf 3422904355) (lf 3422904355)) (lf 69823350956079) (lf 140202833862863) (lf 3326217))) (node (node (node (lf 1286277) (lf 1105925) (lf 1286277) (lf 1286277)) (lf 8560118009301034123400) (lf 8412634141899923931268) (lf 66527500738601)) (node (node (lf 84022336846697872777953286) (lf 16107044871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 91880723694654925561987088) (lf 14698504387) (lf 16175194319)) (node (node (lf 12684861589) (lf 12483723322) (lf 12684861589) (lf 12684861589)) (lf 136902151184567) (lf 122060287959238) (lf 1007675)) (node (node (lf 125905692565667) (lf 16107962480) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 141302345441489) (lf 3162391))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 118210990497987) (lf 132506789388489)) (node (node (lf 7896026205551422750854) (lf 12885426193) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 7449862223) (lf 62129856946257)) (node (node (lf 10671579287) (lf 15033876534) (lf 10671579287) (lf 10671579287)) (lf 4501284809600976371738) (lf 123709622509769) (lf 140203773386943)) (node (lf 56628540203047) (lf 9371806279240076607646) (lf 55531981545509) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p2469673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b12585c48d161618d42b386e70dca03dc0484b0b8036123431a863b0dce086a584c6e70e692c1e0228114895f158425785668f130f8c3758788960b0f843c24b0386d606940994b018b1a17aa57fc4850c692bf636d863495f719cc31b4af98b4e1f7a57bc2f308612bd64448af1950a2982577c1d915db081c12e4ae78906158a567c20906692b1e2dc84830ac92b16372863495871b143b84a8f83da18fa542c56d15452a0e233863e94fb0aac2084a7783da18da53ac1ed0669292e36e8a4a900b1b1c3b847df877a1dd23d8c1e304b9129603e83d10fa6214440f423588e21892071c6a904c61a82000caef00022b9c5424001900a228411a8879094a2204067887506a60cd4000834f10e2084444c8a7514ed000611a8879094a2204067887515260f8445283b115ce21940118021000221743ba811502e6038c0c887df10b21faa252c4a5100a22841a6888915ce033c0138023004204540c58891158615fc44688850b622bb2252c8051142222457380cf094a229444885bb0f2622743d88899159e159a3d8c5bb004e00843258ac30afe29f444244a5900a22841a68875046a21e44448ae7019e219401380230042000442e811502ce038c44887df0fc21ea43d8883b0fa22a0c44c8ac30afe175c442856708ce12945438acf0a392a1e27a8ac495072a1c1d88339066607b41aa8a8e846b033c573880511422b1c11a88a5068e22240118021022a062c541889095170d8c5544a838b76009c0108af0846b21d4563823490870d8c54542358042008c40288a1068e2b9c06780d51506220408a818b10ca08d43b9877509fe06443f587a9108616b211ac02500420ec418d83c710fa0e6421a8433059e0d8c11a4af390b2210a541c3471112009c0118021022a062c4488a83114a16ec578cac30afe2214576c5670bd2119c28b84a495070d1c541874315e12b1e4448aed11022b1c452879711212b3e013802108ce121c5798884958f0084011880511420d1c5738115110203540678865004e217444881910f3a1fac44e87a90f9a2b1c3b98771079a01f454a84fb09ea15fc5674ac790ca21745634aed900a035457380cf11420d1c4448027004600844488aed0afe175c44285490e862bc445287930ace22742338af38cc6129a578c86510ba0ef43b98775063a13fc2d682b30faf21243dbc07d0f6e1f5a576caed11112bbe5738aa294f7169c53d4aed95862242573c80515cd1afe35f806a95d71ad43984ae98da21dc2573c57b11412b96243856295c70f845494ae18bde1d1256fc6c715bb17bc3124adb8bde18a256cc5ef0d8e190c3134ad787aa0cca56ac2110c6d2b4e369877295a31bdc3c04acf894a2212566c4870c6929d63228a74959708445404ac9858e0242563c6cd0d9e01f2562c4f70ee12b0e4468ac18b62158255fc2c507192af62dd87849577121c2b24ab985fa0c723f2c8590fc92ade0c483fc956b1dd427f87728fcf216c3f34ab38d56190c5294ab187621dd2557c553155b13f43b84aab8d9a1dc2554c2f3086d08d611a88709547009c0118aa2954f16fc552c6f30f012a8e29c85489543170c26e85a4953f1b8c3c14a9d891a159a54dc21106692a662d38774952f0f6c50e4a958b4e1582549c35306652a4629785ea951f21c43298025004208e2546c5c70acd2a1e432885d0eea1dcc27f8a8695170bcc21c4a898dba1e02197c355065d2a1e369807c950b1cec541c02700461522540c355066929fe44a8a6f113129f62538a7b88ce159a53cc6c70ee529de5378a758e962252537c5ef14dd29ce355889494e31cfc2a44a6f804e00943044a6d8b8a159a3d9c7b3027529ae237862494d31ea4401826494cf0acc3b94a6587620ce23ffc8570ffd298e36d863694c320144504a5f88ee154c27f862494bb121c31d4a5b804a008411e4a598fa220c642b883094af1e5c2bf85bb0bd520163a488748f671fa43d9880504c92956229860894a717bc3034a4d8a222932528c2750d4d293e36d86a6949b0b2c0484a4b8f1a1e02524c4e70b45291e0fc8626948b037406d8a14948704f41c44a2d87de173c3c54a2b871206242cf4a29945628a4139827512222354449875d13c6273c26f8a2d003a29060a6859e947f0f641c44a3d88a2181251dc0d9063d28e60fc831c945728ac5148273122223544e78a2d0b3928d62d289ce945b172c2e4809094532354488875d13c628d451486a7145a273c26e8091146f0fb41c64a358eba278c51683ef071928b648888d5112628b40ac89cf029628bc5148a2a945f1a84353829f09ce01aa516c91111aa273c0a58387145a1a9c26e80910eba28ba519c5870ac528c616381c8945f0fb44f14a2d8302244446a82cb01221bcc515c75d13c528a637a86f301211f0e02b818f0f86216c3f647cf8f9e289e02b87ad8f5a1f0a3d3c7a70011289626f86a49447002402b87a710b21f02510c7cd10b220ea50fc4dd0b92167250ec3990711286e1e387729433121c2af4a1788a626d250ac1fd03fe284e004807d0f56216c3e74a118f9e01f2507c4450d3d2836108863a941725b4325896e941325dc503c34b128928164e185711369280e4ae8a01868225824ffc9ff13d227bc32189f293ff27fc4f2864b13cd27fe322865713d927f64f089fb8ada270a4fcc02b016a055c0a7807f00d5) (ReplayFast.packedGroup 6 0xfc00e403b80760072018c0310039204642f801c8113022400e403d807a007202bc82300ad002641180088f7f208c3df407d908e01f23e3c8510f8d1ed642887b48fa7215c3e947af90ae1eba3fbc8570fed1f8642b87e08fb7215c3ed47bd90ae1ef2407c85b106d1fd642d87f4860f2164183480390b220723fdc85910051f5642c87fa860f203c18347d390220c1a3e5c813060d01f63ea807c8f8f1f4c03e40578f96015a3e2c7c500ad1ed63e3805680131ed400447af8f5e00225cfc571179d2c5e3238b16961700545854a15806e2852326c64d173d2e8600a8ba0978717bc5e1436f86de303a5e4c04117912f061ae8bc08f131e543c440e1806a0382171c09905c50b8604c82e08323025c0c8418f812e063a62fc76114350b7e04c82de83ab00940ea41d3804a074a06fc03501bd080e01b8202840300dc1004205806e081223cc03908f111ee01c847a88ab009c22a451b8136146a024c0210091011e01080468a3b026c28e451f8136147a025c021009502fe01180be98170a3c6054aeb8cd22baa29bc0a30a6d126602084988923010424844958082125224bc041092d124e020849288c300bc23040538076014a298c0a30a6114d605185348a67028c29940c980560322065c02b01950bde05082f685eb028417a42fb81420bea0d3c09f034d06b604f81ac809f00ec0274051807601420d4c09f035129360208a4c81f300f407c40fb807a03ea07ec03d01f9087e01f821e843700fc10d40ff807a03fa066c02b01990be605082f883d700b40f541ab813e06aa110c03f0441087601f821c88c700bc231445f805e117a232c02f08c907a601681e883cf00b40f34bef813e2fba606c02b18190ea601783a898bb15d45a34c5b8e820bfc0e9860698b301340994c5789ba1a9262ac521097d314e247863e98a317a42f181a50b2d313e26e869e989b067c21c4c4b8a26141439a4c498e5e141c39b4c4789ba1672622c4dd0dde1a7a621c04d0989310626e8514987f0ec461d4c3d8d8e30ee3ae87729873013409a4c378d36168a61ac14b071130ce0aa84329863060c1c44c2f8d6e1ae40354c2d84da0e1a3e6c7cd00f930ae2da878497c711c45f14c298b821e12613c6230639309615a82b306391f2602b88470f91308e39784eb0e6930863558704983f1d743b54c1d8b62157a3d5c7ab0011306e06784670ac9306613982cc8f5b0b7c02b87ad101520a642b8828982f0aa4153831c982b09cc1c34c13871e0e1a608c743168d209e42d8826981f1a2c2c8875a981b02d40ab80ca981707140f44c09809a04aa603c4f70e1930160e3838698071214377863498031bb43c54bff8d8a1e2a5fec5dd085d2fee0fe85f70c4d2fe634585850eb52886510807c97ef09d41c34bf587321d325f9c4eb097d2fc62e2878a97df05dc0aa81a897c72f8c3124bed871e1daa5f5c6ab0ed52fa6355870697cf136c2244be588ce11225f1c73f0aad2f863ce852f0e692dce5b9877097bf033c19b4bdd871a0e1c0ac8a2e97b70e6421746c18e1a1aa435046bf8d821afa416c85910592f66108833097af196c5a24bd585fa0f1c1bc4bd394361dcc5e8c3b712ed0fe610b833887ef0fe404583f6979f11c42ac4bcd879e2f2e2d587748ae703642b9855697930fa45264bc789e6154a5e2c18907f52f0e322862897830f7c0758332962f17bc58b4bbf85fa2ef61d9831c9777114c4d94ac9807e2b225dcc6eb07da1e0a5dbc2e90dd61cd25dac3f30f091f3642c87cc909b21644264bb380fa037c3e988510fc52ec61d8878a975f0fac19c4bad85ba1c325bdc0a3013a119c2388b7a95d7028c05086db15d52eae16e8410975317bc5a64ba78146028435486db0e652e9606785669747114c2514ba18032123407c8566973f17bc3558b16973b17bc5a1cb430d3d2e6e3548b998d8a1a825cbc36b085d2e561d884109727119c2af4b918dc61e0256fc64315bd2e3e36d8730971b082c31b4b8b808a08e25aec3b1076e2d725c4c3b70ee52e1e18d862a948b0c7c522831c8fa31f4403e4b858dba1e1a5c1c4710aad2e06067812a96ff1bb43c04b7d8d0223c2590c34f164223c25bdc4bf12092de613a838c96ef1aac3024b758dba1e925b9c73b0aa92dc64788b1312312dbe1f5878296db19cc33f89190bde2452596c5ef16592dae37d869e96d30e4447e4b6788ce2d0a5b2c6a90c09296623c8a5900f92d8e077835d02652d86077813296bf016443580ef01ea03225aec38911f92d6e233855296b314e458c4b57826623b25aac2dd04752d4e3a488f496a31bb43c14b4f8e9224825a6c74b12292d2e2b68b498a7215525a3c0d90aa92d1616e870696871b143124b4188ce1302590c0a1013a0cec1a38b20967f085c31f4b3d842e18ea59dc2fd063d2ce61a98438966f1b143134b358a7e1e9a599c0d916630ecc18f4b2f860a1d12596c1f90c512cae29d853d14452ca6455886701262c9e05e8a228f57216c3d547cf8f9e01f2592c2870502104a591c1ed0c4d1f063e080569643097c10888f8963f197458b47a987620e1a3d3c7a90f4d2c761d8838f08692c6e3a588f4963311c42a94b1788a6181258ac07d0daa1f544238852906b216441a43a9888a139423143a7875201941d34b1386b62c46108825e961f1b9c10a8636961b0d6c1984ac5891e)) (q (ReplayFast.packedGroup 6 0x1bac37480909b87167c4114dc199621fcc0e94dbf8c6e0aec17a4dbd8be217cc3d34dbb80c200a4016825d04c20aec17c4db98d8e1c1a6dacdb5003936de31a863b0de2086a6dac49d10ad36ce29c8db18ade2d1a6d7c6370c7e19dc2484dad8de602426d5c62901ae32926d4c6ab0039369e2288a229b4b05fc2cf4da38a16168a6d0c02b00520664075812a9b3f06041fa4d9d8dea1e0a6cdc6bd0d7601aa6ccc1f90bea0c8406d87ae9b2f11d423b8a129b2b1ad43964d93888612626c8c2dd0cca1c2a6c7c31f1afe0eec3e64d8d8ed60e546a64d8b82fa069a514c75f1452264a6c4c91100260044456449d8bde190c363849d0c49361e01c8d88893b1d74363877109f6127401c87731b0e05d432186ab1ab21c143e6883b09f6146a6c4ca271b05127636386430bde1aac382849d0c09361e1588ad89b0b05fc07c4d8389f636060ba8a109aff0c7c15883209afb14fc23485569af71a0c02684c29af3004c00a803c9aef069409a4d758136025425589029ae714b42f64d718afa32e26b7c2f10e6535b623d85569ad7195c4a94d69819e2d2a6b3c6c71ab13596355870c8d671f243594beb97d627a26b1c56d1a31358628085329aab355450847d78fae16b26afc4470a1212426aec83b0a35356e2de85b91979356604d80990e15355e3b083c91a75355666b87449aa7027c05185ec96c706942c18b629aa313844674d4f807200d42ab40498f7201226a6c51b1a97015c4204d498b06329a057c571015d351e3f881909a8b13ec2544d438afe28626a0c9611a7f0edc68f4d3d8c4a1cfc2a94d3b8d9e1dca69cc6af1a6f0b643864d35872634ce357876a9a630aac159823a9a5f1b1461d4d2d87261daa695c8550da934a62c38ca69a4f17dc0f986269a4b1ef43e24d1d88d23472691c5ef13e13486154823a9a1f343c0c74b5b8a722d6a68fc7610ee9347629f855290970b6435787068d67212c3594d1b8d62289a68cc5390aa5345e33b8acc9a2334442ce4d15878e28ea541c1ed1505344e02284a69a23060c2d14d0f8f8e1fc267ec667008a33f2686c2190c7d342e10983309a130f1c683c1f9157134163368acc9a0717cc2f88a229a031ee402384a899ff0e4c3b5827f06ed32763678c9c99fb2a1c27e84a899f71ac445f4c9f85fa327a67cc4e30a6133de47a8011002a004c42d4cf5994a189a0b6c16d015604ea679c17102d2044a678c5ef0c921822156c2ad04c933be009884699db004c447427b836609ec13240af8ab2154c05780de8047029c2a085548003008c0108001022133ae077813099d315040558554955f16a45574ce789fa154a672c5a915d1338e4b786c712d933860fc895c99bf114c2534cdd8ce62b3266dc4870acd3366243863e99af17cc2f887aa99ab14ec29e87aa99a7071c13b4a95819e2a52668c5391399333e4d783b31311333666582170ace170c65e4ae58b0e2b92665c217091e32f2664c095013208f2663c1370b3d331615582b3046d10fe21f8744992f0c7c6128c9701c1330e229860c99831b1c4d44cbf84d61a8265ec015002200fa65dc045047532e602284aa996f121c3398afc996b0b3c3854cb38d8e317a658c53b0a7a1e9a657c66114a932b61db87749957245c46d87ce9953199c4db4ca781de1582652c1f703e6284a651c2dd081532860778332840b08f411d81b10409327e1e3831e993b0b4c3854c9b87960f243e7490d921a0054008801310453266228847a992f1f843e84c958bde274a649c9610696250a648c943068a2572647c7611321323613486a29917141428784c499130ecc643c3910815321613a8bdc9907320c4a2834f1255320e1a38345124d320622285a298ff060c0a84c7d869e011411e4c7b93d6197c4ad4c79858a0b240e44c77842a18fa63ac275185e1a82639cc2f0d3d31c6047850b0d4e231c13b4c6f8ce618d2636c041007a158a07ec18701f9319e287849897a32f446334c6b876e0f1c4bb4bd18eea31945e84c698306053a633c98b0fbe25d2632c3c70ee92cb64f5895b13e22cb44c44c638e2a1c7434f4c618ebe303e3ae899c9817061c07d4bcf93c226d42be893691d3061c07f465b8cb619944f44053813a014a472c93501b225f2470c0f5066523763af899091b30a3435048d580ce053a469c041007e18fa2a7c5ef03f21d14314854f0641233e34f88c70d85232e26f8448918f1a7c14986a691870bf41d9833d147122fe0e88a52917715ac5ac401d913e007245bc88b117d22ce44188ba915f21ec45b48ad912622ca447c8a3115d21ae45388ac90bf221c42f485b90ee216a42cc86f10b1215e44d885690a3225c428484790e6211a41bc87f106d208e4478822812321ac048481d90d62072409c869102500ee014803a806321840184811803e2042431c02d1815014e0148052809f00a4027405180520142024c0950091011e04a804680970254025404980660122023c033008d012e019804a8123218c0484015802a0242009c013012100460088090803b238400e48bf919e007245dc8c7003922de45f801c9167235400e48af91ca0072456c8e90039217e465801c90b722ec00e48599166007242bc8dd0039214646c801c908f22dc00e483791860072411c8d300392076457801c902722b400e4087810e0072042c08500390106020801c807f) (q (ReplayFast.packedGroup 6 0x21a400f8a2710160b841128cc29c4b21ec6f88dad063a1cf43b5444f801e00340058e15111e197420d88831be236b443d84c90ad22d04206840b10d2218400f82850f8a1f043fb8e2506460c740b3874106020bfc3d7844f0c12074c11882d10956129c27987cc9c4b21a400f8df10836220c6d6800f001a002c70a888f099215a45a0840b050a289c41e880b0cba386415382e10452114c711c4ab1c3f129c279851c96831da420d888300160034007838f072a21ec70a888f099215a46f88dad10d2218400f88930f8a2d044438a71163e1d042f985f1063e029c3d74b4190ee00ac016800b001a003c1888e19113e21ec70a84c90ad2106c01780290afe1634297888b10b20dc429c80d90d122d042ab4e199b5a21ec007800d0016385444784c90ad237c443b841b110621a400f88931c32217c2bf858d1116216429c8c5d01b20c7c2ab873d0e8213ec3a588970cae1aac3b58d8d0c0a1c342a38409021d386643b8e210016003400786ab1c2a223c20d888310f613242b48dad1be221a4430801f1bfe2c7c39c87410be617c43b5831f072a029c5114dff8d5629c62298a71163d36b6007800d0016106c441887b076620dc1de88a7076223a670c88928993224c20d888310f623a445383bd0016003400788771bfe1cf43a4874b111e225c3ba85a71c3e227c6d6887b05fe0c043a187410836220c1ca876910d221840178029001e003400f800b163e217c41187c50a5e12fc2ce87af08ce132422884409c3f003c006800b10ee1d24447874b112e21ec6ff82ff06021d0420d888310d2218400f86ab0cae36b430283951b4d36b643d8dff0836220c47488a7077a1cf46f8886910c2007c3b58773156a1dd4206840b055605ac14287ce91d3002c006800f1bfe224c4118dad071e387c711889f0f2623a2711cdff10ee36b41c7873d0ed61aac7104e1f90ee16d470f8e218e96225a6d6c00b001a003c43b887b1bfe0bf441b8893104616d417f83010e82106c441886910c2007c3a4874b0b3e223c44b814b1b5a387c1ca87690f8a1fdc3d784510c0a182c32f81d29c3f1cf46f8841b11061dac20686ab0316227c3c985e69c3b216470dc0d9064537fe449841b110621ec6ff83bd114e002c007800d076620dc1d88e19801e00340058e090f161bcc37a88231bda02426ffcdf11bfd373e2df8dce9be321dc20d888310f60d046f84e1790d2218400f86290c4e13f43e74e158e9221da6ffc89310ee1d2c44b800b001a003c43d831f019e0c7420d888310d22184015801f005a38542068411071e0e54702831110462b0444580d901b621bc1b3884703e208946d38dfe9c2b033c0158029001e0034005818b025a216406c88b71582208a709c6230aa53846140840a8c7b083c31e4e0f89f618926eec6f71bb936b620d888310f6003c006800b07620ecc41b83871b5a1e2a706c2c10d41382e16583fc91d3106c441887b00be003c006800b07620ecc3c28783106e16fc2e085b511d13826007800d001616d44114a3784e628da703c7930f01381616781ed005200b4320822b04b621ca701c5a908da154a6d6c2c51b59380622988869bff21a4430801f1a0618226fec4711632128c2d385170bc537ee2d88ac10ace15fc2338cdf110d31fe4348861157f1dd455a87d6944309cc1c648e998fe2afc048441b801a002c007841b117f228c3a4885a883723a41ba887b0836229c200802b001e0034005802d10ee0e64188875d0e960d8c44b88470cbe288442b85ef03f222fc31386b10d5221a4430800f001a007c00586c50da21b4c350869f04e6208c51384dd1422058c04848bf8cbe1dac45f8dfe944321ec200841b114e23a41ba800b001a003c43b802d00560e64188833b0e96225c1b1884706ca2164510889f0cbe15ec6fe8dfa9443197c3ae886910c21aac3b58dff03a20a0c4258cc50c0e1c3463e86cd0e82146c6fb8a209bff21a400f8dee9bfb003c006800b1bfa217c33982730db6086c31b4dfd801e00340058847112e114c02284a708ce09cc36d821b0c7d37ee20d88a7001a21dc016802b11d20e6418883630e961d743a7838707620f5c1ec87730436024436286370c7e12142848a4f0d2937e6543851a9bef0f3c18f81730ee937d61e780d5063d37ce01780290a5e15fc26348e990fe224c43b88e91be31d2445148e990f6106c453802b0052003c006800b1be20cec1a3886f034a35dc095858301fe23a40bf8dc29be31d841e382fd10d2218400f8cff1876319455a831f184a05cc3e74d77805600a46bb4c298b1e35da20dcc29083637c41ed83e307ca02440068c709be330a43c18de98f2e224a20cc59b0d4d1056015802908321054095441b98520034005800f10b600ac016878b0f02106c20e8310985337a41f28c29112537be3da881b072d37b60a5859e98531e5c6144deb801e0034005874b10b537a637a8dac9bcf0e641c34de58676095a6e3c0cf01de371a6f1cc170e15378602288869bbf0b546128706955716a45554d61834a179c2f4858d1ac1377637c80909bb70f3461287729bb309cc3504dd7877a0c725c4c76117113756260885e96571cfc4348861003e150c30286090d6207345954dc9805200b46e44dd3890e226a6e8c1850255373e2e080909b9b169c5a54dcb831604aa6e4c2f304c1371e5a5888a9b8b) (ReplayFast.packedGroup 6 0x3882017c00f001a002c00e82dd1bd6225c32b802f0052018c26084c30a2e1c346c886a90d8a394471085350bbe1e0a728c41b00c2003404785050a021e2c35183eb04ed38b601780291ca238b42614e519bd6225c20d800f001a002c2338483090e388442b833103da2f0a6e9c883001e00340058e15111e23a46e5801d1b76211c6f588971ca6119c7288adf1ba622da729c02f0052130428b8d910d8a1b1c31a889a9ca314e4007800d0016372c00e8deb112e106c2338adf0aae226c0678485066639447294dcb9b96394e006800b001e394c42d4e219c42106a729c06100be00ac01683ab0621372e015800f001a002c0168dcb1735394620d83e907ce024253acdeb112e106c2ab8bc3019e29d2727c02f0052003c2978df309821cb428886db0931373e2338bc29b97373c6e588a69b9f373c4494dcb801e002c006838f1b96217c474841b005e00a43ae876b0d52224c411852f1be6391c260888b08ce126429c85570db6033c35083810665372e37e88e9001e00340058e15111e37ac44b841b10d200a400f802d0cba114c71486b10ec6224c41180571b9e391c42088a7173212ac251846715fa215c2388dcb116e21642d880450b3e159c439817f04ba08340484b99950e1472474c00f001a002c6f588971106106c434886100c2017c015801f005a190443b8311071e0eac4748b990ed61aa435586b1113e224c41187c11c8e373c4538e4f110e114c52a873f0be617c42f785490f4e226c05e86db10de1a841c08273066603ac0484e4f8c8237ac44b8869001e003400f800b0d1219cc42b85ef1c9e1a843628c3b0c4a1dc41df8d869c9f106c006838104e608741984dcf8f26373a5ccc6411bd6225c39c87630c0d23a6007800d00163854447802d005621dc188838f00be01841d5837508362e6442f8e4f0eba23a2727cdeb112e190420d831310d2003c006801f00161dac35586b10bfa180c44f87c10d1239344238b2b0a912e666f588970c820e3c1ba841b062621a4430800f001a007c00584531c521aa435585fd113e1d8c44988230d621f047268549165614e46588873116e06c433a85b110ae167c3138383173139362a28745015206d41834e299c522c7a724c7b9008d386623584a6981737ac44b85ef0836002c0f6820d0c4e2b6436288a70f16169c0c38dc7012217346054dcf88360fac3c183310f0a0b246e74ddd98161e126eac3c10f9d36b61f58836882b0034005800f082a22fa6bbc00d1bba38623c8c4dd0dbe1a7a3c6c78d0f211326014802d04ba07b46f588970836003c006800b003a36ec56c84c8882b10544494b9b8622216a3dfc5390e8910563a7833b1bd6225c20d8061005600a4007800d001600b46d6889f082a215c32285ef0f7e22cc5a08859069e21cc43b82f31b920c4412b8689073207b4106888704ee189c5cd8b1e8f7f37ac44b85ef0c8a227c19d802b005a0d2c1a6887710e621bc188838f1aee1a2444384531b96189425184a709ee147402387bf1081372e20d800f001a002c2338471116e03bc2c185629aef37ac44b85ef083600bc014800f001a002c016826104ba0b3c17481ed0c52119c6bb833301de03ac445809108e2149c6ea4d77883600ac01483b1065a372c20744158676106c014802d082a220c1a588730cea084412e44158676106c6bb83dd07be0244372841510e619d46e4441588360f741ef8091067600ac016834f10ee21bc7268311065a10526bbc79d08361d3c19d8029001e0034005833306622f6410c8847069e21bc6d08b631aee02442c68dc71c77149c2d38c509b5b37ac44b833b005600b437e8e49113636b471d4e4d88360cd431f80cf08ce123c4458e4b8a72155a71dc33b08360184014802d11060d2c439821117b238ec12b4e499bd6225c19d841b00c2017c015802d1c9221dc18883ab093a23a645383eb11d139266f58897067600ac0168dad90ee0c441c783990d5636b443f4b41883600a45b18d770b1a2d02723c4dd0ed61aa4722c59d1c87144c34f4e418de617243c54e3f82d205ac3ba4e3d8dda18fa71dc2bd05f138e610e8e0d8592383271bc3eb1c6b1e2c38a87849c6703bc56b4e31889a1522717c0ef0b062b02713c3eb0f1538861f883f301213876163821c9c330b2410e47918f2236ea702c6ed114d37c61ae81a5085d36b63af876a9703087419c487b8f2a21ea5a0c887005600a444585970b2614e423881a51702155a43dc3e10f0513261f088a6889f0ac4153840a883721dc710800f001a002c70c889f1b5a21ec6f888770836220c014802d1682102c167844f10be38bc44584c90d12389c13081ed06ce3872264c41b110637c46d6800f001a002c2648b41081a113c42f8e2f1116102c7028285108e0b44718886f0b1a224a718c53910f6003c006800b1c2a223c26485690836220c4348861003e03640c68c5d0aae13ec3e74e2f899238b62bf88929c4b0c0429e87449c0b003c005800d089e217c6f8841b110636b45a0840b059e386444f8e2503da38147138847044a38ae3038e298e721daa713c029005a1a2412d444f9c4e003c006800b1c2a223c5a0844f1c4a07b432e8df10836220c6d6840b059e386444f8029005a0a0416b8a5310e6226c33a825a9c4f37c420d88831b5a003c006800b1c2a223c5a0840b089e3894153865d1c32)))) (q (q (ReplayFast.packedGroup 6 0x3c445802d083621dc1ac888f1bd6225c1aa88470cbe00bc44d8869003e10542fd86ab0c0601845138887114720f4449c0451c3e32e22fdc76b0bf61d747024061805e226c20d802d10ee0d541a98deb112e018435486ab113e1b6c3398dbf165517ee20d800f001a002c3b5875d0ebe229c41b889307d638243c54415805e226c007800d001600b420d8877082a0d644478deb112e0d54423865f1c561aa4355889f0db6228c16785fb0c123804595c02f113619cc398852f112517ee20a802f1136003c006800b005a106c43b8359111e0d544238deb112e197c71586ab113e1b6c45182cf0d5217ec4498b2b0472011442f86730a5e1cc2595c1ed045218fc31b84670ce6129c44348a39bd6225c32f800f001a002c63e823710be07b457d488b801e0034005802d083621dc1ac888f1bd6225c1aa88470cbe0d4c44181d10d620e54715487f82fe03ea389c7130bd121ce33a8ad48e571b1453b402f805a106c007800d001600bc1aa885a8993124c2b3436f819e0ce2017c893001e00340058823001e0034005802d083600bc02fc35710b500be02f888b0a7237ac44b800f001a002c423864906de220c2f7802d082a106c42c88a306b2223c52f872b0992189c43980d7165600bc0e6887f046d2cae36286d30d96229c44f8ad98b6a381a439cdeb112e10541b78883001e003400588470c9200b420d88a306b2223c42c84c914ea017c44585ef0c4e1b145a485a710e6385c36986cb114e381c44f4a7585ae074411b487f90d2218400f82d705a21f3a439c5a70836003c006800b031a16ac0ba88a7081a1e2c1c88dac89931cac02f888b0a7237ac44b800f001a002c42386490bde297c1b78883082a07dc0f9802f169213240c68175101f044c1148410899307dc0f98deb112e19244348861003e28446cb80bd0992089c68d8a52805f21a4430801f005d1cae02f888b0a7237ac44b800f001a002c42386490bde297c4348861003e155c5e180d701a607dc6528a1108a2110440784ca899337ac44b85390a92114432485ef10d2218400f811101ae034c6528239047607441688e1686531924238806388a6344a02fcdeb112e003c006800b083613244498e2f10b2211c324805f158237ec2bf8de080bf37ac44b800f001a002c016841b06de132443f88a7112616c471788a306b2223c439849d113e1d7442c88470c9217bc30d886900be007c194832b01ee018c0d3872b110e114c52a8b1f19720a246a58b988e5715fc6f9852f0abe17ac241872b18320242474c5a7117f1d743b848a3801a002c007885a80c7018c36f86e1012121fe26488730836003c006800b108e186c1f585c500c61e2c3628dc5003a0dbc4418deb112e1aac5eb48738836152c007800d00160dbc441802d082a21fc43b835710b2228c43988a691470e441db876117121034369818d18fd21ce007800d001600b420d8847099221dc1ab88591bd6225c324805f0b8a21cc449857f110e01146fd80f70bbd21ce20d8deb112e17bc2e2855f0ac2119c1948bff0c491e360228e188993002c007800d10450dbe016841b001e0034005835310b5018e20d800d011603dc5c0402f81ae034c6cb402d805e106c01688a707c20ccc19880631bd21e0c3c281871aed018e20d802f005a229c1f0833300c6002c26488a30d161e341b78bf91bb91326007800b001a00bc20d802d114e0f845ec885700c621cc00e833109920cca439c6891b9113266f588970c8a302a016cdeb112e018c017800f001a002c01684c90d1219ec6da462f893a0072016c00f001a002c6f588970c5e0074355875d005600b43b5838f173518be007800d00161d74031862f0ce6216c017841b0056003c006800b005a0c441c7876b0d52208c7238e3906620f741ef80908c5f1d74031802f005600b443b8311071e1dac35488930f3a393a264cdeb112e106c014800f001a002c016825d1b9208440f6801d15b2215a031c893001e00340058e15111e00bc20d802b0052018c6d081a50256371c2d384c910b5177e0a7859e8993017c015800f001a002c01683110732053c6e140639bd6225c4438453001e00340058e15111e018c32085df111614e4017841b00c200ac0168597099221dc1888399071e38a435486ab113e1e746fe889b043218bc13b86a08bbf221c007800d00163854447841b10e60ccc19880f71bd6225c017805f0056002c016887706220e641c7814f0bbe38a404886a91c1921ce005802f0836017c1ea83dd07be053c04885df801e00340058aa11045132620d800b06620cd41ef80fa80c7003c006800b117e221c0178deb112e106c014800f001a002c016865d00c621cc12e820d042237240f68857003a2b645e185ef0992229c2388627066622dc36280f7012217343c540639bd6225c443865d0e9e00bc43488610056003c006801f001600b4031887706220e641c7887f0ebe38a4229889316561aa435885490f82177c42b85ef19e22d043a281cd10b202a40228e190f4d177e20d8061001a1b6c31b86a1043209da031c00f001a002c00e8deb112e00ac0168062805f37ac44b802b001e0034005802d1c2a223c6e5801d005e221c031c87706220e3c3558e28805f220c007800d0016385444788e91b9636ec423841b1ba6229c716888b0a7200bc233855714ea033c44d8333090a) (q (ReplayFast.packedGroup 6 0x21043fc8b991972074c0da85450e892ca639f85f10be62ca42a44deb88a6197458f8a710ed618342f885f3050e2ca26f4c57b0f261e5c48e89010d5637fc58f876b0be217cc1ca8b289bc32424051809f010201fc04187390eba243449285b10f26179448e857f0d562c7c4824ddd80ae21226ecc9090146027c040807f010617a46e9c5b11219372e354876a9b931d7c1c8876a9b8f0e542054dc589ea13fc3824dc3877a28ea6dfc4df0b3936ee3378a0c99eb028c04f8cf50bc9366e3328b4499eb16c40118908980b197452a4b7d8e02103a5bdc2850815092619c824906652be60a6838a94eb020403f8083122216d44864a13829a23f2507c14d0b4514fe07e80b888d3301410d432f8ada392a011c56d00450b4e050809d04220d8412f40239636008a0f7c2d303de08ea15bc36519ed041e70186cd0e761dc2082c3cd0d9e0b4c0fa82b68047008c3208a130a7e24141978919122a283c067809f013a14e42298e030a9202ec47a812d11da041c06c80d711f21d74455809310ce1dd43b883b1056a0ce45498a1103da08444808a2714ea23c2011c53f120a0cbc48c8a13019e2be458d89150cba283c06788ab013e027404988670a72114c2a9854908ce11a405d8023025a23b406c810511f218ec0f6821111e200a411c4b738e9633da57cc09f013a2be25abc135026602cc07f4b218d521cc2509ca0f169514fe19789191156028c04e886709362c8448a8a0f16f6190433d867311e2247450985590aaa2dcc233873f0a8214fc36684bf08f6112c4178609039a1eaa509c32f12322c845bd867b11e2027c04e80cf14260cec1a78b569427033c48c8673123a19ec4788641141e2454051809f013a2df4476812d19ea23e406e80db1426112c5ad84be942702ec509854899eb027404f8133010201fc0418ceb86ae33da5bec0cf123219cc48e867b11e219045078915093622ac051809d0126219c02e80d901ae034c47c8b7d097e112c50984630aa610ec675873900521822675c9191156024c43387710eea1b14366863f03da366a5bec4670c62154c39d8ab10671284e455809310ce1cec39f853f0ee2182436786cd039a284a5bdcb210146027402e84c5098e110c2314b21865e2464051809d0cda131423385390146027c2a985a70bca244257cc33b02662c84476432f8a9622ac051809d0126219c57c8a0f0ada0cbc5be89050a722d2c2a9846708ea11dc5bd84c508961a0c33f854911e2247401186c70ee21ddc39c817119e92df645580a30142024c43384711632156469e873b0e7e150429f86c50d8e1b443ba8629123a05c435a8ca516fa1cc257cc61b0146027404186410ca2364c4824a0f9222027c2d380a30bc90cbe48a89111aa636ec48080a3013e1d742f28af911f21d3c322875d19ca36ec3b687a111ea24042f788ab0146027c04988670bca169c3ba877107620f041df86c50f8e1f8c507890508e215c45cf8629015e33ac06781ed065e23c2507c61b0a96028c04e8083141e364e2628d93098d283e30d854b0bf2028c04e808300ba1c746df84bf141e118a6dfc499088e1a7a6ddc79d093a24726dac07d100208025edc0a1013e2f6a22dc6bb08b636b634f8511089136ae1ea8dab02ae28726d5c74b00ca0f541a9831106620e1c1c481c702aa079c11f842e9b470e444ba4da185e61cba6cdc47b105e20cc3d587b7039a0aa411b4d81866a38741994d79803203226bbc2750d49356e1cf83a100d521563db885494631a5c14e8a31110d352e1f686f50f15346e1548d3a99d734f42a985590da21cfc29f85411b5533360aa814e99970c0c3a24cbd8cea3216107863698ff120431d4c7587ca1e12639c6f907c61e0a636c8f90026004400a88ae986b1dcc55a8e3f05562842617c76119fe0ddc1bc8ab5081a102c51382a502ca2842538c57714e13066297879d0bd9302e01380250c192fe631b86350902085c0204bdd9c4a0bfc3d74a8f878e317c18e86c5151d2e6e6d1859e90b323b40098015002221625c0c2db0f9d002e0058d5a9683002c6bc4b2b8016366a593c00b199528be0058cbc91a7002c66648a7801631d244fc00b1909021e00580869137002c63940858016021201ec00b007902260058088807f002c01f4897801631b2020c00b0081222e00588d28d7f002c35f488780162f72441c00b185d01ae005806a90ef002c517486f8cf618ea434c6c50c7d218614782768a3f002c28f45fb89ea360228fc6c50d8e234c42b441b8372080a20ac5ab07821dda1acc6db0c710c9e52f809188ea0186265844080bf155c27d85548057062c2f4402983a20734511401f86b60f545ec400f86b60cda006c0d9021d002e20d800f001a002c00f887700520d641ab888f0af62162014c877003e15a420d802b0052003c006800b0e92223c2bd856d10de33ac45b402f8bb612fa016c6f11bb1007e005800f001a106c016801f00be21ba00fc00f001600342fd885f082a21dc030838f005a106c1a98883072220dc4458359111e37ac44b8355108e197c017889b10d2007c3b38823144e20f428f8bad113e1b6c3398c6f0c6e12141938219186a024228fcdeb112e21a400f851f1b1a13dc5eb45fb882a21dc005800d001e00b420d888b06b2223c6f5889710d2218400f8b1f14e217cc2f88b26882b1da4030c00b001a) (ReplayFast.packedGroup 6 0x1e2c3b483b1081d102633181730aa216bc28c84a91b22011a02ec6af05b61c1a004c6870e12040c381878f12421e4c48e809f014629d42f2858d120a198c29c879712021db4455886708e22c642ab8173101e189402e85f70bea152425180a709ea0024204405d88e2198c31287390a72155c06788ab0126219c226805d11f2036c5fd87a71a661f02407c8ab01262ea4365841480bb01fc0408083121a29d402e88f105ba0d2c4078ceb0665203e1d88b6880bb027c04e836102562eac02d805d13f2167a381c9090b061c0a384c6870f1e24842b4856d0e07028c04f89090b761792343c0a3013e29d42f4467d8db61cd2081c1030146027c2f4867d14ea249233ec1031aa6207429c88ed0ade152c45580a30142027c04988670eba1c0c48e85e90b4e1dd43b886c5056a1ccc39a86a90c8219f42cb867316da1a2433f891911e224543a28aaf0c0e33ec6fd8b470aaa073464d807d01a61f2a33ec81d11da15bc2c5867d0d0e19c4482891511e20ca448c47038eba20740818d530a7223b42b7854b0146027c5a98597155e23d438189010e1237ec24d88ab01261dd43b88b470aaa154c1db83bf0d8a1b1c06984670fa201f448c8635106219b423d8915000e17c43e587448e0723b440e856f0a721d7408180a3013e1c0c384c5a70bd11c0e050809f0eea2d1c1d888f906a610da081c07f0102020c67b8b4f11da040c1a6834712022dc447c41038e9e353440e853911da15bc2a588ab0146027c0498867020623e406c8b470aae017c2d385e50b2e126c38187690e120e5402b87c10f8a21246c7874117ba11d44078077077216bc19182b31875203e04988ab10ce1f046c782ff0f9220045138d8714220c8c0c6880f04051c2606c805f1156024c480879d0f2e24744928dfb0e120a0c41587d10f6e1f1c3de88410fe2146c0c8870d02261994025482b8d9e0f3461d47099156024c4338057144e2104508851b0d9e346c384470381b2017c5a3876b0e0620ac48047038126219c381828500ae289c4248a0d0b5e06341dd840c941b22ac04983bd186a1032415c8f50f3a2c6c48e47039156024c20583b9077a0eec20ac7b7081321242d74103903a23b42b7874f1a9a01fc0408083121a14e42a580a3013e024c4338b71120210543a08b7300be2abc5d480cf124a1e4c2da891d0bca34cc2cb80570f8a20ac2048a0d0816104c1d8870302060ccc2a48373089637aa506c05f019e2ea43b488f50e1230bc27a85528e070ec4199835511e9102624d87410ade0b7447884090ed61aac3818df9122a37a4233868314191026201840917f137e63558703122a189434189190dda2b525fcc40d072223d447e835517570fac1994b73903a23b42b78b7112021d3c6a6807f0102020c48685390a96028c04f809310ce2dcc3c985b5123a17942cb849b1a66289c3dd8bf901ae06342aa811302ea2eac0254d33872a34ca5fcc07f0102020c48685b50eda22ac049883d108a284428d85af05aa154c2338bf91b221c2c47886410c962836506891897f31b1415a878b16d3102c1f58b6896e72074476856f16e224043a78d4d00fe0204041890d0a72152c4558093124a1e840118dfb0bae165c5b98dcb1bc2284461d891905561b14339840b17f20e4452088fc96e72dc44808d4d0126020403f88670106289c1ca876b0d622dcc48a4de98e8214e445588670c4a189c23a81bb08aa1ebc054854896e31d3c6a6881d0a7223b42b7854b1156024c433879d0f2e24744928023155e165c24d8b711bd21b3c6fd8a110f9a289c41d86af1bf21dac6fec2830e1937ee06b85ab0aa937a63b885ab1bd21abc3b58df385061c1a6f4c8ab0126219c02b8a27108228446fc8d1b0e15339e1ad8bd896e3028404e86410c9619945b84415903a23b42b78d4d0a7223d420a805f019e2abc4928793123a2ea4617855309ea36444788a8103da084448c864b0c5530be23b84f31232364456588f0975313fc6734415903a23d420085391a9a1d143a7807f0102020c486854b0126219c5d489250f42008c2eb859716da30bc47e8415072a289c6e58c3b0eea1b142d58de1123229045fc4dcb9156024c1df83c1142110563a7881d0a96008c2cb8b6d1a9a22ac05180a10126219c3b58dcb0e621b1461d8415077e284451386b1169930be455809310ce0e441db8c2e975323d46a68793123a2ea447e839116361daa5d4c81d00fe0204041890d11da23d429c8d4d0e8a37a42da878b0dda2ea448c4d4d80fe0204041890d103a14e4476856f0a96028c04f809310ce1ce439e875d0ebe1d8c49288fd0f2616d43cb878f123a179448089210b2e0d3424d8de90f161b1437689190c96297c383870505b635326f5c921123a028c04e878b0d8a1bb448c864b0c4e18940f6846708e20cc4482835509821d2c3474de987620fac51d88f89bc322ac0498ce5142237661df8b298da630ea58dc6ab16992076051809f010201fc0418909103a24842c08dd30bc9284e354869e903b23b458d89151212020403f80831ba615ec6ec8de11212028c04f808100fe020c2f2857f120a19742298de9124a37ac3588b29180a2434484809f014617942bf890508a61ac459486ab1156024c433859f0b3a04dc26f8df30a921da43a1853b0a7a1f143d781af036620741be8a129be7024c43380570f92))) (q (ReplayFast.packedGroup 6 0x1a8229fc5390e6a1a1429f47578a7214bc29fc9630ad62c62066ccfb0b4e1d2429c80cd0f3219c431b863508ce143c29f85b719ee0aec39a852f12c615ac2a9453f8e92259a066c74919f6152c4b3875d0e9216cc2db8cf70e8e25ac4b786ab0ed60e3c3ab86a70d42166c26b84df07161b0c4af8065053a0a646e4896119fe216c6d7879b0e92242410c8435034a033429f4cff842a07223abc749058209cc16182b90c6e257c3a887571b9210c44b04cfb8a26169c3a48cf512e6170437a8cf699eb1b1445f4cd388e2191c56e4cab87ca32963798cf698cb257c17e895c943328640f54b81830a0fd20f5c7470e92157c2b08cab0ea2273c6328c7d0b3a142403f8447098e334c3c5818512122e045a082c319ea03a40268897039207ac14e8ca499eb1584490859e99a7157c2b089cf0b3a14246d28cd299d72664355899499a71bd45a04cbd816e053a655c0090f0a2e9c3c04ca58f161a840c282c3168300240088b4098fb1674638c50109c614d2632c3a90b3930fe1068330835706ac0d6815b009a04c2617c00904e6221a606c3f11b392fe62e68aa497bb17345edc4830abd2f5624c8bd389861314274846297571e3c55e80090b0216ec2b087810abe2e9e0c28a4c970300241f983f11212004c00a8011112e2d043ac833496fb01341304b73809a097a5b8c2c912092db607b8560920b0024482454f8c92153a547c2fd151d2da619f8dc296bf00240ab806a96bb1d045ee4029804a00a25a9c653148d2d3e01c8d96969b1d7c67f4b3b806e329222dc4cd08b50ca62b78328963722646554aff8ec22f4a57dc75f1a692bae2898c709593199c63e4a758c9233ea517c6e7197917ee04d85fa941b00e46c149f98ec23192492c76117a921861608cd280ff142403f41c5838a2182490c0b71b09247600480130022005442b49198012004c00880151165245657f891090ff02dc43f49118012004400a8013111524260048ac8920b004c5174901878e2ae247ec3eb066123e60778357066923d600c814e91e3289c2fd48ab850e0a0c11b4867838a079a42ac2750d41203e10483308f87005c065470987662cea2c7c59b0711103e06a811280b317cc02c440990aa1b621d7c3e116190ade3718afa82071b4c61d82b10105028e14387ce8143072c303409f8d52181a04ec7a30e650026004891081270a0c17040838bde189a040c1c303cd01fe223849280b306c43034023802e053a004c0090206028c04f808100fe020c29c8909121a160c2d885e480130adc0048925020602742c789210b0624243ae8023120216344828aaf010201fc04180a1123a01641d788f9081e024c47e840919ed1c0e3ba868782e21552049c8670126289c4558c9b1aae1dd42d58a10881f34d447a88fd08130f545ed43af8cc61d7455788ab0126219c5e6882b1422289c35788f50ed60a1c6618b4c8143008c48082b7020602742c7858d120a0024492858312121d7405180a1013e1e7462885a70eea2c641d88919086a2e9c5f642d38d8a30fa04ec02312020024492808100fe020c04e42b7804624040048925010201fc0418569013b354c3cd892119ea243202cc08100fe020c15b40238206008c2c189090ad214e4004892516a624843ae8aaf08120404455809310ce016404e87b5144e1f343f88dcb1bc2063c61d89190d9e0aac48e841106960d0447888f90cea0b4a04ec3950eba22ac0498aaf0ed61f3435886af077e245448e8c3b15d61b4c48c405980b2040c011858d120a160c4848569001224945a9892108121d74080809310ce1ee43f5883b0f82063c1ca805b06960d04478804711f2027448c8bd905a60ec433a891d05b627e204ec75d0ca211c43b584a90d5e2e6202dc3950ed60a1420940598206008c2c189090a7216344828569001224945a9892108121d7408088ab0126219c19d8aaf00b20ef461d88f506ce23c4333805b14221f3451382d713f1016e049886705a23314208840b050e1f0a02cc103010201fc0418ceb11f1008e004892516a62484200875d0206028c04f809d00b6016401189090bca169c20787df0eea23e40778357025a0ebc6068b5c881f169c0118909013e027409a813316be103a204c009124a0f043ae8b53124210243ba440f8fbe23e2204c009124a040c040807f010616ac484890d0b0633d2004c10302021a1c3c987970f1e247448089210e121c0c29c8a75001224642048b4b0aae017c233880f02ea05ac20782dd11e238f40f6821111f223b61a08322881f1bb4207841116361e2a407c76d11da16bc3768af30f160ec44fc440980122464343870902061c0c3c789210f26247404f80a314ea17942c689050a721e5c480876d0202024c43384090d8a2ea43c583b1101e23b44fc8af30b5e154c2338635141a1ed43f8818f081e104458dc391068223f41f588f8941b0e543578e29081624541a5866f11e127e604988670fd61f040c78395081d23b6455809310ce207616a8b80901f0ec406e816711f20fac47e875f07222df43b5440980122464343870902061c0c3c789210f26247404f80a314ea17942c689050cc614e43cb89010eda0404049886700ba1f043e287b515e61ef43f884090aa6119c236880f01ba05c40b388f9103a0b7447882111c7920763838769081d203e4558093031e1f3416a86ed0e0e) (q (ReplayFast.packedGroup 6 0x14342ce4c31831230c270fc73d16b938763ae89d89c331d744fa4e178d4a1a7c16282769c2b00240098011002a20da706c3b31c130d045224e07858609da6ffc1f90caa18a26f5c509088e13826c1c00909ae16040354a5d8cf629726b0c0f50671354e0ed8c789a9b006407d4d358df21e2a68bc5e70bd215fc2994cbd82fe32f2670c5ef163d2dce2c2897307621d743ba85a716e6311c4b34ccd85960b0c3504bab8cd218da5d1c5770cba2e8a5b9cbab12ce0334666818119ee2424161874d0d422dcc307863712d933362cf858512e60ec4655c5a7194b1d743ba4bab8b0a0b4c4b94b9d828a0e2a5b9c58512e60ec435a8b43987a25ba58bc0cd0e992b9e0778ae695a716e45ed4a918d122dca534c34712b9292e0c48a018302167a3ccc79d1b4116162c287990b92259a431c6cb169d1e662c2877f031207ac67b896105860fb44af86718d4216263548dc88b0b16241f883f30b0916262c4895f07de0fb42c2c58519ed1626431895d0ce21e042c4896f076223cc43a858b0f322582431c95d0ce21e04066897114021e663cb89688eb30e5416d840a8ea71f043e287cd0fee316c6ef4671859632ac3384751834a17aa338c0cd12e216245008961059625bc1d888f310ea162c4af83ef1949162e3af839105fa2bec55c83770f82113c0dc8a688b131b743c0879312d1161650f89668a7f1ba43c045038d121cda0f5c3e507c633da066c74903d625bc2c480cc86bf03cc04240cd8e9207ac4b7835f0ce21b6c31b85030e6a0aec066858519ed0336004874903d625bc1af86db0ce2140c3968883019a16044b34503819a14fc6a980090e9207ac4b786b711060d7c3388afd0a06033422384e10b3e04fc0a18cf7161e216a29fc74903d625bc1af867115fa140c36d8637019a1a7c350872f088e138c14688610ea213821afc74903d625bc06689690f320d7c4b1858b0a5e178a1afc74912d225b43a3896b0a7e1d4c67b8163162e1d24354835f0eb2259a1afc74906be25944b684710e8e25ac3238b9c8eb31d1c3a4896b0d6225b406681eb12de292c4b9875d06be259467288f310ea22e42cf87c11a6a1f344af875587922b4a3a9c74912da07ac4b7874712d61b7c58b86a9189e259a2c2c0cd0e92354c26e89668a7f1d244b680cd03d625bc52589730eba0d7c4b28ce50f3223cc45c82a30dc214fc2d587cd0e9225b447988750e8e25ac58b86b10f810d7e3a480cd06be16142b0855f09061d4c3ac8cf68ea71d242c281eb12de1a14066855f09061d4c0048749019a07ac4b785850dc21a8444186a70abe120c23f86b70eaa13823cdcdc912c11d563a4859f02aa2a444b447538e9207ac4b787530f3633dc15c87550d361624397479b819a15843a4875982fe167c4b34755819a354a3a9c0cd0d3a354a2c4c79912d1160609f859e86db0bf43a2435f80121d244b681eb12de03343a3896b12c6191c1af86a90b020db43aa87530eb21624028879b00fe159c431872d1433140467c48638e921d1c4b58647019a07ac4b78a4b12e617bc3ae88f310ea1b146f586df19ee1894041816301ee11bc235895d1c4a28523cdc749019a07ac4b7874712d617bc34f86a50d8a37ac36f886319ee1894041846703da159c12e80f719c2250a1b6c74912c625b43a3896b0c8e03342f7836c8b031d244b6874712d6258c32380cd0bde16041b6c55f08ce01fc5a1435f8e9225b43a3836d12d507ae06687490e8e25ac37e86ab06be25940f5896d093a25cc5d58a1906db2c5c4b141eb9b060db43a4835f12ca1bf4066874712d625b424e897317561e043a981ea86db1d241af89650dfa033468b8d5306da259c3a8cd350b3d0db606687491aa625a44b384dd09ae137c666435f8e921d1c4b586fd019a152c29c8d5312d2259c26e84d709be167c69a836d12e612744b687510cee162c6c1863508ce35344b0879b06be3584494856f0aad35363a4874712d61aac06689671aa6167c69a8d4c9b071d241b68973019a354c4b3859f1a6a257c26e874712d61b146f58d8319ee37fc3adcc5f12b91d462cf84910a661d4431d8ccd16e205dc2f487530bc90db63a48969019a1e3c3c08d830f090d7e3cd875b06be0db44ae80d9125138161e3895c9c070f1c17e83249c0303940424ccd8b3e14cc3a886350922160456085e502fe02dc66647518eaa1d442f14ab18eba2ac26ffc0cd0e92354c4b3859f09be05fc0a483f9010937e63ae87de9bd71bc437a86e112da25cc6f4c49d12dd37860c381890665372e14682f49b8700242ed81a311061cca6d7c20d16192a463cc8a909b2f082c12e4d85843218da066c7490199360e16587491aa6259c286859f030233da50cc585143103364b480cd12ce16c44b24d538e9216744b34d35801205340a2814b09ba135c26f8cf700d6216c13887570d420b2c63c829b070d33ee0df82648a7f1d24066878112e61d743ba83b10a7d1d5e00484df09ae05140a6806b1462021a29fc0090e9230bc4af89f91a7e25744b0835f06620b0415d8431086e057443b40cd8e9203344b985b512cd03362d38cfb0e9203344b6874712d612744b787990eae14fc69a8d831aa633da6c1c5b312cd354e3a485b712cd34d63a4874712d612744b782eb057a258469a872d0d5230bc6a6cdc912bd34d63a4874712d612744b782b90e42) (ReplayFast.packedGroup 6 0xdac5f74e999d32074a7d2c9ab076626127d1c2fd130d222e4888c7711153e8606d8b4e9f3f27344c489410a723172059c0b3007931a61d48c690b393e7634f82c50d493e6e160863e9f33265462f89809f2f348c363898513f22662691c99713f2260a317c0110c5d2dde4f58d2316ed18be48e80130c5e3aaa7cac2691f26021a634c4630752019c0348c689f27081c0e44f91802224740098851003a3e3e3558b829f1b075c0e44f8b81161bea7c4c6f51f0f09a43504f85829202123bccc01188a2d442e587791c7a1a8416089109f071e842f48177034d3e064c0849d13093dfe24e89aa9efb262c1de89749ef7067460c4f79878e28e27bbce690d413dd613586a498d3168c63480171c2d3db668884d701163dcc2cf81870b6e02e47b6809c9ee704fc0a48f6d00d53b4e19c83311da600f27b8c1f91df93dbe2ce8f690b453db665f80849ed70ccc198803d04262d027b4c1831e6d3d9e10c83389ecb12e425b85e29ec726541db89a69ec30bac399414f8022053a7afc2c3057a0a827aec3ed0b9200525bbc9eb16ee27d222fc6810d12117a7adc5c90de631027acc5c50abd3d5e0c28b409eab0d1451c4f47811a3d1a7a9c98f01b224b27a8c2cb0f013d3e0e480869e9b15ec2b689328ea31e5c3a84c5784d6315c0094f4b830a060405c80849e930e444b04eb185963ac27a3c08f07fd235630988d507521a941c285a291ab184c46a4f4580223d1278ecc470021235678e88d49e6727a44fb8f3313dd2bae4c08347127123561d48f211e4e2354575859c91ab0ea446a85a29e8b2a644354f438022142c5074f418ada3a3a79fc9970d8e2662436ccbd0b410006000886c9e7b1e8c399868c9e77004400e48d5802a004446a84629e73072c12b4f37816a3c6a79ac0b712423c6c09a4f33893a27ca798c4b709d21192256c4ad08861182797c1dd05413c7678e8a4b199a004a796c2c71e5709bc0e44f2987da0fbc0094f2785961a7a792c79d0e653c8e6e489ae9e4306240c085a09e3f0fcc1f880129e3b137434f8ea90b393c6e0ab814e9c87142c7214f19940a278278bc1310266056c0654f158a72272273fc3e11cfd3c4e29c898e9e2312e4256855e9e1f1e4c2f1409d85ea0272786c61308c53c2e50a831c8c5f18bc4284f0980d6226e26b889a9e0f1a8435b88831e0b356c5ce4f03858e0ff2780c17f016e03fa77fc79d0ea13bf632280829df715b44f185b113990f161e183c514213be60f1836306213aae0098eaa9ae71e746b94ef78d56181a77ac3dd086d3bce179867504bd3bc636f86e116813bbe399872d05720a3434082f49ddb115c2608eeb89c61122774c1d91b2d2c062978b009dcf082c75d4ee58c6a18fc337821a9dc707841884ee190420f4a76fc66f0c6d3b761a58ca29db70b1c10d4ed98752130276bc0c301713b563ca87829da7039c1b94ed187e617043c54ecf865a18fa766c20d06713b2e1f883f300293b2617382568def0fcc07883388c731bdc31c4ec784222972762c0eb066d3b0e26f869e9d8312340204ebf8af615dc4984ebd891e2f241f383e912213ab67548eac9d7719bc31d4ea3891e0f7c1ee8ea29d73123431f4eb786b62a6a75ac3d507113ace108835b0cea2e9c6734eb1857a1cca757c7330d522c7a756c1890a260b2c755c011002a21aa754c51303120b2c0094ea781ea159a750cea106693a961ef890906a60f745a083349d47004c7494ea18c7e3a7e37886ef16813a7637286e716813a6e39a872d05320bd274cc7f70f893a5e26f8e169d2b0d545ec4e93891a123c00880409d2305740d34e8f802a004400988b69d1b08645938566899b133428a84e908913a2e2e68e8a998f1e943c242f9998e0de214ac25f04ba0a5417c4e8b8de61e2a744c355187d3a1e1a7804502212e2e1a78b8a9d0b18dc10c89149d070a5417b4e818dee1be45a04e7f8f4a1e0273ec74b13d5360e2db8d829cf70ba43984e7985760bda73bc35d15ad2b1e2c688f901de32845e08ac7121139d61d283a300d539ce2cf859d028a39c626b806a9cdf39bc4978341125539be1a6834712ed362e2f68d8b0bc539b6332870494470dfc1bd8303060a0e4c5114e6b809e12fa380c40b05aa0b74380820104ca189c3a083768b170ecc2c54e6984e2004a733c63f0c6e19b42484e658df21e0a731c39d073601aa730c2750391397e1ea833096f725341a589a0962b1dcc55a8b1485170a2c5bd4e11850e384272ec33d05fe07c46eb4e5b870a381a72cc6df0dc2004272bc69f0d4a0b1436f8cee946328c44a9865313c928c6322865f12a900260048a30801700240054b2b80122caa593c009164d234e00488d2914f0024453489f8012227a44dc0091135004e00480128023002400840158012005235fc0090d7d2f260048bc8910f002444348838012220a585c0091615013e004804e80a300240284a4d80122932035c00900d521de00488769cab0a2c6f74e53819a25c43a589e89ca314ec29e8a149c9f00241c3838904da05140354e4b8ce61b9431cc4850c712e0e2f786450c092d861b08b60853715c45c141e9853607a2676c009002a33b2723c9f5077a26aa07ec55d01f938b66ff87410641162e1a0858a9ab700246ad4713853e0a7418847118e221c4a677c009002a33ba5d3c009066a18ec5d386369c43))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1434f84df00fe3a9c2b380f71eee00f253dc77314f6258a546c34f125129ee1e483cb11e622e4494857d008a1dc43eb8a8708de12a23f1c1f71a411d6e630875b0fc6265a3adcc9112d216c43ad86c50d3e01fc2b380cf193e25723f1cc651922152c46088fb128e25d40fc8a391bee0c841e680cf14f61b14368869f0f8e137c03f87e30ac62a342b38f770b6220dc2cc80a50202038253dc0cf0ee229ec315500582d6044a801c51d095140064a3834512e91846308810483bf183c0ef4fff9cc63ad27efc5a30d360e2a7ebc39b05260e1a7c1c7a10bc616347c1478f8f1e27da7a1cf4314813d3e3758e4385d60b32474c5c90a7d0e0e1f483e70025077e082838303be23a47f7886b1482390c7eb8ccd03123aaa6d6cccd03123fd20efcd7704ea3d3c26b84dd0d42077c03586fb028a33345bc48e98e960e0c6d68e431fb6137c7eb8ccd031224747a18013003a1b1c4744fd79c863f6c26f84d71fae3f7a6d6c105070636b45208fff03be39ca7ffc10510b63fbe26f84490d3e14447ed4dad9e9e29046d64f4f9aee09d40e484dd0d420b2437d4dad9e9e13746d680889e9f3f6c26f80851fde3d3a7fec47f08913fee0d285e49fb338bc49744d38b3e16740a284d300d53d162f484bb0bcd0e0e1c187798e9625ca1c1cfd90cfe1a042d388091ff609b413a821d0ef216dc61888090f221d743b886c507063c2426b839d0a6202723bcc79110123fec13a826d002a2d04474875d0d8a3d1434f8f090762166c1c48339073a1de27fdc6a11ff31b144744ff78e9625c27fac01119d93fb629c829a9fb320243c8867f0d0219047ec8fec9fe7004c00a80111d1e15c442f4fed9bda3fb27f8c6c5197d3fb648e8905002600545a080111d1e211c42f84711fda1b143508fef84da39ca7f6cc3b0c560ec40fc8feb867222ba60acccd18293fa62c18efe9fb319fc3ae8fd89fcf159c0768598901333344044fd98f223f641d88ccd0ee6132436281850d3e3f9603f85669fb320246f684c890131b8461744c9802a2d04264444587ae1112171c7cd10120b8a7dacd6f00d53e6e0a68a1c9edb39d41504e57802a052c2d24ba18abe160c5d04c6b98d6333a726c041007a159267ac2c51f3531a62bb89b896bb16cc2db801494130e1c15c8430888b0bac21a4105820a111422f48d5872226ba3c7c987077a26b2335c9a70fbe2602309c5771369163e50484b786820d144a4445f9a2239147ce8014820b04146348fd90705041663488d5020a3f942ce410591aa31a45fb810508be1e3c7da88ac88bf33d446a8c6917ee0414309858f141e19ac7ea410596ba31a446a8e4d0c26041422f844b070613947f38fd71f6a395a22fcb5d0c26041446a8c691c9a3f9c225845f141e395a22fc8d518d2163c726410598d233d4082845f09ca0e0a082ccf511aa31a47268fe70c262d740828691096e3db27f3cd770b362de27b6c38309ca3db47da885a9edb0e0c2cd838d04da09cc34e806b073a057c42d8f6d1e8533d663488d517ee393463488d519ea1b742c7869e99eb169c67a8fe589ca393a7ebc3830b362de42d3838d04da09cc035815f1fca3f5c7a14fe590ae00744358fe38d8e22fa7efc58f1fb533d65078cf50d3d0e0e1c185a29faf061c05c4fb58b96053451b8f429f231bac3ca8f609e631dbc3154f0f8b3a167c272814500d52d7663488d5188a00b45ae827500263c360a5838c96bb184c634810516ba216a726c59d09ca3c3267accf510d52d761d48a0e8ef3169c7558c6d1bf22462342c50f0a2618fa33bcf2b042a004a25cc79d18a112b64d483bd1305041608284b90c261182082cc6911aa3f64507861308c2041434286771e1e283c3c78fe4820b31a47ec8a0f1e1e184c5ae8c6911aa3f647f18fc708c219ec33984ad141e190462287791aee00b4747886b0d3e1a94447803f108e00c44088813003a14e42b6875d0d8a098c72688af155e04145e68fb496bb31a47ec8a0f16ba3c3e6bb88ac9caf223c0438089010a3e425aec61318d23cc42308fd9141e112c3208fc71fc63f7c3448f0f16b939367b5833906ae3f5a5aec3751aee395c447885710a200c4408881310d622dc2f7875d0ada14e4304854903a21f1402b87c10e8a20e4726832716b93f7e6348fd90c26283c7ef8fe59aee3f527f1c14b0b6e16827f0cf2b040e18ba7efc5b50b393cae79580129e1f16d47874fdd8dba3c227edc69f1f3a1bea1c1c3830d493f6630983a89faf3ee407d4fd5810e0224042862e9fa712744ca4fd184320cc27e7c95f1f9b25bc4b68cb312b92dae7ce8e4516d521b643685608cd719ac33b846098571aac6e4478f8f1e30aa634c61318d13f2e7ac8bf10a22124a7a4cf4912bd3f260758b409f8f16c42ce4fc58ec234fc66087709f872e244b0411b8662046c19c4fc1920a2d0419b4fbf816e00f2667cccf13393ef64cb83b713513ee60c38fb89f770ef44c54fb982fe16827dbcf970ee13bbe77786a09f6b212c3e74e4589ba3912172c26905ca0a827bcc3451ef13ece7348f4e9f6339a40e4400f807a00fc0074cc1998226aa7d7c4dd1f5b16cc2ce4f4f8d422dc47a786fa850b1c2c14287049e9b3d344e5856f127d0ab61be82ad06f13eae3af8f4906ee0ecc4b04c3382b230ca7d4c0650286021c13b4fa79186261a5f7c431086a) (ReplayFast.packedGroup 6 0x226446d8917138e16a42d5856d0a72289c80f87ed105e0b441df84111876063c159823b021604242a48c99065d027e02d81df0d22027c4a88ea70a5e23bc2f785a70c822d948138d290c82040c3ae88ef116a21c42d383410976251430f830b156a407c4a64ea78a5e23bc45a88710bde169c37e864116ca409c6208d2992921e74814901d0d8a09e430f8c3a9883040c3ae84bb0c3e1f245138ab5101a2844170816b082112ee3588395183d0c2e297857f158203dc77890250e3a178a04fc09f00b617bc0ef86910c822d941858345069e07dc53a890f0eba17bc5c98a6f0b4e187c25d8ab5203e270a25dc97f1a5224da185d021121e29d43ae864103ee17bc5c98a6f0b4e269430f8c3b156a406c362901f061625fc4e1816312d236d42af84bb188136d61a9848308fe3a946da4c4186a631047538ea511963daa812c55f0ac2120c23f80f51eee3932810c4010f46243c53a875d0c8207dc2f78b9314de169c30f9021156a12c425d901f0abe270a810ca750eba07dc2f78b9314de169c513861f18762ad43628a1102d6104420682cf07221ccc4c988298d7239ca04fc1df0d2214bc02d85ef0b4e2d9441490271fb2027a0fbc1f70da6020a806cd5b1c9d027e2979027013d3f66297871906960d3c47f902111d51c6604c80950c8208ec0fc88f71fb223fc3ce83531cea40a438c86df20193f6604c8097204a104204fc641020629d43ae85ef172629bc2d3861f0ee62ad4362901f061638fc814809f06960d141a789a1060f3f644bb409f8b4e40a432085ef1726406c183809f134140a6297879d203a1ae46b7501d80d6068c7a2501584da01aa04fc1630bde169c2bf901512ee38bc2af8ac1125e119c241847f01ea15ec31488b316763ddc113809e860f29d432085ef172629bc24d8411081a289c3e08391105e40746588745060e001423c8629044a1da430350278d6e371a812c099012e0ec41db841311f60e3c5fb8389029a36fc409482991e619042f78829172700e401b862890531d7453a861f156a17bc0818a6f0b4e0c2c80f8e3f02e6259480a8c93203617bc80a857f12c220a45c98628905310444ae82291c5e24a4413c57b0225187e2f7810314de1dbc0ba80830c4a00dc27d830ba03e1f5a02dc1df0d2227944a9874d0c82209c4ed875d105217dc2fa873f0c3e0c2c02d482985461b4c3b983b107920efc1e68995134e26041cc8a1d1b560d4c0a588830f223f02185c5a709e22ad467284ff09f60ec44e2862b0afe07b40fc89810abe3584560833108fe010407b830b1f61187e3a0875d0b4e058c71f81750b5605cc3b989c50d8a187c2bf9015064a269c4c0834b081a157c1c88ac1090611fc4ca80f5007a39a4783405b8a5e1d7446b8913112a169c24d87d70fa21f1c2b68cd510521ebc3f884550a9202f449c818f0b1a3bfc4d3834b00b5209e4ed85a70a5e209c1a5834f134e24e4810c58d1dfd209e3ae86410936225448988d7104e1dcc3698ab50a5e169c8108cd504f20b5c4d3879d1e8a3d940d1888300d6371e26b84ee85af0b5c6e350218ee61b4c55a88d71226169c4e287d70afe405471f9021134e10444c08e2f0abe24e4233857b0c5208a459d4cd591ae244c44a901e904f1d743b781751a4e189c31281f709f628343eb882719aa15b45a784750e8a02a422a854896cb19042258b6502090a3e1478866a0472d2c2b687bf0a7205c40568553062e01f45a7882106060f42810c1f90c52306c191501f8b561f3a80dc1f92035407600381f308f218a280dc629064615440b987d6a0331e74580c1a51601069e0bb8155034d405e297857f0bc540563ce852f0afe16c42f1501387aa0e1a808c0cf0225403e23f8040a01b3a942184fef9d4a0cca7e6c52d00d53f0e2bb898c924f0d2c1a689269f673f0c4af4a59867629646414e059332317c4c24dcd9b9a167a0efc1df0ef136d64708f6a83bf077c7fb4be381ce00f20efc74b03bd296606383108eb717d431241df83be31843ad86110c822f8c24d868314b2257c4b48e050b62183c30a8fef1b69381645c887511e625bc6308965201e15b429c8aaf15f6326a6dacfb316a7159c25a856094b325bc6328c911f9a230447d8997128e25d43638b5303f220ac6fb87710bea0c84315855109f629625f1c75b03be18443498e0517c6183c30a8fef0d263184320900f076209247d98ce304460c4c6da87709f6703d407b803d1c8a3eca6dac8f3117225b44b18db512c92f8e63086110c8226344cb89990d8e183c30a8fef0aee1dcc3b883b10b4e09240678be3131e03d407b88370b3a13747d94e058eb6077c630900d1c0a403a6dac5a91b69403e6718772a01b077c4af4b878ae211c45c38be28eb71d6c3bc500b9dfe25023adc74b0eb5401604288b3010e0d4c7e050038286167a3adc75b12e134863db884120051d6e0ef86b50f2219fc34086410eb52cee0b990048eb731843ad895f1a4225b459d89429b6b11c461d82350c560f241e585f71b692cee59d86c50d4240244b18b7312ca11c419c80cf065d40260e38e38a00f15c45ac4b3b98760ec41e583b711e621d44b1896112ca11c42b8823519ca2f8c31585f5019e07b459d833701a60d744944d2192da250c6488c651c0a28e44ae4a7b8bee36623adc96d0eb6152c630895f12d216c4717894314f6)) (q (ReplayFast.packedGroup 6 0xe4c60f47178f7620f40238e2282b3169c0ef81590e3a1c7c44187170bbe276a38bc15911061c7c38e86a900b61a242d385df136a33844ee45df8bd205542cf415982b220a42ef81bf0b4e077c4ed81050e1e01ac2c0900310a1056641485df037e169c02d8689044619040ac88b718821c5a45bc1bf020a169c387806b2006169c2c0885a82b3177c4148c610b4e016c0ac88b71883167c2ce81431ce122de3208689037e088c38b45818b0222ce3c888579e7a004a38bc9dd136a224448788ad0bde06bc58f8a550d623a620dfc01b1d2d056608285a70d12088c320870f00d636fc62090030b4e36fc082870f00d61a243208159037e215c38a87170bc617a40d0859690af1e446df81050e1e3ddc1bdcf730b3d06fe42b803110be204c40888b708a617bc08185a90c122e0c144901e82b336fc7e38faf0b3e360c09b815902aa396445983b7072212ec5c4837b06f21b1415781bf04ca3ddc403881310221f22459c8b312323cf63708f769cb31e744214c418b4e263443e88fb132e114c2f7860917060a243e487f903a606bc80188368bbf20a42d381df00b6177c62081df1e7a25aa620c96b132a36fc7da89a71bca2e247f888508bbf20a42d38c4100b636fc0328f6d0bbe167c0a48e591f0e3c727b6c26b197e1b144c98c5f12fe08247c64f3d9b7e016c177806903be1a240f0901d0b3e16740a484dd1cb23c7429882691eda3cf280ec993115a09ac65f901b1f1a1b1410483a315fd310641481df00b631043a645df810a177a80dc1d704d60a82620c5a718823ed60f082ef00ca01a41b1879d1cea3ed480a82e506223c740644c4183c2169c6df82ef0dfa19046f28c4104d632fc7c686c503da30ec0418fbc9bcb167c7d78149002239647c34c41844600ec45988570062204c408803f1bca310280ac36b034a10e27efc4df118d3f6672680e90ac13ed63ce819d1085384e0a48791029d20a62d388291c253d8626f87911012395a797c0671e113c1679c8c049d873c140354e138b4e077c02d8e130e99393e36281ed1df9384e04e8e728e1f14b4813409d873e0bbc13681e10541016e02d8e1303be027438787210e3a1aa434888830d6e393c4f0899b1b9226b40d1897113360e9459c8ea793f2261a727c9e10b4e266c8148dc91359384e02d809d11061adc0a289711ab63f7a6eec89f1d86223a6d6c14d14822a841c685c704e6004204ec09d03be1d32694cd7717ee33ee26b8e6299db0efc6ea4ac38da211dc31240ad86a60cc204ec05b13de077c4f489590d2217bc04e80ad13c1226e0f68330815b14bc3ce80ad0b6e16cc7fa86e11ec102b629784ad1cea1e74320901d20520bc436286df0dc23fd40ce8b39148e261a04ec959135a02b404e8d3f133502763ae889b1562403403484d70a562b0c3d1809c995b0fa41f38ff4913714bc256900d113616cc6d640ad820a02b42d3889b13360e441db875d123e238c4508ab50ee61b4c53a87c9144e201c508816f06f633ec1bc489b9ab629046df859d111e137413a88090716052c676471984d63cba30ec4df1ff90c1e7318e4e813f025c04c841080b7077c348805b013e0c1c35b84d70a5604142774307860e26a44ee875d0f3a34a430e86a90e421c3c3ba8c1f1b862c7230ec79d0a5e1d7469485b70b661dc448e86c51ec10c1e3ae8cad132e1dd41d88e4f1ab625b2154c01119dd037e2798624815b135c29584ee813f016c0ef8691013e276c3ae852f095a02b44d3879d0a5e12b446b8913112a1dc457487750d8a1b4c7539029034616c460c89c50ad214e4811861d0aa502b63ae8cad132a1dd41d88e4f1ab625aa04fc05b03be1a4405689510eba17bc04f89490a5e12b447788b510e21dc436286d10da640a43ba85b12046253204fc8ef116a21c43ae87710da21b4c25d809e815b02b4487875d00b61dc436280df00ce226a06fc64100b602b406f89a50ee21b443ba83b10bde2e4c5378a7512d23774085cc9b1325037e056805b0c82243c085409d813a1ccc15c86a2815b17bc02d81df0d2214bc25682a906760d2c1a2834f01be16c42db85b30eba02b418388fe81bf14bc25680df1fb223ca056c0ad060f1e7429787710eea1b141d88ea70346306421b858d05d62162056c8c5134224642b68539155e0a8c5a487450eea05c405640df8bde19045c981f70eba14bc256877115d21dd43629029060e26845a5853902e21d14056c7d1015a1f8406f42a983be1a4429784ad00b6190415485b10b6e16cc38c810b0eba384a753c8831f69377673a8ddd1439384e0fb85ef172629bc3b88ae90eea1b141d8902313423a3c3ce82eb1b8610d473a89648e33025404c890704761d742b685391c261dc2085c75d14ea042a154c1df0d22016c38c82a90eba19040fb85ef172629bc29784ad0ee22ba43ba86c520523a9c81189a09d4f1dd41d8852f095a0c2c5e8900d12c137761c3814520291c6629784ad0e3223ca154ca750c821d74085c1f70bde2e4c5378ae9013f37543ba405b80b6077c348809f12aa042c4ee4237998a30ec15482b1046d042e2d38d2913520d2c0854d298a5e12b43ce90290dbe1b8448e86d5833a17a2256c6b7020a409a085c75d1132245c2d3849b0dfa190420084bb0216152c18584ad18762ad436a8077193337742d646d58daa289c427410b8976) (q (ReplayFast.packedGroup 6 0x20ac1cc8389065e2d3c09b8301017a02c2550c3630c8206942c6804d026a04cc2b685390176033c2a4832f0896119c61d84bf15420ec429482471cea10ba30fc75d13ca279c363877112d60d8c2bf85b113ca279c363840118760ec430f88f11f32157c470848308fe203c80248f186c616c41cc84d3071229046f683108c3f30ec0ba83b106c615fc2a588d7122606940268e2f026626047cc80ed10560e641c487d71d9213c45a045818c3e25b40ef805b0d1e330430f868d1e6627b44788dad138e1d7432087710eea1b3c3668ddd1276271c44c88db122e2d2c0b880d31636284466b85809bbb0d8c0d2858d009a35a40994dad92da0d8c3ae87710eea0ec47e383a91b5923c64f6849b0c8237744e385a9122e236c2d588990d56307c47886cf0f9a20ec80f8dfd8a3637f26eec9ed0d56226446d89170c82307c4788ddd12d923c63ae87070e0a30ec1418d1b11e137761b189ed0d56307c1c7875d0c8237142bf854b0b4e236c48b86cf1f5e1f5c2cf816302e605ac48e8ec912763c6c6ee89829e3715ec1a38df7021e1d042a386049d930b9c0d2804d026a10bc1eb8f369bd316c47da4207840e3b22550c58d06c606940268135097e031c28b85290e1601ac1678ce08c3f330402d81df1e661a34347861f0eba17bc200864116ca040c3b8877515d21b141d88de91b5a18741ad8aa11f2d37a624e88df113a246c3ae85ef20460c2a6d6c6c50b6215fc30e8aa11f2e157c470880f00812a8644f8dad1fa9187e02d849d123617bc66081df1e661a34347864116ca040c30f8aa10e99187e2f78c3b0b02187a550c49d11be227448d85ef0d8a1b443b78aa10616160480f4aa18b4e237c48d854b0afe18743eb816302e637a4550893d068e37744c24aa18afe0d8c0d2804d158e2c0c09a898501d202cc0ec8f6d13323c6c7018aa103da3ec27b6ca5109ba3f826f4c173113a246c24d82231bd224f42bd8b3b0b023496692804a9bd315fc1b181a5009a2b1c5818135130a02cc64f832303b226640f68e609983077c02d8cc113ba276c6eac49d13bd330602d81df1e661a3424d86411bd2169c2d88cc113da27947ca89a8998333044f389a7138a1b1c7c14cc18bde0c2c5c98ac30eba29bc2f787710eea330436386d3123616046ea4de99eda25b47b681df12d63db402d8de89edb016c3d081df1e661a3424d86411eda27b44f289a91df63e563ae86ab1132236c48b89c70a7215b455784bb183e3634382870d0d9e100c80f87749edb016c3d081df1e661a343208f951eda016c3d081df0d1a17bc3208a6f17261274081891b133226ac7e288b717121b4480f8efb06153ed62bf855e9f3712c42af4f9593ce269c3638f831df627127c1c75d0a7215b4557805d0ee230ec1df8cd49edb016c0ef868d0d1e134c520859f028a052c7c185290a4601ac797cdbf1f2a18ba77dc57f0abe12c42f14ded828a0322269c1e103b2134c5208fd4991b14a42f1430b893a272202dc05b13c6016c6468689137e0c2c2d389f713e216c480389cc991b016c18581df13ee256c6468c61133a278c4f586410b6227344f888e7114a248c77d8f6c991b016c18589e30b6616dc75584ad12e6356c256827307163b0c2cd814519190c2e02d89e300b625cc02d81df13d60c2c7978c61133a37b44fb89f10bde27ac34489bf163e1aa42568fb51cea01ac0d18e589bdb1e744f589f113ee239c45289230c821a444ad852f0bc637b42bf89cd1edb334453a85ef0e8a0c0c18287c1106a230c19387a6965f32c459787a69e7b119c56d4f2f80b625cc18583991e5d37b62b4857b2015230e22885430e8a0c1418187a68617016c461830b1bda0a7c7394ded9b7e29044358ded1165230e797830b83be016c4f589af133a3724358839118c227c42f789f7114a248c3e087c513c61f943fb830b0d2226fc1118c0503a6000c18181b306ee0df41da813a861720d44d785ef11ce2294320868912b6230c4c4830b139a33442b687bf14be0c1418184cb0f4e114423a84409e5f016c5208dbf10d609d45fb838b0302051444188b29d2f09b41c54e7185721cca6f2c2eb0dc2370a6eecdb50abd350600a8d88991b220c3708c8c99c30d8c0f0825690530d6c40788e1001d16063588607050e307a0accd4112bd042e04d8095120e11c4254405b82b2077c02d810b13de27a44b8858113361d743ba8d3f076226b441489e08b03190434489bd0eba17bc574845314aa181414486a90eba247c47188a10ee21dd436286d3076237546ee8f9b1359042e0ef874d0b0231840ac81df00b63384085877507623ef441489dc99c31dd41d88f6313b620a625685de8217160463081590c8217bc4148ae919c229bc5c9890f0eea17bc58f86b102153386414858118c2056402d86890c8212b457487710eea1b4c1d885df0bde15dc2298c05004a2c7c6ba8b930d62326c43e88c111f637544c548298b0231840ac805b0d1226344da84ad1a7e1dd44cf83b10bbf0bcc1b1879d1cea10c2256c52d095916063ae805b013a05643b887750d8a0ec4797900c82b305644b881590b4e27842ef8159105227842d38ce1037e04142c04ce182b220a44f0805b0b4e266c6df8fb5135a37944478cbf0d8a2e222efc71d0e3e177c441409d8d7202722c0c70f00d61604801888e9883032418848b78d62) (ReplayFast.packedGroup 6 0x262c675898f170615b452f84511c1225d476883f11c29211e058868d005e15fc24a8b531eb22d0425883f10b3e179465e81a112411076058841d0d8a1e94200864113ba264c3af89df13b635642f78a6f0d562acc5c9861f1705202600880131b522142394c36303b20c4220ec0b1188e107238fcf1506da261220ec68f005e190420e878a83af02141d381d70392091c80d442185da10ba20ec7a507c60f94210841d002a004448e89050026214401d801d0bde3ce477b471587c612545a04177933237244d540b1816205dc4f7802f10f619fc2e285b51e32272c2d38b59137906fe7d389ee82ef00bc0bb81bf0b92172c2da88091a8106fe0588177005e38dc33f86810c821b7435a8d4b1ec21a843c88275037e0dec7f98e8f0022247463688130062217c423881108e207e41a28539065e2c640b98dff0c561d042fb8d99184a13fc3e8437b948202120dfca2d099105de017887b0b6a02c433f85cb0b9205dc36e86b5037e0dec3508f771dde35bc7c8827682ef00bc43d80b10cfe1a0438e87950e2a1df42da85c5140a172c2e485a70d421a7c7bb82632012137c456801104d21c7c7ee87291da631947d5897e829f167c2f4817702aa053a43dc02f1c6a02c4017874b0b0920264048883028a28da058c02f15b202c44f040e387221d7c6e480e306ed042e48b810b1205219e1438def0a86230a42dc62906321d1238fc997131e26347898b188a630fc43c144958b8a06140c085a516a63f9222fc1a30bd110661f6889f010d0dee54485c90a6106fe03380691fb906b626f845e816302c43a641058022216a058c02f0dba2be4082871d0e42220c35c86b7188227f405881bf074a06b43448363108610c40ad83e3062207643c088e90b4e004400a837a835b06b436e81bf083202040f388670d4e137400983e31e9d10661d281bf10f61e0c4748a5907620f8c0088cef1c2a24746838c6c84a728e44ba41ad87b64032058c02f15f21b74082871d188227f435b86b911061c7c35480b10d12164c5ce8cd5071e06b400d81d9092a3d6c3c187810b9624247d841ad98ce31044e187830f02381c2d385cb1696033c12981ad08320582129c36704a604c2633c0c5191a3dba129c25306212e7634486dd028a40347618a3704ea0fbc620878111d2169c7ae801106f73a3c48e8b5910bd02c6320802f15f21b74082871d18821adc35c88830e3e1aa434880b106f6006c2318cd5071e2e74027859519812e760638c67173933563b5875f13252e76188833b06ae1e0c4c983b11b922e744d44c678396264c4ed8dc914a626a21bdcc4106f6013c2ca8c6708c6330625f8a1f09310dee1bd8c6789be1a9c7038782988317143c0437b818e22b40a180b90b3e033c07485a71696270a058c883074202c20dfc3e50b961e1a082caf9005e1b746208cc100ce01940df86a1020a1a24309837b0e5322b40628fa9115a167c05c85a70b8a319a082c02f0dba1a846208cc100ca06fc033810515f233541bd804f0d220194703872899ab3304032802f0dba1a8462081bf00ce2be466a837b9166172c1bd4cd5818e019413b8fa9010e167c2d385c5017227f4633c0cf1692270a609c7430a9d1ca60178e350f062fc46338729182533066208af9005e3f7436e8cbf0f221a7c7c484df115a384c00885cb0b3d310657c802f0dba31040338065028a40347618a3707de1a7c13a8f43191b137c4564c41805e1b747ee826d1e0d30de074803c9827165425f4b9d92ee262c6838948964b1df472d85a495f300bc56cc6dd15b128963658083054e1c1a431c26d10c628944354a4582ce063a478c34107762912431c26d15f1134e16081c70441077e0a6808881af09cc1c540b1828a30dc5ce405b8b1a0d9c06381a1187100be05889e3016225cc05884d3139a077c4f589f100b627d455981cb0c822ddc35585ef11ce22944918f330d1a1a3c017840106c6035c4a0861f0e7631841cc83111f5e218c2d385b718ba3aac4c483d71d11218e5208e7300ca032206bc3630802072c47388a5124606942c6804d026a04cc06180cf0c3e2d2c63085a7073236fc2f2886b0a46167c5fb8f2d02963aaa017c0b109a627340ef89eb13e2016c4fa8ab3039617bc5b286ab11ce22944918f330d1a126c34782230c8226bc3d08dc9133a33442b68a5f005e25041a688f11692154c06b80d3164a01740e78862964b1f0451387cd107a1b2c550c51b0e0923c624d85a711e22c940c58f4491e31f045138af30f7616bc0258b3a805f0d9c2c6804d11e2169c5a48553019e119c017813291e316341b38c8d1ab60c4406180c700d63ebc2f3819b1e5d230e3b58745072a1f140da87f703a5134e05884d312e516061d88c1289a7077c02d868d0afe16c405889eb13e227d455985ef0c822ddc35588e7114a248c34784d30802160430f8c6111e20f641eb8bdb1d55187e3b582871bde230c3e045818b6206942bf8f9b0bc9134e0ef805b0d1a16c43d08efa8163077c26980b113b5134e02d80b113be12744ee40b180b6077c2c089e713ca1b1c3ae87710b02077c4b5858103be016c347868d1e66330430f89c513ca279c3638641154227944f38f33138a24e42d585a90b4e02c426989951aae2bec66a44d386c60e646d584d314823102058c5390d8e30ec1d88913112a26047cc80d917f6)))) (q (q (ReplayFast.packedGroup 6 0x30fe1f38c3e959f03bc5674e1389da1192706c03d007e0cd2524c0c301ca02e21bdc41900263ca41bd4a0f94921b0a435ca0f10d52ebe4828b41175e31b2592cb250d4d1d6e23a875a9c130b543834a3787de0dea20cc419029a28da1bdc14b16f2022c2e5837b1bdb137c72b44198dea09cc20c84df0d4d379602f847a9bbb1dd43b883b10d8a227a6eac439057a10ca185c30b1389371e06e8fa0895b0bac3708c7d087239d42568c229b87220c7924dc19efe269a1d3c785074e1e026d6c26104ba0aec1104dab819a27826d4cdc9134936761f18d9c9b3325045a3898890bf004400a801310bd363635a8ccc9b1316340cd85e6988716342978c429a971d841b64b878ca22e1a124ce890491341e2be8e869717199c5c54cfd874236aa677c31f01ba036c785470185161c023a9cc0b0ea5338604d8d8c99ab15f467e4a238ebe288a61ac099186909261b38248820f16a40834c5b9816316a30ac3530c291c7e43e871e85c702641714cc7804a37025d0c48d174128261eb8a08998305fc79a462f802a18ba3abc69b0ead17762ee8dc2991b07e4716400984ea00223c6c6450205195632a878c901300544044c7d8bba37920ebc5b703ad07de32481f694b329646484c7581124012563c357158d31ae32b8ef691a717142ce42198432234a20cc6f5083107ae2e081ea98cf0bb46704ae78b0e2b9a593c219164d313e1ba8c6a98831db4630477f8efe3ab20fdca270f8228440fd87a696fb0dac5be4bb1812e026420941fb8d9607ec3134b9d8d96113c3134b938d9228425b2c3f31c2904ee3f2813a966b150459a4a1b8d8e286a5acc51b0e1507167ce81c496670bf419f8b3295f3276c4ee8dd513c5032605a8157019107160e286a495c32d040088f1695b325bc4b9849d12d529be1638220945b279c36389ea944b02347c54a0580263cea461c501111f138c299484788a626fa3d9c2db17d11c564ce8fd313311a4e3a48972820b0334082468f838600fa30ec539129918567528f6a8b0b16142af4611899e16721d3c6f3074d12562f786250c4e11dc0ff87ce829314b473a4105820a3fdc308802f020a125437986f51fea27a4058868f133627cc3af86ab1b7e167c2ce8149027e135c34b888f00d60bb45f6901a8c2304144d689e90162266c61589f2892b04144f480b113e61aac4cd802f0f16287c2cf81811b923fd41f189ac874f0f8c1f28ff485f71efc4d0425187e21e2a10fc40b081a0a940b287b2829f1e5c5824105820a0944058802f029e311c30786150e96125437a8cf7043e07ac17d83a70542125e34e859c83d71e5c63a41d796561a5c0f5414f805e125437a82510c1e094c3a58683016204143088cf7043e01a4299861d092e232c349869d0b3e053c0a4879703ad1a4e2d28f751f091876264858580fe1672264cda50acd125601782510e9616143c542538de6313a10fcd830b3907ae09f85a0820b07ac1288611016200bc37986f5020a1a0c30a8c7d04a636fc24c83ab0dea1bcc6a08495043e16742cf869d0292281224ac3f31782331a1d5c5951cd5094e30e8b53168205fc07980f7007a169410f869d03910416128861103d600bc37986f501621a4c129849711961d2c30786410a6e1b140828965136a27742ce859f1b8e11c434e813f029218ac035808503da3e32129c02f099212546df84931fce3f2a0f5c2510e2a1a0c01780b10756094c3a587810f1607ac3d2425389ba1a9c1318bb104a6264c4bf85a105fa04dc1bf42538e7a1d7c4cb89472002094a38ac2510c2202c401788470e2a125c465860f0e961e043c58ccd0f4a0f94082c01302091c5601787810e2a1e92423c4dd0c1e1a7a38fc8fb1bdd1c565f88715092a0f8c5a984c88c3f137446343ab9cfe1e2a128c02f01621a3412888470d1e2894379871f0936088c32088c307561bd4516819d1e890eae30f83aa945b385448e801500263a3c0088c6d0ebe214417e853915c1230e582878505963b2c1f988c28e3f1c7c3c24a2584a21e040174a0583920212474c4dd119d211e12880b10d1a126c3478223005e19043c2878105961c7c379884711d20f946a048e98c3e2772423cecb0ef70fcc6c4471f859612545a98e211681107617e8e0c84a300bc20e8797016209441d5c9ed13ca26a4615899684a300bc20e8797188e02c4346868f0e3e1dec12842499f8203ac12442518dea1b1424d82230eda19041d5861f04a2225448989e7132a271457d85390ada015c6df88491186058c12480cf16961bde02f85ae84a31bd436286410bde020c5b2862503da119c46588c30662092437b8251007a072434e8fb887571904788857f0c3a2d4c7ac88c301ee119c56e887a852321dc14883aa8c3f21ec423861e90f7225448989e7132a269c2c589808c3f17bc5378b930c3d211e39c873b0e7a1d7c5c9899510fa266447d898b19d6263c4ba8a25170615b452f834108a238241dd87b71082146c38682db0ea51c7e017841d0f2e311c058868f044619043c588470e3d219e0bd818502651c7e3c5887b0e3e225448989e7132a269c2c589811b7e3b441f888c28e3f17bc5378b931b7e280446183f10c3f219c38f86ab15662e0c6e488ff0c3d219e2f7899911f633ac559876b10ce2e0a461ce15123220246e4487b87621ce439d873d0ebe2e4c4ca887d11f6) (q (ReplayFast.packedGroup 6 0x545a08011123a24646368813102200c400e804114da3a3c18c87630c9614e42b683190e72297c39e83411bbe40141d883bb1a1e1f34362883b0e0a08d428d50058eb20c7c06e87ce9a1f07ec2da878a863334cc18c416582ca343a1e2c621078a0c920a7c1fb0b6a053c2e58918a0073a3c0f589a08633192c1a083189fef0fac3c24f5992920d3c4974f518e96260279cce1512be24b47ca8974978f37145e3870498c722ec5da8fec863315b429c87c511e2387c3a0847506312ed60b985ae970b33845d64aa3831e1042541c55715060c8a50fc2dd03ea343c2084a019ea22af217cc9991f4a07ec2da899913560be44c248f18a7215b43df85f50bee3b2c03c88f08b97172c5da46eb8dd614c2264cc471f4d0eb6223849083f703340fd436d8cd218d20fdca1f154607ea128c57b126d07ee0fd83ad04a22dd4631836d07ca2e145f886c513fe280423384c89403277431285ef13b50db60fd83ad04a22dd4500836c98c70eb412881fb16ea28046004b7580223ce20fdc9e1075a311c0fd8aa38e9625a2514ca47128d1dee57d87c087870bf45fd875b166a318c3d381ff0786036c192429f8e962dca0fdcf5904a20eb414f8fa70ef60f845c2878b0d8a270c4ff89fd13ba23343ad89930a722a8c4878a2913b635044ef85ef02c62bec3a28a5f060a07ea3bdc3ad04a20a7c1b68dbf0ef50db63c58b750f090a7e4e1829f1eb20db25c2c79517090a7e7ac8251075a300437689110f020ec41f28dbf0f4a3fdc31b89a503da264c14f897e9fef1bb433986750e3a12443508e3d1fbb071c10d4fa798021bb41f98910975f0c4c1f58e411bda2eba7acca1f1eb20fbc1288d409eb30eb46f682511c823502592cc010dda0fbc3c0891109ba3d6430f8b249f2f2df40e182209d971f143e087af18c6036c6bf4e0d87e63b2c0088e0c9f2b0fcc6b54f918e9625b279dc81d08153c9e6ac8aa3103a1c1a78fc3f31e3e3b2c79d4edf84223b7a6b5c0eb1f4d33e61818b2e98c71f343d380db00bd233601c8035065e233250bc65b13e63f744f3465b8cb635ac4ac42b7856e27cc4f3865d13750ade15b8f9513791e264de845313d112be50b89da84a303341d684190dea318c3c4825113862fc43c08f97020a0af4045808f132636a435488b31e4e1cc47c88cf9095e02dc2cf42f985fa0be27cbcfe70e3a333217cc39105f13e466df8086856f195c7cb4251875a094463186eb0d6a33343c54251856e0eb420c8c630dd609441b6c9dd0a720db269ac341134d0db6514899313b625fc2f7836c98c70eb437a8f908df30a1c30343198aae0c6431442b78a960eb437c8d35058e022c0478fe7056e318a503c341140d3f9617e80e29db331c476c45c98dea09421d6c5cb0b920eb46a04ed799ee2a0415445c5806a2eca1d6c0cd0759107633c8c84875b17144e183ad083a36ac2d38b4b019e2b8c4b4441d8b8a270c20c85c5083a36ac4fe82a30b4e2774448890f145225fc4c982fd1b8f14e43a285f71a32371c5a5441d883a2782766c6ab1ca510762e2841d13852d6e4e2874b12c910762e289fd0dea169c20e8b5b1a19107629c85c513fa1bd42e585c90b4e34645a58467019e38f416086a709be166c445897f12d22d1c76b8936875b26942e289c30b4e171420c89fd075a36ac20e89931696033c7f283f11b921aa47668e3906713fce4ca8ff18e96257a20ec9c3134a264c4ee8ff1007211dc23a8aa3121e10744bf43ad8b8a27f41d68ff308ce17142d38ff09fe71bd42e585c90b8a2bf46378c62875b17144fe85a70f4a2d441638e3d08ce3fc214fc3411571057621884371cc639d414f815d07593e6e7cd89b90cba27927f8cd1913853c1e1678f068c7b19ec31e4fe78116023c7a78c00816319cc0584fe587e2084c19c4fe187b60c1a7eec65f12ad3f5635589569f233e443c54fd3940625c2766c3f11d9929a653489289f970dac62c4fc1851a10ba7ddc48108913ed64b7865712d53eae1f186f50f0d3ea651b8ff49ee736fc2ce859f09ae04fc4418f729f4f0d5c1994fa185de07841304f9b8c8a19444db4f9985de098414e873098c71bb463184df092238f448482c116a21c743504c639efe318c1618b509f2f198c4db4f958cb227a237cc6f91a6a3e463c083e30f492e5e0cc8b969297197432f894a9f17083c76f4f89890212f2732c3f11cc90a561088294990b1bc46424f83974e2f627c0cf2d088e3cd26d8c98f1e2625d46d8892c9eff1bc43534f7593322ae44c24b0f961e004a7b6c50f0a2618d27b5c2bf057618da7b0c2c1058a18da7aec26d0d721a827acc4dd0dde2942284c50d0a122cfa7a7cf351212293431b4f45807e010431d4f39802a004c72b4f358c762dc431a4f2f8dde2452796c50d0a1218d2794c6370a2218ea78dc3071e2f01a47394ef19de2220c3514f1193ea19344f54f0b934225dc6d9892e9e0f098c1664efb932a265c4ce849d13313bde0d181609ddf09b459586a49da714e44bd430b8616271a764c93b127a127449c4dc19b8226a2761ce3f08193ab64c48f81130537b66f6814b14822de40424ded811602346f64e8793ea1aac4f54ad995b225b273fc06700ca1b0a735c89511ae244c3e74e57808200f42b34e37841a097a71ac0f7168138be174825e9c5b131426184e90a69388618f8c9f1f75) (ReplayFast.packedGroup 6 0x53c0e087810f0a367480181eb0d8a0ec46df85390ada38540088013123a31b43af8813102200c432582fd0e8a17d42fb8afb0ef61fec1e187a700ee04e41328a22829f30340a7423583f616d455e8a0116ea06140c0827a83ff077c20081fb0b6a2dfc0e08c0d0b9608d43c28013123a3a3c0ff85390e820c0c706833b05bd09ee5608a6d0b4a15fc03f41df8dfa07ec2da8419175e0dec78b8fe081c707ec3c9879701c603cc0ef899904a626aa0efc0e309ba03cc0fd88d309e21e5c3b681df1342262c47f88810ada09ec4d4877b15e6318c4cf85231eb6119c1978bb51a3109ee04780f3011a07ec2da8e4109920fd20efc0e303be094e1298dc883bf038c07981df12bd094e354825283bf1d2c0fd85b50c221bcc3c988e881e7137437981fb0b6a294473985a51fbe077a071c1fb0f2e1e4c2da80e301e60a942e4827b053e27244cc891b11be27b44d58f1f0ada0e443c586c5055a12dc20a874112de1d2c4ff8627089e0a9a25bc34d12de35ac49e44158ebe1efc2f789e7078b1d2c4b742ad802a281214fc0e304f607ec2da85c901e60a943cb82ad1342262c47f88c5110226a448c875f0c963b44362877b0eb60a7c3a08cf8853f14e43af87450bde0a7a13dc1fb0b6a1724152827b01ee2dd2156c1fb0b6a038c2e480f3046a0ab432581ff0e821d0c18182df06760d2c1da8ed107e61b145918330876b2d044828ed685bf23341c8875f0626372457d86ab16b62ec43258b9d0ada2a1452f87c50f921f043ff88070f9a0ed438041ff919a07ec2da85c90eda0b7c1a681ff1d1e25947ca893283ff0e443af85390e8a17bc0ff831592260be63a588f285bf23341c8876d1b922ec43558b5b03ff2bec3af85390ada2a140ff877a855b07ec2da82a51b921aac7c889e4854f07ec76886c507e6058c29c876d14be189c20a81ed06de2d2a11ac5c9054a0c4c43e88c111f6263c78989971c2a15b432582a702c63b44362805d05be0ab43a08a5f046a289c40e883d16b10b7e1a68f38855b192c2b6875b00ba38540b188fb118221f4156873914be3c9c3b28f3a855b15b470a816311f6230443e876d0e8a1f042fb8af30f4e0ab402f85af16910ab60698f38854f23ec43e876d07621e2c36286f51c2a058c325805d0f82289c4018af3107a0f4c03d82d518c62d62152cc0107e23e9a079c1fb0b6a10645d740e383f61e5c3c9837b01c603cc4cc875f05f104165a688f081e707ec3c9879706f616d40e0827b0b3a137c079897712ea0a945a086f51b921aa42cf8f77016e22ba079c1fb0b6a1e4c3cb837b020a070413d859d09be033c079898b13520bf41528b410dea2fc41d88909057a3d544a4831f0676280c737825f04b203a40ec803a854b07ec2da8da4853f0b7c4b040f383f616d43c9879706f6070413d80cf06821c240fd87930f2e0dec2da81c104f6033c1a0887d11f6265c32580f305fe319414f83230eb207e474c8ab30e9621ea14fc74107620c5459b8bf081e70d040fd85b50b3a137c067831f06420ec40f681f917e2251c37a869d1c2a360c0798f8d1cad09ee0fd85b5158229b42bf8dbf092507063b681c112f625dc4ba8983117a21e447b8ed30ada1d7c1c88dc915f61dec355898103fe1d2c63241ff95e61fec3f287450bea17dc3d382ad02da33a409c86f6838307044d0898b11fe231444089a90a7215b43af82fd0e8a2bec3bd85f50bee1e9c06d832f144e017c1e241c183821cf417e887d118223ec4c78319132d07061a081c10ebe0e441d98afb177a2cc41bb8379037202ac10f41c186821db443e88c111f6263c7898997063215b4325873914be070418e831f19de07fc06e8475082a34620e0c9970c963c4c4c7856d11f621f446083190e72297c3b683b107760ee420a8b4b06362ffc31340e383f61e4c3cb837b0b6a300437683b101c626644c28fe51355038e0fd87930f2e0dec2da8c0107621bb415282a703f61e4c3cb837b0b6a30046a180e3131623fc440899f05fa1dec57d87fb03821aac14f89a68383262c3af81fb0b6a30041d8879b0b3e04dc6cf837f0546099413d81c1180a0b7a071c1fb0b6a350c3c980e30e820bf4632898d0e9633ac58f899481c707ec2da8c0107621bb407181fb0b6a350c1a08c0107621e5c43e88c111f6263418f8759019e2b042c1892d0b3e03446cf895f199a1d2c35489951a062c7a152c1fb0f261e5c1bd85b518020ec437682a5054f25dc4ba80e31b9231943558f50854b07ec3cb879306f616d460083b11b7e1bb430d876d143e26844c58a370676280c73784b7068a0a9c15286ab05bf1d2c4d342a7980219043318fe71e9e267c5c0817b0b1a3162152c56d0a720bf43af888111fe1dec57d87e5109a289c4058b250e0e0b7c15382a51505343e0b6837e964b0bf45d486d9055e0acc541c37f02da0c9251bc9a10ada14e417e875f1102231447f82fb0ef62ae454181ed01b6399c6de89a6943f07ec2da8c0107621bb41a08a1f0e7a1d0c17e830105fe319443e88c111f6263c2b68d3315061f043e280d90f4e1f6c05f854908a21d2c4ca4a1f83f616d460083b10dda287c071898e943f0d040fd85b5180236fc1d886ed0a7215b4541831d147603740f680e31a9e027c71e8e6719d618dc23384910c82154c33d8dc5143e251a1bdc1fb0b6a1064592837b146e))) (q (ReplayFast.packedGroup 6 0x39a103c36b009a3e84103806a86f701341b5811d01ce1634092874b067e273c2c6858701ca1644026802f040e0a9e76c859c840f0dac02682f30a562a442608457007d039e05b836b009a04c458182a71f96030c0cc80e7040e04741bd842d08fa273c066802f089d11f62168207016e3f2c0cc804d06d619ec3a584b5002a2f4a227cd93098638b42748fa100d510b605b804d06d604c406180e71f960664103811d16060104223859d139d0dee2b2847f1c99081e07382a7040e0dec176861100d50dee1bd80b7009a0dac09880cd005e030c153825f16fa070c01f81e108fa3bb4035437b854e013433d8485098a1484035824983c20bb45be4207816e013458189ce81cf02dc0268b0301ce322c33d842c81cf02dc7e58199009a0dac09880c31606039408e900f009a02dc7e581991606039a08ec1d9040e004a073c56301cb174407185d2816f047412480ed01d20394073868b005e02dc153815101de0dac026837b089e0b9c163825718ce0764035803d08ae13547fe444f96820ffc2418399071609b413a806b007a115c62a437b87c62f745a042a786d6031c0cf8c38823b092407680e9016e0dac02682a706f611fc25f8eeb016e0dac08e8c39033e0cfa08ec36b018e045c08e437b807a07641038b41090612fc2828bda854f092407680ef01d20394073868b005e1a243418641016e0dac02682a7022e067c1bd8b41067e115c01e81d9040d0dee225808f06f6006c22b82210787319c035437b807a1ca41cc8bdd17b62ddc70e85a71f6d0a9e12480e70d0603940768689016e0dac0268c39018e047422b80b303b2081c5a08e8b15f216e4090424981ca039c345802f0d121a0c05b836b06f603ac1e180bb018e045c2278499092a112c1248f3305be15b415344998a4614a45a083dd0239125602680b701ce0dec227868b0d121a0c07280cf097e119c18182498ea20f842df8248889f0394073842d8d16105601789ce87870394073868b005e02dc1b583c318710dee07280e70d1600bc05b836b009a0dec5ab83c3834a273a017c0e3005d0dee07380e5016e0dac026808d033230e4063837b0962126422381870bca0f0a1bdc0bb030a04740c3868b0d061a24090837b097e31c41e1cfb9139d0dee22583a91f7227f4153c54904f714e44e041218a521792073c0e5016e0134073808d01da1d2c090801b17a9048607380b706d6066461c804d01ca03ac1878dac81cf039405b836b009a048461c837b0e96069413d8b410906322c23e8511054e005c073822104be0bcc216841f0f0e2be213dc0b706f603941b5804d05ce2df412f81d9041a09ec074847f0aba395a090c0e5016e0dac02680c3018e045c0f180b30242130c23e847f168203fc1738e3683c7006c0ec874b15da004c153848317a5048605984571cea01ac17683c281cb02dc1b5804d0cf612d40728b41090a0dec26280c30a0e2b5456680fe81cb19ec1b5804d1dd202dc07281850332021461c8481018e131426184e9023b39d4210806a816f0dac02681e30cf63ba405b808d089e125473a40b7809a0dac0f1867b096a105408e81210b0e16342c88b41090a02dc73a84b708320c4225bce750cf612d45a084850e962c4c07f801908c610e426085250f3d02de0f1867b009a02dc20b44b5841e0b9c12f449581ca02142408eec889f04740f1867b06d60134774812106220e9c5a080e5030a02142178481083308fc31d4417890a148426040b783c61d2c33d836b009a3ba42c68457007a02dc1d485a3139d10560f1867b023a0dac20a831116fa105c2138b50882b078c33d836b009a3ba420c82e7047e105220cc67b04be083c20c83e5030e300220cce811229105631c8b4101ca31fc04243f5896a01ac268851483c7078c071830b8b1a273a0f1c74b0b1a2be4090836b009a0bcc3448a9116fa070c1e18e7503b2078c2c683f5007a115c57c804d0d1214ac18584c087eb078c2c6836b009a039c57c86890a560c2c0ec81e309820ea427683f505e61cc412f82c904410fd65b589ce87870e9c12f842f065a08821d3c08f01160b9c12f8909085d0dee1b5804d18721314261819f09d20cfe73a8ee300d50c2e1b5804d061603a4241847f01da00f45778b4086170dac026830b04be2df40e1827b1782039c1068b4108fa0a9a13dc221011e022c13d430b88ce033c3a482f30e960c0e799832f05bf0c2c4e642a7807a03fc152c1d90412097214fc3a904a509ee24c801901fd094e2768e16846b06141ff41ff81ca066460441fb81d23b0431f41df8ac203b45ba413982d2059c18f41058ada2682079c84713d5038e06680e3020a03cc4cd81fb0de616d43c0879704a626b2082c0e3020a07ec2da8b7f046a272c1d387810f0a26b437a86dd1fea0fcc4c3813912e1041607181fb020a266c3cb879312e21d2c4d683910ebe2fac4f9414f867e24fa09cc16313e61b143a589e913fe1ecc4f7891f11c622844f489ff0929041607184191f51038e0fd85b501c62a94071813903f616d40828a8903f616d47d581eb055904160718139020a07ec2da8c0d0b961e0436e82ac820b07ec2da8b7f029e08d4544810483831ae446c872e820b246c46f889d135627244f68999130a3e943af82fd068204120a7c1fb0b6a10645d78a8906f504e607181fb0b6a2dfc0ef823503fe) (q (ReplayFast.packedGroup 6 0x2aa2018caa7001d0076229893080231ddc36389d4801f028c009801500222d04482800f0a3e0592007ccf70e9600ec362800f055200c448e890500260054008804106b218ec32086db003a212c1ba8813102220246f78c1e86b300540098011106e05941d883c709f5059600a801100261d74018891d00821dcc362888a807700c4488891c806300540098011168224141ac88af14ca00ec755875d019a3fd400782a902ca24641a5803b1d56005400880130ee61b4c55a87751026204401883691d1e16ac50882d7144d0da601d837f1d550d660668ff5001e0aa40b289190696194c01d8eab002600540088041102620440188b4103f20ef472e83231bae1cf43a083010fbe0ed43b986290b4e15440b986d31d1e28442b287ab08d6217c2bf8d4082cb00ec755800f055203347fa8015002600440b2883719ee1854156c3451a1105960098015002203347fa800f0552194c01d8eab0eba204c4088031055a30ec3ba8ab50da6189c1a281f91eaa0c8c0b2874106020bfc42d8173169e1f5a156c013002a00445a0890506b200ec755875d019a3fd41b486190ee21b4c00980150022204c40882ad16960c5c6e342ad80763aac3ae86190ee200540098011100a0ab43628e8f1eba208c45685b11ce518660098015002203347fa800f0552194c01d8eab0eba204c40880310ede05d430c862703f201241da87d68c4f00540098011168224141ac461980763aac1d88013002a004420083cd09f722bc63a8cf686b30d6445744c187622a621dacae90da213ec315435987aa0ce20b2c7430e7e194c523876f1ea902765498968809307e41a286530c4e1d04190831d02e217d43158d27170e036406d8b4f0f4e01243f1400f8146003c48c8015002600445a089050a3e004c00a801118761304007876d044602741da83fc813b03347fa800f123230ec1ac891d0da61d7455a877506d20054009801110262044018861918da0d0404e883705fa0e446fb840d06f21f5c3a88164813b0054009801119ee1d743ba85a7013a39cc4114751947603643a1830105fe2d3c2ab46199682241419b835519ed147e1d883bd1fd5003e0078d4086ff1dd42d38b7484fb0dfc492827d04c9130628f801c86b3004c00a8011008224141ac400f801e3a3c6e98b7484b714bc34484c4801f003c051ceab0077038c486400f802a004c008803b120a028c00782f30ea20334051802f1219028e12d885f06d2004c00a801100822d04482863b1d6e19d43378c6d003a041c3ae8bcd0145096e00980150022010401d890504b621bc007425b85e61e74297868904b6130439b86190f35003e48e80150026004400e875d0d8e00540098011100a1dcc2d383b11046003c6368c5f0ec91ec6179868917c11e6e27684628ecb3c6c41b40a3968200540098011014622bc5658cf686b319d41ac40a3819a3fd400a80130022214432e875d10262044018801d101220ac3b580a319851d4612f836319ed15be2d389f886d31d442b48013002a004401d87651d1e15bc42c83690e922b821b4c7510eca3a3c2b7885906d233da3b2c0150ad2004400988968ea3004c00880150ad2225c7a08ff48e0314bc25f46158c2a22ba37bc57f1575078e2c3804d06ce03b407481e300811a3e07680e9161e00f22aec55d030e3cd2345c55f1eda3cd40c385628c732b9466e80ed1d3918be6dd848d042219bc7948edf1ac23d141fc8d531c6918460d6886a8ba7242c07189228ba326242e5c0e312f9172657e86db1bd61a7a2dac3b1071116466088b688a43210471144e98a72270a264ccd101c609ea25bc6a9183d12d66d18976896314e46a5449987160e1c0c08e0a892b333c6278f7c88fb2ae47a9832288df23944e0444f92fa0ef44d1442d9ed62c220c9c0eb0326031c09544178b76178a20ac1f908de1b2431543af841a0eba1bdc999132a2b7c4cb42a795fe3df43b9429f91962d9c7ef4249994e0cd419985bd0b722422103c18701c907fe3db88330a722d242a98bb3000a11ea08ecad51b760f7c52640e78902116426040b786d6013405b844f023a19ec25a8ee9049201ac07382f31de62df40ff8905033204ac061820709021a3a0ffc52b082e1b94276873081cf013408e867b06d612d407380c303fe300c00840e7889e0924035811d06d6013433d8ee901ce1634153829f090222b2153c45711590a7e08e836b009a19ec77480e70b1a22b4073804d023a19ec2c6874b1db23eea124c11d0cf60922092c08314a61b14590411d81ce16342c8836b023a119c3a5830b05e62a440f689e1024a070e4ed864513b904964ed8adb13b904763a580e7053e0494061844f085a0474047858d0b2202dc1b5804d082a0dec12f82a716fa070c571830d040e1e7c59c429f889e10b408e808f01ce16342c880b706d601343a5833f082a0dec034852104be0a9c5be84c11cee070c14f444f816e0dac063819f181110b63a580b7009a0dac0cc812b0116039c2c68591082a0dec5be82a7061a0f7c5cb437b85e60c2e4e780e315f10a9e1b5804d1f2e097a08ec0e70b0e16342c8836b009a047406180110e960cfc173841501ca097c5b882a70a561cc427684c0854f0a9c4e7411d809a0dac08e80e70b220dec18580e3005e081c21689050f6218ba216c0b7009a0dac09582e7074e0c345be430b8616) (ReplayFast.packedGroup 6 0x3bc1244a019c32038c4ea49e187b610ca127c48d049d247675183df0c7609541968e8c92330e94217491192c20ef44b9490d891a18d2485c3ef001d2416764894091e31abc6dc453f8b9a14fa472c20b14b9234e1618d0d075a3dfa078c453137102e605c8084807b03c401e48cb834a1e7421c421991f203bc5e082188dd71bac2df43e385d60f8c21b428d885e231c1468386918f39e419848af85d63bd22dfcb0503d616fa456c1a50b1a17b2450c5f70e8a06ec31445bf8b7e003a062c0c5010917062df85c0912f144c07242f7886610e415e82f68b831704007488b8a1e061c007486f842219d47c1486b86c23b1242fc19713e1216e36f86e1001d190e6c18d1081bf190c36480df0e0921662f785f3040520de3ac8a2690471a8428686a489cf1bbc62944e18d421a9c27384e090270d6c56b46f387ce288234cc3d91bd91a2e046808f07f519e66d38e990c1118ce4dd89b7093a26e2316c38b070e06041fe45cf8b9e003a2e4c6f3001d15e64b188bb12c915766df8a410109156e13a838a88bf25fc20ec9f9132510663ce845e87cb085463c8636865f1234187c55f0b72093e2b1855d0abd09362bd893c81f309447a6824d0ad2158c2af81870b6216e4127800f01f21bc4686425184a22782127c24b065e19ec7a68569049a158c07a855f030e0c3c127801707ca33d474f86a087cb003c10d8684865f15a4126868b1e990c3e3398254849f3d342b4824d0ac6157c0c3824b049e013c12a866d061e13b45f9430f8032061c23184bf0a0a3a7c6a84277853a079a12acf6d1e69093e00b8f4d0ad209342b1855f030e3a7c31a863f0cf6083c0058bce849b3d34243824b9d7e24fc2bc89bc848f1c1c70289f4824717244e840e9807e0e641c786a9024603a2093cc0b1129048e35480e318c21daa074c399071e23743b5403f90462cac05b836301d202ec061803f024e02143a4820b03b20724149869b04ea1a6431b86c31ede13ac123848f1cd2048c2c189ce824703b40cc85610266062412a8122848f1244287832f0ad23fec78c412781d20c3c0934245830e2d5a093c03f0916111c074882316560d8c12286c50dda1bc43168633001e097412c8199024e0bb436184eb1a22091c2d385e5139d091e70e877113b109161b1803f0916021c223848d003603a405d8823165602dc12286370d4e231c428812305ce09540078277033234441c4827b048d091601f848b041e003c0cc8087088e123400d80e90176208c59580b706c61a9c463885110c23444217838904f60914123cf01026615a4127403f81d2030c05b88231656384c12386ef0c7e082c5f3803e848f03a406180bb016e208c5958e1306c6093431a863f0cf2083c1058247049600fc409800f10ce232c0cc83e50ad210e43cf8583065f09ec127c54917762742126c0e9016e208c5958e130d2e1a64061830f0892021410581c882a7093c20c40e986c60c44074819902a6217c0fdc6ef0de2003a0a9c0e9033206941b18823067e139c389872902a6023c245850f010a3c744e741538e520d8c007885b0de20b9c107841d1efe09cc218879f01c630040a980e51d8207ec05c40e986c6208c19f84e706222cac38980b71c2603a4173824f047e093431d8f29025604d4233800f019e3ee42ad832f1852273a074c36306221ca421788370e92216442d808f0dde1a9c7038e5b1e8602e406780e910be119c197c32f13ad217e31a82430c7d0cbe19789c090b721447bf800e90b30604524483786c610bc1d88729010a112424588510d4e1b1452683d91e421bb4630883690a3381c161884787b2003a41bc77313b1208e0338065074a031c77c86c2824710bc09182569027083c1238b97001d20464a08347131120264c283471279200e2b38561090e16623f1cc8f0ee1172632b89d4811319d41798258810f3a9474a4085810a0224043800e8b6b06042174197832e278a174c6db0d6e1cc4271869e832f19d436d819705d216d435b852d0e6116d60cb867505d228bc2da86b911061b6c31a85c9001e3ebc4ec45c98fc6276409f85a28b6b1b6c39885d90a4e003c7b985c885d31c9417786db05d23c244ec42e985de19d436d806705d2200c34f42e985d2003c62280670cea17220cbc79b131219d436d89f70b6a0b3c17982ef05d226bc1a0872700d6065c00783fd0a4e32244ce88091eda17a2404c1a11d22069c1c447278d6e14b439641978f3616d417982ef0cea27dc1678989135e0d04644899d1012220c3938973032e0e8461885e890131b6c34f872d09c6200a2dac6750db627dc3978c230e6a149c517800f0b6a1ae436d86a710071f8c57e45b58cea1b6c39a85270e5e1aa4441852f0d6a27ac517800f137e1ae4611879b131218dc0cb81ed04162184401813d135e0d0458f87390e821dac18e838f0b69200e04582770ff7398c1ec84348fcb0f6452147e39b0637aa3d9c1a50b1a3f2a3cdc2110cea298a3b2c6e70dca003a3a8c5e90bce14bc2cb46278016159a30cc1f9178518562428c6e8a3f1e5c63944fb851a0bda1bfc9ed130a3dc44ab4253803601a41294369931e0bf44bd435986ae3282154c9f90a9a327a12dca95193d078e2c6804d04b506ae23f81e282cb013465380ef16c205f40d540a39dbe18bc1088dbb149a061419a40418ee20ad43ba403b86d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28de43e88fb118233b425d8ff2821325d455480cd133614e430d887d11f6230461d82d70d8a257c3e086370c6a1d2c10b8481132a02946de8108922b25d44c9898f15de2aa455d899d146e14bc3ce891514f606743ba85a70bd52c0e0b88774946f25d44af8a370e962f045814abb8f2e2aea48ac52f0f3a10b43b28914946f03344cd897515fe251c4af874b132a197c1a98401155221f447d899919d61dac6f78991109628dc3628fd112292bbe4c9898f0b1a3c4c5778ff1160703343a68975131e03344cd8991146e2a4c067887f1b9928de4ba835313263a945d3832d0b6628da57fc21119ce0d6c5d34aef9326163449685690fa6175c7f880cd1336262c554861b10fa23ec460899515da26743d08dfb149212ec37e8ced162a1b6c15189911ee62452576c0e313212b860f68a6281f7061407d4adf890e3072523c64f14721d0452346218e8218841904ad1834a0d7421b4acd8b822b440f58e14957b1a245db4abb9cca17045688b650f092aa663080e311b92a662b6898e94cf2ea45e346ad89fe0aac3e646598cb21ab40e88cc2801723e46a4820d00151fbe65083331ad2263a37bc5bd01da1bda006c99b125a0d1c2a58f5311f623046208b4b0b5616a40068a11079a299c23e400d8a963d4c4cd892d10fa23ec460800d1fe5182e1de839505161daa006ca27169616a42d586b109761dac143800d017a151c66b860a801b0d1c2b685390a92003422881910fd61fbc3e68e1f1afd28de4ba8a371526257a51bc97507ba0f7c51b859c94f71db463080cd1336292454c87d3080223ec4608a7b09492a66066899b02e216ac5a54a7b876203344cd876d18c201044c885a705461f4c4ba8ff1132a1d343c68a9306a6265c2ce833109ba137c10b803d1c291f4e7f88abb1552265c066899b131629ec4ce8a99132621f447d88c1132a292425d8a950db626443e08ced1f5e1f343ba82a30b4e3dcc70a41098cbe2a5425d8a490ada1efc3e08a270f8a33b441687cd0fda1dcc15582b3198a104411d81cd031e01143e98109000a35b255dca7b181d2aa6066899b131629ec554895e95071b4c5414aa9933a21f447d88c10e9631845548994954b267443e88fb11820cec1a5895f128e1d2c6308995154a265c554cce5154f12ec54a8aa0954b3a541088675174d2a863c687ce9533033453d898b133626644ce887d11f623046308d3314922a243e78a9587822f2a544c6cf15070efc3b94a7b92ea30344c989750b8200c6018878494db03344cd4a3789ba3852502c66f023a339a0b2c3610b0e059214ac04d06c219ec6428294923317043c249119302195c4c248e18f2e22b2187c57f061d218e2b68dc681bf17bc06f461181c618423aac0e310c51d1e0718fda829b0bf468a41418ec21d52042c1410109051e0a3808481eb03d404240c181820212061c0c30109032e0a68084816b02d404240a5814a021200cc0190195054600c8150802f005c0a840fb802e03ea07fc01701fd1bd62dd855e8d7b0d8c48c45bf8f2e30342df462b81ba2d2a2d7c7711f8a3cfa1f9c91112b900c660683f30061161637a85c0892710e4502843288ef36a44c940138e96004a1e2cc85146d004e0098968842b03344b841d791c2203c042401380261d1c07181d70d6a293463086a9042a00dc1e284771112273448389cb138e263c32586c70ee2371457d8c9b0ee511de35486b501c629340eb8013042a00dc1e285f91ca614e4630856d150a124c4ce85d313e22bec3bd864b144e2bcc41e84771b8a16bc0b985571fda161223bcd19117611dc2c2c6231541124e542856d0a7200dc5578493132e245c6ab8afb1636326c5e544938ada14e45578a85006e192c3638a79100a3564382870702ea0ac43e687d110761f043ff851b05b22e1c23888a104010f16630889d123627d44f68999139233943b583930eaa124c3e042158d6a08541e2449399362f2c3e6401396563f1c2d880130b3e137c0a1c1430109085610a81d71f2108563a380e3149a3184354821510fa23ec4cd899d0c961b1c3b8876b0e0e18ac61d82831a36361a10ac0e30ef2038c5268c610d8e1dcc07186a9149a318410a85f91ca508561e483cb0d8e192c3b887051b8a026c57d862b1b0e00e454287d680271d1c0eb86bd149a038c59586bb0d6a1aa47e385b11f5e360c34d859f0026055468b87a1042a16c42cf801b01c61d2c13889210b0616142af85e50a2e12cc660836b12e225bc4b98c650926251c4cb86c71cd9124e4ae89431ef225b2138c5610ace15fc24942158426185c0e441d794da075c26e869704e2004c10a860f0c6d09c60eb86bd1b05075e53686bd149a3f1c13881d70d4e21847d6801b1ccd075e53686ef03ae004a138c2711efd297652e801294db29b40428dbf16ba137c7bf860f1ec129b60718747149a2cac0a1859f1f5e168c2d385b10b6e1a5c007860f1e6a36142338a6d1ac627dc753899a94db27344bd89f9131d29767348f7e949b1d2c0718973149a2cac0a285a30b4e2972532cb9b01ae003a528cb791d52294252ec69b15620e32526cb2b028a167a524c5390ada2aba521c4591f1129060d28a3b8b1a179251bcf2f001d2886205840d144e30d22a1c73f0a86181250fcee71dc9281615e8e8294070d140248c8d1bfe037439f874114f62ea461287d08493) (ReplayFast.packedGroup 6 0x1a6439c8b990d2627dc00989eb110627d432b80a117ee0f5c7d78eaa814309d435488771f5e2dc40508f2a97331a4c70e801318c22fd470e801318c2278c5cb888317322e6c7398b5d173b09cc1eb83869737137c7ef8fd70efe16725ccc0cb07160a4c5074b97972e387234cc5b70d311d5626b8e6300d62d6c51f8c570ea92e5e0a2839d118d18466bb8610972715fc56f4b87970627c25c0c5271dfd2dfe095812f0b1a014a5bec52718921cd4625871083d71e5c6ce81ea953716ec3cb8fab16f917263cb86ed153507ae3cb8a9b03d617225bec79717f207ac0074b7787c617025bac5ef16db1ad44e84b6b9b7a1d125b4c1eb10b62a6e6ce8a9a894f244c5028916887f199c253443d887a10fa0f3c3110e96079a5b3c69313ee256c19d834b087226ba5b2c02d001d1de6071877896c326241a2895a947f052c51f44bf8b0e12fc2638487005d034e1438e990f8200a441680d31bca155a5adc3d71f3a135c1834b598be6332a5a4cfd11f920cca5a0c5b70b3d2cde5068df096631b8435082691e112c9624e89d288bb14a422e84c6960b2c143504b23857610ba590c19d0ff512661c384990c5a0b1c31b4b09870e0fa41f3800e95a32b5c43f8eb494cb1b6c3504a2b818a02e242fc5f90e9e31ec322885e918f29940a58a2a852f0f841ae81a515a210cc14b88c6960b3d846e5873095df0c8c0f684e695db17042214ae587e630ea566cacf00152b0661589ea95771b2c5c9478385963d5a3c0c7830f020fb42e045318f0214c42e0490b833a003a3c2c0ef16c62b94029444392161e12170ce3f05c10a9602682a50a5e163462184c70886030c5f18130955b16f45b64aa78c520acc31245cf87823b0a2e6c5cd0b9d140e3ce82f30a5e140a552c79317722a6e2e0878085c30b84208471b833a1e7438d852d0ff529ee2e385c3001d29ae1b28e75018e3744219408983b20222514c361145128de2b1855f01da0952347c48d091e1a3a514c0ef153528862c68c188e0716ac3814a0d87ba0f7c00749159d4a0d62439c79d1cea10cc21881a305e201aa3c3c5c10f0d1fbe3f7817f002d1fbe7df817f02a11ef6247855e8e2b2ba43688e0e8e1f2e9c198400d801a257a33cc8b3186d0dee2c1837a821b38fc0c8400d955203344cd800d131a15dc43e88fb11821d2c4ca865d08a6264c4c880e3133a04342a48a710e7e14ec789853d0d561ac43048fc70b6200a402b8e9909be167c42081af1f7e2e642b38467174504364c880e3133a264c066899b001a26342bb874b132a19742298aa910fa23ec46085450cf238a435486ab19d61ac40d687c50f82015c51384610f7a1f6c3fb88410e1e2e647118ba3008604344c58e750e2a02f465c8dbd0c121d140da81d28e2b1e7405d892d017e0d940d280a5086604ac0c288b2821b1c541a5810d008d1c565108ced077e2834556467981762644071899d001a26343a5899508a603344cd865d10fa23ec460838f0ed2330c30281cb050e06dc3a085f106221f1438f833b0f5e100405380bd1c4224b41ab89748c171b44535451f8db6298c0e08860842719d41798da10e621e7450c400d8426265c0068487132637a44c8400d819a266c4c7800d0426265c33989990cf6251c3368641093621f44af8aa919d62bb44ce899114922e144c5887312ea147c1a9892d069e182a28fc98b12be147c1b2860b92be2aa40068213132e19b43398ceb0ed6266433d89470c8221f447d898b1bde22ac42581ed0d8a18fc19884851d49147e4af8aa9001a084c4cb866d0ce633ac3b58999019a266c4c9867b128e190443e88fb067640041a5898b1bde0a0c38685171f5e290475285a70fdd084e066800d0c3600bc4c8400d8426263c0068997019a266c43e88fb11822aa4576899d12be1d2c4ca8ce5154e257c109898f001a265c3a5899515da26744c987150a5e262c28f860b0f3a1aa453d8d2f0e59084e4c9800d132e2bb44ce80cd133621f447d88c1155215fc1098313021224544c58ff1132a17bc3228bd10b4e157c2b08467019e2f0c71081f903fa0c0425d8678922b3fc448a403b834a1e7401d491595da084c305c00d132e03344cd89950c8a17bc200899d0e2a1e74297851f0d521cb439b86c505e628a228fc0cd133619145298c1f050e1c7a109c9751fe2084c066874d132215fc6f48ac101ee36d21bdc35d0491084e2bf8aa9001a2bb41bd8999001a265c576899d13162aa410985a715d21dd402083c11fe2265443e88fb118212ec3e742138afe00344cb80cd13362f6c2af856108fe03dc07a8e150426147c3228ff28a3f3ec442d81cb1eee1aa430b8a5313290dee4ce89970dfa1b1c3b885a70abe119c7f8837a821303344cd83410212262a006c00d13260c3e243830e82130c4c066899b068e40044af80b7125900367f88aa90a3e04243058401131e126c0068873819a266c4ca89990cae26745e6887d11f62304675882b183e29243db8def108237f23e9c51b0e1900364c9851f133a0424305898f0a5e1e7406688ad0019147e084860b13261e5c28f8acc8c1703344cd898f13160d04189887d11f62304554899101c6267424a800d0c162f341538bd102021ed43e087f10d5a2a8a084c98f122a0424576899c82131f4c4c58975019a266c554876d0f422a945248a37187604243628873128d)) (q (ReplayFast.packedGroup 6 0xcd40aec0cf104d029e036806f00aa01c40408b1b01320254066891f0ca608ec0fc88f703da029c10d8906814f174c066891f039201b4037805500e2020458d86530eba029c3ba85a7012e026420888ff0a96081c48740a780da01bc02a807101022c6c04c8095019a247c32985d30476029c31181f911ee07b43b7821b1ac6241a053c06d00de015403880811636026404a80cd123e194c2e9823b03f223dc0f68c3b014e057447542078f3a2c042b6810a82bb0ec447983570661029e036806f00aa01c40408b1b019a247c32985d3040e1d6c3ae87710132025411d81f3199222a404b88650aea057408980a70aa21e9c31287f30bde0752103c5d300da01bc02a807101022c6c066891f0ca630ec1d88099012a08ec0fc88f703da241c10d88eb0af6081a10dc8f911e5081e036806f00aa01c40408b1b01320254066891f0ca608ec0fc88f703da025c1b781128393174c036806f00aa01c40408b1b019a247c3298d671235057604a8097069e045207ecbb111fd020647980fd0e92247c48780810ada15dc483830f1205020602a806d00de01c4479874b1cd603f40ae81c904461d2448f890f0132025404d80a512361b6c5318afd0f3a1c9c0f68467038239d4035823b095202040d1833b14b2240c30a8a0d086507260e481c5838a247a0e4c8f30cbe05f20aec8f302ba05f63a5891282bb071448f80990136197c0ae809911fe071448f834b012a197c07e817c838b1d24479417f8d6a29920becae1047503f602a806d00de01c417c8e6b0c82026404d80fd0ce605766b2891a81fb0154036806f00e20be473580cd123e19044818577016b114c6ba40a58132026c6b240a19ab21c1c1408dee80cb1dac529854307262d6474c4013802625ca017c85f0cae27d2009c02f002606b41838065014207840e284d71cea01ac062814302c2068c4f140a180260194722802f06c606b44f180b51d563e7426b8e7506220b94062806a80cb00bc00981d913c602847d78064814302841d186428143190c176871880cb3ddc63c8eaa805f004c0d689e312e600bc34f86a109ae13740528e7501f900be050802f0026278c4b98faf0df60afc16281ad0e8e135c73a815d054231e4032415d92e639f40e580a1005e1a4c4fb89f513e217bc63540a1802606b4183895b005e25cc4f18c4501421b14378800f0b6e057435284d71cea190c05a859f0e3205fc0c082cf0d2627dc4fa866512e61d2c4f58a930d56091a0aec9e30026311405086f1001e16dc24b40fd816a3aac1348064816b3e145a040a5997e190c73440a1816a1a4c4fb8307133a256c01789f512e6004c34f84d71cea1a8462289e3035a028445288e712461d2c4f5828f0d2a2e4c4e684c90ada2d6457d877b01fa262417e83450e8a17c46de8ecb014a058c73440fd86a63a9454983110662071c05940b580261a846228973035a18dc7b081c7001e086c525803d1525019603580c502863bda017c973005e004c36d869f09ae1a8462281ad0d2627dc73a806505e232fc134800f1f0a292c7b985a7030e05f453d80b9085e030c1a98f9e80cb00bc00986db0d420c1c43080b50db63c2434f84d71cea06b40ae88b30286079c2cf80b906ca0d4c07e863e805f019400981ad0d260c1c4b9802f016a072426b84dd00d639d40ae8eab1166216c175814303ce1cbc2158160839334444598e1682bb01ac73a813f032a058205ac013060e06b47b784d709ba01ac5af80c50b3e22cc04581c880cb1a4c1838973005e004c0d6806900ca0bc473a871902ba3dbc05a84dd0b3e0724370872f0f3a278a0e4c00f0b6e278a0aec013035a1e44598800f1f0a167c05c85b70b8e081a0aacd2703e62b6c27e847881a30d94465401392e60344441801313d61a4c4fb885f0d721aa4183899d02aa13740ae8eab0c86278a0aec2eb05460e9405088a51246150c3b58b5913c60e4c3e487b50f3a068c72c88070fd22ce421a8b6704ca26241d882fd1a1e0c7a0aac0d111060e9434989f70b4634442ce81550b4e278c3ce8faf1f8e003c17584ad16720d947cf40d180260c1c4ce80a113c625cc0ae898905fa03447d785a30b3e283c26f869b0b4e16dc2d8800f0546273414e89890d2627dc45289231f3e218c1b289f10e2633fc06140d1860e26740ae898905fa25cc34989f70026278c05088a512463ebc06886c30c86019c26b859d1e6e003c65e8fc70b4e0a8c4e68f9f10c60d940d289f101d22dfa068c307133a05744c482fd12e61a4c4fb801313d627d432b89e30d52028445288e71246019414e829307020cec1b280d1004623d4052854316d61dea068c69313ee004c4f5894113120bf432b86a9114a239c49181831b7e3e140e481ed0642150c3bd80d116d50e0614c83a30e263cdc0ce85b482bb25cc4f1830706a63ebc0ae838107460a643898b3701910e0650680130d86019c65e8a9282bb0d4c0098faf0b46167c5078a0d09ae0e8c14c8bfd02b90c1e30886a901420c1c13983d717da0e1a183c69907020c1c2ae84d70b46278c5ae80ca87031a641ec8eab09ba1d543538381070a231a3aac4dd0c221dfc2d28e731736032a34cc2750d323aac7d789e28d330f6478646118c2234a46bb8b5b07b213747554611835a032c3088cfb118d02866308e1d172e02843aa8610814331844f18b971c3a) (q (ReplayFast.packedGroup 6 0x4f426a806a80df109c12f8261041607a2036c6ab13b5008602a80211a4901560e2890f00aa01b4037807105f239ac04a86571236191448b865d12060204477809911fe0bcc3ce81c90f62140c49186c50eca1aa40ce809681330154036806f00e20be473580950cae081c48d40958136246c053805500da01bc03882f91cd602540f680a511ee026458d8efd0d8a027c47f80b511f6240455c892307623b5205ac09f11fe0154036806f00e20be4735809503da026458d8efd0d8a0294269809b1236020447780b514de229c1ce88f30716055c39440b580aa01b4037807105f239ac04a81ed01322c6c77e86c5014a227c6178220813f029c04a81ed0132029426988f7177e2ec404f858111f5026604d891b013223fc12185d2813302540f680a511ee029c04c88fb12022ae449183b10f2a2a7a04cc08111de19d417982e90db602541078f5d00d6243c3ce81a30e6a1fec04c409b80aa01b4037807105f2091a04bcc1f163a30ea04ac09702fa240c04088ef012a026c2bb8115122619bc75d84670952198c14940998a4e003a04bc17d120615dc036806f00aa01c458d890f014a23dc04b891b013202d4491823f11f6042c1d883b3024a23fa085c0a511ee243c04b891b016a248c11f88fb05fa042c48385bb02fa240c328809b012a029c2548467174a0c7a05ac0971236243c04088ef00e201bc0368055048623fc3ce812507621d743b986c51b421ad405a8e6a82bb1dd43bb873d184d04960be890f010223bc01d82f300a2097c1b188f2813301b4037805500e22c6c04b891b02fa240c04088ef0d02049204bc17d12061944053810b120e243c04c80971ab2057436289230b762a6c3c58b9511fd042e0be89030ae2152c04088ef012a01c4037806d0136015410d8e6b0cba042c25484670c7619d448d88690541086e0be89030ae2152c04a809b04360c3c18384a8861f0204477846708e23aec48b43078ca2198c48b829394c6246a05ac0b502fb0a4c48d817d0d8a0c54150c6571ab105f604088ef02fa245c33d863685270204477817d122e19ec53141c98d1214bc5db85c10f621ba436a800e82fb07240be890e8487029447b83bd013d05f647f820702f908fe3c98aa517721ba45764207814a23dc0538099012e104464483b1077a23ec4918793177224620bec099013605f20e4c099013607240bec17d12350726479808111de0bcc344807100de01b402a874b06c639ac12c86450396294c3548503121d05f632588f30e1a1aac0be409f814e027a0aec099013619440e44085810a01aa052c0a511e5049608a8e6a814b0204477835502ba0294103890e81fb0d541088e950cf62e9a052c90f02ba01c4037806d00aa03f43a58e6b022a240c2bf80a501ee2b4c1494115812a026c229865d095503f60be830711d605740538095012e4044052c8eb02ba02044778355014e0254038806f00da025c02a8acb163619142f781150176029418881cb150231ac0f6823f0486246c2978124814b029c0ae8645010223bc1aa838f014a246c15080fc860f23ac0ae80a7010223bc04a8097060e4044565430792060574038806f00da015458d865102150a4e053808111de003c74483b1141a027c47f415d82ba15ec475415d82ba02044778355159a243a053c90f0676020447780a711ee0d1c1a088f311d623fc0d2829305e61e7401d80d1076239d4296829d12460b9665585e8853b14b43ce83e30b8217a2149c08111de02dc481891b0cc601c4037806d00aa1d2c123c0a51cd5029e053833b053a23ac1a688f311fe0a4c150891b048e356448d42a185260204477879d0dd6248c15f82a0858b1b9404342bf8eba1e743b983b11516067442d42a18f3a020447786eb12461d7417982930ee60ec443984310a5a0e3c25b87328527020447786c50526246c17987b11206014415086410ca22c4c48b42a1810223bc149891b0d8a1ec4481807100de01b402a8d750e96114c7354293810223bc36282a11246091c14942a18f2e0f841d78786853b029c19d820711e50a4e362808111de025404d86c7122e084431f8ad508ce19ec2548902848f020447786570c96129a103c207016a05f210dc08111de1904337810a840f0204477807100de01b402a82070e9639ac12386890435091e02a806d00de01c404088ef0e9639ac152821b814a246a103c08111de1904152891b0cae05f205ac9030cba02d2053c33b010223bc05388ff069a0d0447588f711e62b340aec56d120d029e05385771205029e04088ef014e23dc1a388f3016e23aa053c56d120e0204477857b11d601345b14081819a247c0ae89070ada243c066891f014e0d3c475806d00de015403880811636194c0ae834b11fe042c2c681a5040e306448d42078ba601b4037805500e2020458d80cd123e194c6b341c98d8e1c2a0aec0cd123e029c1a788eb069623fc1a288f711e60cec2e9806d00de0154038808116360d6448a8e33076223ec3af87750ee6169c363890f1236160c5c040a780da01bc02a807101022c6c066891f0ca6026404a8097047607b40fc88f7014e23ac0e488ff08220ec40ae8338839301b4037805500e2020458d8099012a033448f8653047607e447b81c906a623ca0e4c0a711d601b4037805500e2020458d8099012a033448f8653047607e447b81ed012e) (ReplayFast.packedGroup 6 0x38c20e89e2816b0e645044005800a038c05a89ce802f1e54071836507322a5c1ed8137186610c40cc82f102a2005c06181e682170ae427d40b5816e0d940d2858d0f2e02d408582f7092600e42198f5f0b82179a09bc39913c1010e2b689c8800b07fc0218125006e02dc1b2810113c600141c78e750732135c620899305fa0f1c4fc83790b4e04dc2d040058eba126c3a789fd138629245e68a850a721d2c002854904360bf44c98a3f04420a8c020800f0b4e311a110c05500661f4470f845113b5086e02a803314922f3454285391bb61efc21e87cd0f6e2844412883308aa335c2f780db1ad9001602a80330e96270c3a789fd14922f3429c80bb06220a3c10d8ddb0f7e1f343db87d10fb220cc3ff80bf000a036c4ed8557064221642a7847a843700cc02a830105fa02fc4c987d9147e0e1c3e683b107ae01043b9800f0b4e1b1430f8e7283ff010c4e741c980aa2a1472a40438b1a010c0d28125016e126c60c874b13b2270401980551c3a2f345428a49129e27544e8812310561aac3e6883b0f82146c69b417d993e2642021c58d034a07fc0909019024a00dc05b849b008605f400785230bc905f673a8163147e00cc02a8c6102fa26744c7887d128e26644158a490cca1edc50888410a3607220bec05500660d9417e8013193e376c1e382211201010e2c681a503fe049401b836501162d5c0218365034a16340908e7502a6406405b849b18c2004c02a803306ca39d40a982a302fa086c17e8c9f12020f1c6fb8221819e2ad455f812f0f8e01f415480c70fd2201c3a2806b037a09e41328d0e8437015401982a30802263c4a38999179a292433287b71082146c10c87730d8a086c2178ccd0d521dac38682d90e3d086e16782b90d8108661d8876f196a10ba0bec9f902fa1dd2103c399173907fe1b285b30b6e003c01a858d034a2d5c02185a7024a00dc05b80130eba27e43ba817d073200320bec3b102a610bc4c7894713320b3c5a58665063608ea0a9c3d7070e0ae4217412592fa25fc2c681a51832049405b894501c626240ff803300aa16340d28c19130a054c43c8101093625ec0be85a90b56169c5208517193a28440e4cd39144d054e3ae85d0824b02dc4a2865f1ea100de01b834512fe00cc02a81c9006e0d140a9879d130a19942c6812513121d740d28879016e1004103897d024239d40ff897b0b5216ac52085170a4632743e387cd103e1dec80083d1147e1dcc00786c507ae227c2ae41ff8b1a07fa103c037068a054c3ce8985024a26243ae8101093605f44be8037068a054c3ce858d024a07fe56f81e98e963ab20e4c037068a054c3ce8985024a26243ae81010936169c0be85b112f905f602a803312f63b4c04f88051492010438181fe82a700dc1a2858d034a054c60c898482a700dc37e8153068a0d942c681a5016e05f473a85290bd905f601c849305ee10cc7af818918da14142f641538b1a06942f34125806e0d142e5410b9cea14a447040b58f2e06945bb8b00807310e414c82f6806f02dc01b85690ada25344a881a51832255c085895b016a00e208ac1a506ca179c09288ad0b7214a40078e751ba9042e3cb85bb0bcd02d656f8955093a1d2c4a940738b7216f400740378e9600dc05b803300aa254c4a780e312b61d744a2887109361d3c4a881a50b1a2e4c60c894d0c3a255c7ea865b183e2924381882b0f6e28444208dfd144d00de05b895312aa253c071895b093a00dc4ab4039816e253a01bc951006b06945104033822a236c03988b5016a22e401988bd04221d2c1aa8acb11ae03dc01c88c9090e3a82019c0cd11c607244738033118a00dc01a81e88067042c06688e302fa22c42bd8073116a0724473811511b600dc0198035119a00e446484871d8e22f41a38e030646044408988c111720ec405d818b07320d8c1888153085d028e1ad80a283d30ef4476417d822a236c03988b5016a0714464810b007303344718577006600e40be4073819a238c039865f021502d606688cd11c502865e080758eca3a12039c0cd11c6233406688e3022a236c0398345069e0d2c45e88b11172231410c88d080e722e402a80a1117a00cc01b823904760a04066811511b601cc01a885d00ea2314468821901f222c408987b51a8d01d60e488e700ea23043b08033006e045446d80cd11c600e45aa83b711be1dcc3628cdd016a232203ac055014222f401980370472072c11d82810a96072447380cd022a236c03a8073006a2174103835901f222c4089875d03d223142028c990ee907a61cc81e8840f045446d803700660f541f383e9118a003c5aa848f11be1d9476785670b8623420f4c3531c66397c67e83d506220ccc10b8d7901e9028601980370472088c0e488e7006a0c4c7018321064622e439e83b1077a07a4464811511b6230446284870e96235c1cc885d070e33d4234863f0c761b1433988df0d5602843b541e9819a238c0198039016b15dc05a843e8393038c46841c58cf6121c2c38a36816b114c05a41578f2e055a0bec65d19bd055e3758296827b0d8456741258b7a362208ac0cd11c600dc01c8bc3021722e405ac74b11ad029e43b827505210296339842c813f15b44bd409b80aa2d2c06d8a490eea010418b8d5481331a2c1fd82cb11a502562b685771361020639c862513a501c613a826d028e)))) (q (q (ReplayFast.packedGroup 6 0x33744e94639819a275c1a589d9111a18e42d6838110920efc16b80568c7338744ec80410476259c4ec888d097a188e3a589d08c3f1d2c4b342a58d120a922aac6730dc6029474d417d934606941b2894f019a275c4ec8e1d0aaa25f400289b300a6114c2bb80330b0604d405d85490e7e14ec29e8029180900ce06689d7136615dc229894f068a06941b2888d138209ec5e68549006602ec2d38b7f18a2033c293852d02fa39d44398445108d155606689d713460694457861f1366014c229857716c6270413d854901762dfc06780eb0aaa38ec007461f806a268a30ec7811c39186679285270a5a2c8400746118d9a091a2fdc3cd1a75174e60b83d0888f111c2448fda8ba302f401445cb84861ffc100412d8336380409645c5868628e22dac47b033116862d38a348b1703d46c0458186ce3b8a2b7c6ef0d4d157614584a486570cac05c436d88ce0db22a8c23b1ab9153e56287651b0a003a0acc15912e514d676e89528a631b1c68d87068a57356c06b44fb93ee27ac77e89f089ab1b2c70444d38196168a261c1170e8912fe6488970897b12ec0cc44b784d601aa256c265048512ae4e98b191365129e0fc80d90686019419083cf079a0bfc18082930aad026e2298a550c0a0a24216406581b20d0c19140338066026a02ac05500c9129602a86b281a700cc02a80d2892f00cc02a8abe892700cc02a8aba88f7015401986ac88d300cc02a84a488af01540198aa088ab00cc02a8a02887f015441b443d806601543e7404980660154024440980aa00cc2044435806601546d3442d80aa3a62215c03300aa3b2a213c0550ef50c6602a80330631107602a8cee880b01542e243e380662cd21e8c0550f590f16019805510390ebe0198b2e874701546f742e380660b8a1c2c033198d0e0602a80330fad0dfe019805519d90dbe02a80331a410c5e02a803316290c5602a803314450c3e0198dbc860f01542c542f980aa395217bc05500661d4a166c0551ca10aa60198e1e854300cc61a4029806601540144299806617ea14bc0550066363a149c055169d0a460198cb0850300cc66b427d80aa00cc64d426f80661eaa132c0330f5d097e01987a6848f00cc02a8a10848700cc02a87d08477015401987cc847300cc02a87b6844300cc02a87c680fb00cc02a807c843701543da421980aa1f2202bc05500ad081e02a87c483ff0154513419980aa1f020a9c055142905464aa8953093a255a09bc94b1952254a092c721059903ee19a80fb0661048636e8530822f3e8c4cd41159a4627c2058c67b0789001600285870162045424386f5006f00140588587022a049401b811707322b7c24389d9151e264208bc0050162161c08a8adf1c3a1bdc08b85a70b72003c4ec8115000a0d9405b80b1034a121c3b886c50c7e31dc76d8b22822f121c0a84115800a02c40d28587022a16c40908e7503fe37a208ac0b1000a04dc08b8399022a1e5c70e81a50b0e066429485e502a627620ccc0b1000a0d9409b8117073204543cb8e1d034a02dc3a589d902a6290428b8199040e275453c8b2513c9081e51882190ede0dfc4f3419987320d943ba8ddd076208e47e0838682a7169c2de85b90eea003c13987a8826f06942c38c18822f001405885870a96049401b80b70202045c0a9874b022a1e5c4ec8efb026e306c64f41158b0e04520a9c5870bb2045208bc125000a02c455481a514ae27544c889d91436274a058c0b1139d02d60cc80ed026502c600285870e9e054c73a81ff022e02c405a855e822f0d9408b81531cea00142c381ff0442081c0f2821b001e02dc2af80b505d610bc1658fdf047301ac06381e68437161c2e1855e840f00142c3811702a639d40ff822106ca006c3a58463097a086c103422181da171c2b2421b8a4a141c47442078a6a003c45982eb0e4610e20ffc0e3000a152c0928037016e040423384870e9604dc51f81fe826f318409b4153822e1d3c07180050b0e152c0928037016e0d94080806902a61e7c05a82f7073231842af8467090e086a0f2c0c3186e04ba0a9c069000a161c1b2874f016214ac0f28399147e054c0ff8a7b1e1e12f20f2c0050c72038c630852b0e9e02c407180050b0e152c0928037016e0d9408081e5025e081c25e846704371d2c09b4207800a03b422b84ed0cf10796295874f0162038c2c3854b02021d2c09b8467098a04642b1413780aa00cc5188b2d026e0bf462f89f9078e047c6fb84ff0006325a09bc997132a18644a3411f80aa00cc17e8c5f13f20f1c64f8ddb1bee13fc64b807d0156201c13e41178e9e038c0028587024a02dc09b82070436119c243811f022e1d2c5188b2d0ac215bc006411f83320014241800f05d611fc24384670e9e02c4103819f01c6161c09280b706ca047c73a806b06221c4c0ee81e5001a30dc518813109661cc43628c5f1659047e002848708ce1d3c103819f0b0e049405b852b0442169c2b0811f097e1394436422181c61d2c0068a3113f22cb210dc0b1040e161c10d852b098a047c2b1421b833e161c1b28e7500d6086c18881dd0ac6047c65e8c371902130a10dc587022e158a103c19903fe081c53d815083ff0e6423f8483001e0f5c06b838704de032a09bc005016a04dc0a8c5870abd04de00280e3090e1d2c57c40b5800a29ec2d380e30e9e1e7c0928365016a) (q (ReplayFast.packedGroup 6 0x1e2c4438b5104e6132e2e087a48807223406689d70cae1aac3b5839506820c046ef81ff0ffa132c52984a504060c7420183bb0e0e1bfc38644a5819a275c32b86ab17ae2eb427b8408860303344eb86570d561cf43a083010ed5102606689d70cae22341a086ab08120e54252875d151217743a083018602181a2eec75d068237dc21e44f980b20bfc18e44a58cae0d0420483950d5612943a082ff0c0e132e03c842c894b1aac6ef86d903fe213a239c05904050c0606689d7050e1aac32b888d0e8206d418084350c091026355876b183e1cf46ef8139081111065638004887703344eb865f0c8a253c3cd89d288532234144821b0fba07fc41e8199106a180c30087630bf217f44ea8967039610b414882230ed215243a289cf017602a419380bf04be270408088930876013c4d9857f0a5e32dc4e9844108ce11cc262870108c6019c252879d18323dec7b2842910b61772214c42508520c42252c9a31b161e4c112444188822b7427c84ca864f03344eb89d5040a1dac144888d04361f740ff883d033220d43548539094a1d3c30085fd0a921d140da80a9085a097c05f832713a61b6c44989b30ce614bc39687930f3a276437b89a2894b0a242524205840a23723a7c88d0ed60a2430184a48b7f16fc70e474993a61d2c32289d08e3f03344eb833b06960d044a78acd12f917fe6a189b2836f03344eb888d0d56195c3828543136617fc4be8005134601e414382190ff210b462d81b70ece1d122ffc0cd13ae195c35585430e0a26cc143838f039622341ab83110176152422885ff139e1d9c3a2858d0332086c0da824910360ebc32683968e0b1aac06689d7039622347148a71163e0e3c14380bb0be617c44b3842d00520c4403c80bd13460d9449a46c9862609ec06689d71382195c355888d198631ac71589b30d920d1c1a08967126a00144d146c98be61d0432b856d14ce1b2418f82830e1a1c1c61285508d9315b43a085f1063e10aa326c0cd13ae01e406689d70d56195c4e08dc9132222344a786c9033219344b380cd13ae273c3b3855913b22a2454a86dd949208ea326c94f1b92264460f864c8d9337244c884bb0c9b27644e789670ab31db41f58355187e0cc45ec85c103da14643c586c50106156230ec0e30eda30ac4b385598e9613fa28cc9f101c6274a27fc9d101c627aa18fc0dd063e05d45a540bf817e152227ac75d155e10f2279c76517551356336848701ee03d422c8f810891128635286a1144a14345b8449f83b619bc6cb441380fa3b821fac9271eb10f4e4a780e312b50f0e44681fe81030f0c06689d70c961354446876b0e7a04e404081ff00ba0b6c364870d047620ec28d864d0c45020630d8493048e1c14279808082730eec09c840c87871aac11ec61f13a1081670e87930dba18720bdc5270a5a1e742ef8e75108605ec0d18909078507ce441885b0e5a35bc1fa41718afe1c7a0b4c75d06fe06640ff877308f61fb4551416783f223b203cc34b139e199416e8a5b00f2102c3ac84110e9e1da43b3839103fe25f45a28bad0fda20f436284f70a361d2471f816702d627645a58991138216ec713407986960b743328a5b139e01e44258d91168a06640ff85170ec61da43f6883d0826062c0b4818f03e61dc44ec857b02e213cc28c8d19136627042dd857f0bc905c60b8823a83e720f414c84f502e30ac4392851a80f30ad41d8866506960b7452d83d300f205c40b481750776104c4be87690ece0e545d68b850332081c3ea87f703e6011424f84a1126a15644b38359138107ce1a582dd0cca2d5411e820503e619340ea43d3856a0ec41a582dd0cca13f403e8221047208ec41087f11082109c0cc86af072a2eb460f84130a3610241e9818f03f21c9227ec9cf09fe1b2436684fd13a627646b18c010b7627023a7c34b0cca0b742058769168a2eb427b876708221d644468b8503fe081c2bb87ed0fb61d240c681390e860c0415480bf1c611d2616e8665031e1bfc15987248dff1bfc27b876b0e8f08ec1ca81988e531abc455876a8e4b0d3c65d428d834a0d5c1cc83d508661e74146471f890e19cc59e832f01ea158a37dc93513220d1c0a683c705fa37d424b46f7869a1d7454a8a4904760dfc3b48041187611ec20546f586d63132374c3530a5a149c50688728dc724040f8811e8dc310bc39284328d9719141458e1114a50eb679683ac8d830b6c47846b38d42372c39945cd801e149c2dc8fe88033006461b453f8ab60e241c5826d10a1110e5dc853f0b9a110a270ceb909c11ab676785668a43015c2904699828e0e2233cc2091cc1196e05e825e8c873b3c3778a0c8c77146c02b88408c730b047ee448597461bfc58f447993560d044c242d784322032119c7e1048508c62428525098908ae3638a46844b18e40ddce1d13b203344eb834b078238fc3ba8773082210343b481730d8a06ec191831f03da08ac0fc82250e82274c3038bab13a106ee06689d7069627641e082d7111a387454a807904361f740ff882f1c7e10341c8821908220b3c3b986c50eea05cc2d389670ed227044be84790c7624d459d810f046601141188547037626cc30687450a5e33744e889d30cfe2dd4398463b8b060d5c12444798a8a352408789348377270406689d70e8202a43e580bf000e06ec0da8b3b171608cc4d984790c52) (ReplayFast.packedGroup 6 0x1e74297832300e615fc2f581a3033a01ac00784d109061452191c0cd13ae015409189d5040a0c4c00289350a5e0bcc4a7879d111a27042ba83230e5a19cc33f89d313a2304c2534323819a275c1898005126a27042ba812313aa220c29784190b4e09ec5a342db824627543ce80cd13ae190414e82f3129e199c32f89b313a214bc6ca429d8c82048c4ea879d019a275c39a8c2317c239d44d980d10cce01440bd894e81ab048c4ea8205079e1dd40b98c3b0d8a058c02a8c9f064626440f680d5001e0f5c1398e4281ab048c4ea8205079e1dd42d38bcd1382149c7f48935011e05cc02a8c9f13220e641918c3b0d8a1e7406a89d303f2253c1798e590c3207ae0d18882824701540f589d91c3a10244e9829d12fa0e5c4c8812307620f5c1ec8775001e0b6c5e6817307c10b6e0f589d91c3a0a744be839702460ec40be882b111a125c2a5853909ea1abc16d8c1e81ab2f3406a83e195de27021cbc29d12fa07ac4ec80551c3a22341e382fd156a37dc16a4123880207ac4ec829d12fa20ac70e81230a962aac5e6823b10320e5c3558622872f25f460f839705b70a1c3648622824707ac4ec8123053a1bf44e083e113661d2c16d429d888626441ea829c888703340f589d900aa10244e98e1d088630ec3ba86c5092616ac4e082bb1366129474a8359129e24d402280f9167512961ee8a0d1d46139c59f8ecf0c4d124e0f589d91c3a10244e98443156a223416a41238dfa03344eb874b0245110e1a9888d07620f2c7e88a9305aa13c4555800f01ee2702204c1eb081227621f0c9d507c2274c204c49d0c450f862bf83e1019a275c0028487143a24842b143e18eba03344eb897d000a24d41a382e28577152c3ae835307c2274c221829d057626444ea8a7907921022221c57f15a6283215dc6e906a60cc4549829d10e603dc034886100ce216c35b8ef11e4a134415d800e88130dd43ae80cd13ae29e4363864b07620f2c3f18331070207b41da43e186a615fc2438d430ac601cc3218fd085c7264406689d70df60bf46ed429d952633f43f78a1c836f05f406689d7053a06dc1f089d8836f0ec4022873b00aa06dc59d8774853b2a4c06785451a0d06de02280cd13ae199c29e853b0e861cec2008055111a0ec41ea8ab51876264416a8d31169a090c1718265159206c43924157819a275c4a781b71366199c0ab873b0e7e09ec47c80ef06b207b45e08ae3076227643ba85a70ace3a34233862913a5055e14e81b700a603344eb817d06a622344e785bf034a055c1468b6313b226444e08a490e060b544ea879d0dd212e42608432853b03344eb805502fa06dc4d9894f0cce014c446838f0732264455489cf02ae2d8c4ec89c114921c0c16a89d5064e1ba425c82370b4e08e43b888bb1a5506de0db827b15ce24520dbc0cd13ae05f444689cf0b7e055c1468ac7006a27644c889c113aa292438182d482fb06dc4e74055939e259c19d80cd13ae05f44be8341068e0d144d18935129e00140d289b30812275472c874b1cea2744296829d0cba01544ec4409819a275c0be897d068e24d44b38341134600144d986630c3e0b6e20189d082fb273c4b382db036e05f431142d59aae08ec21341b7819a275c2b685770af627044d98441126905f616d82d5155226444e78967019a275c0be834f129e06dc4ea879d05e61ba437589d900aa19043228735058a274a02ac94f05e6273c3ce82d5155226444b3888d057e1cd439986750d5201544e942bf8d8a0afa0dbc94f019a275c44686570d562bec02a854313a62d6474a842d07be330c05889b282fb0b6c16a8aa91322273c4b380cd13ae223449a8409129e055c32f89d902fa27543558d57084e150c3b581b7198626cc56389c114921c0c11d417d88021e740be440985b6100418982d5155226441118351102a0f0c3588d2c85b70b545548991139e259c19d80cd13ae22344d1834b069a253c49a871f04f61d2c4e8864d13aa0a944d9865d16b21e6c64a809a85ab259c3118967139e0b6c1ba833b019a275c44682d5126a0d341a389a312fa0e641ea801f0b7e274c20489d50f3a2bda204c6ab15661dac180c28707450b564b389cf05b603344eb830112fa0d0416a89a3136606941cc865d1cb22754201c6ab0e0a330a180c10112ce273c16d8223067603344eb888d159a27042b68301134619344ea82a51366114c32e855913b212ec1ddc1ff0e2d0c0606689d712ce273c16d80b7034a0e6400f89b31cb2274c2298f8f13a90b6e06689d7129e0d3c1a58345126a268c146897c85ab03344eb8341068e268c05b893483a717bc38a8456839f01cc6a4408185e6232a02ec9d90f26110a02cc0cd13ae0d0444686570d56016402e81fd05fe294c5fd81cf063a0eec0ff849280f70eec123405d819a275c02c840306821d9c040896680b3016439c805c80b31bf406689d70cae1aac44683071322274c02c840280bb1bf406689d70cae1aac44683071322274c03d870700b20c0416a805d094a0d0420086070806387437681d280b303344eb83410802016417f84f91bae0ec44ec86ed0bb901ee06689d70cae0d04355840900f613e41d884fc80f703344eb86570d56102427b870d05b6223418386cd13b201ec36284a513a626441a084010dfa0c0420187390c0e074e0e987f30faa080c18e83b10bbb))) (q (ReplayFast.packedGroup 6 0x3344eb894f0cbe26cc023803313aa015400a85390a9608144d1888d0c36023c4ec81bb097629240f88041046e034c0b44015819a275c4ea802b12fa011c44689c100ba24d400a89d302e226cc229865d00421cfc2a480bd0f360a04451894e804303344eb802b12fa27544e0801513a605c44d98047180a2c7c214879b039a253a00ac9c1008e00ac4be80cd13ae259c00886450bde02ac23380211366301458f80770d5210a404181af039a1b144a7856701ee03d434f84db002a333474440218bde03344eb86451382017449a80470066268c4ea820500aa223424d81f50eda12ec25e871515060082055c5ef019a275c32289c100ba24d40238033134627541028055111a2f0c5538077136607d43b684bb097a1c54010c37f047608943ba8021167501de06689d7180a2c7c0d8842880bb00ac4be80111a91011e4b380cd13aa00ac4be801113ae15a42b6857b0aee270449a89b311f203bc0b881ed0aca373c4e9402b8066268c4ea896700560ef406689d7068222341028c3b0fbe2ad4023839500ba152c5e681f102d20acc70d405d8066268c06689d7068227544b381b700560ef41028047072a2ad43ef876d111a08940cc81ff15e6202c2d6807705c1011e2068c1f08160a2c1e182a0805703344eb803313460d040db888d13b2081409089b30056145c02389c100ba26441c883b305fa1c245a6837902720664055813a808f08143c980cd13ae004444680471722274a023c53908e23fb43288455114215cc25184a901b61134023826f0f7500ae4ec8793019a275c01989a306820044015412193b21e4c06689d70066268c1a080110a5e00ae0908391076600ac20641f58a5e27643c9857f082d06de06689d70ad215b42bb89c1136614bc0db89d90f26105a0dbc205019a275c2bb89b30ada270401989a30af624d41a083bd18761f7c3628cdd13a62a0c24b8e3f02e610440b388ed059e253c0f68367152105f62388123847639241b740dd8afa2c1a047c52f0f261552008c0331346169c091817d011e00444ec820501ba274c0db89d1138212ec54a804103e303344eb89c1111a09ec0f5c56d09e906de06689d713820db46b140dd811e081401989a3002227640be89c10b4e2a5457489670066268c06689d700222764446874b13a212ec22b40a5847234aa008c0cd0066023c10289d7134603744be83410b82004409180a5024308fc4c840a58766029206ec08f0f260482047c1b713b217044ea80110246037404741b78eba1db401989a313aa05f44e085a71a7e1dd43b88aab1322113c36389d30246033401989a313aa05f444681b70baa142c3428f6d0d3e0844320860f0d52253c34a849b170906de6188de10612259a0bec0110246169c01989a300e616ec4ec8d3f011d055e39785d90e61029617e8391177e32241bb81ed1e0d023e61789908023048c2d383b10312055c04782c7058602940be89d90baa004427089d282fb02944ea815707da264406ec0330c3a268a052c157076203344eb817d0efa0fc41f6897d13220bf406e89b30a5e2af4052894f1eaa274a06ec0cd13ae048c0ab817d0efa16ec4e08d8d13a20fb44c883f112fa0bf401989a306820af415183b10b4e223424d865d0ae22efc59987091a3a037406d81b703d6253c33a89d30956334c238841d03fa0f8c27b8d0083d700cc4d180cd13ae0d044c8870901b603745998bbf111a07c412f87eb0722063c20641b79a3a1cbc39a86a90a2e13e412f82650f72090c236855309521cfc02382270c0d05f62d38ab113b1055e1d885a70b82276470e877482473fe42c289d8810b0d745a440338066259a038c69f04e609b4038800f09a2136c04240d587ae211a019c12313aa1e740198b6913b100ce09189d5040a00cc4be86e902ae0bcc15f8f2501aa07ac72c41578c460a744e9803312fa05f40ab8935129e07d40918a7503ee0b1415d81b713650b1644689c104f637ec27a429d806625f40be8157126a253c06689d700aa07d409189d5040a1004446861b0e9627440db89b30576270413d8dfb1492034c11b84f5062e22dc23440d3911a0c9c0e6876901a617c451e41b782fa055c49a894f019a275c4468453036e152444980bd107620f418781ff163e0a2430441f5819a275c0fa894f0cbe188a0fac12313aa03344eb82f3053a0b143a44033824627543ce820500661b1462f89910ee2169c42d819d0e3617a20c8c2f306c610c2019c313024627543ce820500aa03344eb8401111a0b6c01980d501a224d4171837503ea145c29789b300a215f40bd894f008a12a423381910d521864222818b0bc2176c08980cf0aca11ba0c8cc1f07460a1c0c841f580aa0b6c09189d5040a035406882e306ea24d43ce84010e6a3c943548c1f16da223418080cd13ae223452989d30ce619d41d189b3129e06461418ac881ab0e3c73a876b0a5a1aa4792403380aa0b6c06a812313aa1e7410282cf05e6253c19189b3072e0c6c4e08191126a00cc3114191819a275c2b88401008a1c9406c81f50226064436e87ea872f048c4ea82f30646014c17582f100aa1e7410285270a5a003c73a806b033a29ac3f282e28637048c4ea82eb00e6152c19189b305e6253c16780cd13ae015416d80d50f3a08147f489350afa011439281f5092e0c6c01581128647048c4ea82eb05e2) (q (ReplayFast.packedGroup 6 0xec44b487750b4e12f21e6c04d18723f2c24f80b309020f321d3c3a100260334534819f067614cc4b4876b071e12f4217846d05ce003a0afc95d042a21d41d080bd12e629a42c286a904460334200833b0d6a1aec595896f033e004c2b98963009a1a0c0af83b1078e257c73183a709af135c007415f817a30ec4b940198b0e01342c98595026a003c00c815f074d165e1c78c1e8b2b03b42c9c5871f9513ae27585328b0b12ac4b44523809a1a0c291858d191617922b9c6630ed61c1c415856585060f422b1ca2f001d156622583c28aab0514252455382e20f0a2a7c45b078502ae2f285330a0202ac351432f8b060cba2a4c4230785091609982450bcd00663e180188a8b115434f4513828a0042132c265107d14367e88e350665142e06584a48a0f003c3b28d0c89fb332c1d744fb8cc2344a27bc48d089113ce0ce876489cf052c272c46d09491386293845b0bd1137e73a852d1fd113760d185e6871b003c5878f610719006e00d8b0b08de153a26dc1fd1c050e36065838c89b301740778f6709a5135e0a5838889a711bc227800e870b18045fd838489a30f0c7b48010899f1aac4d385350375034e64280d2899729a401d83a0867b281c150833d0585130e48484f2898319cc38744bf842e1c3a204c409001d0b1e47c82c706b112f60d085e4897316ac5818b9e800718a455385cb00061012255c45b095311541e144a784e62c220a3c73f028d0556324815480e32154038442d9f1610b20c9c357032500462d18010894b167c00844939f0a0042065c0cb0021050e0a1801088f7136400844798b36004209fc13f002105160a280108297052c008446f8b8e0042236c5b70021116e2d9801088b316c4008445589ba0042227c5c30021112e2678010888f137c008442389ae004200dc01b091a36da0a3c741028d0556003815480df108c03741ad835a29b2050c6730141110e43d81ba82f305e411e443b8cce1c9206ec34f01b910d63338d70854b0d5c152442d9dbe287a20ac64f0829009e0138434804b0094216442b87ba36ba042ca0d010908c63398230885319ec57f441d86a63fba005c13d0015106e3368a42882f1b9430a425389ca094a19fc363067d039e33680e68493160c124411d8cde0472204c57f15a5100e23c829e813f027c150402f805e020a1fcc91105410936126829e832f02f40cb43f19f6a0852082c105057d0fb68008a6c87c73f0c53643e1941608521e6c4591af50f0e2ce80108467169400840af8ca211c469e80af0da21b4c119433784120cda1d9c3e906650eb67398010843f3524039820d01de0d8419a41b98372087a1d5cc3714650cc6198835312d103360668fd28743033425f4397819a285a1b9c0cd09f50dc606684c2822f033408b436d819a200a19cc0cd0ea1065e0668196856f033415b40f9819a03e2125c0cd04950c0e0668302865703343c44327819a32b20dfc0cd037d0c8e06683aa863703343c7430f819a12e2184c0cd1e650c060668f4c85c703342c942e1819a0dc216dc0cd06e50b1606687a0858703344ac42bf819a26b215dc0cd0b290a860668986853f03344f9429d819a1e7a13dc0cd0f45097e06687a484a303344de423f819a272a11ec0cd13f9089e0668596844b03342cc4205819a24fa0fac0cd13dd07c6066868c837703344f441b7819a1a520d8c0cd0d2106be06689fe835b265c5e18994835307647c9409d87ba02720a7c475029e1d6a0bcc0cd04a205943094171875a18d20b4c0cd018a1d320a7caa70dad051e2f885f3085504ee4418eb082731a24026858d1b2504860668e6f130e053c4d640e38a4e178c20c81f28027004c008407180e21a82069c0cd16a2132c600401381c63184009814b01a6032c13a81210d4e221c42a875709ba03541c183fc8243038c63080130296216c50080d301961d743bc813913c6048439c8faf001e31e40e58c6a82431d7404140d389be1674071875d0106318400980d3027200bc26f8145035a278c5ae82731efe1a9c4f886c50d52137c39c812100d618942768be482731d7427f40a7891a111a009c01309be168a009c0e318c2231c09c80e318c21d7400980a70275004e0718012814f356c1d084d7014e134a09cc0e318c204e426b869d0716356c09dc0cd0eba1de43a641398b4a038c6308a5109a504a61a6894082431ce4302844b053d034e0a5814509be29347778f9d00d6116c00740bf935e26a461e89aa817b038c00840ab8a26141c2f2408f82f206a2041c69313ed01e660a86a50d4218b42868b0880ef0c7c123405d81de329c2b3848d1d7a328419c83f902520cac0a38b2680b3081c21a87db017d01563108556808f0f6c60040338836343a015c21109ce28346734015879a2ca2008c9cf12ce004406689d7002a00cc4d18079129d004601589d3019a275c01989a3002a00443a589d100b230ac24e897d132227641aa8e271c9e23f2015c02b0022350c4d98623002a100c0158015002203344eb864b0cc617fc4e940318c0e2c7c708863a8057005401989a30c3e2744326805912f900862a8870c802b08f44ea820500aa00cc066802b12fa275c4d1888d002a152c01889d9097612f45248a9506fe011c0f887750ee6274c159847b02d210ec3cd894f0e4a0082018c9d5005625f400887930061011e54a84568043) (ReplayFast.packedGroup 6 0x1e7428182f30f621aa444186c510b6065404b46098f62189c42d42898c122e0c14481b487e31b6c33a8c8507e1192618f81468c87004c38184f48c7b0f0c223850a89ef111c27b463788b2350a316c79d0db619cc2978be10e4e0704175806b0346106427085e08c5705345364627833a0f7c21b462586b628a40288b108c3f0d940cf80c7026911be30f867b090e11bc12a4623941a143229dc53b0adf28345a4453b851e208c2b7827681c30bf43b085ef02821d14712853b01c1188626985d880671d846598901193e0bf41e380328c3f239466d80b112420d7c30ec4470465176625485d88c33265458f898c8c2b27e46d840a7888e029c22446138abe01fc1e14611951a250a307c043049a15dc0e289ba879b0dac1e642b1856210ea2e0c92104e1164e1ad82111d6e339c2158ea1141a222c254454d8a722592140cd571bee0f1c4fc8c5f193e125c0e480db0a9a0a021dcc9f9151e169c6af83c280630d041dc8c250e8200c229ecd3f010505560aa81cd1809104e20982c709a50a4629e853b033200a4416829114aa0552209c8f901de07b479e856686e709cc37885c0856b164c20982b506e518360b981228c0f0d044c4421f8b66087c649460388b2157a206c4590ac10b364cc889d130a3dd417e8df70599024e208809308190b3616687448c03169c25445ff8b4e12a400745fd884613ba256c451095912162f78cd308e212122fdc84d0db117ce379800e8bc311b400745dd828612922edc63b0e151766007814b0949175e1a5834d0682254c49c821f1301175655484968b972aa454a45c79d2a2b2c0c2809886d3170c4c783690ec237da2e1c5ab0c5517061f388868b7f068406045bb863e309405242ff8e820bfc04d428185021d121b9c2b106e516962d289a48b6f108c03880108afb258c2be89288b6725841a689288b630c1413745a593c60edc4c941b5836a00922d1c40b081a278c3ba8773156a38fc15583808b3f27d41db8998878b102c206818d078915be284856e8a9f11ec2a7459d970e27aa104c1d90411166e498834d133d0af61a5895084af26bc1a5895a84130824407833504ae061415e83fa8b3336ac2cac9a5068225fa19ec33d0b1e0afa2c9c1750d0d03ee10b80fa80f70ee403d43ab890e15fc37386730a5e243431e8c77098a0eac02745878346107c6e1425984ae096434480508ae7108c35244d78e421c7421841538732135a070c1530486380c3f080e08a8b111c34f418380de108c70b80110786060c52e44d785f200b437780d509ad006600c821487e318dc10583f08997160c0ef42998bf61dc414c877283b7076c10582588843082c73043f18b0601cc1978fd8874f069425580d5074e0e6c21043a7834a0e842118e63018201aa1d0cf9d001e11b41e142f9805a215434f8455088e108c06a800f1cc61a620e4c6cf0c21006600c8968819b1d9431a406f8dde151200cc019071e0e841f880cd067602041f880cd034a132c4b1895d074e0e8405e801305f200640378223080225bc0e489650acb160c22c855f07861794247888e839325cc4af838f10ea07241d1857304f21b1406085650d3d132e1d082f907e2033419d804d038a25a40d2858d0f662d5c780818709490e9e4b483f107420be41d38963038a259402684cb12de02f44b9801310ea033419d81a50b1a2d5c0b18a4905a90e9e2c382cf099625bc4ae8019072602f44b983c700260fc406686630eea1da43868dc5074d161e265896f003225741c983a1017a25cc00982f9071e21d41f88223019a100419d876912d20694217858712c6198c2b986cf0d9a0f441d3870c8b0f01340e2858d10ce2d5a1e6c1a50b1a0f3217cc95d019a02f44b984cb12de338c1f0896d003221d42008cb305f237cc1d145858d3e3d742b2c42300d51556109869e83bf01cc0ef40718296216c038401992ba02f44b984cb12de21d43ae801912ca14e42b68aaf0ed620ac5e686af087900661f880cd12d206942c184590bca145c00c86410742257405e89730eba132c4b7887504460334200876b10561aac357896b07a219bc671870a80330fc4066895d12d206941d080bd12e61d74265896f10ea0cec3b5882b0d5e07fc29989650b06116400c85e511860f0a299ca49179a091a00cc1a5017a071400c852315b1132e4b480cd16e6132a037c0cd07e201bc19d80130d521dac1c78883033e2dcc37045298c0a18342f9828700490fc6534821482bf16e43de406f842a057c06683a1067602f41f88ad912d2071402681a50b1a1ecc5ab8867030e19ec2f385e500de14a421086c2818305142ad81610182111c00843f192c6257443a83a1017a25cc4b786a90446033420080130ae6258c4b783a1017a25cc367801310ea057c1f886a904460334200876b0aca1c34354895d017a25cc4b7801302be1dac36680cd12d60fc41d3828719850e9e28b8969034a25cc43a840107460f1c4fc85a70a6617920afc95d042a02f44b9815f0d6a338c4b786cd002603345348b2b033e1aec43a85850d520cec1d3858712d2160c4b2876b179a0e3c16a843312be175c2aa45878d52161410a86b50d762cac05e897302be338c1d3896f0d9a033453483b101aa257c299c01310ea25cc3ba89690b06259424fc5ab05a90e9e1d080bd00260334534819f12e60cec1e68533074e))))) (q (q (q (ReplayFast.packedGroup 6 0x257400a8bfb0092091c121894304de0aa40b6854101b61a8c180805482ff0ec41ba8401062605fc23482710a610a0661e88bf02ea25941408943028a257400a81f905710a0661e88bf12ca05d443a840104460a044ae801507021a1c14280d4850312ac14042718d5212ac7ed800f0846052c7ff4229985e08b20a2c459094a0514310854909561cea088c6871a8902be14c801b10ea02f44b6897312be338c61e88bf079602bc4b285a905a902be14c896d12d202f44b9801b07c2338c45f85a710ea257c61e83c907960ec4057854b0702352427886871b8a1c541da89290e161aa42fa85f71fb6111c41482711286033c114857b084e196c08842b9876a0e0214dc64b0d8e20ac06a4299803625ba116c4e7043f12ac007417f86ea0a8c61784691a5d05b61b581a5074e2cac1ce80c0827316ac1e58d1e81ab07fc1e882990e1502be7e7801b842a006c06a8019015e1e6c64940d592d205fc057c0bd042a25a400d8019067602bc308829b0b6502be4b9821f12ca25b44b4801b00320c4c37e810101aa2584649834b162e04e44b184710ca215c425c80af0b52376409140d5820225cc10f896512da21d44b4801b00320c4c37e82b91286194c58b854d0ada1b4406a870312be050412387e706b6169c80c896308e23fb41b781ff080a05b41168393060a3cc41bc435b92da25a410f87410af102be2b880ae85731e74179801b003200ec0d28a0d16fa1a0458b40af897202ba10fc21512d2006c00c833b043e073c308829b85362c5a10fc21f003108e623f8483141a20a200dc0bd003505fe58b872702fd04e633f852f0b1a04e40f1804d06c2144422e8f9900d60684291420f81ee0eca0abc19d0f3a14bc2de857f0bd5013e2ae8dc880372c5c11c896906b6139c00d804f0eca055a073c20f1c5d013e29782b9009e039c1c642b98ac6392c22d854f0416142a00dc01b0cd20ae4236814b083608cc6af8afc8837066c236852f14750ae63b2841b02af11343b28669001e006c2a982b90cd21afc7b58156889b006c334845b0aa5106e297858d08360e3620b838c803719a4562844d0036139c1c6c66909860e32226c669158a28bc273800e86b725cc11c8969162e17e437e895f02fe25847a483b710ea0d6a156c95f18ca25741e3871d1bea125a0bfcb170f3a19a428f817e847308544b9823912d22c5c43a896d055a25942a6856d0e0603544b08dd909ea0e5433d828b0be60fca156c239055a25a21bec5cf070104e62978138855b01c422c84a481ab1ad425580d50d22139c42d423992e608e410a429b8f3a1a0417986270e5909fe354873e84730ab43a180950dfa21d44b6895f12ca15344b1814108e21b44381829b0ca2088412382390c861c143f48841072605b428e867b094609fc22685b106f91d0e15689690e863d2443a896d12c2257c4b2854d076e15b433d81410516190a3a1cb170e831e7433f852f0e5a067423685e8855b2c5c2fc86fd055a3d2443a896112be0edc1adc55d0cf50ab64b48b170d6a1cf44b6895f06b6250c156895d0e7f116425583c300fe111c2b380f710ae03d21adc95f0d6a1e7434082f31b421cb4362819d16e6317c21b835b12b91cf63ce8459202d1cee731806b04ce2c2239cc79d09c2283421b472d8d6a0fba394c6c515c91c9e36d86b505f11a460388b790d421a7c2c2854504e611541ce86908e4b169c29fc0710466115429f45f389ce01c425585f288e711b4283431d8d9e072423983cf06390a06409842b1c69084e44182128027004c14042cd80260b3214cc013053114ce009853289fb004c27e45a38026168a17dc01305f51bfe00986fe8e43004c39446e380261b8a298c0130a610dc600983708e3f004c5ac411f8026047a38ec0131bb51c6e0098b84892f004c24b471580261c52381c0130e051c5e0098a948e1f004c5444709802629222d7c0130b5d1c1600988a0876b004c1da404180260102153c013054d0c660098318875f004c1d7466b802619aa18bc013062d1c0600987be8df7004c69946f980262aba37bc0131a351bb60098e248dd7004c6fb46e7802638fa36ec01315551b660098ce08daf004c66a46d180263392364c01315691ace0098bd08d4b004c5e646a380261d12343c013150d0de6009837886fb004c1be437780260dda33dc0130ed5184e35881fe878301c41c480d701aa0b5e269810388aa08ca049c0130c8a040c2f785270c2638fc1e082d70125184e32281d28a4f004c35886f90ed50fbe3ce885b0e5a1cbc293868685271164309406180261d0c1828703052608e4123883900c209ba069c67b01620fbc069469d99b206da2e9c69d0ba61c1a34ec21910a630941e88c070db1096e1e3825b1a3d1a66273851380de2d9215cc1710a25070635486db0d421a7c0e08673143239c435941c18d42070439782b905e91a5622386a68d2719d435486db0f311a4634c800e8d1b1b6c297867316091a1e175800e8b9f004c2e746838026091c0e48a87184108062fb8d910401074e00981d2821b004c0864667802614e4524863b193a190a330c0131056307c2e18a490c8608ec141883b0fa5073e3ce81a5115e073a25cc013097101c60a2888300e1197622c857f0a5e405c2f284a50f3a069a327c6c51e4917b62bf852f202e17b463e80728c9b004c17f8744812f) (q (ReplayFast.packedGroup 6 0xf2c0ba80ac81bb00644f280f112a622541a986fd039e1e7437489390af6025c33d845902b20e4c2f48057136e062c42080dd0a8e224a078c1410a9603c44f38c3d1fc60ec41e58b0d02eb0e040f683b481e3006421583530f3a0bcc313821e80bb00cc0ab805d132e03c44f84157835e28c47cd842b02ae1022078c89908020c4c45b80f112aa05d44f68d57015e05640ff893b18d226e4341804516760a020bac01911320d4c37e81cf127615ec0ac89b9008a114c29040f181e21aac4f682f3037903c6111867b02ea03c4294405d8066191453f805d133a024c355809713e906f600c86e90f3a0d4c313817f8d52216c399405d8c8a29fc2f78033093a017400680af0126025c7ea824d120a0564319804508a632bc7118655039a05b61d7883a82b300642bf8aad1b6a180a04bc79d0bda09fa02ec0190c8a29fc2f783530066002c02e817500a2024c354827f03e218cc60281cb04c2097417688610941024e32285ef0a4e056202ec0190bde0d4c77d879d0dd20bcc313809710b63abc4c640338066152c4c989a50b4a0e442d1403393b6278c02e8a3114fe264c4ee88b70bde00cc36280930d5205665c1854308a213f40cc409380320d4c2a2858b0d3e1a8422a81c7141a0cc202ec22300ba27744ed864508ee276c35589dd14fe278c04989a480bb070c4f18af913b6277400c82f3085600cc362841309a601742af8567044a03dc007852501ab115428a405d803217bc1aa8467047218a402889b503da3c12019cefd187607b41d8833080373bec4cb887d133a265437e80928033085406a801b006625bc02e8019192616cc14a8a2912c62594331816d162d017605e8973003625bc019896110ea01744b2854d0ada047637d810d8e1e190a02ec0d5003600cc05e8b1712de017433189630cca250c4b98ec70e52341202ec05d12ca006c4b780bd12e600cc4b0870f10ea15342b686fb0c8501760198961003625bc08e894305ba02f44b9870f0a9601741f986c9194a1044373838080bb006c019811d1286056406a896112de0b7405e8973021a258c5b9805d12520b6c44d843a82b302f44b9801b12de00cc4b081591f663d243b78edc823b006c4b780bd12e600cc4b0870f162e21d408e89650e2e1b74123816d07e610fa0b6c01b006625bc05e89730dba258443a80d51dbe1b1461d805506fd047606a801b006602f458b866f12de25cc4b0870f0a9604741f98c3b0d9232943628f8b085a2e3474981630701047605e897301aa00cc76f811d0d8a3eca0a2c9f5114a2624183899c823b3b7c6dd8bc90c5d044e0e2846e80bb017426c83e709a5043606a8145162d035605e821512e603544b98313003600cc43a83e112da25844b78ce30d8230f41df837f040e1a1c38a83b50ffe080206ac033003625b41f98b42814702142ed407d8d76108c25583a080970e6c616404988b20eb2019c215006625a42e48048806725cc01980190146259403e804b0c2101f60248a05162d00ce4b9807d0066012458b80a3003621d44b789651252250c2ba8665010a258c336866710961cac39040858aea07bc36e8045010a07fc0e4824718761bdc15840858b5605fa03ec969034a00cc0248b170146006c43a896f12e625944a186650dba02144b185710096257441586a504761534213864312be1abc425867b0d8a0e3c03e404b803625bc36e887512d20124025895f018304e416a4085803625bc4a1866512ca21d40248969093615342b6866715f61abc4af86610096257203ec2f901822caa025c35d15ae021472f82170a9e2f8a019c0a3006625cc00d896f12ca24a436e857510ea012458b82230c361004502895d10561a9406c807d0486200402589631afa0aa41908203037a1c02025c01b12de20ac36e86a504761fac3dc80d90936012c08681128067006c4b7804901462c5c4b483cd01aa25744b9896312ca20ac2b881070d4a08843f482430ffe088c019816d12bd04460ff81c881ab084476f811d10d607ea051c9690092035400c80a30c2209c458b40a38092028c58b40d583b60a640ea804912d218dc125887512e625744b189291056198c06a8943008a077c08881ff03df1abc16c867b050e2b220efc6e7081d03560248969162e076c31b854b03aa25cc49482ad0532258c331895d10ea100411180d500921b147c5862081ab20ac02a80d4822307241238111117d076e4b48583020207540248b170a96180c206848d091e03b461b81df03b625cc4a1895d0dc6257c33b86170a25076e1b5866f05ce076a0eac049162e25a4200831301460a6413889731286199443a8929162e17e42a586370afa258c0228281167604442d68381108a1b3c11b81ef0fea212c0ea4281808222fc65286cd19e60b54234427181461e12137cc251bc505fe6798ca4828b34147fc84870cda2cf426a8566809325b44b480490532192c05e801b12e609bc0a2896519c600647f185ab0b5205fc61d4145828a0062137c0bd053225cc4af826f12ca21d4368849f1fc509be2a58969017a006c14c897319c6192c0248019015e18447f18c3b02820ec41e588290702111c2788dc50d523f6a0bac57f0472180a06dcc3f045902be22c8d4880ab1abc38382830cf501264b6829912d202f44b98c3d00360f8467188bf02ea21d40578b170502152c2d4875b02fe) (ReplayFast.packedGroup 6 0x18dc4f1829d006600e40478a92834700641a9853b0ade0c4422a84d080ef00643a581a3003603e408a800103aa126c0f68397029e18dc0f78201139a27ac4fa84c913121aac57d8a670c760bf40ff826f00ed080604881390402080e36e82d4840324f40a68984829f006c4f18993029e121c0f9ca8f12fd07b600d81a303aa11bc0f6814e83df045424d899d133233ac4ba898f132a3c4c32b866083db006c058846d03bf006425283c3019204fc211833e83ab006c0d1818780320d4c0378a0d083a02b47e8850d10fe085c007803d030e18720d1c019003600dc1b2856f00de006a08ac0bd0346077c354801b022a075433d84b5092a19cc65b8ae108f904560ef81a303aa0454297858d11061aa425e85a70d66073a0f5c1051b922a620efc01b03be068c346811483bf00640f586a90346075424a81150dfa006c30d8cb7032e220c02d867b054e12d423e82b306d20c5a096c0190a5e19cc2c68367009a078c77482310902077c061812c83d70454297801b0ce62e3c17786db0d42218453141df8eca39ec00741d5803601d408a41cf9e46267203ac67314c6085c03a8afd090211b40e6c4930949071e03a84bf033603ac09780c30373120457e41ad803208441aa84c08347006c316811482eb1e740ce846d067105b60e883a282cf00643d884f31cb101ce6a183ab00e5045605e811482bb222c12a4115803619cc08a815d08ee1aa44c9849504f6006c36d872f059e321c4d2415d822a09ec00d84770d5219cc36d879b1b0a1cbc46c82f4822b006400d810f000a04540a7c993126e270c4f1814d12fd045665b801a821f00643398353097e2bf420b8075090200f420e406d80da277a00dc0bd003502a622c854b054e1acc36486c50da61514350869f0702108c22a8163001e39a413485dd00d5006e00c874b0035024e533863a811b00640d283650b0604ca011c08d08b6008c119406780321e741a98067034621cc2708a0c80ab1d2c00c40278d8e015200dc0270036024c4f888a5139a26744f589af0bde19146158dc90a4e132438f856d14be184c0cc884f029e0eba049c027012602a44f24093804e043c013801b0bde191453f85270f1a045404981578272074a08ac98f13163c4c38b81ea812726841c883b70b9e1752030c6a30e3e19142f78ac3060a1c0c0a084ad00c1009e00c801b004e024c4f289eb132a27144c089db05fa0f1c7aa8c3d12a6279c179879d029a24e401b90151cea27e429685a7061d024e013801b012627c44e6899d131217bc17e87008127009c00d80931132265c4c189c70b860bf41e380130e3a0c5a049c027003617bc3228a7f0a4e1e3438a8093012204e422b4093931e25d40ba8f130b8613d2048c15512f5009e00c801b06a6009c4f289eb132a271444a856d0a72276c36881410272190c16a82790726279c33d86e90d520244439806b141a116c20c40918f3a108c34f84ef10b6094c230846d033a362419c40278032006c0068027113227c44e3856d0a72277437c88b7027209f432182d5194a0a8c4f685a70f3a1ba42f185e9061e10640ce81f3001d009e006801b0bde191453f852701262734264871f0d4615b41828199004e297c41a809109f9024e32285ef0a4e29fc006801b093a1e3404982df00863c5432140938c8a17bc293878d009e024c0de82eb0bde191438a852704fa074c65281630bfd013e4e1823d09d2190a019c3b1141a1804652401b8066045424a801b13ca27ac4d38995112a013a00dc033022a125400d89f1133a26bc4c485ef0c8a0e4417e86ed0a4e0ddc1bc81b91571006e0198115092a006c0ab889901e226a20abc033022a006c24a854b0c8a29fc0aa80f112ed006e24a899710fa262c4ba8645003629d40fc8167035a074c0b9815c822b00cc2a5811513d626544c08155878e0bf40aa89f8822b055c019811513e222944ce89890bde191404986ab13ea1bb422c873d031a092c4df80f31282014460281db038e256a08ac0330a9605b44cb8983078e0bf408a81558e3a1b240aa416d82ae00cc2f78645093a1c540e7816d059a0f1c756416d8c8a29fc04986a908b21e3424e854b0e7a0634125805103aa076c0d883ef02c605b41e3849682db19142f7897908a630144a281cd0caa05b444941db80321e74179817b0daa05fa0eac92b023e07f448041cf8bde19142938a7f02ae10040198efb12ea1bb40ba81cf074619ea0e7c0190d5219142f7873d131a114c602818d125a01440e389470c9a0bcc0bd864f0709071e0e6865504ca224a0c6c4590f3a06942c185e682eb00641f1857b006e24b20abc9db13c62774019854b0bde19143c68715132625fc22f82fd02ab1bac1c040dd82b21cfa02ec0af0cb900ce02e803313ca27ac054c9a7132a22547b1804f987a013a019c033015227c4452899d01261aa435580dd13e902a602e80a9021f22644cb89a91f7a03c61c888b71a7e2e242e785b5081502a602e80330a9617bc3228a7f0f1a1c54054809301e237042d7876906f903c604986a901bb1cfc2bf8aad0c06103442d848308fe3ddc07a40a980ba17bc32287150f1a149c53f80330626152c4c5801b06fe02bc6528497040e0864148892d031a05cc41886a30af6043c0aa80a90f95017600c80330a96055c02e89e513d626540a080dd13ce28b461e88bf0762))) (q (ReplayFast.packedGroup 6 0x474009811480ef02f4162807708b212ac25284eb0149024602080bd0002011404880a7012a2bd4059899d13162664086c98f132a3c4c25d810c816702cc4d78ac113e902ce00082b715ea025405981771b922bec6ab89a71342150c32140b38ed202cc4f38f630a6a269a059c6ab0165029e05e82c5014e01da048c041017a0004022801b0c36088c01c806315ea0454048811d828a26ba08acceb0239018e2e38018807301bc05e82c500c6110c01c80a788b212941e188c3014b17a42f18583034d018e00c8e951596333471a4045817a010400082b70036186c02280630d52049c33d838f022a06dc04a811f014a02441c989eb01e627340538988823f00641a984bf04ee0c44268869702e1045605e804100020adc03186a90cf6049c022801b0c36088c08a811d012227ac0798528823b19ec15b898d132a114c294411580323a541ef859280c7011405e804100020adc00d861b01e2025457a8063014a02444fa89eb01e627344c48afb0d56029e30282fd0c91024604881390406029a009c2fd0025029e0a78984814b000457a8095133a26644c68ceb12ea263c4ca8619128e0da432c814680c7088c05e80410802011400d80f100020adc57a861b001a018c4fa89eb137e26243558afb05fe174a031c091077204e44c2870905a9011600c804100020adc00d80451cfe003405280a708b212ac2528063197a1072053c0190082000400d80bd008a384c27b800d014a06dc4f180a706a600cc19984bf01e9029600c80bd0d5219ec1c78e7f005600fc0528459094a1524064833e808b006c05e804100020adc0788045001a029c22c84a500c71164029801b0a9602f405580f91242159c233806302aa05a2055c01906ca160c0d28cc10119029e2a58001056e278c052810112fe276c37183c7023e3f5427c4045803601040008045001a1184078806f017a015c052845903be12942a481fb030e1a82052c11513c5015e037805708b2132c2c181a5094a152437881870155015e00c80bd053a14dc2fe8e7500ae1bd40cf80c705ce058409f800e80af006473a806b067e0bb438c80c2808b02f4053825308c901060208001008a0294354867b0dfa006c0e6809515ea015c25a80bd001a0ee446a4057801a00641c7813707220e4c4cf89a71292114c5388cc300ae02ec0e588410622224c1ab892e814b073400d804500021b6c34f86a11abe029400d86db039a000434f8d5f08461a840378041008a0474283818709c9073600d8041008a047436d86fd017a186c22c81cf039a1aa433d84b5001a37240ea41cd839a006a0eac14f135d073e00d8041008a000409b811d015e00340e786a91b92267c4d3892f03aa25220e7c01b0082011408e84590db60736037869f0d42108c0e0c4a5030f15140c3806b1f0e09ac249800e830f151409f8f770285047605e827b038211da07fc01906b223e410b890901863d2a022c04100361b6c000879b0cea065c02286b30b4e154a047c6db0cea154a022c6750db618d44868a2f171a3a4c26981cc8083006405e80010036023c08e8053030e1aa435b88830d7239d40ad80ff0002025457a867b008226744f589bf12b625044e6898907262c7c0228db31676051a020c001044e1bf402085a7039e1e7426e41cf8036186c4bf814f132503fe00c8365033e031c09586e103ce061407f415b80321adc73a86b91106014c05e835300ce0b8c4f1861f01f6079c019815b0dc1061e04780010036047436d869f0d4203c46af80a58c7218fa020c0011b62006c30d8615194a22fc0208979128a24ac1e586d70149047600c808f0002006c36d83630f3619d4179819705d239d407e86b9023a0144779886102e2293a08ec01900020bcc00d80d112fe0ee44c940fd8db61552047c0010036023c09b80bd0c3603f408e86a91106061c00681cf13d626fc4ad894103ab2c7c5388cc30be217420e7c6fd022a053c22c8979128a2604495841908a6145c21a418780361bf405e861b031a00344f1814f12fd047600d808f026e1b6c37e80bd0c361a7c350854508460a3c31c863f08ce003408e80f900c6053c0b4c9bf12b603cc6898940829f0bf41e3871d0dd60c5a08ec0191cea0d9418880c3018e12da031c979128a2604031892a822b25fc112825a81fb006405e835301e21adc4418e7500ce278c01984d7158a1432078c01906a6061c037856e811f1b6c33a8a2f171a2bf448684d31d260d7c24980b9046605a4109400180321d2c05e80fd022a000457a808f023a110c35580f0823b03f408a800115ea023c33d81eb096a07bc17e8dc91356269c00989ae81fb006c243808f0c6e278c0f98992811f0454000801b011e00141cb80fd024e03c40e7800103d619ec24d811d1b920e4c4a4866713410476000898b131e3c4c08e40f1822a03c44cc40fd822a006c002808f000233ac3b48af501e21aac2678f6313d503c608a800113ea279c059c9ab0b3e03c2047c1150002006c31b807793b600e623b86ab13bd001607e8018800302f400c874b003201dc3548115003600e400280f90cf6000404781ef072608044e689eb13ea13244a08989005e299c06c82fd03fe0c7c6bf8246811f006c31b814e8073006408a80771cfe006c3548353085219ec1c781a3007203ec13b83111af213440598455083900e600c842906a6) (q (ReplayFast.packedGroup 6 0x43434587828057001c000833b00560106020810f1d660182048c38f0cf5010600c86230dca123c2dc8b3f0122010407a84cd10e500ae4f18055000e3acc000802b023901860ad80f08057001c0158001067602840308ca50b4e3acc050805305c615bc04e85090785027600c85a70c3e2f042b7809d02622f8c65e847b0465027600c80c31e6e11ec2d040618032000419d856f076202b4549821717c6122c23d84491c2603c2015c007000200ac03080d501de0272030c0070056000419d80610239027e65b800680c300646508bc111f203bc1d88ca50b4e3a32015c6751d8e0bcc31240078032000401580e1092a038c003874b0002027c054834112ea260c43c897b13023b4c2f780608153262c4d489a712ee17bc17e82fa813f027c1a08104800f00643a58001029e001c1a089751306372435480a8800f0064000814f0b1e04842c18223110226a44d38645000e078c34481ab0819053e2ca800081c7181c4d740e18056000419d80e301c20fd412b824916f600643a5800102b22bc40a7415992aa0d2c4d4414f80021b440a7834b0e2e37644a38953048e184c6e4414f8da2262c4d388b7028204e421e41498ada2dea070c019005600040ac8161029204a407086450e96053a070c0190e962bd4000815d069a262c4d380e11341057657a892d126624bc49c88b702b9058600c81590446038c01586fd02020a9402a8f9b02c2025457a899713e227944e389a91f7a0e445c488b70a721c242e58b1b0e3e0164157830506ed058604a8161139a27ac4df84c908e23fb42f78b1914be2a9c3064161812a2bd40038dd902c227144db870902c905866ec80950bde1c5400683b7072234fc0b081650baa114c0b7828906f105962e5817c82c312ec57a89b102bb172c0e94007800e267a0acc0190e960064000802b01c6002c0a481590032000401580e3001604a400c8001001605242a5822314fe01742cd8007069a175c6ec892d0bde114c69f83b70722182c144838102de0de2003c98b134e17bc52a88b70c16074c04d827d000e06cc652816f06290566322814f92720d344d34129825226ba0a4c93b069a26a2071c02b01c6000409dc2bd1349038e015817901c600644ee89e302761d2c4ed413b95ea17bc4c989c309d20182071c02b0002038c4d2834d126d038e00c802b02ca0b1c1ac80ef09a60fec2b3818100fe08ca04bc85b11061cca015c0190276025c015879d00020cec0718c8316c200dc0d28053028b011446584371cea0ec429682e4808b0064175813f008a052418740e3803204ec04b802b00020cec0a180d501c6008c3a580190dd21e740d881bd0289038e000813b067600ac04b80e3004700640a180670f3a0bac178813f00d60ce40ba8425001e112c11980230192079a071c79d00020cec0de86270cf60e3c21883dd141a04fc071414380321ba43ce81a5115e17a409fc45b0bc104ee09f82f300561e74000833b027620440a1814f0a5e1a240a24157803239d42ef8e591e8e0b2c485414f803200ac09d8143027e1e74028817b0cf60e3c0a78e5882870064179879d0d52140c028817b03b611b40bf413b803204fc04b802b0f3a000419d8037007602041d28e750a5a0c3c236813b07fd04fe00c874b00560bcc0de813f028603cc2ce414380560bcc000833b0f3a182209fc00106760bcc0de8019027e1e742cb8191141a116c0a141458cf60e3c0ab413f85e6069439c4097803200ac3ce8001067604fc04b8c83006e160c0d28053026704cc07685cd05d6051421c4097827e00ac000837b012e03564ad834f1281025e00c8055012e05640d8845900ce1ba43ce8001067619ec1c785e902ae0bac178841f01aa01ac056844b004608720abc73505a610c20aac0190b06069404081459ae639d209fc13f0056000419d8459028a1cf402881db003200ac028817b0f3a19ec1c785e9029f06440ce83ff0596161a0a2c01909be02020a1c0670ab2006419f80c9094904fe015813d885612ac06a4137925a0d1c4ba412b916e074a015c01900561d2c4ee89db13c6264c44889c30c8a038645b81568057000401580e1023f25441a2897e81c300ac00080e101ef25fc1a3893681c300643a58223005600342a58101006e3e6c53f89dd13b612bc4f189b512fe117c2f7871501c20a2404d83c702e607f4192402b8056000419d801901ee113c254411d92a20d3c49b40f7941a035405682c11a160b2434a858a80570064000802b08560354179833b09a603dc112855f0ac212240eb80f5065a076412c40f7803210ac26980d501de04f42b38489018602e40a18549067d035600c8e35083900ae11c842b09a6159c07b800f0a4a1b7c06a4013802600ac0db410d80320d541088acb14523ae4028820901e9027604e84d3012102ae0d284590b0602ac2f288c3046502ce29c86428003015400040a7876232944e684c91b31029600c835315263f4443f84a508da0572048c01906a60cd4549856707be2c9a022c0190f3a0d9406881a505d60bc42708433001e0614236812b061e031c7e640419d461ab200dca73024d004e00c8353097e2474549850d01ea1bbc4864001800202f402082b7008a02443548177024e01dc009809501662674086898a8027006c0008041017a0adc022809100ee1aa433d812702ee088c0318443096a) (ReplayFast.packedGroup 6 0x5e00c8001001a002c1468037036e014c0d283650ad202542bb8135016a11640568ba102be02a40f240158032002c0068001053a005401b89b513b600641cb840100020dd457c81530d5219ec0938cc3074607444a8401580320d941cc83d50862042c809400d817a006405b800b0002005c00e82b704461004080800d03e202b453f803305be14e403086f90e0603142388fed019e204c75680150246009c14d403380320d941cc858308b201240f082ed0b02098408c8560803b006400080b7001615dc00680ac802f002c000800d00162be2006c019073200fc0a9400b80320004006801706ca0e6400e8053001606943ce80d1088a10cc1ec85cd0089007600c8001001a005c1b28399006e0f5467e80a100962fdc44181e71c72046a006c01900020d941cc8081001600641798399152e0f6c3ca8bee80170064000839900e228744f183b10e4a3292003c01907320f02000c0bd00aa0064000801d0016163c12b83f5000e0cec019809d0002001c00e800b04ae00e40a48b7b15e214e437c870305aa003201cc9ab0696255a019cdc106960542005c0190e960064000801d0016048419d80070056084474a8acb000a1a2c3c18185021a35342488ea0805704a46e0834d1209002e00c874b00020074005800708060404111802b00ae110c01c86ab0cf612d41a0803280af100c1fc86571a6900e6000801d01c61254003840308863294355867b096a006c6e28341021203044d0402b803a001c01581c500ee00e2015c019000200740058495000e02fc1a081e880170074003800b14520a5400e8062801700643a580190446001c77d802b0016023a00ec0190e960072012c9450a66253200ec019003a001c000833b010e015c06a8c83004a01a42558a0d083a3f4443f813f094901a631b801280af0064003801d08020004080809107da2d8401b806900ae02541a28879130a25e44bd8107018101a600c8007003a024401b81b700a6000419d8069010e06942c1832f011a04d40f280ed013602a600c800f1e9e3dac1f2830d085d026e0db848f03f618d2048c001067601a404384ab0add01a600c8087003a001c0008efb00d20b7c1bd844116c23ab43198345013501a61cb8af10a7215b403489f112b627ac4fa8485156617bc53a86ab045e297c044c63b0e19021e00e8001023a0004003801d023e0cec57c856f08aa1bbc509867b071e068a012cec9069e054200ec401000e00041118087004a2044044880900aa2bac00e86ab0cae126c33d8393024e355c1e881ff0e0e1c3441e86cd0a35007640482b715d61aac33d852908a602a400e40258032088c2008101016e01540128033800e000415b81150066015e04a8af5056e015c57d8d57043207fc40b8351078e27e42998497136227140b784530d5614a44924057856e26ec4f38453116e0eea012c0190e960092019c9eb01e602e44fa4025800e00940198459003202dc2a48056810f006401280330956021a044c1370001009602a80190122088c00380011df63ab404480b7015a009404dc1af14fe031404d8f10818b06bc4f689e508a602e635585290cf5026e62f89f9078e050451684970bde05cc26d809a815b18cc4df409180321d2c0198223000e3bec09e808f85be009629c81af00d227c44f589f5156617bc293871f004901a60d78a7f0e1204e416a89ed0256279a030c9f113d626fc24289f4806700643a5803300c2001c4f1899312fe2bd41e389f90d92277c24f89c280c300cc00080f70032001c047806100ae03a4034818280af006473a8465007e13dc02b408f8066044c0304033803201844f180331d29022675683471209018600c874b00572be4003c00100c200ac003849501c60224048858f0242016c65285a7011d0246000858f07e2048202dc01900b6220c0964089800200ac2cc80618032018401580010112320c01b8091034a1e740298b6106760512048c0890056047c000408980320184015800700020cec33a82f301121e7401d809100a205ec39a876502ae06741138d7281231a4c0488166807700643ce82f30cea02dc01d80811cea14b4611876503120c3a044c0010056022407b40a9868e25e2044c02b00c2001c044800106760b8c00c82f30cea03f444180c7033e1af40978c850469022600c800700c200ac000833b006e0aec36d8675015206e400c82f30cea0ba473a808918de298c25982410e620c44062888281530064179867505d239d402a8ef301ce3e841188861001e01ac0ca88430152120435084630e46131a054c4c50e46299204fca2b0031018600c802b00020cec0308c83006e014c04f879d034a160c099409f800200ac08f80618032001c33a82f300c2027c3ce807300a205ec33e409f80020184003833b011219d404f805101ce0894562800f0152093c1af40a989a60db2030c007032e19d403080ed0d1e0332030c00106760184044c01904160222030c67500c202a4642800e815302a4246890d1ff2159a054c0190186124c05c40618cea2b12015c019000200ac19d800700c221bc05483f5015a014c36d84ab169202640cd80eb03260cd45bf8883042e151406140ad80320cec339858d038d02a6000802b0676001c437813a80c30064015800700020cec03083f5013b3284163868b178a03bc54e80fe80c300640d68e951596)))) (q (q (ReplayFast.packedGroup 6 0x1abc57a80430ada03cc05940438d5200e4005808b011a022400089a112f60ef4387851302c6125a01cc0310bf2022c019800b0042023457a858f017a26ac4c28e470aba00e2018c08b001600840468af5017a022430d804300b2018c33d84ff135e0f4c4c489cd09920e545eb8bad0ada06645d480310bf50166045803300162bd405e8e870d561abc0734043811600cc0058021011a2bd42c780bd020227d44d58957130a391c4e48f150086279c01c8703051639740a386ed00b1023602a8001011202e40348021017a022c005803301de00e403184ff135e0f4c4e688a509920b742b6870d0cf6299c36c838f093629c40db80bb097e144c05080cc80c700e4010806315e215b429c867b0e121c0c08180630ada002c29c87030cf61c240008375134e25241d1865905b2212c38686cf0aa1018e045800b138a26844448b7b129a0b7425d8d9b175a1c3c36686ff00af0dfc37384108073008405e808b001600cc08089f51356255c01c889d1392010c33d83950e1202cc10d837f0e2e0b4404f40218112002c019800100c6015404680210c820adc02680b700ae195c27f866b01bf169c31e405780660224000806300aa008415b804d001602f4162801b011602342c6805701be09140c5867b15ea0fe44fa89ab1c8e27243078395082230ec15580b281bf1aa434c4021811a015411180bd0116002c06f80f5004213fc4d780e31312273445284c90ada19ec37d8a670a52081c17b845105520c7a010c0e915e215b429c867b0e121c0c08180e90ada14e400587030cf61c240008375134e25dc1d1852910560a0c229802081d3022430d808b001627144d0888912f60d041de843f0cf612ec61d87fd0a52081c074831c81eb037c046808900aa088c05e861b0116002c01989f5135622744c28e47080627244f38ca50cf616a41ca82070a5230ec2dd80e988a20aa206fc055017a022c00580331d0e037c35586af112a039e4d389c50ada1c3c05940df800200cc044805501de058c05e8e87011a022c0058101135622744c28e470806272478a860f13ce1ac430984f50fda063c53e8c3a8113015404480f701ce022c0058033017a0b7c57880df01ea13fc4d7851907a6121407440df81ce002c019808b05be15b433d853915e227d44d589ed13ce1c24381839508ad022602a808b001600cc05e808901fa0b7c57880f5135e0c6428c4089817a03f411180f701ce022c005803305be2bc433d80ff01ea13fc4d78519090a037c1ca84070111040e387874681ff002c01980f7017a022c16f80e70ada14e4000837514ce03d427f89af0a320ad42f78ab30d9606d438040f581ce002c019856d0cf614e407a8dc081fb03dc073808b001600cc4fa89ab113a27b44e4867b072a015438b81d313cd03de0198055035d03ce387882b12ed039e02a808b001600cc05e82df1d0e15b457885391b821c2438b80db0d5e1c3c27a40db93ce27b43588456813f1fc4551408d80c6006c06d8000811700cc00d80af017a002c16284590002160c01b84e70bce178c0d084e30a020274035800f04ce0e1c781863d011a3982027c0bd0d520124136809100f1006e02a809f0066002c05e89e30036277c4bf808b138619ec578882b134a0e54027408b8066027c00580bd13c6000400d80e701e6307c1c78621011609cc3788c2f09323c0c34e40f3813e000407380f18c4219ec13986f1071e006434a80cb0715027e019806c8037015400080e70172002c079809f0066097c07889e313f60e5c00d80ef0cf6277c4e189a509d203d638783950c8503be354851281730fa405c409f80d2000404f8ca101de083c59383b107d6159c65589e281e7039c0348001015202d461f821107620fac1f489e3001e30ec362863f0916009c5f140f187d63fdc5b780b9112d03a606f871a81cf01541858033817a00ca00cc1a9003103860bd801881ab1ba400c40d19bce0062067c0d1003103360f38018818f287400c40c5883a0062061c2a5003103060618018817f064c00c40b99ad6006205bcee9003102d65658018815b39d400c40a99d2a0062050c7130031027e47c8018813b356c00c409b86a6006204ac3a5003102461cf8018811f0e6400c408d83ba0062043c1d9003102061b1801880ef0d5400c406986ae0062031c367003101861b2801880970044000403f8d521a32019c0010066004600c8071002208b4211852a806f11641e14033801600a600a89e3003b00040068017803201c400b400d800201c4006838b01ae0e241d88ab707fa30ec11981850d8a007200ac01513c5009e00c81d90cf1005600080710de6005200ec4470d36027c2c2401784ea156c6ad86b70ae50056006800100e20e241d883e9194a003c2d38102801b00640008d5b0d6e16da005c0190e9602f400c84010002002c0068015051a005c4c0803713d6279c4158953068a26dc1cb801b036e0dd400e867b0746212c01388ab0d8a29dc4f2401d80321aa4357815313ca08ac20a83cf1cd5005e00c800b001a0e5c0008015051a00dc00b801b034a00a400e401b80362272014c39708a61004000837500521aac33d8cc302da14a2014c019080200041ba8957130a00a44f681530d5219ec0b68cc28053114c0fc85ef19e22f0c376846b005100761cb89bf015a22144bc89bb0d56150c33085651361) (q (ReplayFast.packedGroup 6 0x6c11f8015040a000c150800d024202f4041800b029a004453640038002003415f800b0036000c008807514da162400186db0d3e01bc6af84730031006e000800b08b2003415f8019800200445368dc900061b6c1e1842308aa1aa40e086a0802b000400580bd001a0afc001801506361b6c0088a6d0032098c338401980020afc5368391022e0dda00ac0150032002c006800300d202f436d879b002212ac0298b49013203ac0cd80bf16fe0cd444182170a8a030200cc00b001a000c02d803f00020afc0088dc914d90056005800d000602bc2c18603081a123c24680ed0d1e30dc265863100061d9405e80111eee39a41fb8124801b000405e8083001a002c00a823f0032081400d8051003a0b0c008800105420d0c315401d8f3a000c33a82f301c21cd40ba87648037002c316800280330054005879d0006018401d803500a601140678095015a14b4187846d012d0056000800b000601cc0dd800d0656000400a82c30006063407c807304a2116400bc4a500020814490856708ce13ea00ac00300e6063402884590f3a19d417980e10e6e1cd43b2819d0e210036001809b0082002a001c0bd00aa002c0088001002a000c161800d002e06ea00ac00100060b0c00682bf14da00540df401780020afc5368001000e07d4041823f03ee29d40ff80170b5616a41234003800229b40fa81bb0bde020c00c82a1000612c411f400380060064005865d08b200dc252807f1242159a00cc001001a000c00582bf14da005400b85a700ee12ac1e184a5088e21fc00c800f041a0cd200cc07703020cdc2494017800214f200ac0010016003415f8a6d00ba09fc6e440038002002c041800d057e29b40fa81bb0bde005411f853906e2000429c8101044606ec18980c304a2191c238856b0da234fc2d58001037617bc0018556802b002c2c18459002a160c14940158a5e1a2402684c707520f0a006c00b0022000400581f5037617bc0418a6d001a0a8408b80150586005c380823e802f00040fa8001078e06342e28204802b0004006800b03ea06ec2f78015047e14e41b840158102055422c80370956129422385c0801b002c04d814301aa019c3ce888301ba05d404b82f30045002e0008daa800f2984000c055000200341cb804b12a2197c4ed400180aa002c003800d056e005400080d30162023c618804680170154003800d056e005400283f9002e00640058015000a0004014811301be37e47854019805e27aa00bc0010042006a003c0bd000e006400a4007802a000400f8001000e006a00ac055001a06bc02581c3001b015405e801d001600540068017004a009c17080330cf60e3c000800b01f200e4000800b094a17641e180c9005a108c05086c2804f000400a80270cf60e3c02180310956129c1164031800230c40728031036e3db2021c63d09520e0c5fb40318002002c61880e5112e144c22a85050a1e233c2768322804f00040188014804b005c00d8001011e002c04d8ad0802f0054000801d001600340108025002e19ec1c786210de209cc06b86a70932248423c8b53036d0096000801506e6188200ec001002a00a400580f9003a009401380330cf60e3c31e80398b4e30c478581fb007208b413980d708f21a9a01cc9e3138625fc2c889368067000400a800d00631aa4016822d00d900a60438420804f0844000800b00ee02d405483e9187e003c43f80051d421a146af8232804b007400a8001003e006e000800b0036176411684e90b4e270c4bf8c5d126d0076012800d002a000407880178002013c036400d8002005c0064019832e1e6c00e40178002001c0184015817a002c00b8905002a006416f857514fe14e401983f5004e00a44ad89eb13e23a1c4fa8a750652024c5d64029801624142ba801514fe00a44f689550df6021433340298aea376401484bb016500ce00b8af9000200ae00d822c80531b444a989e7145a0b7436080a28033005c000802515f2012422c809104da01e43108037001218f200bc001002200a400080710016005c00a808f003614fc75a80c70b4e04fc1d88ca512fe256c4f88941139a07e40324017800201c400b804901223a5a00bc029000e000200ac0bd0066088c0058019060229fc00a890505be00ac29c80171d5a0364181805f004e00e433d8395040e06643fb82970552316c23a89e48073002c4828e870ed21c5c1de83c501b5009e6e089ae802f000401380770c7a2be42d3822d16960f9c1068bde802b00cc000800d8022005c00680010022005200cc0390002188457c827308b2006431e4039800200cc0388011002e00e4006c00d13c500e603b820f0de60b5c00740338002006c0128031045a2be2018c00100160c0404780710a7e3ad406385a7014d009600080218c42006e1eb827301a1002e0198021001601541cb400b804202f4045800b020202342c78af50072010c33d801b135e0f4c4c489cd09920e546cd82dd0ada086c0ff8ba90fe201ec208818f148a05ac5a5401b8002006c0058021011a163c021808b0cf60e3c2df803915ea00c402c870f072a07fc0128d9b05ba1b3402b81c880b30dd41d1827900fa01aa021c0390062022c00d800b0042023457a858f000202f404481010d521abc02189af07a60b7403e8513043602740b1814b0fe20e240c78b948087002c045808d0072) (ReplayFast.packedGroup 3 0x340008014800f00045368083003208fc00782a1000e00343528202801f004404d800b095628342b780c51fa203ec43f813f001e08cc223803c8033004400086371b55001605e80550002001400c8082803b372415f40198006000419582b7000206ec00c82230a52307a002c0110002020c002801d063630ec0088001000a020c00e82bf022608fc15081bb000e003425d86a50221005615f801503750076000801d005636aa00ec00100220014150811314da317c0068001047e1b3400dc00d000e1a9416a4019801a0004766401180aa004200acc2b14d900460018001017a0c22006c00300020a7a001c0550002))) (q (ReplayFast.packedGroup 2 0x1c6d58005036e29b404186ab001e08fc00a801300390056006800114da1b7400d82a08027004404d84ab141a15bc052400f801a00046d5800514da0b0c00782bf076e0e44651833b067a0d241248204801f00040018011037609446d58459000a014c19582c30026003c1258016801f000c0554007800e) (q (ReplayFast.packedGroup 1 0x328c1c780110de20044001802d04e6035c34a86a70196108c00486c2801f000c000800d000a0b0c16e8397037608a43628be8800f000c00680010376) (ReplayFast.packedGroup 0 0x15405e8001001a001c00282c3001600ac15f800f076212ac193833d045a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469673 : (runProg 6 (evenMask 217) (s2469673,get4 s2469673 0) p2469673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h46 h58 h59 h62 h64 h117 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469673 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,Z919,Z1587,Z2554⟩,⟨⟨(R u71 Z302 71),Z3913,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),Z1775,Z2686⟩,⟨⟨Z527,Z3990,Z527,Z527⟩,(R u57 Z1232 57),(R u71 Z1988 71),Z2863⟩,⟨⟨(R u71 Z726 71),Z4070,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2255,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3611,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z950,Z1622,Z2610⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3933,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,Z1817,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z560,Z4010,Z560,Z560⟩,(R (R Z1346 u59 59) u155 155),Z2038,Z2898⟩,⟨⟨Z778,Z4092,Z778,Z778⟩,Z1513,(R (R Z2326 u110 110) u125 125),(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z980,(R Z1661 u161 161),Z2647⟩,⟨⟨Z448,Z3951,Z448,Z448⟩,(R u71 Z1148 71),Z1848,Z2792⟩,⟨⟨Z612,Z4031,Z612,Z612⟩,Z1382,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z811 1),(R Z4123 u45 45),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1544,Z2418,Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3897,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1003,(R Z1743 u106 106),Z2663⟩,⟨⟨Z496,Z3972,Z496,Z496⟩,Z1186,(R Z1900 u69 69),(R u117 Z2836 117)⟩,⟨⟨(R Z682 u110 110),(R Z4050 u26 26),(R Z682 u110 110),(R Z682 u110 110)⟩,Z1409,(R (R Z2219 u105 105) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z882,(R Z4144 u48 48),Z882,Z882⟩,Z1567,Z2479,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1601,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z310 71),Z3919,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),Z1783,Z2692⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,(R u122 Z1308 122),(R u71 Z1997 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z732 71),Z4076,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),Z2259,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z957,Z1630,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z376 1),Z3939,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),(R Z1824 u164 164),Z2753⟩,⟨⟨Z569,(R Z4016 u26 26),Z569,Z569⟩,Z1354,Z2048,Z2902⟩,⟨⟨Z787,Z4096,Z787,Z787⟩,(R Z1530 u126 126),Z2399,Z3318⟩⟩,⟨⟨⟨Z163,Z3757,Z163,Z163⟩,Z986,(R (R Z1687 u105 105) u113 113),Z2651⟩,⟨⟨(R Z469 u106 106),Z3955,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1155 71),Z1852,Z2812⟩,⟨⟨Z619,Z4035,Z619,Z619⟩,Z1392,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4128,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2422,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3901,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1034 117),Z1748,Z2674⟩,⟨⟨Z504,Z3978,Z504,Z504⟩,Z1196,(R u70 Z1944 70),Z2840⟩,⟨⟨(R u7 Z694 7),(R (R Z4055 u26 26) u48 48),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2223,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z896,Z4150,Z896,Z896⟩,Z1572,(R Z2485 u110 110),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R u65 Z25 65),(R u65 Z25 65)⟩,Z933,(R (R Z1612 u64 64) u160 160),Z2579⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3923 u48 48),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1794,Z2697⟩,⟨⟨(R Z551 u140 140),(R Z4000 u48 48),(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1316 u89 89),(R u71 Z2003 71),Z2887⟩,⟨⟨(R (R Z763 u14 14) u48 48),(R Z4081 u45 45),(R (R Z763 u14 14) u48 48),(R (R Z763 u14 14) u48 48)⟩,(R u62 Z1485 62),Z2269,Z3297⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,Z963,Z1635,Z2630⟩,⟨⟨(R Z391 u137 137),Z3943,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1127 7),Z1831,(R u62 Z2771 62)⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,(R (R Z1370 u89 89) u123 123),Z2059,Z2908⟩,⟨⟨(R u1 Z795 1),Z4103,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2409,Z3322⟩⟩,⟨⟨⟨Z189,Z3823,Z189,Z189⟩,Z992,(R u42 Z1701 42),Z2655⟩,⟨⟨Z477,(R Z3961 u45 45),Z477,Z477⟩,Z1168,(R u117 Z1881 117),Z2823⟩,⟨⟨(R Z628 u69 69),(R Z4040 u48 48),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1396 u26 26),Z2188,(R u122 Z3089 122)⟩,⟨⟨Z858,(R Z4133 u45 45),Z858,Z858⟩,Z1555,Z2430,Z3385⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3905,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u117 Z1043 117),Z1754,Z2678⟩,⟨⟨Z512,Z3982,Z512,Z512⟩,Z1204,Z1958,(R u117 Z2845 117)⟩,⟨⟨(R u7 Z703 7),(R Z4060 u26 26),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1426,Z2231,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z900,Z4157,Z900,Z900⟩,Z1578,(R u57 Z2496 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3598,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,Z1616,(R u122 Z2587 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3927,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),Z1798,(R u117 Z2730 117)⟩,⟨⟨Z555,Z4004,Z555,Z555⟩,Z1336,Z2017,Z2892⟩,⟨⟨Z771,Z4086,Z771,Z771⟩,Z1508,(R Z2275 u106 106),Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z975 u148 148),Z1639,(R Z2643 u113 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3947 u26 26),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1139 71),Z1839,(R u117 Z2783 117)⟩,⟨⟨Z592,Z4025,Z592,Z592⟩,(R (R Z1374 u89 89) u123 123),(R u57 (R u42 Z2067 42) 57),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z804 1),Z4107,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1539,Z2413,Z3351⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,Z999,Z1722,Z2659⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,Z1176,Z1889,(R Z2832 u53 53)⟩,⟨⟨(R u70 Z667 70),Z4045,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R (R Z2195 u59 59) u171 171),(R u122 Z3094 122)⟩,⟨⟨Z873,(R Z4139 u45 45),Z873,Z873⟩,Z1563,Z2469,Z3412⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3909,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1057,Z1768,Z2682⟩,⟨⟨Z521,Z3986,Z521,Z521⟩,Z1213,(R u7 Z1974 7),Z2850⟩,⟨⟨(R u71 Z717 71),Z4065,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u157 157),(R u42 Z2238 42),Z3245⟩,⟨Z907,Z1583,Z2541,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,Z921,Z1589,Z2560⟩,⟨⟨(R u71 Z303 71),Z3914,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),Z1777,Z2689⟩,⟨⟨Z528,Z3991,Z528,Z528⟩,(R u57 Z1234 57),(R u71 Z1991 71),Z2872⟩,⟨⟨(R u71 Z727 71),Z4071,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2256,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,Z1626,Z2613⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3934,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,(R Z1820 u164 164),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z564,Z4013,Z564,Z564⟩,(R (R Z1347 u59 59) u155 155),Z2042,Z2899⟩,⟨⟨Z781,(R Z4093 u45 45),Z781,Z781⟩,Z1518,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3313 u126 126)⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,Z981,(R u65 Z1670 65),Z2648⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,(R u71 Z1150 71),Z1849,(R Z2805 u126 126)⟩,⟨⟨Z613,(R Z4032 u26 26),Z613,Z613⟩,Z1383,(R u46 (R u42 Z2122 42) 46),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),(R Z4124 u48 48),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,Z2419,Z3373⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3898,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1004,(R Z1744 u106 106),Z2664⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,Z1187,(R u70 Z1935 70),Z2837⟩,⟨⟨Z686,(R Z4051 u26 26),Z686,Z686⟩,Z1412,(R (R Z2220 u105 105) u123 123),(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨Z886,(R Z4146 u48 48),Z886,Z886⟩,Z1569,(R Z2482 u110 110),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,(R (R Z1609 u64 64) u160 160),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z311 71),Z3920,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),Z1784,Z2693⟩,⟨⟨Z538,(R Z3997 u45 45),Z538,Z538⟩,(R u122 Z1310 122),(R u71 Z1999 71),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z739,Z4077,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),Z2266,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z958,Z1632,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z379 1),Z3940,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R Z1825 u164 164),(R u62 Z2764 62)⟩,⟨⟨Z574,Z4017,Z574,Z574⟩,Z1356,Z2049,Z2903⟩,⟨⟨Z789,Z4098,Z789,Z789⟩,(R Z1531 u126 126),Z2401,Z3319⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,Z987,Z1693,Z2652⟩,⟨⟨(R Z472 u106 106),Z3956,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1156 71),(R (R (R (R Z1876 u5 5) u38 38) u45 45) u53 53),Z2813⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,Z1393,Z2170,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z845,Z4129,Z845,Z845⟩,Z1550,Z2424,Z3380⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u117 Z1037 117),Z1749,Z2675⟩,⟨⟨Z506,Z3979,Z506,Z506⟩,Z1198,(R u70 Z1947 70),Z2841⟩,⟨⟨(R u7 Z695 7),(R Z4056 u26 26),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u42 Z2225 42),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z897,Z4152,Z897,Z897⟩,Z1573,Z2486,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,(R (R Z1613 u64 64) u160 160),(R u122 Z2581 122)⟩,⟨⟨Z315,(R Z3924 u48 48),Z315,Z315⟩,(R u70 Z1093 70),Z1795,Z2698⟩,⟨⟨(R Z552 u140 140),Z4001,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1322,(R u71 Z2004 71),Z2888⟩,⟨⟨Z766,(R Z4082 u48 48),Z766,Z766⟩,(R u62 Z1490 62),(R Z2270 u106 106),Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,Z1636,Z2639⟩,⟨⟨(R u65 Z396 65),Z3944,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1832,(R (R Z2776 u38 38) u53 53)⟩,⟨⟨Z578,Z4022,Z578,Z578⟩,(R (R Z1371 u89 89) u123 123),Z2060,Z2909⟩,⟨⟨(R u1 Z798 1),(R Z4104 u45 45),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1535,Z2410,Z3324⟩⟩,⟨⟨⟨Z190,Z3824,Z190,Z190⟩,Z993,(R u42 Z1707 42),Z2656⟩,⟨⟨Z478,(R Z3962 u45 45),Z478,Z478⟩,Z1170,Z1883,Z2824⟩,⟨⟨(R Z630 u69 69),Z4041,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R (R Z2191 u59 59) u171 171),(R u122 Z3090 122)⟩,⟨⟨(R Z866 u26 26),(R Z4134 u45 45),(R Z866 u26 26),(R Z866 u26 26)⟩,Z1560,Z2433,Z3386⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3906,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u117 Z1045 117),Z1758,Z2679⟩,⟨⟨Z513,(R Z3983 u26 26),Z513,Z513⟩,Z1207,(R u7 Z1965 7),(R u117 Z2846 117)⟩,⟨⟨(R u7 Z704 7),(R Z4062 u26 26),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1427,Z2232,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z902,Z4162,Z902,Z902⟩,Z1579,(R u57 Z2497 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,Z1617,Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3928,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),Z1799,(R u117 Z2736 117)⟩,⟨⟨Z556,Z4007,Z556,Z556⟩,Z1339,(R (R Z2033 u38 38) u48 48),Z2895⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1509,Z2317,Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z976 u148 148),Z1640,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z421,(R Z3948 u26 26),Z421,Z421⟩,(R u71 Z1142 71),Z1842,(R u117 Z2785 117)⟩,⟨⟨(R (R (R Z602 u5 5) u14 14) u45 45),Z4026,(R (R (R Z602 u5 5) u14 14) u45 45),(R (R (R Z602 u5 5) u14 14) u45 45)⟩,Z1375,(R u57 (R u42 Z2072 42) 57),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z806 1),Z4109,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1540,Z2414,Z3352⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1000,Z1725,Z2660⟩,⟨⟨Z490,Z3967,Z490,Z490⟩,Z1178,(R u117 Z1890 117),(R u117 Z2833 117)⟩,⟨⟨(R u70 Z670 70),Z4047,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,Z2205,(R Z3103 u123 123)⟩,⟨⟨Z875,(R Z4140 u48 48),Z875,Z875⟩,Z1564,Z2470,Z3415⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3910,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1063 6),Z1769,Z2683⟩,⟨⟨Z522,Z3987,Z522,Z522⟩,Z1214,(R u7 Z1976 7),Z2857⟩,⟨⟨(R u71 Z720 71),Z4067,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u157 157),(R u42 Z2239 42),Z3246⟩,⟨Z911,Z1584,Z2547,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,Z924,Z1595,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z308 71),Z3915,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),Z1778,Z2690⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R u57 Z1235 57),(R u71 Z1993 71),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z729 71),Z4073,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2257,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3632,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,Z1627,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z368,Z3937,Z368,Z368⟩,(R u7 Z1113 7),(R Z1821 u164 164),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z566,Z4014,Z566,Z566⟩,(R (R Z1348 u59 59) u155 155),Z2043,Z2900⟩,⟨⟨Z784,(R Z4094 u48 48),Z784,Z784⟩,Z1519,(R (R Z2328 u105 105) u125 125),(R Z3316 u126 126)⟩⟩,⟨⟨⟨Z161,Z3752,Z161,Z161⟩,Z983,(R u65 Z1673 65),Z2649⟩,⟨⟨Z453,Z3953,Z453,Z453⟩,(R u71 Z1152 71),Z1850,Z2806⟩,⟨⟨Z616,Z4033,Z616,Z616⟩,Z1384,(R u46 (R u42 Z2124 42) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z824 65),Z4125,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,Z2420,Z3375⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3899,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1027 u5 5) u53 53),(R Z1745 u106 106),Z2665⟩,⟨⟨Z501,Z3974,Z501,Z501⟩,Z1191,(R u70 Z1938 70),Z2838⟩,⟨⟨(R u7 Z688 7),(R Z4053 u26 26),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,(R Z2221 u123 123),(R u62 Z3167 62)⟩,⟨⟨Z889,Z4147,Z889,Z889⟩,Z1570,(R Z2483 u110 110),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,(R (R Z1610 u64 64) u160 160),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z312 71),(R Z3921 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1786,Z2694⟩,⟨⟨Z541,(R Z3998 u45 45),Z541,Z541⟩,Z1312,(R u71 Z2000 71),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z745,Z4078,Z745,Z745⟩,(R (R Z1480 u89 89) u125 125),Z2267,Z3295⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3642,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z959,Z1633,Z2626⟩,⟨⟨(R u1 Z382 1),Z3941,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),Z1828,Z2766⟩,⟨⟨Z575,Z4018,Z575,Z575⟩,Z1365,Z2051,Z2906⟩,⟨⟨Z790,Z4099,Z790,Z790⟩,(R Z1532 u126 126),(R (R Z2404 u45 45) u48 48),Z3320⟩⟩,⟨⟨⟨Z187,Z3818,Z187,Z187⟩,Z989,(R u42 Z1695 42),Z2653⟩,⟨⟨(R Z473 u106 106),Z3959,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1158,Z1879,Z2814⟩,⟨⟨Z625,Z4038,Z625,Z625⟩,Z1394,Z2183,(R (R u122 (R Z2998 u106 106) 122) u126 126)⟩,⟨⟨Z849,Z4131,Z849,Z849⟩,Z1552,Z2425,Z3382⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3903,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u117 Z1039 117),Z1751,Z2676⟩,⟨⟨Z507,Z3980,Z507,Z507⟩,Z1200,(R u70 Z1950 70),(R u117 Z2843 117)⟩,⟨⟨(R u7 Z697 7),(R Z4057 u26 26),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u42 Z2226 42),Z3211⟩,⟨⟨Z898,Z4154,Z898,Z898⟩,Z1575,(R Z2487 u110 110),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,Z1614,(R u122 Z2582 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3925,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),Z1796,Z2699⟩,⟨⟨(R Z553 u140 140),Z4002,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1333,Z2005,Z2890⟩,⟨⟨Z768,Z4083,Z768,Z768⟩,(R u62 Z1496 62),(R Z2272 u106 106),Z3299⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z972 u148 148),Z1637,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3945,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1833,(R u117 Z2780 117)⟩,⟨⟨Z579,(R Z4023 u45 45),Z579,Z579⟩,(R (R Z1372 u89 89) u123 123),Z2061,Z2910⟩,⟨⟨(R u1 Z800 1),(R Z4105 u48 48),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1537,Z2411,Z3327⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3825,(R u6 Z256 6),(R u6 Z256 6)⟩,Z996,(R Z1716 u38 38),Z2657⟩,⟨⟨Z480,(R Z3964 u48 48),Z480,Z480⟩,Z1172,(R u117 Z1884 117),(R Z2829 u53 53)⟩,⟨⟨(R u70 Z661 70),Z4042,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R (R Z2193 u59 59) u171 171),(R u122 Z3092 122)⟩,⟨⟨(R Z870 u26 26),(R Z4136 u45 45),(R Z870 u26 26),(R Z870 u26 26)⟩,Z1561,Z2434,Z3388⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3907 u26 26),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u117 Z1048 117),Z1760,Z2680⟩,⟨⟨Z516,(R Z3984 u26 26),Z516,Z516⟩,Z1210,(R u7 Z1967 7),(R u117 Z2847 117)⟩,⟨⟨(R u7 Z706 7),Z4063,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2233,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z903,Z4164,Z903,Z903⟩,Z1581,(R u57 Z2502 57),Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3606,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,Z1620,Z2606⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3931,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),Z1800,(R u117 Z2742 117)⟩,⟨⟨Z557,Z4008,Z557,Z557⟩,(R (R Z1344 u59 59) u155 155),(R (R Z2035 u38 38) u48 48),Z2896⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,Z1510,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z977 u148 148),(R u1 Z1649 1),(R Z2645 u123 123)⟩,⟨⟨(R u42 Z425 42),Z3949,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1144 71),Z1846,(R u117 Z2786 117)⟩,⟨⟨Z609,Z4028,Z609,Z609⟩,Z1380,(R u57 (R u42 Z2074 42) 57),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z808 1),Z4110,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1541,Z2415,Z3353⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3895,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1001,Z1731,Z2661⟩,⟨⟨Z493,Z3968,Z493,Z493⟩,Z1181,(R u117 Z1892 117),(R u117 Z2834 117)⟩,⟨⟨(R u70 Z673 70),(R Z4048 u26 26),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,Z2214,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z876,(R Z4141 u48 48),Z876,Z876⟩,Z1565,Z2471,Z3417⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1065 6),Z1773,Z2684⟩,⟨⟨Z525,Z3988,Z525,Z525⟩,(R u57 Z1229 57),(R u7 Z1977 7),Z2859⟩,⟨⟨(R u71 Z721 71),(R Z4068 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u157 157),Z2243,Z3247⟩,⟨Z913,Z1585,Z2548,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,Z925,Z1598,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z309 71),Z3916,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),Z1780,Z2691⟩,⟨⟨Z530,Z3995,Z530,Z530⟩,(R Z1237 u26 26),(R u71 Z1994 71),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z730 71),Z4074,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),Z2258,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3633,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z954,Z1628,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z370 1),Z3938,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R Z1823 u164 164),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z568,Z4015,Z568,Z568⟩,Z1353,Z2045,Z2901⟩,⟨⟨Z786,Z4095,Z786,Z786⟩,(R Z1529 u126 126),Z2382,Z3317⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,Z984,(R u65 Z1679 65),Z2650⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u71 Z1153 71),Z1851,Z2811⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1385,(R u46 (R u42 Z2135 42) 46),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2421,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3900,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1032,Z1746,Z2667⟩,⟨⟨Z503,Z3977,Z503,Z503⟩,Z1194,(R u70 Z1941 70),Z2839⟩,⟨⟨(R u7 Z691 7),(R (R Z4054 u26 26) u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R (R Z2222 u105 105) u123 123),(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨Z894,Z4149,Z894,Z894⟩,Z1571,(R Z2484 u110 110),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R u65 Z23 65),(R u65 Z23 65)⟩,Z931,(R (R Z1611 u64 64) u160 160),(R u122 Z2578 122)⟩,⟨⟨(R u71 Z313 71),(R Z3922 u45 45),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),Z1789,Z2695⟩,⟨⟨(R Z550 u140 140),(R Z3999 u48 48),(R Z550 u140 140),(R Z550 u140 140)⟩,(R u122 Z1315 122),(R u71 Z2002 71),Z2886⟩,⟨⟨(R (R Z761 u14 14) u48 48),Z4080,(R (R Z761 u14 14) u48 48),(R (R Z761 u14 14) u48 48)⟩,Z1481,Z2268,Z3296⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3644,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z962,Z1634,Z2627⟩,⟨⟨(R u1 Z383 1),Z3942,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),Z1830,(R u62 Z2768 62)⟩,⟨⟨Z576,Z4019,Z576,Z576⟩,(R Z1369 u89 89),Z2054,Z2907⟩,⟨⟨Z792,Z4101,Z792,Z792⟩,(R Z1533 u126 126),(R (R Z2406 u45 45) u48 48),Z3321⟩⟩,⟨⟨⟨Z188,Z3820,Z188,Z188⟩,Z990,Z1696,Z2654⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,Z1163,Z1880,Z2815⟩,⟨⟨(R Z627 u69 69),(R Z4039 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2185,Z3052⟩,⟨⟨Z852,(R (R Z4132 u45 45) u48 48),Z852,Z852⟩,Z1553,Z2427,Z3384⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3904,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1041,Z1752,Z2677⟩,⟨⟨Z510,Z3981,Z510,Z510⟩,Z1202,(R Z1952 u110 110),(R u117 Z2844 117)⟩,⟨⟨(R u7 Z701 7),(R Z4059 u26 26),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u42 Z2227 42),Z3231⟩,⟨⟨Z899,Z4155,Z899,Z899⟩,Z1576,(R u57 Z2490 57),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3586,(R u65 Z31 65),(R u65 Z31 65)⟩,Z939,Z1615,(R u122 Z2585 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3926,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),Z1797,(R u117 Z2729 117)⟩,⟨⟨Z554,Z4003,Z554,Z554⟩,Z1334,Z2011,Z2891⟩,⟨⟨Z769,Z4084,Z769,Z769⟩,(R (R Z1502 u14 14) u26 26),(R Z2273 u106 106),Z3300⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z973 u148 148),Z1638,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3946,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1132 u151 151),Z1837,(R u117 Z2782 117)⟩,⟨⟨Z580,(R Z4024 u48 48),Z580,Z580⟩,(R Z1373 u123 123),Z2062,Z2911⟩,⟨⟨(R u1 Z802 1),Z4106,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1538,Z2412,Z3328⟩⟩,⟨⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),Z3854,(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38)⟩,Z998,Z1720,Z2658⟩,⟨⟨Z481,Z3965,Z481,Z481⟩,Z1174,(R u117 Z1886 117),(R Z2830 u53 53)⟩,⟨⟨(R u70 Z664 70),Z4044,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R (R Z2194 u59 59) u171 171),(R u122 Z3093 122)⟩,⟨⟨Z872,(R Z4137 u45 45),Z872,Z872⟩,Z1562,Z2467,Z3390⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3908 u26 26),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),Z1763,Z2681⟩,⟨⟨Z519,Z3985,Z519,Z519⟩,Z1212,(R u7 Z1968 7),Z2849⟩,⟨⟨(R u71 Z714 71),Z4064,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u157 157),(R u42 Z2237 42),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z905,Z4166,Z905,Z905⟩,Z1582,(R u57 Z2503 57),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,Z949,Z1621,Z2607⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),Z1806,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z558,Z4009,Z558,Z558⟩,(R (R Z1345 u59 59) u155 155),(R (R Z2037 u38 38) u48 48),Z2897⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,Z1512,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z978,(R u1 Z1650 1),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z442 u14 14) u26 26),Z3950,(R (R Z442 u14 14) u26 26),(R (R Z442 u14 14) u26 26)⟩,(R u71 Z1146 71),Z1847,Z2791⟩,⟨⟨Z610,Z4029,Z610,Z610⟩,Z1381,(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z809 1),Z4112,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1543,Z2416,Z3359⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3896,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1002,Z1742,Z2662⟩,⟨⟨Z495,Z3971,Z495,Z495⟩,Z1184,(R u117 Z1895 117),(R u117 Z2835 117)⟩,⟨⟨(R u70 Z676 70),(R Z4049 u26 26),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1408,(R (R Z2217 u105 105) u123 123),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z878,(R Z4143 u48 48),Z878,Z878⟩,Z1566,Z2478,Z3422⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),Z1774,Z2685⟩,⟨⟨Z526,Z3989,Z526,Z526⟩,(R u57 Z1231 57),(R u7 Z1978 7),Z2862⟩,⟨⟨(R u71 Z723 71),(R Z4069 u48 48),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u157 157),Z2254,Z3257⟩,⟨Z916,Z1586,Z2551,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469673 ok2469673)
