import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2475458 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139654620758136) (lf 155653) (lf 155653)) (lf 1450033) (lf 14832853205) (lf 3473717)) (node (lf 270353) (lf 68723839311901) (lf 61030211084331) (lf 3424627)) (node (lf 828750302635262088) (lf 13893181639) (lf 9445818463007429755056) (lf 1187975)) (node (lf 55528088969251) (lf 12396576851988690042896) (lf 3285391) (lf 98967321215016))) (node (node (lf 1105927) (lf 8855234388183685070992) (lf 69825364451359) (lf 3522881)) (node (lf 1220629) (lf 4362592287) (lf 62129722662957) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 936859236700815496) (lf 140754200363192) (lf 868359)) (node (lf 1384489) (lf 51132995625029) (lf 3162383) (lf 12080463924))) (node (node (lf 630801) (lf 170432221462550) (lf 17248805073) (lf 3424597)) (node (lf 117108525703317) (lf 1441187619047604256) (lf 69826572574799) (lf 139269)) (node (lf 2080595991) (lf 6241755205) (lf 1720444884563640414) (lf 12885426193)) (node (lf 7181000739) (lf 1818774) (lf 3162395) (lf 13422592072))) (node (node (lf 253959) (lf 172627486801946) (lf 1603340847750348836) (lf 3359083)) (node (lf 1253401) (lf 1613893) (lf 1657386792662171696) (lf 14630469637)) (node (lf 35736342749209) (lf 6376005711) (lf 17249067201) (lf 16912449553)) (node (lf 15906349229) (lf 12765570287955624935450) (lf 3408169) (lf 136354072559706)))) (node (node (node (lf 1204357) (lf 62126769446957) (lf 139103053766861) (lf 3408183)) (node (lf 1319057) (lf 106115557138589) (lf 1941613) (lf 3252619)) (node (lf 6107127827) (lf 1646665) (lf 991351) (lf 11275395112)) (node (lf 55528894308389) (lf 14027432137) (lf 3416479) (lf 119858042454056))) (node (node (lf 581639) (lf 169328347742228) (lf 17114587355) (lf 3408201)) (node (lf 46732801122323) (lf 1040447) (lf 68726792429613) (lf 3539325)) (node (lf 10805813397) (lf 1044949476249731208) (lf 208915598770268) (lf 16643981319)) (node (lf 1333091880732508168) (lf 12544200349672429731908) (lf 3293455) (lf 139650057355316))) (node (node (lf 1286289) (lf 106115288703129) (lf 17248788641) (lf 3277149)) (node (lf 7822122132367603810436) (lf 141300197744817) (lf 13503521126143666798638) (lf 10200743941)) (node (lf 6375858207) (lf 14832738507) (lf 140754603065566) (lf 14227767313)) (node (lf 3020251173) (lf 66526426865737) (lf 3490077) (lf 138551887888456))) (node (node (lf 647215) (lf 4362575925) (lf 16712081641) (lf 3309933)) (node (lf 10330320810210796666888) (lf 55531042021443) (lf 1657386792527724592) (lf 868357)) (node (lf 10805829785) (lf 14027448519) (lf 17249050865) (lf 92369177608216)) (node (lf 3288719399) (lf 120960977551514) (lf 3162411) (lf 16107044964)))) (node (node (node (lf 73733) (lf 91882494649641645491191824) (lf 14832803997) (lf 3359035)) (node (lf 1812111379) (lf 139100905971885) (lf 62129722712109) (lf 3449251)) (node (lf 1286173) (lf 99135164195684672269221896) (lf 25233924214) (lf 13422362631)) (node (lf 99517413531813) (lf 6107603027) (lf 3547567) (lf 136350717116456))) (node (node (lf 1630343) (lf 103366442524820) (lf 17114587343) (lf 3195211)) (node (lf 46732801187861) (lf 8523341855) (lf 138554573168844) (lf 3441023)) (node (lf 14832345237) (lf 58829979607107) (lf 141304224653501) (lf 17046683655)) (node (lf 101716168319113) (lf 12544200349672429617172) (lf 3277077) (lf 12885721152))) (node (node (lf 1417349) (lf 106115288604825) (lf 1153043565163184288) (lf 3342687)) (node (lf 2080579607) (lf 9445602264933595545776) (lf 140203907735759) (lf 12080021509)) (node (lf 12819112095) (lf 15906513101) (lf 140203706269886) (lf 819217)) (node (lf 4094009381) (lf 1794139) (lf 3277089) (lf 14227947604))) (node (node (lf 1695889) (lf 4094074925) (lf 16712016041) (lf 3375473)) (node (lf 10330573015638421438472) (lf 55531042086981) (lf 132507192074449) (lf 16643981317)) (node (lf 12953329821) (lf 14966972619) (lf 141303956250817) (lf 116558433779736)) (node (lf 4228243499) (lf 68725718605909) (lf 3522861) (lf 16107044970)))) (node (node (node (lf 1122437) (lf 106114751766697) (lf 139103053717661) (lf 3350935)) (node (lf 10109185061857406386195) (lf 532543) (lf 68726792478797) (lf 3187075)) (node (lf 2214830101) (lf 12101460473106039078920) (lf 17181909224) (lf 14630469639)) (node (lf 2751782947) (lf 6107586579) (lf 3244301) (lf 109963242962996))) (node (node (lf 7379382255801213173892) (lf 4228177943) (lf 17114587295) (lf 3260753)) (node (lf 117108257235091) (lf 139650795946142) (lf 1957999) (lf 57349)) (node (lf 2214846491) (lf 13826097355) (lf 139104060407996) (lf 11274616849)) (node (lf 8560118009301034123400) (lf 120960574849172) (lf 3375385) (lf 138551351017536))) (node (node (lf 918828892453732484) (lf 864792845361676440) (lf 195720318328900) (lf 3424613)) (node (lf 10268893331) (lf 9445602263833815416992) (lf 1974385) (lf 13422362629)) (node (lf 12819095703) (lf 8707854109071898132676) (lf 17249067257) (lf 16107044881)) (node (lf 11879686309) (lf 52232909905947) (lf 3162407) (lf 139652204838996))) (node (node (lf 1695903) (lf 8389107741) (lf 132506789159081) (lf 3482023)) (node (lf 6789122479188201341064) (lf 116561655931012) (lf 9445818464107210014928) (lf 17046683653)) (node (lf 2885984291) (lf 8781650092566125297862) (lf 3187075) (lf 131951596797976)) (node (lf 7449600047) (lf 68725718556749) (lf 3309873) (lf 136355548954736))))) (node (node (node (node (node (lf 548869) (lf 139654889193596) (lf 548869) (lf 548869)) (lf 62125695688745) (lf 14832853197) (lf 3506485)) (node (lf 401425) (lf 68723570810925) (lf 59930564976683) (lf 3473779)) (node (lf 50029725442067) (lf 13893181639) (lf 974931) (lf 10200743943)) (node (lf 55528894275619) (lf 12396716465226540220432) (lf 3293443) (lf 105564391079976))) (node (node (lf 73735) (lf 1482805) (lf 1576312102422429726) (lf 3547567)) (node (lf 15944596496403) (lf 8523358271) (lf 68727060930637) (lf 3441021)) (node (lf 10537361557) (lf 8560226109437932765320) (lf 140754200363192) (lf 1106026)) (node (lf 26940786663461) (lf 46734814781461) (lf 3211535) (lf 131953475846196))) (node (node (lf 237573) (lf 1396180759831953430) (lf 14966988961) (lf 3473749)) (node (lf 117110136316053) (lf 1441187618913386528) (lf 69826572574767) (lf 1187845)) (node (lf 4228112411) (lf 7315497029) (lf 1720444884563640382) (lf 12886089792)) (node (lf 10994736874783114616866) (lf 1622166) (lf 3195163) (lf 13422641224))) (node (node (lf 647175) (lf 172627352436762) (lf 1908935) (lf 3391851)) (node (lf 18143619768341) (lf 46734143692867) (lf 13577312605488510795824) (lf 14630821978)) (node (lf 35736342732825) (lf 7449747535) (lf 141304224751857) (lf 16912621692)) (node (lf 8707709976289488486564) (lf 122060556427466) (lf 3424553) (lf 138553095848026)))) (node (node (node (lf 1204359) (lf 62126769446953) (lf 139103053766813) (lf 3424567)) (node (lf 1450129) (lf 139101174472885) (lf 62129722712165) (lf 3375481)) (node (lf 10404368998033204142098) (lf 48933703852101) (lf 1040503) (lf 12080021511)) (node (lf 55528894341157) (lf 16174948557) (lf 3449251) (lf 11275108392))) (node (node (lf 1122439) (lf 1387141674136010772) (lf 1827023) (lf 3457353)) (node (lf 29139004497941) (lf 8523341871) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 12684894365) (lf 1663051) (lf 208915598770236) (lf 16644104312)) (node (lf 1333091880732491784) (lf 12544200349672429731860) (lf 3326223) (lf 109964048269376))) (node (node (lf 1417361) (lf 136902151184565) (lf 140752388325584) (lf 3342685)) (node (lf 1237015) (lf 106115557171361) (lf 17114734831) (lf 10201636888)) (node (lf 86441664369572614550798358) (lf 15906480331) (lf 140754603065534) (lf 14228267092)) (node (lf 7315234859) (lf 48933972287513) (lf 3522847) (lf 139651399532616))) (node (node (lf 9961593105864873607174) (lf 4362575917) (lf 16175145161) (lf 3285391)) (node (lf 10330573015638421454868) (lf 46734412161093) (lf 141303419363565) (lf 1089642)) (node (lf 12953329823) (lf 14966989007) (lf 141304224686273) (lf 98966247473176)) (node (lf 4228259887) (lf 122060489179290) (lf 3195179) (lf 16643981412)))) (node (node (node (lf 172037) (lf 106114751783081) (lf 16980353229) (lf 3391803)) (node (lf 5570207763) (lf 139100905971869) (lf 68726792478821) (lf 3473785)) (node (lf 1946378261) (lf 12101424440460528091144) (lf 206716307161176) (lf 13422878792)) (node (lf 94569275629700) (lf 5704933443) (lf 3383707) (lf 138549740404776))) (node (node (lf 40134926082057) (lf 101167217803412) (lf 17114587295) (lf 3342667)) (node (lf 83418980732527781374738436) (lf 140200686117039) (lf 138554573168812) (lf 3473791)) (node (lf 14832607389) (lf 12175256455500821782594) (lf 140754468831452) (lf 17046757502)) (node (lf 6789194545579406164104) (lf 14765695172) (lf 3211543) (lf 12885770304))) (node (node (lf 1417373) (lf 136902151184553) (lf 140752388227232) (lf 3514795)) (node (lf 2080563219) (lf 9445602264933595545760) (lf 140203907735727) (lf 12080685108)) (node (lf 14966595743) (lf 14832738501) (lf 141304359002353) (lf 1187940)) (node (lf 7315234853) (lf 52233044189211) (lf 3178789) (lf 131955623329876))) (node (node (lf 1302663) (lf 4094074909) (lf 15638012073) (lf 3408241)) (node (lf 101715631349911) (lf 97926681079912863791333380) (lf 132507057856689) (lf 16644087928)) (node (lf 12953329817) (lf 16040714443) (lf 17249018049) (lf 119856968712216)) (node (lf 7449468971) (lf 51133398294557) (lf 3211569) (lf 16643981418)))) (node (node (node (lf 1220741) (lf 132503030833321) (lf 9298154428528259072156) (lf 3375425)) (node (lf 10134659219) (lf 4362592303) (lf 68726792478765) (lf 3219847)) (node (lf 6241394717) (lf 128106595147973) (lf 140754200363192) (lf 14630838362)) (node (lf 3154452519) (lf 1744981) (lf 3260685) (lf 116560312827956))) (node (node (lf 7379454313395251101828) (lf 170428463366166) (lf 14967087313) (lf 3342673)) (node (lf 99516339626131) (lf 1581121) (lf 69826572574827) (lf 1105925)) (node (lf 2214846487) (lf 14631403723) (lf 1153060608667254972) (lf 11275477032)) (node (lf 8560118009301034107016) (lf 120960574849172) (lf 3408153) (lf 139650862661696))) (node (node (lf 253969) (lf 1116998273120665752) (lf 195720318328868) (lf 3457381)) (node (lf 10671562903) (lf 5033730115) (lf 62129856946257) (lf 13422862408)) (node (lf 14966579351) (lf 1695823) (lf 141304358969537) (lf 16107315312)) (node (lf 15906250925) (lf 50033349713947) (lf 3211559) (lf 14630551642))) (node (node (lf 1695919) (lf 35738221977645) (lf 136904835670185) (lf 3539313)) (node (lf 720660063086346376) (lf 116561924366468) (lf 9445818464107210014896) (lf 17046741118)) (node (lf 2886000675) (lf 1712209) (lf 3195139) (lf 136349643374616)) (node (lf 12819243183) (lf 68725718556701) (lf 3375413) (lf 138554572243056))))) (node (node (node (node (lf 548883) (lf 62126769446959) (lf 16980353243) (lf 3522869)) (node (lf 663569) (lf 68723570810909) (lf 1630363545496281162) (lf 3506547)) (node (lf 6107144219) (lf 1646791) (lf 24831246418) (lf 10201653272)) (node (lf 29140078370853) (lf 132505178595529) (lf 3326211) (lf 109962437656616))) (node (node (lf 188423) (lf 169328817643556) (lf 1827035) (lf 3342661)) (node (lf 46730922074131) (lf 69823350956079) (lf 68727060930605) (lf 3473789)) (node (lf 12684861595) (lf 1044945627757707400) (lf 2072701) (lf 16107044871)) (node (lf 26940786647049) (lf 51133264076821) (lf 3244303) (lf 136351522422836))) (node (node (lf 630789) (lf 1396180759831953430) (lf 17248805025) (lf 3490133)) (node (lf 117110136348821) (lf 106115691389105) (lf 69826438324303) (lf 1089553)) (node (lf 6375596059) (lf 7315628109) (lf 1720444884563509310) (lf 13422362641)) (node (lf 1425579) (lf 14899789974) (lf 3244315) (lf 131954818023496))) (node (node (lf 385055) (lf 172627486654490) (lf 1630375) (lf 3441003)) (node (lf 48929945346069) (lf 55530236715075) (lf 13577312605488510795824) (lf 819205)) (node (lf 10625473221738958618640) (lf 6375989319) (lf 17249050873) (lf 17046683665)) (node (lf 1433647) (lf 999920078253801626) (lf 3457321) (lf 139652607492186)))) (node (node (node (lf 9798992004) (lf 91880723694654925561987088) (lf 14832804045) (lf 3473719)) (node (lf 1712273) (lf 139101174472877) (lf 68727060930667) (lf 3408249)) (node (lf 86871888846994) (lf 48933166948361) (lf 2039929) (lf 12080701492)) (node (lf 88253503491431971867082756) (lf 16174948553) (lf 3482023) (lf 11275157544))) (node (node (lf 1237127) (lf 1387141674136010772) (lf 2089183) (lf 3490121)) (node (lf 46731190542357) (lf 8523341855) (lf 139104396091597) (lf 3383707)) (node (lf 14832378013) (lf 58829979623499) (lf 208915598639164) (lf 16912449543)) (node (lf 92919941079177) (lf 12544182333624451366932) (lf 3490067) (lf 116561118134336))) (node (node (lf 1679505) (lf 136901614280873) (lf 122060556337312) (lf 3277151)) (node (lf 17044108140563) (lf 106115557105825) (lf 16175194319) (lf 11274616837)) (node (lf 10805829787) (lf 14027432133) (lf 140754602934462) (lf 14630469649)) (node (lf 3288703013) (lf 66526426865689) (lf 3178785) (lf 119860995244116))) (node (node (lf 1302673) (lf 4362575901) (lf 16175145129) (lf 3309935)) (node (lf 10330573011789929414664) (lf 55530505183301) (lf 132507192107217) (lf 16107044869)) (node (lf 106113677893785) (lf 16040730831) (lf 17249050817) (lf 105563317338136)) (node (lf 7449485359) (lf 1810525) (lf 3260715) (lf 16912449636)))) (node (node (node (lf 303109) (lf 132503030849705) (lf 16980353181) (lf 3440955)) (node (lf 1812127763) (lf 864795044384964764) (lf 59930565189709) (lf 3506553)) (node (lf 4093878299) (lf 12101460469257547055112) (lf 206716307161176) (lf 14227767303)) (node (lf 98967590576260) (lf 5704933395) (lf 3178765) (lf 139649252048936))) (node (node (lf 110512261243017) (lf 103366241058964) (lf 17114587355) (lf 3178833)) (node (lf 83418980840616371454885892) (lf 140200686117023) (lf 131957301805228) (lf 3506559)) (node (lf 8117414157133615939732) (lf 12175328513094859710530) (lf 140754468831420) (lf 10200743953)) (node (lf 8560118009301034123428) (lf 14765695124) (lf 3227927) (lf 131954281152576))) (node (node (lf 1679517) (lf 136902151184537) (lf 140752254009504) (lf 3375461)) (node (lf 10256524826167014998022) (lf 9445602264933595480224) (lf 17114718415) (lf 12885426181)) (node (lf 10671579287) (lf 15906480325) (lf 17249067261) (lf 868369)) (node (lf 7315365933) (lf 51133398278219) (lf 3227941) (lf 136353669906516))) (node (node (lf 1433735) (lf 8389107765) (lf 136905372803273) (lf 3441009)) (node (lf 101715094462601) (lf 117111747322053) (lf 132507057660081) (lf 16912449541)) (node (lf 7084274890716363292816) (lf 16040714439) (lf 17248952513) (lf 10201366552)) (node (lf 4228243495) (lf 68725718605901) (lf 3244337) (lf 16912449642)))) (node (node (node (lf 1351813) (lf 132504104607917) (lf 1826911) (lf 3408193)) (node (lf 10403094675) (lf 4362592287) (lf 68727060930661) (lf 3375485)) (node (lf 6241361941) (lf 128107132035269) (lf 17181909176) (lf 819207)) (node (lf 10846892702916925472774) (lf 48933972369477) (lf 3293453) (lf 119858847760436))) (node (node (lf 237585) (lf 170432221659174) (lf 17248805085) (lf 3375445)) (node (lf 117110136283283) (lf 1441187619047702576) (lf 62129856929871) (lf 1089543)) (node (lf 4228128799) (lf 6241755211) (lf 2089087) (lf 12080021521)) (node (lf 7181017131) (lf 14966907031) (lf 3424537) (lf 116561655005256))) (node (node (lf 385041) (lf 4228358187) (lf 195719848296484) (lf 3506533)) (node (lf 10671546515) (lf 5570601027) (lf 62129856946225) (lf 14227767301)) (node (lf 14966841503) (lf 5436465227) (lf 17249067249) (lf 16643981329)) (node (lf 12684992677) (lf 12765570287955625001034) (lf 3309863) (lf 14630600794))) (node (node (lf 927837191354318982) (lf 68723839311925) (lf 1117024664621220008) (lf 3359091)) (node (lf 828746454143238280) (lf 1630279) (lf 9445818464107209818288) (lf 139271)) (node (lf 1351717) (lf 62127843434573) (lf 3219847) (lf 138548666662936)) (node (lf 12819226791) (lf 12839352759550854397980) (lf 3391797) (lf 139654083887216))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695672361) (lf 14832853149) (lf 3359031)) (node (lf 1187977) (lf 106115557138605) (lf 1630363545496281130) (lf 3539315)) (node (lf 6107160603) (lf 1695943) (lf 8523817079) (lf 11274616839)) (node (lf 55528357437477) (lf 16174948559) (lf 3350935) (lf 116559507521576))) (node (node (lf 319495) (lf 169328817643540) (lf 14967070927) (lf 3162439)) (node (lf 46731190509587) (lf 69823350956063) (lf 68726792429645) (lf 3506557)) (node (lf 14832345243) (lf 1044949476249747592) (lf 68726792364093) (lf 16107233392)) (node (lf 1333088032240467976) (lf 48933972254741) (lf 3260687) (lf 138550545711156))) (node (node (lf 9887797121271134814212) (lf 106115288703145) (lf 14832771233) (lf 3391835)) (node (lf 6641530511650192507012) (lf 106115691323553) (lf 69826438324271) (lf 1187973)) (node (lf 6375596055) (lf 13758980293) (lf 14093884494345342271550) (lf 13422960712)) (node (lf 1417261) (lf 14899789974) (lf 3277083) (lf 136352864600136))) (node (node (lf 647199) (lf 1548349) (lf 130857454583974) (lf 3457387)) (node (lf 48930482233367) (lf 55530505150531) (lf 1657386792661942320) (lf 1089636)) (node (lf 10625612834976808796176) (lf 7449862223) (lf 141304224751809) (lf 17046839422)) (node (lf 3288719403) (lf 122060556427418) (lf 3522857) (lf 868452)))) (node (node (node (lf 1089541) (lf 91882494582086001678942224) (lf 16980353237) (lf 3522871)) (node (lf 1543675923) (lf 139101174472861) (lf 62129722712141) (lf 3424633)) (node (lf 119857371898002) (lf 48933703852041) (lf 206716307161176) (lf 12885426183)) (node (lf 88255274378863047984037892) (lf 8855378520966094717072) (lf 3514795) (lf 131952670539816))) (node (node (lf 1368199) (lf 103366442524836) (lf 1826975) (lf 3539273)) (node (lf 46732801155093) (lf 8523341871) (lf 139104396091565) (lf 3408255)) (node (lf 12684861589) (lf 58829979639883) (lf 1711436585126035516) (lf 16912539772)) (node (lf 101716168335497) (lf 12544200348022960848916) (lf 3227925) (lf 119859653066816))) (node (node (lf 1286277) (lf 136901614280857) (lf 140752388325536) (lf 3318163)) (node (lf 1677910035) (lf 106115288670369) (lf 16175194287) (lf 11275378728)) (node (lf 10805829783) (lf 14832771277) (lf 1153061708313116862) (lf 14630920282)) (node (lf 7315267629) (lf 66526426767385) (lf 3211553) (lf 14227898452))) (node (node (lf 1433745) (lf 8389140541) (lf 16712016073) (lf 3342703)) (node (lf 10330573015638421454856) (lf 55531042054213) (lf 132507192107185) (lf 16107217008)) (node (lf 10805813401) (lf 13893198023) (lf 17249018097) (lf 109961363914776)) (node (lf 3154468903) (lf 51133398294605) (lf 3309867) (lf 17046683748)))) (node (node (node (lf 565253) (lf 132504104607919) (lf 139103053717709) (lf 3522875)) (node (lf 5570224147) (lf 1564735) (lf 59930565189677) (lf 3539321)) (node (lf 6241361947) (lf 12101460473106039095304) (lf 25233924184) (lf 14228185172)) (node (lf 1368103) (lf 6107586627) (lf 3195149) (lf 105565196386356))) (node (node (lf 6198790635083801870468) (lf 846777897163456660) (lf 17114587343) (lf 3211601)) (node (lf 99516071190675) (lf 105565935485086) (lf 138554371571884) (lf 3539327)) (node (lf 1302559) (lf 120410416455883) (lf 140754468700348) (lf 10201735192)) (node (lf 8560081976655523119240) (lf 14295793812) (lf 3277079) (lf 136352327729216))) (node (node (lf 1679533) (lf 136901614182553) (lf 59930162274341) (lf 3391845)) (node (lf 87421443301523) (lf 9445602264933327044768) (lf 17114718383) (lf 12885991488)) (node (lf 14966579355) (lf 15906611405) (lf 141304359002305) (lf 1187946)) (node (lf 90673421238059478307651620) (lf 52232909905995) (lf 3326245) (lf 138552693194836))) (node (node (lf 1433759) (lf 8389107757) (lf 136905372803241) (lf 3457393)) (node (lf 101715631349909) (lf 112163609419908) (lf 132506789224625) (lf 16912523388)) (node (lf 2617548835) (lf 16040845519) (lf 3162371) (lf 10201415704)) (node (lf 7449468967) (lf 68725718605853) (lf 3260721) (lf 17046683754)))) (node (node (node (lf 1613957) (lf 132504104607913) (lf 69825364451407) (lf 3440961)) (node (lf 10403111059) (lf 8523358271) (lf 62129722662989) (lf 3391869)) (node (lf 6241624093) (lf 1044949476249747652) (lf 16712007864) (lf 1106020)) (node (lf 11745435815) (lf 48933972369429) (lf 3326221) (lf 12080414772))) (node (node (lf 368657) (lf 170432221659158) (lf 14967087265) (lf 3391829)) (node (lf 99516339658901) (lf 1441187619047702560) (lf 62129856929839) (lf 1106053)) (node (lf 6375612447) (lf 5436448837) (lf 69826438225983) (lf 12080783412)) (node (lf 7181033515) (lf 1818822) (lf 3490073) (lf 119860189937736))) (node (node (lf 647185) (lf 172627486801962) (lf 1603340847750348836) (lf 3539301)) (node (lf 711652314142883974) (lf 5570650179) (lf 1657386792662171728) (lf 14228168788)) (node (lf 1318945) (lf 5436465223) (lf 141304358904001) (lf 16644186232)) (node (lf 15906218149) (lf 12765570287955625000986) (lf 3375401) (lf 131956025983066))) (node (node (lf 139273) (lf 68723839311917) (lf 61030211084363) (lf 3391859)) (node (lf 828750302635278472) (lf 1468216364241534982) (lf 9445818464106941382832) (lf 1105937)) (node (lf 29139809902627) (lf 62127843418185) (lf 3227907) (lf 139648178307096)) (node (lf 16040583343) (lf 12839492372788972978204) (lf 3424565) (lf 138555109113976))))))
set_option maxRecDepth 524288 in
private def p2475458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23de24a82f108b1181e30386ad0b7123d611e860b0b161ac42a148f3891611622bdc69b0af5207e40f806a815702ac11348f184d20afa477c269044923b624588e691d70a6411e45958b2a011a403c8070d1d23a613a852c91cf0bbc22c48e584ea14aa2bcc86708b115de2bc857691c7143c05786950c8a0eaa470c27d0a59234e057822691a31164463c8070cb119b603584c90b52193c33648c3831222d4460c85d08b522d60578419831208a220bc56b083221ac2568416883314dc29a841911b922be296869d115b164c355881290d70a3c435489b82e2105422744b786ae016420a84b690eb0d4c17d486f899e13fa434c089011a114a205c869095e12b42058059051e14da434c5330a6a0a342054821806603c2205c40b1041212e15984d30a9d21161458230906f141c2874639825a0d5c460462b8cf218aa2fec6390bf91b662a086cd8d56164c361c68b0a211b0631f868c8c73162434685108c4f093c28e45e38a52163e42c869c8b031bc42c0851d00061b242c786d1002a004c12a82570daa1b3411485fd0b12178444d85188b031bc42f1851f106e15cc37c85810da908b642e822c8bc7000c364858f0da20054009825504ae1b5436682290bfa162430e85650ade156437a86ed0df209f410582a30579177e28585cd854615122c7c58f0daa000c364824f11a116fe12788688b1f000c364824f0a3e160441b86f88b03142c15180030d92032c36186bb002a004400784710d9a11a4376820b0356177c2f185930b161aac30f88ad058200ec0af80fe86c700540098229062317f417fc5890d1a145a022c36106c5000e06580031169010e123886e8007004400986d90de216fc28480cb01a221d42c780f1008a010c360801700061ae4289868b0d26164c2c686ab0c560aa42a1854506ce059c2e685d10af216042d086270c72212c17f83830622211243ac8b5113e1a2c2c986ab0a120a8c43a484b8d821ae446945ab855215122c3c06b0b0e16aa423c8910a811b6645785bf01961b6436a88470b1a180446346d9819616fc45783c10786107443886f905461b62423c3c305fa005c00888468db30bf400b80111166212c36c48af91c222bc14f88c291c315cc36a48c3918622ba46fc20b0355230e2df80cb07820f0c20e82fd060a1b6400b80111097142c4258544916f032c41e48a5851614da426c84d0d2d16fe2df88a50de121360d385e78b22179a2dfc84d0daa15cc45b82390b7e17842c485fd118d22de0658573116e230a458c6910bc5224642c8654909b224414c80cb116a142c065884c9123039c0658299116a22c446f86d10aca15bc37a88910dd9237e00a801110f21b342b786ed04160b0430f858b0bc606aa46ec4ad1181236e40285fe91b3201432048d7886e235626a8548914b032c45241fd83fa01f2469c4c1098601aa468c5730a39233e23485189127233430e436386c615022dfc0150022147412988928b1f16fc2c786950a25233635085fc919310941e048c7802a004c46348c3916a232446148cb90b2150a464c01500260f0420e851d04961b441148897912e17ea45bc0cb116d231e114888b0da1231635086569187229437848c1895e016245fc8170bbd22f607888bb8d2a22e632985be9097212c35a48b78a1622d643886f8916711bc28c447588ea1462458c5090a161bc4457c5590df122b62a2841d11570c141e248a98c0e1ab430d48a78b161a3a452c3cf1089170634c85c091471a3c348861e909b146428e88a3002a004c2ef85fb1099228e2c986ab10e9228623d885e913f1424289489d8a8a0d9c2a145c38a160a8c11e45a380d6042c2d1869b0b85213644d86cd049a213244dc015002206ac10584690dd92266289885b0a89225e2c986ab0a89225610f82d69127069c3664891802a004c13e822d0bf617f42ff85930b12162c355861d0d46150c15e84dd0a55223e137852c8bcb16342f2488d8ab6222e125851c911311c4129851a910f132c2a54417882e14ca442c52d11071a34440c6a10d3d21fe2b9851890fb10bc1e0487b8496146a43cc47110bd21de40b85fa90eb1514439c41d078121c621683c090a7214c2f2486f843e0b62436c68d0a2518162c8860490d70a3402c46458b1e1912434c5650a39219e1d688658cb619e432148638c5218fe350863e90c308a4300858d0cb6117242fc24d0a3d2176412860090b71a2c42cc6ad0d55215e34786910ce90f1e21a83c690ab18ac429c6790d25214612f86118b261842427c015002608a2426c2290da1212e18a862d8b1e18b2424c42f08a5211e3158315108b20f436c4827904e17f2421c3910db92106234883f8ade146241ec305078517b62e3866b0bd920ee13a822490730bbc22e48378ab2147241ac3910a0920ae1a4882a90671aac35885930b1617ec30d860b044e0afc071823e905b0dd441648318916121a417c5070a8519863568660905b07fc03e482b869614ca414c657104f1a84346480b9016001a412c58d0cb5208e2c4863f0755206e003818b103520862048058903f168c2cbc0470afb15f42cb45778aee001a40ec0071037011c2bb86990b29206634588178d5a181a40ac06b0702168434c86349027142c154854290231274407c27d0a55203618283be901701ac2bd869b0b4520262d1806a900f14a4402c58b0d45) (ReplayFast.packedGroup 6 0x6401540218d7a008230bc00f0c2d00ee00c803a806f006401b4039803200e203ec6bf00f9002e005807c801b1c9c00646878e2e0032342c72f00191a0e395800c8d031ccc006467f8e460032335c7130019194e386800c8c9f1c1400646478e3e0032318c7090019188e38d800c8c331bfc006407580ea0032039c073001900c6018800c805700ac00640218042003230bc6bb001900b6016800c808f186402340078c32001a2ebc6190bad01ae327806a8b07193c2c1459b8cd6166a2c2c66b0b0917de33585f68aff1a242bf45d58d1217522dac6890b6916be34485ae8c271a6c31845eb8d3617aa2f4c6990bd1176634c85d88b4f1a442d345f18d4219fa2e5c6a10c8d1726350861283af188c0eb414b8c46052a2d6c6230c2d048632981208133194c04c45058d0e14122d4c6850a09169e34085048b3f1a0c28241d78be2075a0a5c5cb029504862e48120813316b404c406b8b5201aa2cdc5a700d5011e2cf80468b33166402345858b36011a003c585000d160e2c180068aff15fc0034639811218e2205c56b0815212e2af884a913715b444d40d5804a0352108c0830421083e041820e82cf02040b3416581020592059c013016502d600980b4841b020c106418d802a06320c7c015031d0676013819c85e7005c1794381810a0e021c1c085070521d600f887485f3007c17c403b805600ea1c7c08d071d031e00d80c68193006c0644221811608820bac08902e900de0158036807300ac01c482d806220b206fc02d01bd0bee00f82fa85ef007c17b4195803a06520c9c01d032525ce1a3833892e319c42a1496f82da0b624b6c37706d613fa33cc4fb06da1402333c6790ccd25ae182831e8d3f1a7c2894969806a04024b3c2250bff1a442ff46638d42198a34fc69f0d1918e629a86390a6d16862d0806a92cb10b42a6496383f207dc11e4961823a089a2cec0470c9e16724afc48d0a5517ce0b882d48af715ec003457d808e15f42f9495d89161f4234fc6a10d3e14aa4adc3510641256623d8520896715d41c684fe896312c402b84b292af015402984b48d5b1ab440949558826105402c495380aa015c14a4951846608bc09780c8929f09bc3d9467f8cfe1412431c3a903fb218c18a402f805e07f210ac21509a613fa4a6c01b003e0eda41ac2ef106a116441286828b431a642d048658752219422e4941892614a246cc20b09d1201e24e82ef0a5223641d446418d22190232cc6910cb116f634885bc809301242028806926b156c28e4931855208fa48bc2bf115208fa403c30f100e1d7c3b1808d01120fb4229856f0ab215cc3b387430a160a8c48b89310a85245e48b875a923b252c47048079282201c3b38507126a1d6c187891d0e9615d41e083bf0e86032c18282a30e8e0f2440c889e92971a8c49ec60b047d183e311860e900f24d43ad830f0aba201a482c09f120924d649a876307da1424288868d0d421a7c3478756926b1014024c30f011a0224024804d123a106c2298569126a24f42b6875b0ece1d7c3a18507053e245c3668542923b103c48e49498aa6201a2c9c5930781251606583c0923b0c3c02686c7128a1d7c1e0891d05ee0edc4a3c09b0e01251618787530ec60fb428489449107220c28b4945811a022422985110d561a343ad86a10aea1a7c447874292870f3c28b4941861e21a249fc6b309ce19de33c8676927b1594229493b8aca146249cc4df0b1619d249bc50f0d820ea249ac55508a524be14f85429243122c22d45a58b4a01aa403c4cb0a91196e32d823e8d1f12342944593819608fa187c921061e24bc28e875e861f2484347842d061e1d8c3b3841d07da164c491875e8d57144424e88068b2714643a985930bbe24d43a1824b0e7d164e35585930d3a14a424e84690eb524d604580890a8a177c14b874305aa094c133873b0a5a24ce0c486a90c0a0892490c42d061e1a3c20e83ed125e24843af46ad89be19c635586ad0ce124863b189330ae21d9c3b189350a52248434e49358eb612743a949338ece1d0c2ef89318d56164c34e888e925f10b43478767083a248e4918510925b030c080492b8b1e14b22e6c5cd0d391a3e216850b0ecd0c3e207830e8b17162c347851692530c1419349278142249617083b6861f10b418749238d1624862c986ab0b552476046808712170c1423783268d6b02bc114430f8ece1d2c20e83ed087a10943a7891d061e1d7a32dc6b10c171a44305430f8722147428c846f0e8e11a43ad84710e761d4c187865789161d5a2c6c189044a162642e8838861f0bbc485874304160c3c0c4873f0c4e1cdc2ef83cb0d6a19141d4430f85de118432b865b0b1216342f086730c8606ac274830f0751242e177824b04aa1cfc39b8189015e0f2c4858460923b1d9c212874f0e960e44283891d123f1a2c33ec5930cfa141248ec7671237141c28848e3879a238a48cc6c30b9b164c35585cc922f12ec3ab4915879a144a380c7010d8e0032489c20b0351244610584e090ef21dc11f490f89761502486c48b0976211c22d451b849a146a485c8650761242632a845a920f1a342c4865708b5241619c83ea9207154c29a42ff85fe195a310c8e705de219a2c8c5910c41201622c852f100a1962480c2ed08b123fe14c823e91fb15a429d48fb892614aa47cc393072a207240cc819047d)) (q (ReplayFast.packedGroup 6 0x1ffc4f187c9140a1a34349868b0d2a107446686770c56205c42c88b906861df40b9844f08a60d3c154823f071e032c1b483c484bb21a420e889b0f8e24343ea87eb03121fcc25d88390b1a19543308859106209742a149f992f626742cb8a15132720942cf490d881e112c1d9834d05ed226e288868b10b2263c288868b10b21a34506889b1026144434688cd141a1a4c2f28995121a1a2c42c82ab12f6213c31f8367143610844fc8992932b008c013871d0312069a4c9c5110d261794486868d119a25ec42788c50f9e1c544ca880904e6165c24f82ed1325286e3ee841d04e1226e46688c50f82226c3de4a0d881e28324f8c08513e127e61e4899d13f10aae1558a198986150a486c9b303121d42434c9230fd6062448689230fe50c3e18788689427006c00f86df081e0eea187c089011a0c3c22a4a118ff21fec3e285110d1a231446687e9031208a40508a0b10721f4a505c40f07691c264be89fd0e11226e0c483a384520e8c2f842719136101413883e702d6043404f88c881330e44054810901311b8e44d80090dc6101413883e702d60432108c40f0a6d06ae0d581a703d20842384ca031416281450989230ef605cc38486b10cb228443ea82710fc2285e1c885a684e31014212844e840f011c31d41d784e2061410381bd0922075a50ac2f1093e264a509c9230552151435886590bfe28443ea80af045206243f54a11881e0ecc3f987eb141f0b844794a0d8fce26bc4ca4a0b92461fe24fcc59b1012193421183910b2e0bac1f783a886cb0a7c4f489770a890d0e4bd86f50ec21cb401983cf01560d941a18543098627e22e8c5d102cd27e6019841d077e0f0417e80cb062e03bc1bf813f13f10d960228365062d0d0e29f874f06fe137c1a18996940b278c34588590b55280e501897d940a0aa450585430d621adc453859112f9282e25d8a0b0a221fca505c6970b2227a43d949f78c3e187430d85ff0b9221644bd822504c227dc12f4a098f5a1c6c3e74a078f5e1c6c3ed4a058ff21ed413489950fd1280e2b687fb13c61a2c42c82a90a8612ec3fa497d8a221edc134897c927f130c101893e84ef09dc500c4a50a5527fe13b852a927f24fc2a14347868e0bda4fec41d101927ee1c883a893f327b4404464987da0f4c1da8261014219220a1c59d0bde09d40a149f7913a150c0bf814503e617ae40484bb0bd5236e474826391b6089a0a1c83b0286098a4fac5ff044d27ce44089b88457004c00a822a93e3020c27349ef8986070c2f787550b39098e131817f038526ee4dd85f093db02ac4bd859693d70a7c4f4c26912e9279e1b7833893cb17a40e14419814210624f1c5110ffd123e1bf848f09bd2786091809d018d168e113826104be02a40a285a293bf09cc4b049dd868a165a2f5c5eb038502ae13980aa93a7274c35841cb84ee14ac0e5825e93b70ab415588088dfb1cfc0058652866b1a3434585c910b209841e98544800f0cd431980470dfa001a4eac9d511d1276613a8227014223a41f683b48287050c4e549d784ea23a4295834510a20ff408b811d04c2192611385ff0c290ff61fe85850c91275635189d3914e246a4e8c697123521de2c08877109d004610e85008007004c008800301d9273e112897b139b05fc40e49cb92f6089c2c280910b8e042a4e3c2751392227435886af0bfe22042e4899d12f623a413083f9138e17042ca49c984ea166c2d085c7139223a429583f907f61654428c97b039621442fd49c98d461a742ff861104c2271e4ce82270152042a4e2c1c304c5270e3d084bb0f452706065865a937f02b407846518b0e194421149bd8b6a051c11f49bb87260e542bd49b98c121abc4dbc23f130e15124dac2990f75242633e8908936701fc04181aa9363229c30a45b5847e258c2da80d4935f099c29b49ad8e561dda4d5c2ef08c126a614a85368bdb042c2f681c2934f1fa425d87e6934b1ecc25d87b493470bbc1d849a18e561dd24cfc3930b4d224e4498226933b09cc05882269337054c16a4999806606a24cbc0330631225e2638896932b06242fe82249327062423045a383e6168a1b8c37112e526464c68260931f12ec409498d8b5a1ada1d1c3a308b9262e1c983950aed15f62ff88b1044a09cc138857c931302bc3b44987883a25124c2c9810be20e661cc857e930711bc3e54927918a233422e8927045126061cb85f092ff09a4113497d8f2225d43fc497b84e206141124979853e1eba4bbc5910d6d25d610582bc8a470954291489788b6202424a85968e9f0ab4155881e8afb069c0d581e90afa0842399c10910391cbe3a7800b0c451cae12a851c8b6b16d42d247278b561c8e2f886ae8e3f0a7c44b871b84d21a4238bc29904de0af2389c0c5051208c2386c03303551c262d588008e0b00c401683c28def1bdc37fc7f709261fba37bc4590fdd1b3e22c86468d7f1afc3f884930fd116ae28585aa85eb0bd4190403b810e00ea35fc48d093a1f9a35dc8e90a5212743cf46a184ea127434d88db0a551a6e0c4883a83bb08cc11881dd03251a66237851e8d230624112468985320af2006c6ef00191a1e36f86868d0b1bdc34246838de61a0a340c6fb0d0119fe375867e8cd71b6c33546538da6194a327c6cb0c9d191e37386468c631b3c31846238dc6188a03ec6c700f9186636286188057) (ReplayFast.packedGroup 6 0xa8c4a5880e863b12ec22c8911118a19ca165c9930d99054e1408163058504ae20785330a6e0784095805906a2112c22a82cb025f054c0ba412b825604bc18e4423932611621e9c18310350eee0a48808873b05cc08042958036007c1dd420385c20eca0f9c41f0a81075e1c58454818f026c06341c38bfa089a0bfc21d09f9050e0eb80630f1e0aa41ce82750d5e2204295849d0f1501a611383a50a2501961e680af0a2a209c113406383ae050c03281f30552080c0e1829504ea018c0bf81c311d20fec13b829507f21614326827507e2018c44d842280c7019c0318069083e271a0e1c2950406070a14ac50d10ed080e3508750838709d4101829502ff1a8c34e85ff0c16184442c883b12f6097c13082ab0a8605fc0a284bb038617bc0358025047d0a5613a88e913ae0f4c32487148407107c44e858f13ad07ce03282a90eb21bb4392820304ea0a54351869d0bfe184442c883b044e097c1308543113a05fc054814503e616944cf857e852b09d4474852b07f20fec428859d0b2e19a414a84ab0d3617ec308885904be09842a1889d028a07cc4044295845617fc4cf82270152273a115c6150d622052101c7d304ea080c351869d0bfe1844113826101421c243ef83d90b4d080e3e987590dda09d4474864913ad019613a82950552151435886af0d6622042e4867711d214ac13b825f04c2128c24e848d0ea217fc13a8227107605fc08b822b116216142ce85970b6217bc31b81c300ca01a4261820303de272c1f8857d09ce06a40198380852b09d439286ed0eb20aa42a286b10d5e22042e488e90a56072c14a8260891f15cc3954295822e0d142cc85ff04ea20ec113817f012215fc4c2899f07f9050e0eb848f05520a540a1875d0e521bc413a85e9083e10841e986a30d3a17fc3088859107625ec12f82ab0a8605fc2f543d38842107c13a88e904ee0f4c1fa83f704c2165c2d688090d6e0aaa2f4c29502861d7439486f104ea1f8444886a30d3a17fc2f482270faa02843844891852a050c3ae87290de209d4474852b13ae128c1fd85e90bf6224444dc145028e098449e8614912309d44e389cb13220aaa2f4c2750c22216413082ab113a05144e4453f893a137a0a1c2750a221a34349868b110223342e4867710b223a429582770456089415589df094612340bf814304be27bc2a1414393be09d4115853f13e216540a185e907a6271240ac25f0902150a14ac7590dda1c9413a82a9052a17ec302861110b21aa412f82610a8623a40f9814507a6271c4eb42958ff20aa413a87590e4a089c05082950fa6274c13a82270152234c2a1889d102a23a4351860b137920564ce8275044e0e941f885131362168a247c1d704ea123c15485450d621abc45885ff114e22042e488e90a5609dc12f82610946123408b8275045620ec113851102fe1d742cb85950b0a18dc2f485b1038601940348203127e07bc4e5838103520fc4019857c8e9f0fd41fb874e8b6716b4354457d82120414059448f8ff20d964e985aa852b0ed41f689d483af075c3c9878f06ca0a5220cc6450b510dae10282bc86cb1e3425d82a9102a150a1a1c173089d0a5614a878e863b159420783bb08aa113c1b5834d0a320c741c742958f1a243c358860b0cb20aa411f80cb11921e2414a8a170f0d0a5620783b3141e1e2a0ebc25d03ae0d9414a872d0ec21fec3dc829f04d20d0a14ac48f0aca107414a84190c022334412861d13d615f43d84419940e107c210841914120e442d9829f04d21c6c4f4822711a61c743a8861f0c3602a430588590b6a150a2d9c84f0e821c3c3d8818913f208a42d9880913b602bc05480d50cb60aaa20cc41904d2089c0508a0a88331ec420c8a0a891f1ed4134829f0aca107414a87df091e17ec308826107b219f2247c71b0fd10a56202844f0a6614dc09581e105290d961b287ed031215cc20e887f0e561df41548891091e08a2448c0a1015e1f5c1df83b5076e1034434c31b05ed1c2620083b486cb0d941548709102b1ac43058987047d1c26154841d102612ec38485fb0b27205c2c9471f872219f21b2c7e9031215cc154851d04aa1de41b2848f919a26e21b2c229044a02bc13382110fa5075e0eb848f06ca1ec42d586b10cb215f636687b2891f1ed438f87e883af09742be81d70fda06242b985ab0d6217fc45982290a3a028412a877d015e1f5c1da83b7081a0bda0ebc5ab0d621abc35986b70cb217fc305867704e215cc38484bb03ae1b344f886e50f821c744d0848f01560aa411f823d0b2a032c06781990aee23244c087da8e1315cc3f389ad031208a405080af14161f42366c189124115f62b982bb0dda1d6413887c50e561de401985ab0d6219643f481890afa0bb422e42718ae622ca12ec25d0f221e3c1388783053e1b341cec54309761e32138c25d0f1e1e443c9856d04e21e141ce841d121a1e1c1e4850f0d1a23143c582ef11e61e321cec9230f2109c612e87930ada1e3c3c887070e720c241ce841d04e21e2420f84210f161c243c383910f1a12ec24585f10cfa19cc357865509be0aac47b88148e1315b4207844b0f1a0dec25d848b0d590e763c787090f0e1e2c3c6890f0d621abc2f88659114e23cc1ce850e8e13103c1d9878b05c21e342c6c8f31122243a12ec25d12f90d0e4fb89e884bb1c245018a1104ba))) (q (q (ReplayFast.packedGroup 6 0x19ae0048647006200ac17082ef0cd60e3419046c18d820eb21c1c0af07051af623b85208d0b11dc41f4605919a23ba2a9c5530a95006e019801b132d164e254827f0a55158e2768450888b181438d438385de219c413414b820e0a740a5435f899a09ee1c384f883eb154c2a6413f827a04fc2a241e984160af429580699102187200fc1f5003d013e0bb8224803f07a415e401d8632006e18a835f0705003e171881c8013007c28185090de6002428586fb001e1b4c00d801d04660934318824f0c9e253436f80090ab210b446788b3001a1b6c37386eb00660f2c177848b0d9e1974322862d075201a418c401f803e1b5c14c804e80d30dec1f6844a809f003c369801f0dae006c004801d00d2182c307861f0d2e144402786f280d301a411f80cb0012253436f88c904f6188a14ac3f10a5909ee1c885f10c39039e2b188ce80d3039c03486f281cf08fc065800f0da6007c36b801b003a08d413382bf01ce145c4a686df0d1a0024464862301e70e442f8407d87220fc41d54069801e1b4c00f86d70036002400e804f846608d412682670c620af410588410ddd006613d8225039a0af2007c00f0df610b402786cb00321b8c03485090de615644de85488033006c00c816901b603ea034c01f0dae002403e868504fa013c3658857001e1bec2168871019603cc11f891d0c12183c1f688cd0d2e0a5422786df0ab201a4341400f803e1b5c004807d0d0a09f402786cb0d8a1af400d80190a160a8c007823f019603ec0af82bf0c3e186c2ff8859044e150c44e83bd011e16d2007c27d0d8a1af400786090c162204466861f0d62203c470822510da0afc2a28543113a074c1a2811b03da04fc40f407d809e1b2c00f86d70036006403e86fb0a160a8c2c9841d115e11142ef89c101f522be03e86fb0b26107400f86d70546142c02786cb003600642ef86b10d6e182c2c8823f019603ec0af843f135e0afa2c9c01f0dae01f437d82a30a16002445785650d0614442c9868a915f007c36b807d0df60a8c2858a130782032c11f860f0d2e0efc18286db0a261bcc43bc4630a31144e1e485128d8f16442d4407d809e1b2c21685550a9215340ff88770d8e03cc06d807d08a51b1e363801b003203ec1e28169105921de0ff804f0d9621dc4d6486d84fa0af20c2c185139916a614c88f086db12ec2a1404f803e1b5c00485a90d06013c1f6826906d920562a2889d0ca10db6284801b001201941da8686809f002400f86d70b521a0c284804f0dbe09a4032404f803e1b5c14c80090b521a0c284801f0dae006c02786fb14161a144f988e0809f00242d486830a12088c00f86d7009e1a1448e8051819621c2027c051009e103c2aa89a880fb0db403e46e3803e24f2329c47704b116a64a686df015e007c36b8269044e1b9c0708223003e1b5c00485ff0d46194c34285a90ade2044006465381c2007c32946c38796268a2d4c01f044616a2329c5650b53147428c847104b1159e460822884c7098c2954515898a16821dec50b056208fc0a38544874b0a0c500425d8a160ac4068823e81cb17c4436401f938a03941d285670d961bec00486830d0a268432981730ada142c00d80190b52183c34b810101f6094412e801f0032002428a899f0cd60e341de83208b5305cc154850b0036006411f85a3819603ea2b3c0090d0a284c00486851342002434186530df602bc1e682a90a161b1435e800f0a2a1a3434588cd10b2205c11485ab0a86227411f823d02ee051c4b189bb10110e9600480e50d0a271437d82a9074a00244d086531426159c28585a30c9e02bc2d485f10cfa191430485fb047e089c06582670a6e26441e5883d0cd516260c485890451168e12a89c8874b284c2b380090722188c21286e281cb271407286d3074a264c37943a5938a050437d433587f214a20a0c50b0d860aa42858859102e26da072c6fb0552142c36286bd001e002413a88150d060cd407282270bf617fc42c88170c221a8c41785ab113a08fc4b18261039623a429581470b420d1408b859481cb09d4154850b0d8a1af41d288e9115e1a8c34e860b10b2184411f889d04c2023c07281410b690e9600483ed074a0a54343433584ea0aa428586c50d7a003c34f85130d1a1a2c44088cd0b92216447481cb105e16ac44e833513be0d142d183fc902b15cc11186fb0a16002440a82530c62018c234887e902b14842348223102a1bea4e4c01b00320e724e3c4710a3d271621689c50ac215224e2c9c51379264e00d801d1325271621c82b50ac215324dec4d7135926c648f8510935b135403e49a1803600741458234933f0f245094993849608ca4c8c00907da1014311898587220eaa4bec5550a91252e13582bc927f15b429b493d85321b5a491c18b04f60892490c2af12c620ba48bc42d0a91039e0af80cb0036006407380fb0d9524364c2833286470c8c33543bd877a114a1cfc18908b6195432f88250cfa18143498229073e1452483c17305b1226e0c48891920e144243bc01b003205a407cc15901f1215e00d8019020203f40af80cb122d21462b9888a904f062441c481b84ae147240ac47102851a2610586888cd311ec28f464d8cfa1a72324c18b08b517f6061823085270a4414980588bdf0a6411f85eb8c1e14122f4c38d064d15f626f88570a21080e10184588957) (ReplayFast.packedGroup 6 0x73c21f811b13b9021e207808688cb15544b2412f88aa04bc22543dd8d9a217434d42ad8a6e14cc2568008811309bc14f888f00da0afc15e83f507ee02242cb843e84ef141c346868b110221641558277055a130420f86f2855b0ab41ee42778d162164155868d110209dc2a2889d0842168440484650c8d045e14c81168b870cb440f41d58a0e20bc44e866c8113075404441338332170a024c04902650e66024839880130124004412b809204aa005c04900150b1602482c4838b01240e24135809204d2087c049021d01d60248074806f012401b4039809200e202cc04900b120762ae89648ac701243418439086e002a275c7fd05461ed21a7c44f08a60d3c1c741178a12045c28844758ade11d2034c06900d90f1e275856286e70dcc1f583c707c6049e093867e8ecf0f0439bc09b01bd1af6024840d082201622b8c2530ae21af233fc1550e6d18e618383870c7117662ba867e8ba717642e9476384fe082415e475f82e6114a08bc6970b221a2c40b868d0b922204137888f00da09dc11e826104be0d1408b848d0b2a007c0bd89e48eb711e428046fd856a0acc37e40dd809213ec27c821d07160b1403a853a80e7037403947578d5e204a122c2a90489035e06b80728ea714a42c785de83fb00cc0fe474f925e163c036474b8d46196422c474785521d0e2f886af0a8d1cfe2e6806c8e770d2419c464d8c9a14a239bc09f02191bee024854d0df61522397c049001600b2382c0db07811c061928327069a0bea37dc1591059018e0d08062828714f40a144ab8a1612aa324c4970c91018e29e806287a700541e941438446050a379c5070a810eee04283ba805f012401746ef855208f2375c27504c51b9e13786888dc7093c28f46df84ea234a36dc2570a3d1b5e12b89c68c0b062430246d38aae2292367c0d101dd1b2e0bb845a8d0f12e4409465793a620ba250c4a10b29168e25d8971122114e608d82be88ff09f4113446587ee0fd42cb43dd8b4209dc3a7864686c310742d5432985020fec296429387f20bac1d44205840a0a4a18ec0a10b450c3e26182af105d08b601988de80e3220c295406d84de14aa026c36106ce137a025c9d30a0e1512024c04b0ebe01b43b1875300e21d2c3ab8049009a1d1c177830f0ad215543ad831d0ecd078e17f88e6809b0134038832880930124343408d8466026c0f14089839e0af2043c5550a6d01c6026807105ee0234043892900920ed4026807105ee0c6c4a383c280e301241d9406d80920234044806d089901be249845a80db01b43a3842d0ece01bc34688c500e20ecc3a5875311ce124c3ab4071809a0bda037c04b12361d7a036c75700961d7c2168767083a01bc0368071084a1cbc11687530926246c4148202863b141c2c6422d80961d7c28387570e9608b448a87370e02036441e422d87220fc4346868b1102172c42c852907ba11fc2a04195893a2342045c3f10a51012e024808d0116021c037806d009601c4026831d0e960ecc1da80a10cae1d6c3a982f70e0211bc3ab80bd064e1bf40ca84650a7206dc39d86cd031208b232bc56f061d0c76187831d0ade1d6a18ec30f0ea6195c36587470eae0bbc22c88250d4a15942b985590ec61d0c3b3831d101e1cec43c873e8d9701341cd832985f60234043832908c60c82343c08d0112107422646578cae1d4a29cc04b0092099c02682750ec614dc29c84b50ad609a43a1468181860ed233fc21f09f519ae24584848c9f07ac50c46478a5214b425182790b290e66126824f006d04ce1ab813300b10e5e1cb83988c73133421583788c630e441e480e48c470e342254619894e240230bc55709e7135c159854a896f15ac10f8500887f150c44e813f03da202220bc38d0aea1152205c017002a1182191c511105223ca149c209103d00260048292825700240954073801201ca016c009005900c6004803085bb002438242cf801218e2162c00912a9078e0048950838b002425b413580122372087c009082d01d6004886a80b3002402c402b86aa0bda010c40f0ad214ca006c56d001200ac1458075001a0084123822103b614d2010c00d051622940048701045e07644aa400d851614dc145800d005614d41ab84b503be08ba006c28b0cfe043c14b802b001a008430c86170496091c12486830c62193c29a84890c8e1424288868d0d261a2c46285f10cee205c22d845905ba08f411f81a30302066c068809709c215fc25e85a4821f0a2c16882d504961a0c015828b0a6a191c3658681114a10fc2a6402b80120a2c03a87010ad6102c369802b0c46092c12486830c9e043c257853b07da07140f1840f02fa1a1c3238391079a19ac432410f8ad60a2c29b80090e022552015c0090da6092c3418701081615ac14582c5043a0b3c00485090c4601cc018802b0e02043c36b848911ba12b427984f509de191c3678135018a1a1c17d883506451b3e367854b0d011b5e00487010db51b4e14586d3043e087436b46db92aa14ea36bc193045d1b4e004856b051618e416c43bb86c20eea365c00d0cfe12ec28384890042186430b86ca8d9f002433f850709121c0401086190c2e105446e8647001a12ec365c91b0afa1a3434588c50cc62164367845b10621214487882f008a0cfc0bc81f105b605242c385a50c662432362c5550a650f4e17882e907a5)) (q (ReplayFast.packedGroup 6 0x49c464451b8dba1d243d681170fa51246238851a8063002c0184209841212442704a3b8f8e0bbc3f5494b8f5623b43d8493993ee08144a5859684d709ac2cb485d88e628ea39dc7c511ce1fa21f5c73b07d5215624e87a68e770dbc39d43238ff609d43d141bb86461e7a0c8c21b032206ea2a8c855063110d621a85508e37122c49c467f8fe61fac24987fe86731c6c42e86cc824f049c19c873b00aa19fa51dc19f08cd154626a855094732314440820307da2502454c23f115220ba23dc47b0a3124ae127869881eb0c1438083c30a3e03d401b48c392561502296c52d093a230a51bc7d90ffa1fdc3f788ed0f950e0e3f487790f1e0e0c3e24a2f945e1f4a515ca2b100528d63e284bb0f8528ce4d387ee94571ee41518a2a92eb1eec4ba879493cb12ec245848513ca150a518c7d90f961ea43ca877f07061fba517c4bb0fa128b61b484529457200c3f687fb0f721e4c2d187f48b1f15142c7852a878b268c15183c4945317ec112481f8dd21c843aa881e944f1b9438e8751103d11de23b86da81b303641e14a2589261e8239dc3eb0e760f9a511c48b1221285650a87a29443168c3c34a1f88f61b6a4acc25312b12876469877e90d7234c3ba46678cce167a14ec29d1279168e24585a28257159409545d3879e174a156c56910d60b141564897898a225a4dcc50b1371272628480e4936314f44e446318a1218c2448c50913610e7e284839e838714240e1411d8a1204722bec5090af914561e78514826314244484129826204a2031c22300c524de284893687070f2c1c145138a12144a06ec57501b90c8e28483229137142444d40658a120192355c5090d55238e28488e2836708640d948e9895e23a2498c50b1261245628489148a231424288404983c2012250dc08101060b0a4c6c29f125e263449e434b869612d22e0c5c10215154648285508a4715cc2914a1984de02bc4fac9f5023528563cf848b0f41284e3c089110f2d106620c83a89423204c3f74a0f937a0772494c2ef0f95049e1f1812707d50f4e05883d28d070acc15a86828b6709bc03682990b65241603c8928824b049402c45ed857a0afc0f381390bd90d161a0834486eb1ed413487a286e70dd41b9409f813e24141f5834907cd03fe0a8815901fd283603c807b09a20adc2a74a0982e21142325c9550a5500b606c802c87ff099c11343d381520f4a059c0470c960ffa049c0930165281e4c5867c933705744cd43a3918a23341d141b3848e06440d948f9843e091c2ba828905a10ec61d883a9016223e2502c2750f4127fe25489fe940715d4021490784a2241a4fcc0090a6d27de040808305810d161a2845886b3100c1ac45398d2e16443468881050214e429649f385e2129c22c49ef831201ba426c84d0ee20f3c3de49eb925e1eb24f2c6670d65100620086809397272c40049e389a213f24efc4d10a9d178e2f185428d07002c3414991880626424eec7b704fa1e920a7c14f069d26d615489b493af111c16a48e18f4223843d943c589261ec2018c0310789092e125822e93ab1f043e783cb0ee91d2e3a588fa939f0d1429549cd8f3606243c349c98a8a272448784ea93970a8c3db49c98bbe1eca4d0c4d30abe26824cfc7fb0976200a18dc27d12bd0be63d884930f65053618d82f9133e11bc0a642f9863611bc17c409d80f202722e6c5cd111d271e447858f125d271621283e293870a7c3d549c182861e8a4dfc1430f4105560aa88c8909f200c3dd848d00d9143e42786d0823b143c08e8936937b026c01649bb848e08ca4d7c2270f450f9624e88e486370c6c1f2835308e60bda1f2c3e508e6053236cc191045d0d1e21283be829b0bdc1a6834702990f9623982f886370f9418d414d884a053223ec5090db10c6e212831b08f924360b5841682af055c04e43e5884a0f92226c4cf042e1b021f2c46b133e0d1c17b83e500aa19fc464414d87ca11340a6890c935b0a7c3d849a9853e1ee24d1c29f0f65268610b84fc933f100443a4379884e0de24c9c1590e5d2646203805892e31f640a1879a92ab09d413787968de707fc37948e9843a23a21e2c02d0789254640187a9091a23924a6c5090a1620024a4c80302861e9a4a3c9c30f511b2614482348007000c364448d8fee12343fe493d84d20982494c07b056d24361f2809d0e111a7e28484930d3d23c637587a291d315ac27e410d8fde1fdc47987fc813b027408648df8d7e14aa46ec7c307921f42461c7b104fa1e7a460c6bf0fda1fd424587fa917714243f787f706461ff2360c57509f9048e03c807b05710436091810c8a1f1b04287431b86360efa2fec2490bf922be3d285090f461e84191879e848b142c122475f8aea1d7a0ebc57503ad21b61a6835308a921ae14884af0a69219e1c68452846f064411b4733820a1cca283c3050a0d219618383be90af10b44a445b38b6609822a9c4d30aa521361e683c90edd20be13e82be905b0f3428b868d119a1b7a414c48b11851bce0fd84fc8cdb058c4df46478996157c2a740c982620322094c05502520e3c22645d38066145c45d80ec8a2b00cc426851684430764110450788e6119a0f7c4d509ae1cba0e7c67709d107260bb81ef0392073a25bc4c70a2910fe23684b685130a241438058839f06742e9818e823709f430f86a30d6221b415f880f11c2) (q (ReplayFast.packedGroup 6 0xda61c7836908560efa2ddc0ad0b7513ae41184ea8e2f142c38b48f58a1623d2338c8230ce11c9e285872685bb0f2449b40bd817a0b7205cc0b905b924de1c883ef05d624da4a4c0d90ef124ce4d4880289d71bb439287590ff61ff406c87a30ef213ac3da8a190fa50b663d783910f59088616c822105a52426401850b129123f6349868b0cee216426f82ab0a820eec2a143a18a520e8422c400d8516003429a422183f60882224c03b0892189a461c1890cfa28a243ac1891211036606c85190ab221d2452c02d107911261278681089224b243ac87510f7036437148758ffa208c36b89c0909b11bc52548238a161ff2380ca5708cd1bee3cb82a30f51027e16e84251192219404f44638ae622221a5c4050695036616e846301b10d2e2b280e70a6614dc0f0834b13891b262858a4c8d43204413e89328cdb1a843d0465380f205ac217834e8c07082c24e80688bd705441a745bb8cda0fcc41185ba8b871464329851c865f0cbc2e1412b81ce04ac28e458f882601d22bdc7db07221f3a2a9c2a90fb107d62a981ad03e914c630187d88a37142c2d144f389e6235c4b282b5001510c60b9857505b10d561aa81ad0c8d0d56216884a86431e34249878a863f05cc22a42fb948e1dc2173c7c50f86270c1b64293881e23f212dc28b046715b429d4231820a09820d6c4310359077e52b8506816b03bc078808f0169076630f86a30ec60ca452141b18af60b9c2cb41af8bd608f20d6c4390015003e1c883cb00fa0ea414980ad014a003a0c9c575141105d63ff8801138e1eda062c0c508220ed206fc77f09761dda04dc779079a1f4a046c2c5089614cc1a884b4801321341e183bf02b6109421680df108a00242398037109a0efc1e1815b0136077c0ba80cb011a1fac3ea87e1032606bc0d68a0f0516096a0d7c8010ff21ffc24e808b143a1a8a0d6c53b141e15b412d419390ea10ec190408d908a0024239884d07860efc0ad809b03be05d4288868d0d16220442c808d0786253401b83bf02b6026c0ef841d141e08d412d817d0326015c0ec82fb06421104221843b05aa14ec14b85450fde2304098408d877e0f0c20e8267141e096c14585ab11be200a004c84d108a0efc1e1815b0136077c20e8701006e02340d881ad0462141c13381ef129a08cc18f8289001226d4460851b06a902364268845077e0f0c0ad8701006e026c0ef841d011a08d44dd81af04ce141c25c81ef129a26d418f800911820d5428d87ff14b2230a28dc3cd0a361f5a1aac77f0b1e1df218fc38912d60b8452e8511046725343ea88010fc20e4439341df88d6295c3808467006e06bc0d6823282eb2114426817503be229423984b506aa0d4418f41758d9221341e1809b077e056c4ab84b102ea08d429880490df60022364c84d0786211443d8037114a1b241aa895a8d93026c36448a583be064a43dc00d096121361828845909a1dec3ea83cb0f8d1c4e2b9887a8177102c372400d848e003405d40c980b20864483400d801a211205dc0bb0ada0a2c1dc8247114a032411840bb8ada0a2c1238845045e02ec0ef805906ae2292250c4bb0ff10ee6250835506ae0ee416e41b588da087c0da43b9817a0ee2250c2470e260a242504a5d8d1a1a2c46288590b56043252dc3ed0a511626057858894b31f541f887e094af133c266800a91871ffc461880094ab10a43514a538aba10b42a74a518c1e1a5c288464d87221932527c025004e09020fcc54103f21512526c46908e2050a44ac2511129292e2ac8518858713741614a4986aa0eca523c2ef0edd29162168a3e92bb25743e74a43866a165a520c21f08f212ca51ec50b02851c5e15180d6874f0e9c11446c5810e103c0f086c485eb0e2417a400b80160b72034c0690e2d04b62258453025a05d24acc57312b12216442851084db1d3403d876484d709b41354a1d8c1624c237fc6ff100527d63ed87e309261f724c3c7c905de1fb24b4c9b504791b6613486d888ff1eec3d4847f100524a62b282369127186c42c861f0c1616ac4c389308e5f142c4d846d9912616a2348c15b0e6d19c6275823e8b170fb41d944a18db2016211bc4710a31084e3ec8213046e2002192c49f094108de1e4858a842708dc3ec87ef0cb2084c3dd8571104e1e5211bc7fd0cb21f643f788ed0fed084e13487d90fde17fc10984770d221e52109c5ff143903f62ff88d30fb1035e13e89f4816f24443388812801b02dc0064035806a094406b80fd037302dc16e41b3886e0efa0b6c1b300b1035e128803508e6067c06b872f060626f40b6419f833e084c0dc416d84a200d44b48327064a05b41a68289046e016237dc53306a21152301c3910fc9140e3e587d907920f2c40085bf0efd00c61e080db0061049e12986fb0f7609343d487d904ae1dfc13488d3024e140c3018645015e109440687cb07960fac1d646fb849a1ea43ec82570efe02bc12987bb0fca24ec401827d07e2236a093c7a90f761dfc3ec826911a6049c2fd45d790e21bec1df413d8dd61e9209dc13d027608fa21ac6b10853229c288418d870206342eb863a87d71f6449487ee86e728ec3ea41558d1a1442093c817147901ee214807b024e0dcc2a4407b80f60fac2b08429086a0554018433589460cd251fc4d70a910fae21483eb077d28f647f80cb119101ee03d81278852) (ReplayFast.packedGroup 6 0xd0439786b10d5e17fc440864b0f4e25fc3dc434190061bac3d4433b8f520c8640187bb0fde1ff4350879481f303dc43b83bf078610bc190873701f10c861df83c3085e1cdc183c2f7076d0be613d840d05ee02f41db423184621ff213dc0bd076903de43d80f68463200c3dd87ef0c061e5207bc48f01b2053c13d82310aca147440d80f705f226d4364879f0f2e1e0428585a3137d0be62b2881b091e053c3dd87ef0f961ea43ca81890fb20be44d584450cbd0be60a7848b0fed03de2b28a0b081e03dc22a834d076508c613d848f08e203640a78230850f28f4097427b829e21fc49d86db01b208c64da890912aa08c4325849d0fde28f43cf42318d5222042c889b912e907e621683bf145a0d3a03cc0790bd506960ff8992829f21342ac81a5149607e421684d709aa21c40a7800a83f310b426984d109e2002c229815112c9075624e806c834b156448b400f87e2003a0bfc773015e1f32097c79f0f4612740bf864b034a0aa42b988b30f3226e4462812f11ce1e6a0d2c7a302fe1e7c24e852b04f21aec4ff873d0e161b443d281d5034a242c3ce8277123506963c0879912360e6c24e873d0e161b44346869304ee231433b862b0f3a0ff41a3834106fe0bf423084e9034a0c4a0eac7a50a121e8c3cf849d0a5609e435d89ff0e7a1c2c368879b07f2022c2cb879d12161e64289868b11fa216440b84c309820ef4404417f91020aa44dc412f918a220422c852905c2162a02ac05507160d4c097415b8aea087c0ad417b8d7a188a0adc38d0eb501de1c3815a800f1494003827b0cfd001e003852500ee1bfc17c814d8a121444345881701b7014447f40d3835a152203bc00705f20f1403b85390a2101de21a80d3000e0f1417c85250bbe1074284889d060e01dc1bc8421027e051c4fa88a9101a27144e383c9079e282420089c280ef001c17c85df083a079403b880d138d01de03b88650015034e44f868b102e2484003889f0d16205c28483c5113a0c1c1de837880ef0f3c4e1842f0e09001e00380da80cf10cc51240078d7e122403b8007029a034c20e806702f61d5429286bf0a221a2c42c8817000e01ec37f892109b204dc154811082f71494288868b10b2205c003807b0dfe24844538307092605ec09b817f06f21314508417f8a4a01ec37f8509055209e4115417b81a6107435f8077000e12240a6806794ae019c00540d38a4a14443458859000e01ec2d586fe800f001c35f852500ee034c005817b0dfe10e4323417b86ca01dc069800b026e14944fa80070d7e1444345881710b20c1c20e86470dfe107c2ba816b12420de41fb888504ce0b5427b845281a71afc266835b0a4a27d400380770a221a2c42c868d0b961424183857513761bfc06981f90a8a0ac41bc83f7110a04541f0832b0c71034e35f8387083a18e419d83490895019e1c3817f06de0d62003c2970d7e11b4190852500ee1444345881710b21a342e4850909b20a1c3908755000e08f40cd806703aa1bfa033c7e709520a5c183852500f60ad44fa800b06b6207c13c8230800f1f9c25486e9052e14242928307026e0ae403d89f50a22041c033868d0d1617242e5881704c2099411e823f0a4e09e40bd80d3028e0f841ef82df000d0a1e29282970a120c1c14386ff00f60ad44fa800b06b61444346868b06be17242e58817020e08fc1308265028e149c24183e086bf124c3a886e50e3a126c284868d0d1617244c08817047a066c0cc83370e6609e41304287852e142429e891b05721a2c453813710b2205c115889d124209e419b40778a4a1afc284830709b2079403b829705661bfc48d868b114e216440b889d077a0de401e82790456044203bc525050e01dc37f42878d7e133c529407792361a2c42c8817077a01da088c72103a901de35f846d12361a5445c868d119a085c0f2807708d6271c1908307091215d4226838b06be0de4088895700b2271414389c105aa09240af8443088e270c3b383cf00660ed407880ad14110d7e48d868b10b21424154889c860f129c24c87e684f7210435f415b8abe278a07cc40d076902fe1248289017e03e416941598aea295c13d8a1881b71afc2ba852501b6146433f40db8d7e12242ba835f060e28640b5815b060a271c1e08525089e036c4e18a250dfe05641e786bd113e087434584fb10b21a1a512c2b50c8d0d7e24486bf077e056e2ba842b085e28620acc6bf091205642ba815b085628620acc6bf091215d41af86bf0912056450cca570016085c27d4159819628241e486bf0a4a056432386ff113e264634588171261109e01683c286f30cdc3f384a9103d0cde24d8493144d05fe2ba838706f2109c0bf833713210d662ba835902fe264602c8991032528263e884930f9d271e3e184930f812716512879e93871ddc2498774938315d414482d305a205c410e8058937706b42a749a9885621924b0c75f134206b24adc13f02cd255e1428961110924862848920926f10841538544912b05cc2ba889486d3159445942c18542058416040c590a20ecc062812f069b0d341b4490b860a0d1a1d1c183074522861c889c888f3228401b84419166242c1828441077d0dde10f838d08f2290428084af026a07140c9817106ee266c16a81ff0015177621780db11550a9626182a50a850e3e2ee819c8363116c22c81830361))))) (q (q (q (ReplayFast.packedGroup 6 0x3f449487950d9a1fba07ec1d501be1a8c2ff80fd01f209c43d4832108f611fc05083b5087a203207ec7f703aa1ea406f86a30cb207643e580fd0fde1ff43668a1f0f2903f63fe88030f5219643bf87ef0d9a1e544ac87bb04fa03f20ecc2130f51075606f86a50cee1fdc3fe80a303aa1e543f7848b10a21ff448887ba83ab093406f86a30cb21fdc3fe87ef0cd21f2c47680f90fb1037e0ea80df10a2213a0eac0df10061fdc3f787fd0f520c6c3dd85730a3a094c1ee879481bf1fdc3fe87ef01be1f642b281d90f520754247881b0f760ce43ca41d98aca189c06f87d903ab159409541279256112206fc39b024e037c40187e50a6224ec3fb87fd01461fbc24581d50f5211bc3e581d901ee1dfa0ecc3cb045507563fb8983091615941cd87650df21cc418488ed05de140c32a865d0af2198432288310cd60ea40de81c1067a0cc41f985950aee0294313877e824f1494427885112a1037e03d834b1005028e051887f0146147c0a780a301be048628c80f9107a20344de843d0769037e05180df024e03d40ea80df0146076409082070efe049c3ca87cb0fb2200c24687bb0eca1be439884bd097e28cc190822107e2027c3f2422b815e1882103c0a31276093c12b80df029e0cea0ecc0df029e1fda0eac0df029e1ff206fc0df01ae04843fd40d781ae28bc06f853d03aa251c3f88949015e149429e8823064623c436f82a90bfe08aa0eac8790a7a28cc06b8a2f01be036423c8a3505de25241e585251182208c051878f0066116432a865d10b218b418a82fd10fe26c420e83be81af028c16180df01b214f406b894708f203e206bc2bb01ae037e05184bb02421fd406f851f0dae09543c681d5134a1a844d341d58a7a028c371894681bf12ec10380df10f21e3206fc0a30976081c38989a50a7a037c0ea8a2f02421fd43aa86e90e42130426189a303b2182c160861d11020ca419a825d04fe207a160c0a30976081c38989a502421b9c3fa41d98416187c0ec82c11011081e0ea8a2f097614f406f81210fea130426180a3128e281410382c390fe2692103c0af11a61bac466861d040d075625d853d01be04843fa87550dd21c84051887f134a0754161894711c21aa42c8850b05461c5c48e80e3105d0b0e0ea84bb02421fd429e8a33017a24940ca4281917e244a0eac0a30976147c43f89a5073604843fa84c10986075412689a30f1a142c10582c30c3a186c440885905ca0a0418c827f84fe2802140c28111bd0c663aa86e9068e0ff2172c4a3129e14aa161c94f0579075605184bb10fe269429e80df02421fd426084c3128e09f40ea86a90b22081c161823107ea0b941fb881f06170a7c3b142e5854e058441742c38e120284375420789ba128c25282c302a6058440f41d5897604843fa827d11bd04862b285190147028c090820681470754051834b04620e440908a2e84631f7c25d87dc840f081c28581d4840f0754517853d0462251c10385f103aa11c43c6846f0f860b943bb8033079614f451982ef01460d2c3ee87f10c520c6426d8834840f0754517853d146611bc23880a3069612ec376875912921f7c3c787c50be220d41e5803305de18a424b8495083200741f9820685cb16fc051423183aa28bc2378471044608c40ea84bb08e226fa118c0d9070507560a787f70ffa28cc245846f0f9611c43ca80a3069604843ec853107d623b432f85e70b2203dc3bf8a3110a20f2c3dd8579045a1a24050817d04ce08d2090c46f01f1028e04f80a28207231422c40a388e2028c08187f50f1a1fc43f388510cd9040e081814f133d040e0a780a3118211c42378a33020612ec3c787df02422094352830a824327bc42887a28207028c237847100761e543f287cb1466040c32e864501f21f6429883eb07e20ea41d783cb01421dfc12a839c82071ff43668851128d028e237814f03aa267c05189a50f75028e0a78a3308de11c40ea88c104621c94376875912921f143c787df0ffa208c26384c506161a8c34e86a70cb2216403784590c3224dc08d8181030e0b942d285950afe0a041fb81630206028c090430b811603e43e94231829e11bc23881d5097608c20eac14f146623043f887f50f6607543518659061611621a3c937103d0c2e3e182ef01f21f42110c033041606544a082ed05de1a8c35286a90cb216f433b859100de23640a98187061616142cb85b11012058405a41f3897619aa099c28b044208ba08dc9370b4212dc0f940d7829e1ed43ac86ed0e4a252441187fd053e046c06b860b0ce2038c44985a881130c1c3d285090f2e1cf4368870b068e04cc3d385110d1a1a2c34b888110b216441a480890f510d263cb83070f4a0d2428480da826704cc1a0c55508ca10b446b897d034a21c2099c3070f4a04cc3d48947068104ce1a48347060e1e9401b876b0f02215c3d4834102660f3c3cc81f7860a11ac2f441338a121e5c3d481330df61cf4368870b0a2e1a2c42c889d126e25a40fb85a5072e27221a4c30714a21e921a3c79d060e1e9403d86fb0ed61e74284890b11921e64065881912850c1e0a787a9060e21044a343418a7a1bec32b430784b214f437d850b10821e8c2a186b30cee14743cf8a130aca215207cc0f705f203e41a0843d081a10441e080c7060d0d0617c80f90aca15cc0a783b5014226f41e0841d1182) (ReplayFast.packedGroup 6 0xa41e785d30a2e145434986950bca18ac45c81a9062e03bc0e6837f02320752039c71100e607bc39880810e52010439682030e16246c349862b042a0fb4355871c842b020c0408729004600a41d9868105c21c0c1e7831483df26a426c80c30e1e1584438842d0ca607bc2a782b30015080e040872900821cb40acc07d123501ce039872480fb09fc346407380fa10bc03983c080fb26a4005871101861c3c0ac846d0e0e07e43988083004600a4226837b0716080c21d83b305c20c4c315807c8407020c04087290e3a01043968027004600a41df88690a220ecc346869307da22042f2862b0a52069c22b831283f3030c387806780ce10b4432884b00150106041871d081e1c8402087250916080a020c0c30e1e020c207856d042a14ec03a81f900821c1a10ac4890106103c38e820381021ca40418509004e00941208609118a080a0fcc0c30e1e020c20780810e52009c01281f90e161b4c39882450c1e27420fcc71d010606244ca89270bc1030e06181f8840f0204288872883f302043948509004a23fa0efc42f14ad020e0408729010614420eac5850ba1073e1fc888e8107009c345881701061cc4012824481870204528872881071c54041870b085a203438880f101861c0a078c42d005a0f02061c0810e520f242848023004a02bc07685b9102e293a041c083010b10b440640838e2a021403d871907220204394802300521c441e4808310c5021603d871907da0fc4396842d0aaa11942998a3f11ae27e4005835102a21142041c2ef0e390206013802300521c7404088b30e22020c38180850e1e030c38380f10e2a0f2c17783150c5e179c48988410e4903c604088b3119e03e2061c081046d021604088890e0e0204445870b010222cc388871d01061c0c4ca85e10312162449387148107020440d80830e561c3a041c0810c4e1c2c38e870703aa2652040c71d029e15bc2b285730e621c94396870f093a020c04087068107009443c84ab0e1502060138023004a142c1518281048501fe21b89de80fb009c012860d0489017e235886f03f6221a02ec52d0a5100f602e805f0ec201f439c803d0eba11c442f873d10fe1d0444980c280bf01f439c803d12521d7202ec03d0eba053c3b2403d8a221a2c40b803d032e1424377824100a21d92020c38b087d00f628886930c56010439a842705fa017401e874500fe021418982e1040d017601e805d0e89010601e8745079e142403f808112861a2c34a8859117203bc065887100820aa43b2405d8e920f240788750808321c41e080410ec9016e2b081f8808310742a2403d83be00f43ac403f891615f201ec08300be017402d8041007a021401f8a270a22207c349848b039d077e03e873903be01f439c82150eca092c2ba874104da12e4283424b80fa1ce410a8765071a092c25c826d0e8205ac424426d8a120a8c4fb89770a85092e03e85070e7108561c684730aba132c10a80d2845f056c1bb84ad00e903c603f808505de154444f40e9815e0f2c41040c384fa286a03ec07d01861d7203ec03f0082016c02e805f007a289c03e817d007e017c020805d007a016c40f8083010a26cc2f088b1118a19d4037876101ce1d64051848b09c5030e191807d80fa1cf4061875d007e017c020805d007a016c51381890635030e074876101ce1d6403e873d007e017c020805d007a016c40f80f1018503a603e873d007e017c020805d007a016c40f80e901060214420875901461394078c6750cb21b343a840e980be017402d8041007a0cda03ec07d0eba03a4428876110821d64061867b0b220c843a040e980fa1d7407380e90eb21d04061867b0b220a644fb40e98516092a061c4d9014627c203ec03f0082016c02e805f007a289c1368761063203a440f889f0d3e1a3434a869704ce18fc45c8591045e028403f8081068e03c43a0873513ee030c3a4807d05c90d1e03f80810492227c45e873484db0c6405080e900fe020444f86950d2e22e42c880f10e6a030c3a48347045e09243a089f705462284136434784ce0a2c50d874085cb0a8c13640e980fe020418c80a105ca1d14288868d0d2a22e41a38735116e03a21a3c2e50e8a14240618749121603cc3a642e587920f3c1724319868e1d8411a826705160c643a04347807e017c020805d007a016c40f85110d1a220411a826711f61d4219dc00704550ce6124817312590c8e0be831a864309bc50d431b8a22214c4d943198a22228c50d42e58e92030c39a420d8c9e083216bc24908610b0613f81548093056c0248416850f05cc21883870cf213fc4b68049078d09fe440800711c9095639486f11015036606c88cd1102276206cc2550f9e095406c88cd11020f943e984690a4615c4161425581b215cc466888104ea095414383e50a4211a413f428781b2233411182c108d211c414342c184ea148c435425584ea094c12a8227058602bc3ba40d985822334440827504461eb43d882270d3602bc3c180d90ed90b0e13a82271076088c34d898913990b064408007101d09fe469894881b311c423b852301b212743254257842e15d40b9843105ae0124379422b94aa14a2110c26f1109084e3c480630f39081e05c83b683b3129c46389f283ab18142f040df81be21043fe40df89b2037a07ec92b08f1037e3fe87f701be1a8c32c81d50f52)) (q (ReplayFast.packedGroup 6 0x33c420805d029e037c1c883f110f2005c07e876f0f8a1e1424e820b122223640a984c3098203d417883810c6a18dc0fc80c3054e1d8a07ec3f10722210417780fd07520f2c3bc40fd85de03d61f8819481af1db41e587aa81a3002c1c3842b0ebd017602e8573111221040a780df0a16050c0a7812f01bd017602e80cf06450176068805d07e2027e04f835280bb14940a7839b09d6037c02e869d10b2035c40940d18ade170a067c27112160d4c07e8955052a1a7442c814f01be03161b0880c802f005c00983ae816f0d2417940a5833e002a051c0610aca049c0a580a5019e031409580a30f3215940a787c301be0a7c24887850a361f02051c0a3127611c40a582bb060d028e2b2851d049a053c1a580b701ce028c06f829f0296143428588130d62196430588ff0b0203d408987e70fa203443c64113942e28843e740f58eee1dc44768774818b033c0a780df014a0a7c09380610aca039c376894910461e8c3e280a306961fc405b80c50fa60e441e5851d049a1e3c01985bb04aa0e4441a8747035e125c24a841f0336030c0de40c58aca039c0a5840f0189033e067806081db24bc4c686b10d5e169c331839107b607cc3e840cf829e037c364893a814b0184093814b029e037c2b280e7014a0d2c05180b701ea214428e82530f3e1dd43e086e501f2142c3c582a90f9e27542bd8033042a02bc07682fd0196033c0fe83c105c60bac20e85470d62044c2ff81850d6903b611f860701d908560a780df077e0f0c20e80cb0cb6151a07ac85101ce03e40a7834b016e039c05180df0aca08543e987d112ba08dc28e82a904a6273422d865510b203d42a34237829e08da10ac14f069602dc06f814b01ce0e4410a87770ef20bec245850b084508560738565042a1f143cc87c3111220a43c24215829e0d2c05b80e701be24ec2858a4d142a20d2052c34b014a1ec20dec245040e10843a140a58f66039c051814f016e052c3b686d50f6a1eac06f848b06b60b643d6894b0796188432a80a5015a19840f9883106620cb40e081bd04290d6e07380f88297039c07b412786d2018207ac6610cfa0f5c0f94061829611d40a580f512b2049c3eb814f121602dc1c888031266142c40680a300c103d60a5812708de03d2089c6af0b961ac432083f30756044c1ef414b82960c8e42080f682971df41ad835f0f4e21e41b240d187960e4401985bb0a160dbc1bb8323084224dc0b080d102961ada1bbc41f0e4d0dbe261819b11e90c8e0fc832310690d960a788030a162104515435f829e1df41ad89330f72200c28587c9024e1f5c3f68589015e1e4c238835f07a220fc13487fb10660a9436c816100450d7e3e481270fae1df4057835b029e24cc1e58803130e02dc1c883ad0c7e26e21adc4630f921fb409387d70f26162442887a6824f2104093812188e20482093c127006e110407c424f808e18ea093c6d7024e093c234814f1211093e3c9814f0a46147c499824f0f4e053c40189b90f7218143f641fd879607f41d64359815202c410a4235846a0e3a181c303070a0c9a1a9c14f016f0d4c05b82378a16037a05bc0b70fb6122c3ee40b7846e037c26c82130f1221443d780a3016d07a624e81e884fb13041034237846e1b5c3b942378fb6053c06f82370ade15942b987df0fc61ebc24e88790f3a25e413e850b095620cc06882a500450d4e42087de869f155c30b88d70ac61a0c2a6423380ea08ca1a6c4ad0a750c960df81bd06490d26023862482530a2c49f40c7878204a406343478b5e069a197c0a3065d0ce60e88337823e090a197c4a10fe5085610a809684ab1fa407387ec807b00f412a4023804600f440a411b804600f408d4325807a008c19741b1807a008c0d8426b807a09aa191c03d0649061601e80230309003e011803d001d0c86011803d0e2d0c6e0118938840b008c01e82048633008c5034317807a008c1e940b3807a02ca18ac03d00461942189c03d00460ec2088c03d02210bd6011803d096d045e01e811684ef00f4011827685cb008c1cb42b380460eea140c023131509b601e89ec849700f40118896848b008c01e89da848700f41fe4241804600f42da42358046160a10ac0230aed081e011803d1011080e011803d0b4907e601e80230b4107be011803d0b0d0756011803d0b3501ae011803d00d5073601e8584835300f42ce4047807a011a0d3c03d0b31030e01e8596812f00f42ca408180de0202041c0070a5102063f687d7130e117202ac3b300aa0bda030c41d0e8500d6124803500c101ce4c8851080c30c1450783c2809312e423e4041807a008c28488130b560aa449883bd06ce16d404b85f0804f10ac217800a804b05cc20b402380460104003872c8047081c34985e500921c1c4ca870b0d1a2204020872d0106008c3818a5b0d01008e0248707040e1a4c2f28023004e069c0be8083132a1c2c01280c30e1e038401b8305107a203417a842f05121cdc11a4049840e1a34020872d00921c9438e849d010601043968a390e41012601280c30e1e087c2ba838d1482295c0b580490053266c229402581021ca4012872500521a2c40b80810e5214245274029923607e43984025804a1c2c040872900820b0439640258e2201cc061870f01060ee4383803b004a0ce43814025807a020439480c3004e008c03080250d72) (ReplayFast.packedGroup 6 0x142415180f700921ebc3ef806b0fc60064156879c80d70d4c3f080490f5e0a8c370806b04de1444037c68d00de22042e481ca80df1a3429c8881139e090a035c3530fc2012411087ae80cb012c4064005809200143d7404d809200643d7404b885a10743f280490f5e0d4c3f08509123101261a987e100ca1f94025804d083a0122032c42d009b023c0328073009a1f8c3ef835301fa1f82026c04d0ada14cc1a987e100e61e7403581730ee6057c20787cd02fe24541e6869511722514075406b80ca0d4c3f080730a12084c2b683530fc2012c25c850900d6103c16280c90f9a0a3410c877305aa245414b88cb0d1501ae2b6844e809b034c24480650fbe0d4c3f0804b097201cc3ce82bb0a121a34349868b118a19dc42c87dd0fb61b34487836d0c921384026814903d601ac1064065809615d403284ed00ee1f8c03783ed00fa11440b58a5680fb012c20e807d0fca134c0d6407d809612e41a9847d0fc101de27684ef0aea12b409a8075082a05c416a809f08a101be032848906a608ac3f0406580ca1f8c039879d00fa0d4c3f0806f0f7e0e342ba891b113e1f9403b89610f9a0f343b9406586a61f84039879d00de1efc1c6857501de14ec18f82670ee6043c03287cc81df01bc3df838d0aea0b1410e846b0a0101be02587dd14ae05ac03787e30fb601cc3ce80ef03ae08ca077c3530fc2142437083ed081e0b143e681c707920bbc44f868d118a18fc1d188f70625027e0ff80268097027c3f180ef0fbe012c039879d04fe1a341a987e11236294c3f2409f809603bc3ef813b0aea05b404f8153088613d416a409f82da03bc3ef8575013e14ec09a817108a905b607787df0aea01d4209838b095a13f41668454827715d409d807508260e2c2568451059a13f209dc5750276054c09a84f50be5054e1c5857501ba08cc27b89d6827715d404f853b032604d2077c13b01de1f8c025856d0a961f9209dc7dd06a604ec3f040ef80e603bc3ce413b9236216c4c740c98ada10541628413051a0322025c29700e61e741a987e10a1204ec3f2804b0fc609fc30486af02270ef4490802281fb1b8407e80d386a6246c3f0404b82761f9406982970226054c3ef86c1013e04d40c9841d0095054e09d87e5052e0d4c3f0850901ed044e09d87e502a61f7c08787cd00e61e741a987e1071a1efc08983c901ba227c34688c508da1f6c413878882a70d4c3f0837b0fba12ec01f87da8277158448b40ef84fe1a3409d40d3859207ec06987e501de0dec1a987e100e61e740b684f709ea03740a9416d84020d4c3f087df12361a4c33b823109cd03de48d868b10b20db43ee404b86a6012c3f040ef81de07ec01340ef858e0b2422940bf80fa227a039c073011f02dc3f2406f86a61f84288868d118a1f6c30c88810dc21f74003808311f605b4037407386a61f844e9868700e5021e10f824705a101ce04787df010e0d4c3f0891b0d1a1a2c4408073017e0b5c07b40bf84ce0a24295838b09121b02039c073011e1f7c10f81770076085c10e83530fc2246c3458575070e0e2c005805902d602fc07b4073811e1f7c10b802702ee1efc10f878904020d4c3f0808712361a5445c86930bca01cc2ba82bb0a121b843af8773079e1c3401989990336008c11c80ef0ba6057c08c87db08a2059c0c383ed0b9e08ac25380c282ef023c3ef8217028f009c406407386a61f8428482b10a8a051c039416d91ce0ce2047c08f0fb502de2b084f2811f021c3ee83530fc214443468881118a257c03781d1011d021e1a987e10fc60a2c3ee87db02da05dc3f280870f9a02dc04287bf05fe23b20bbc7dd0fb605b424583530fc2142425d8177113e1c6c346868b118a198c42c88f303e6121c1b6890f008a0cfc16d833303e2184c15941778fc615b414580b704221f320b6c7e3055a1f7a0a5c80d107a1a441da40f7902e21641a987e10a12248407b4139843e10c2085c6cb04790246365819c811f2204462849d06a61f8428486e10d1e0d142f883a1066d006615d813b0d1a09fc3f18019052e25e423287e4803309a41a987e102761a5c2c882bf0d1a23341138119011e27a415e801911de1724370825f127a05e409c809103ce17b408585c50b8e17540e681d5031e0df425e803e81ab07b418a408f84d20d4c3f0850902960a6409d868d0d161a5c09388cd102e1644477822711d623fc00c82bd003e068c04780e301a9054e16087e282970d4c3f085110d8e1a5a06ac0d5041e17dc2db413b86a614443f0412f8bba295a08bc3530fc2220c0e740b786a61f841e483cd0f7e00d43b9400580f60d4c3f086e1022d00060028001016d04ae42182e4824f1a5c2c8868b102e0a8409d82be805f0e1c1c5857511f20a24021815102e200bc0b64113879212240f187da81fb1a3413f82770f3903de3b982a904ba008a035c06b0bf101de1c689a1035a05ec229821d02d601dc00540d784a225ba067c38d082e027e47482c480bb1a2c40b885900821a32007c0cf108203dc007401783720772007c09f029e037c420800701161aa42c886a31162190402e80cf01ae1dd400b800e81af001c04586a30c821aa42c886a50cee017442880d6802f214402e400f90f21fa43d887c107e20e4400b878b006608b448981770616003a06bc3f10722210406780fd0f561ed406b880681fb))) (q (q (ReplayFast.packedGroup 6 0x58206fc509113a0a94011820707220b7408e831a818b0cac0604063800a018c062804b00ca023407c8073065e11644568654818b1424288868d118a28dc34588590d1a231417384bb06da26b447689ea80c7001404f88230ffa1ed437687c50fa6058c3f485130792066c177868d0d1623142e4885900c623dc49784970902131c06283910236047404b40c58046051413240c182f605d40c740638e761f4a015c40f00560eca02ac2730232089a027c1070539008614d836a803f127c48040058682103c02a801f000a15a41c6845502de04d4010401f800a015404e840f076a030409a829312a60bdc1d9400581ce027420780c5019203bc0328081013e034c051832f06da23d435886af0d6e17fc2c88005130209a44c68063009e007c0848234818b103c1da80a1013a06c420789b5013a0ecc17083b50142039c06f851103861a2c134837510b20db43d9405580aa039c04e8185019203bc032807f010209a441980c4830b015404e8a0b014210a435880c50361045621a89fd0e5d015608a840f0ad2015208ac0e7081e02740d980ef00ca06141d982e100e6027c051832f13ca16341eb81148367027450580a1086a06cc0d8c7a903621eea0d9c72f1352107406341b184d2070a0c2c40f141605ec4f0818482c70a7c3fe4161857a0afc0b08162800b00141da409d817a282a002c005013a0eca0b1c1630409068e29e80e70e8d04de18284cf08d60e3442e8327084e00da06ec53d01ce05d420782c5095e15a406e8081052214d206ec08d072219f42fd85a70cca01cc02580d30362267406e84b914ae04dc03e40dd895e15a427d80dd0436068a0d8c46d10ea0362092c5330a6e07840c78185105604920cfc1c104c905c61f8864c82bf11b410f88950bb2057c52b81a510f901d62b681710b1e0c7c1c48074832721b41d94177898609f20b8c56d120e14ec10c82c48063009c01840d7843e04d42b580d682af01ac03a40f782e603dc25841158be21d5a07bc56d022a12d41a880f6829b09fc04041158432078448340d7851e035a07bc56d058a115202bc3ed130a05d2029c05700a6064a02cc17102ee0162025c04b01ed0416144838b0ebd01b64f383be80970414036857502ae0234051848900e6067c0a681150722012a0cfc06701cd045614b82a903ea0192025c5a70d6214142d68497092a034c244819f04ca097c08a810704ce025c481804b00c9067e0cf806700c9067e2d386b10902204a082c06d01ee12242b4810502ea14ca082c1b10342055c04683910192067c04082690532028c069885700ca039c2f8867d0b4e06bc35785fb0c2a089412f81d30392125408241b182ae067c04081a381b202341c880c904d201cc461885701cd067e07b82ad00d90416130825f020e041424081bf012e151c20f81f882ff05ec1e04157891203dc010806c80df087c03781b4829b14d4299817f00e900160c78157000902761b88973013a0612036c0a3013e122c039405b800e01b2028c08100a205343cb405180b6068c345881700a20a5c1aa405181021424028405b833e0a5c37e805b0f320c040d9405b81020c240d883cf0ed605cc02d41b18102142444f868b102e0146028823e83471444040419f8ac225920cdc5091131064e1e8841a800b0fa4002418f87c600120c2c3e7000905fe204800482f710940024177880e00120bac405000905c6201800482db102c0d8415f8aea0a1a0a9c8bb00c9004e009835880f3057403c4015802a06120a7c46b0605052628586ee827b15b4117413b86c6034a04dc09b013d04b646e80a2801f003c1a7403d801e00f2093c00f02e9002600780088243003c4224117801e04f207ec00f06e503e60078a3a81ef003c33f40ef801e272a075c00f13b9039e007894c81bf003c45740d9801e1e42069c00f0de1032600787b68147003c3f9409f801e1fe204ac00f0ffd023e00787c6811b003c3ea4081801e1e9203fc00f0ef501ce00787ea80df06dc128803880c307bc337404d94a601fc269800a801f01cc4288237014601bc007814f009a01cc2b9888912e1013603780e700c2003c03984690a460234342879b06121f3c4e682c30c02209404087d08033013400c408d811a09c4039408d80e602342ad88cf00e6023449a82530f0a1f0c2ad888d0f8a023c02685d6811f1e6403083dd0f81023606f8073014621443cc82a904fe26e203dc07b000901f62438325090901ce051800f00de01cc03e88790f3501f603980a3001e01bc36e87ad00fa1b5c3b8407d8146053c06f80d90c3a1824137829f057e24c4071832080e701bc051800f0f0e1eb4137814f01be0a7c42087d303d21f3a037c841024203e434c806f07321102037c84101f21a6413888a504b101ae1ab8a4880cb037c400404d8c2e06b200cc5570c2e0062025c2f5102500662a682b511aa002a002c01906a61f84002804b101a1efc289868d118a1f6c47687dc80930e3409640198fbe01343ce83530fc201243d780050032227c34588170d1a172444085090dc20ab43f18329022e09bc14c88ff039609840938097012a170200cc00506a61f841e480650f7d0016002804d0f3900163e680190fca012c03587df000a1f8c3628555011901ae1a987e10a221a3444082ad0fc601243d786e104de223c14c806e803301243d783530fc2) (ReplayFast.packedGroup 6 0x4015808100e6103c00680d90312012c1da80a10acd00ae0028001021e004a000c001002601cc04680810082004c04f800d01b2028c36686550cc207cc195802b07220302015c00d05960362000c00100e603140468081068201940518391001a036400280dd031219f432a85fb10721ad4047802500fd007644f868d118a23341d180f30be10006062800d000200ac00e88570f2900ae00088570fdd0076000801d0086215c3ec401d80a21ea2000c00d00021e1c1c886310f0a00540378768800300743cf87cf000201bc31887c080031b9400282bb00021dd200ec01d00561f44036806f025901b61c880e48057001400e817301c2136400682bb0056062402186dd00da01bc01d87bd00ee024c2f08609029224c40cc80cb025603ec2fa80a104521804412811108ba0c340d5409383122314466811108ba089411482ed04e60d1c04940778be219f430485fb12620c74114406f800a05cc2b68025071a11ac06782c500ee0042036c189113e1a3434588cd102e2294114893100760c72015c79b07220aa44e481af0792065c3cc812f0231007600e87d10f421ddc45a83cd06210076006803709b200ac021877103ee0072015c79b0ed60e4400ac3cd1391000605783cd0722238c44f83f307de1a3434a863f119a260445c83ad12f608a413680150b9e026400080cd02ce03a200ec121113e1a3434988c50c7e233431581110a1e00ac3cd8799072223dc1778033003a02b41d6402b913e1a3446281110d261794466800505760624450845d0f7a02ac176802a80870e440c4810d114100ae0d480330bf206aa007c013001e0012006c00d0033001400c80e6801b003401580050ad60a2c167804280830d04032402b801a001409e8041081e00ac21f838b0465010600680b3000a11b409e80190082048403687d90dba1e6c3e787d10ee2154c44f868d0d1623144668859102e1924055825d12620524065819700de05f412588730a8d01b6020800d0166001409e856b013a01b2059c00501ae09440af409d82422282020c005001a04f4039808d01fa001400c8065001a028c06e804b027a15ac154809d0722010204ec46d0b3e06bc412819708be05f4037400d801a004c039834100ca012c197809d011a103c50583b30172031c170841d108e116204ec01306820194051832f009601cc04f809d011e23b441a86550182198419581f2813b04744068391083a068a009c341002501d63f388e70f85004e04e801301661f641e6877f07921f2c03a8795000a00d43d487ef0ffa1fdc245839e80eb001407b80748173103c002856d02e603dc0c98232813b02e40098509013a03bc092891b0d1621644c789be824b14243f4878f0fa61e8c0c483c90f8a0c140318391021b19f432a85fb074e1172077c0050ada002412481730265027605c8509081e282c1d980a105c2027407789bf028606ea077c7e90f1e1e8c0c488608173004c08680b901de0f3402e851081df142421a80ee823b00142b6806c821b0034002856d081e282c1d982e11236297420e8343018d02e6059809b8fa6026c1e488a50f8902ce20780050ada08440ab8532801b00142b6800c80af047c059401380261fbc3fe87f7091602e43ec8005023a1ea444f868d118a18fc466810d08b60c5c1ff8057127d047608e87d8802702e4009889f0d16216428489c901de0e4401140ef8fa2154c1b640138172142437687d30fd21fc409287a313920e441c9817b101a1f1444f82ef0d1a231431f88cd074623dc32482810626004c077811f135d049605c87d3023b228408dc00502ea04a2011c509113e1a2c42c82ab102e0ef415480228173103c1d98a0b013a0b8405c80c7083a297444f40c793522034063406b881e001412d806b0766052c17b40798cce121a002c00508ca24142aa842d122e291442b81a5056e22ac03c411988d60c142334115918a03bc28483a3050217c2088c497030e116a077c8f701dd041e09d86d081e723dc324899d0502025a077c649012d02b6056824e818b15a4036c175008305ec0924005818a0194051804b01de001404680c901a6039c020806d072217c433e85050b4e18242fd85ad0cca0ab40408269133a24f402788d300fa0424262824081db248408840c5936a039c020800500da03143dd87d9072217c42f781af0d1a032c0cb85130f9611ac18288ab085e1c02062c06d000a031428840df901a077c06f40c58d16031438f87ac818b1a343458859102616ac44e893701e617243e884c7040617c409583d9033d01b62b482ad02ea05ec060806d12a60d32031c17b077d01060208005007e03240518065013e0cbc03980630102142c14f89e501da0312031c005008200fc03280c900e60cbc046809f0146012c184822300c6142c0324063853e24bc4f285a30d621abc35986590cc619dc47b806308b500fe08a87d9020e1eec3f787fd0fee22ec288803f05c21a4c1bd867712d6288c2398794820f1ff43fb87bb061212e425e80df0f2a1fbc3fe87f709161be428488bb0a2204c417886930d1619dc0c0810711b1037e18280de820f0e0418c863481bf21740a340639062137c104835d02f20632030c0610991010600280630fee1f0c3f8812d0fa2268c0518509106e1a2c42c889d0f660a9434b8591102e1a3437483bd040e037c02082eb04d6)) (q (ReplayFast.packedGroup 6 0x1424288868b102e02dc06d801c8017000c00840078aea002a001c02d000e000c0094007816e001c006822b0a2200b4020800e801b000c006802d0027055400388c5110214ac13787ab0f62239c3d6400d800a0aec00985110d1a231400380bb005a0cec00b8009001e0034018400f800600b4288868d118a003c1f586f6802f00141248016802700142368247000e000c288868d110214ac13385750272280c043803902d6048c052400f8a220094345400d80261a34440800307e20fdc1fa87bd0fb21f3c3c389ff001d000e0428003004e00fc0028027001a02f44928152801b000c013880d107a1074065872f143a1ac2001c0b7000a009c01a802d0012227c3468695110222e4001800d006e0fc40414035806a0012020c3f10dba00de3ec82770fa500b6003802d07da08aa013c80d026e009a005c00500160ee40ad403191421dc200ac42d0aba00da000c55d085a2834216855d00f60e343118867000207140b48014805b09ec00240258552142442c8817022500861b380d48027088c002c005004a019403d801f0026027c039849d005a03242d981090102204435185ff0d5216442d4805501d6008434e8611009e0a64491860b0cb2098c350816d0b9e176c0b2809101c608ea012c53d0a160092016c0b700610046288868b005a004201ec13f0d9d00de1c680491092054440e4013802600c607380050102007c012803104fe182406d80c8806302dc012c00500ca001402580050102007c47280250d3900a617a81f9055e150a000c00100a5008e0008126803f000404a401d80021ee2008c0011005002e235838d0016004435e81e103b613fc52b816b00510016000801d000a008c028401d800a0144288868d04fe0074288868d119a143c26c800500a2142401880010d1a2334462807b0fea116c3248183123e0b9404287c9003e069c00080ab01e21df2018c0011181007600e80050582014200ec001000a004c3fd4005800200140a0801c805b1424012c81710b20aa44db401d8582200a008c57508d6002c1c680110d790016000800507361e9c368879f0f5200940d08031005a1aac24e85110d1a220400e852a805b1aac24e85110d1a2204295811f07ea00b424e81d1026100c63d480370a2200c43454037804a06843d4879f006e000436887a70a2208ac34683f507ee22044ff802d8a221a2c40b88590d1a231428480c30bb60aa40a4892102160672012c79f000a0e6c01680010f4e1aac288868d1102127429586d10f52009400ec8c5093a0072016c02d0a221a2c3d48031806200043d3879f0a221a34440852b04562314368800507360072018c001102e21643cf87a709260aa41de80ec805b00043cf85110d1621643468881118a1ea436887a70a1200b43cb86fb0112164c49b89a9113a14e445280310f3207940fc8619012d00b600087a30f3e1e04288868d11021ea436887a7000a0e6c15d803704560fb41fa83f700161e644ff802c806f000400387a6805b0174007c509079e00cc007402584ee144200ec11f08b60d140e88242801711ac012890d006e295c0a784b3042e002a007c69511721a2c42c80c3034e173c2d7895b01690016000800f00e60254002809f093a023400e807b07e214a435186590102065422d8317022d0076000802d0d5e19cc304800f00ca01cc04a8005013e1274046808101a600f435186590c82010c07383bd0556007402080c302da0fe4178839501520eba021c2830316259a020c20702ee011429f403d80020f9404a402d8002003c0a68094801f003c00087d705821e6a011c2c10fd9003e0078005007a00b4288868d04fe00043e487fb10060f244508022807b00040168005007a1fb43f487ef003a246c00087ed0dca1424346868b1102216440b83a5066a0c3c1de80c3144e05dc2a0841f001900f6002803d079a003402083f10d56026a020c001114a1df201ec8a1001900b600080050f4e1e7c3d487a3093a00b43cc83c9106e0bbc081868c805b00043cf87a7000a1e8c35583f1001900ae1fc81d8803b0a141fd80b111b5005602686f30015003e03d8391112100160008005012a01cc040808d001e01ec00c83f1009603f413a8804801f0004002808d012a003c073802d00960052002c013000900662ae84cb08d60e3402f84ff09f206b40ed81c50895001600080050f361f640ac87d6800b0004284800f000a0f2445287c9000e00b400ac17102fd001600280bf00021fd400087ed0dea142400e4005801e00141e488a50f31004e2ae84cb122d003e000800f00fe02340258081012a02bc08b400f801e004c00087d70f9e001c44d8787002a037c0904015800202fc3eb40138002003c00987ed105a1dd2009c00f0a12004c003801502420c140b88062802b004c0038107113e01c43468285118a2204045817b101a045403a401380021bd43fa877d015e00541c8817b101a1f24289868d118a18fc46688f70c921b0c02b88d2801f1e6c3b583cd000b227c34688c5110200043d38007000a022c3cc800d82f62032002c0010f3e1e9c00388e6800300640028001051600342fe806a801b004c0158001001e0194197800d0236028c025807301a602341c881a30cfa169c21180790842107c31e866505d207040df807d01de00f41f980a7075500ae15680008027000415680128003) (q (ReplayFast.packedGroup 4 0x1cc00380090032028c02580fd04de1d2a004c01d0006001c004808d001e0fc403988a501fa2344001801d01ce002c03280070192003c0398493001a107c2108003003a039c00580c9000e023400783f109b2008c44780610d46182c4b1400d8006007404683f10b99002e00e800300e6002c003808d001e0fc401380fd13f6190c412801108b1002e001801d0022001c046800f07e20e44004800d0aea009c033817301fa002c05083af0c821a8c297826708620b4c09c8217007603fc068400b82e6009c0068101001600ea008c0030095003e001800f00f6039c064804b0006007403d80650b6601a439f874f028a0082007c003003a009c047801100fe003c06c803300e6001c00480fd00f6039c032808d09b2028c02588e70056195432e8859117218b401e8997003601140148634801f009c008803902f615d4236800f043e005c009850109fe016452b816b078d00460bd8575001a05cc3af844f07160164008821d0861001e00380850009001e0018065000e000c00e80c9053e26e4440805a800f001c002401f8006034a00ec003003d001617c8004802f00bc002400980120012009c191000900461448004801f091c002400d84920012005c00502e6225409c800b02ba0ae4144838b04ae075a005c005020a04e2001c0030016) (ReplayFast.packedGroup 3 0xc0008005001100060428000800701ec000c0010006004400e800b000e01cc00680e700ca0cbc4c782a90e46178c1ea89e4801b007400f8011000e000c005800100e6039c032832f131e0aa435787230bc6279444082df067a237c4ff8279008e18cc199835d0d59002e00180a28013000c00e800700e6023407e80f4800f0004001809e800300740018007011a003c1f8800b01920024006804b04de14ac351864113f603e40008014801b0074001800b00ca00240648007011a003c1f880110ea614a420e86a3101a190407e89fa80130074001800b0192))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475458 : (runProg 6 (evenMask 217) (s2475458,get4 s2475458 0) p2475458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h29 h52 h58 h61 h64 h91 h107 h108 h112 h113 h115 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1229 27) 29) 57)
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2475458 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4166,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1163,(R u112 Z2356 112),Z3568⟩,⟨(R u7 (R u6 Z317 6) 7),Z1497,Z2704,Z3837⟩,⟨(R Z579 u108 108),(R u107 Z1777 107),Z2911,Z3942⟩,⟨Z849,(R Z2033 u48 48),Z3324,Z4032⟩⟩,⟨⟨Z88,Z1212,Z2398,Z3619⟩,⟨Z421,(R u27 Z1540 27),Z2766,Z3875⟩,⟨Z656,(R Z1847 u108 108),(R (R Z3103 u108 108) u123 123),(R Z3969 u117 117)⟩,⟨Z951,Z2122,Z3382,(R Z4058 u117 117)⟩⟩,⟨⟨(R u6 Z257 6),(R (R u27 (R Z1346 u25 25) 27) u28 28),(R u112 Z2469 112),Z3710⟩,⟨Z460,(R (R Z1612 u28 28) u64 64),Z2814,Z3899⟩,⟨(R u7 Z697 7),(R u6 Z1923 6),(R (R Z3232 u61 61) u64 64),Z3989⟩,⟨(R u29 Z1022 29),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3441,(R Z4106 u114 114)⟩⟩,⟨⟨(R u7 Z292 7),(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R Z2567 u52 52) u58 58),Z3801⟩,⟨Z527,Z1693,(R (R Z2881 u52 52) u64 64),Z3921⟩,⟨Z745,(R u7 Z1967 7),(R u112 Z3300 112),Z4011⟩,⟨(R u70 Z1103 70),(R Z2300 u61 61),Z3509,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1178,Z2363,Z3574⟩,⟨(R u71 (R u70 Z343 70) 71),Z1519,Z2753,Z3854⟩,⟨(R u29 Z599 29),Z1799,(R u57 (R u27 Z3003 27) 57),Z3946⟩,⟨Z860,(R u112 Z2048 112),Z3331,Z4039⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1293 u25 25) u28 28) u58 58),(R u112 Z2411 112),Z3653⟩,⟨Z431,(R u29 (R u27 Z1547 27) 29),Z2771,Z3879⟩,⟨(R u70 Z670 70),(R Z1851 u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64),Z3973⟩,⟨(R (R Z976 u28 28) u52 52),(R Z2138 u58 58),Z3388,Z4062⟩⟩,⟨⟨(R u70 Z271 70),Z1413,(R u112 Z2477 112),Z3746⟩,⟨Z469,Z1622,(R Z2829 u51 51),Z3903⟩,⟨(R u7 Z706 7),(R u70 Z1940 70),(R (R Z3258 u123 123) u125 125),Z3993⟩,⟨(R u6 Z1063 6),Z2237,Z3456,Z4111⟩⟩,⟨⟨(R u7 Z297 7),(R u29 Z1482 29),(R u115 Z2678 115),Z3816⟩,⟨(R Z548 u28 28),Z1701,(R (R Z2885 u52 52) u64 64),(R Z3929 u117 117)⟩,⟨(R u112 Z772 112),(R u71 Z1991 71),(R u112 Z3304 112),Z4015⟩,⟨(R u7 Z1116 7),(R (R Z2327 u105 105) u125 125),Z3517,(R Z4149 u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1187,(R u112 Z2368 112),Z3589⟩,⟨(R u1 Z373 1),Z1525,Z2757,Z3861⟩,⟨Z633,Z1821,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3955⟩,⟨Z882,(R u57 Z2070 57),Z3339,Z4045⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1318 u89 89) u122 122),(R u112 Z2416 112),Z3663⟩,⟨Z440,(R u27 Z1553 27),(R (R Z2800 u114 114) u117 117),Z3883⟩,⟨(R u70 Z677 70),Z1869,Z3199,Z3977⟩,⟨Z991,(R Z2143 u58 58),Z3417,(R Z4095 u114 114)⟩⟩,⟨⟨(R u70 Z275 70),Z1418,(R u112 Z2485 112),Z3757⟩,⟨(R u27 Z480 27),Z1635,Z2840,Z3907⟩,⟨(R u71 Z720 71),(R u70 Z1947 70),(R (R Z3263 u123 123) u125 125),(R Z4001 u114 114)⟩,⟨(R u6 Z1074 6),Z2276,Z3472,(R Z4118 u117 117)⟩⟩,⟨⟨(R u71 Z303 71),(R u29 Z1486 29),(R u115 Z2682 115),Z3826⟩,⟨(R Z553 u28 28),Z1710,Z2891,Z3933⟩,⟨(R u112 Z781 112),(R u71 Z1999 71),Z3308,Z4021⟩,⟨(R u7 Z1124 7),Z2335,Z3534,(R Z4158 u117 117)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1200,Z2374,Z3613⟩,⟨(R Z391 u25 25),(R u29 (R u27 Z1535 27) 29),Z2761,Z3866⟩,⟨(R u6 Z644 6),(R Z1825 u52 52),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3961⟩,⟨(R u27 Z900 27),(R u57 Z2083 57),Z3375,Z4051⟩⟩,⟨⟨Z189,(R u27 Z1339 27),(R u107 Z2427 107),Z3692⟩,⟨Z451,(R (R Z1586 u91 91) u93 93),Z2806,Z3895⟩,⟨(R u7 Z688 7),(R (R (R Z1901 u69 69) u97 97) u117 117),(R (R Z3209 u122 122) u125 125),Z3981⟩,⟨Z1002,(R (R Z2168 u105 105) u122 122),Z3432,Z4100⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1422 u91 91),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3778⟩,⟨(R u107 Z504 107),Z1639,Z2859,Z3915⟩,⟨(R u71 Z729 71),Z1952,(R u112 Z3296 112),Z4007⟩,⟨(R u70 Z1095 70),Z2289,Z3498,Z4122⟩⟩,⟨⟨(R u71 Z312 71),(R u29 Z1491 29),Z2692,Z3830⟩,⟨Z574,(R (R Z1743 u97 97) u114 114),Z2906,Z3937⟩,⟨(R u1 Z798 1),Z2005,Z3318,Z4028⟩,⟨(R u7 Z1130 7),Z2346,Z3550,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4167,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1170,(R u112 Z2357 112),Z3569⟩,⟨(R u7 (R u6 Z318 6) 7),Z1499,Z2710,Z3839⟩,⟨Z587,(R u115 Z1778 115),(R u57 Z2921 57),Z3943⟩,⟨Z854,(R Z2035 u48 48),Z3325,Z4035⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1269,(R (R Z2404 u43 43) u48 48),Z3620⟩,⟨Z422,(R u27 Z1541 27),Z2767,Z3876⟩,⟨(R u70 Z664 70),Z1848,(R (R Z3104 u108 108) u122 122),(R Z3970 u117 117)⟩,⟨Z952,Z2126,Z3384,Z4059⟩⟩,⟨⟨(R u6 Z258 6),(R (R u27 Z1347 27) u28 28),(R u112 Z2470 112),Z3712⟩,⟨Z463,(R (R Z1613 u28 28) u64 64),Z2815,Z3900⟩,⟨(R u7 Z700 7),(R u6 Z1924 6),(R (R Z3233 u61 61) u64 64),Z3990⟩,⟨(R Z1027 u5 5),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3443,(R Z4108 u117 117)⟩⟩,⟨⟨(R u7 Z294 7),(R (R u29 (R Z1453 u25 25) 29) u61 61),(R u115 (R u113 Z2623 113) 115),Z3803⟩,⟨Z528,Z1695,(R Z2882 u52 52),Z3922⟩,⟨Z751,(R u7 Z1968 7),Z3301,Z4012⟩,⟨Z1105,(R (R Z2323 u105 105) u125 125),Z3510,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1181,Z2365,Z3575⟩,⟨(R u71 (R u70 Z344 70) 71),Z1520,Z2754,Z3858⟩,⟨(R Z602 u5 5),Z1810,(R u57 (R u27 Z3012 27) 57),Z3947⟩,⟨Z863,(R u112 Z2051 112),Z3333,(R Z4041 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1294 u25 25) u58 58),(R u112 (R u107 Z2413 107) 112),Z3656⟩,⟨Z433,(R u29 Z1549 29),Z2776,Z3880⟩,⟨(R u70 Z673 70),Z1852,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3974⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2140 u58 58),Z3390,Z4090⟩⟩,⟨⟨(R u70 Z272 70),Z1414,(R u112 (R Z2482 u108 108) 112),Z3749⟩,⟨Z474,Z1625,(R u115 Z2837 115),Z3904⟩,⟨Z709,(R u70 Z1941 70),(R (R Z3259 u123 123) u125 125),Z3994⟩,⟨(R u6 Z1067 6),Z2238,Z3467,Z4112⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u29 Z1483 29),(R u115 Z2679 115),Z3823⟩,⟨(R Z550 u28 28),Z1704,Z2887,(R Z3930 u117 117)⟩,⟨(R u112 Z775 112),(R u71 Z1993 71),Z3305,Z4016⟩,⟨(R u7 Z1118 7),(R (R Z2328 u105 105) u125 125),Z3519,(R Z4150 u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1194,(R u112 Z2369 112),Z3591⟩,⟨(R u1 Z377 1),Z1526,Z2758,Z3862⟩,⟨(R u6 Z638 6),(R Z1822 u52 52),(R (R (R Z3075 u28 28) u58 58) u64 64),Z3956⟩,⟨(R (R Z894 u81 81) u114 114),(R u57 Z2072 57),Z3341,Z4046⟩⟩,⟨⟨Z161,(R (R Z1319 u89 89) u122 122),(R u112 Z2418 112),Z3670⟩,⟨Z443,Z1569,(R (R Z2801 u114 114) u117 117),Z3884⟩,⟨(R u70 Z679 70),(R Z1874 u5 5),(R (R Z3205 u122 122) u125 125),Z3978⟩,⟨Z998,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3424,(R Z4097 u117 117)⟩⟩,⟨⟨(R u70 Z277 70),Z1419,(R u112 (R Z2486 u108 108) 112),Z3763⟩,⟨(R u27 Z486 27),Z1636,Z2841,Z3908⟩,⟨(R u71 Z721 71),(R u70 Z1949 70),Z3292,(R Z4002 u114 114)⟩,⟨(R u6 Z1076 6),Z2280,Z3488,Z4119⟩⟩,⟨⟨(R u71 Z308 71),(R u29 Z1487 29),(R u115 Z2683 115),Z3827⟩,⟨Z559,Z1716,Z2898,Z3934⟩,⟨(R u112 Z784 112),(R u71 Z2000 71),(R u112 Z3309 112),Z4023⟩,⟨(R u7 Z1126 7),Z2336,Z3546,(R Z4159 u117 117)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1202,Z2380,Z3614⟩,⟨(R u65 Z396 65),(R u29 Z1536 29),Z2762,Z3868⟩,⟨(R u6 Z648 6),Z1828,(R (R Z3100 u122 122) u123 123),Z3962⟩,⟨(R u27 Z903 27),Z2117,Z3376,Z4052⟩⟩,⟨⟨Z190,(R (R u27 (R Z1343 u25 25) 27) u28 28),(R u112 Z2463 112),Z3696⟩,⟨Z453,Z1587,Z2808,Z3896⟩,⟨(R u7 Z691 7),(R (R (R Z1903 u69 69) u97 97) u117 117),(R Z3210 u122 122),Z3982⟩,⟨Z1003,(R (R Z2169 u108 108) u122 122),Z3433,Z4101⟩⟩,⟨⟨(R u7 Z285 7),(R Z1426 u91 91),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3780⟩,⟨(R u107 Z507 107),(R u1 Z1647 1),Z2862,Z3916⟩,⟨(R u71 Z730 71),Z1958,Z3297,Z4008⟩,⟨(R u70 Z1099 70),Z2294,Z3500,(R Z4133 u114 114)⟩⟩,⟨⟨(R u71 Z313 71),Z1492,Z2693,Z3832⟩,⟨(R Z575 u108 108),(R (R Z1744 u97 97) u114 114),Z2907,Z3938⟩,⟨(R u1 Z804 1),Z2011,Z3319,Z4029⟩,⟨(R u71 Z1144 71),Z2348,Z3563,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1172,(R u112 Z2358 112),Z3570⟩,⟨(R u7 (R u6 Z319 6) 7),Z1500,(R (R Z2721 u49 49) u61 61),Z3840⟩,⟨(R u29 Z590 29),(R u115 (R u107 Z1780 107) 115),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u61 61),Z3944⟩,⟨Z856,Z2043,Z3327,Z4036⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u112 (R u107 Z2409 107) 112),Z3641⟩,⟨Z425,Z1543,Z2768,Z3877⟩,⟨(R u70 Z667 70),(R Z1849 u108 108),Z3158,Z3971⟩,⟨Z963,Z2130,Z3385,Z4060⟩⟩,⟨⟨(R u6 Z260 6),(R u27 (R Z1348 u25 25) 27),(R u112 Z2471 112),Z3713⟩,⟨Z466,Z1618,Z2820,Z3901⟩,⟨(R u7 Z701 7),(R u6 Z1925 6),(R (R Z3234 u61 61) u64 64),Z3991⟩,⟨(R (R (R (R Z1056 u69 69) u81 81) u93 93) u117 117),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3445,Z4109⟩⟩,⟨⟨(R u7 Z295 7),(R (R u29 (R Z1454 u25 25) 29) u61 61),(R u115 (R u113 Z2636 113) 115),Z3805⟩,⟨Z531,Z1696,(R Z2883 u64 64),(R Z3925 u114 114)⟩,⟨(R Z761 u48 48),(R u7 Z1976 7),(R u112 Z3302 112),Z4013⟩,⟨Z1110,(R Z2324 u105 105),Z3512,Z4139⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1184,(R u112 Z2366 112),Z3577⟩,⟨(R u71 (R u70 Z345 70) 71),Z1522,Z2755,Z3859⟩,⟨(R (R Z627 u69 69) u93 93),Z1814,Z3052,Z3948⟩,⟨Z866,(R u112 Z2054 112),Z3335,(R Z4043 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1295 u28 28) u58 58),(R u112 (R u107 Z2414 107) 112),Z3658⟩,⟨Z434,(R u29 Z1550 29),Z2793,Z3881⟩,⟨(R u70 Z674 70),Z1860,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3975⟩,⟨Z980,(R Z2141 u58 58),Z3408,Z4091⟩⟩,⟨⟨(R u70 Z273 70),Z1416,(R u112 (R Z2483 u108 108) 112),Z3754⟩,⟨Z475,Z1627,(R u115 Z2838 115),Z3905⟩,⟨(R u71 Z714 71),(R u70 Z1944 70),(R (R Z3260 u123 123) u125 125),Z3997⟩,⟨(R u6 Z1069 6),Z2239,Z3469,Z4114⟩⟩,⟨⟨(R u71 Z301 71),(R u29 Z1484 29),(R u115 Z2680 115),Z3824⟩,⟨(R Z551 u28 28),Z1705,Z2888,Z3931⟩,⟨Z777,(R u71 Z1994 71),(R u112 Z3306 112),Z4019⟩,⟨(R u7 Z1120 7),Z2329,Z3522,(R Z4151 u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1196,(R u112 Z2371 112),Z3593⟩,⟨(R u1 Z379 1),(R Z1528 u93 93),Z2759,Z3863⟩,⟨(R u6 Z641 6),(R Z1823 u52 52),(R (R (R Z3076 u28 28) u52 52) u58 58),Z3957⟩,⟨(R (R Z896 u81 81) u114 114),(R u57 Z2074 57),Z3372,Z4047⟩⟩,⟨⟨Z187,(R (R Z1320 u89 89) u122 122),(R u107 Z2420 107),Z3689⟩,⟨Z446,Z1570,(R (R Z2802 u114 114) u117 117),Z3885⟩,⟨Z682,(R Z1875 u5 5),(R (R Z3206 u122 122) u125 125),Z3979⟩,⟨Z999,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3425,Z4098⟩⟩,⟨⟨(R u70 Z278 70),Z1420,(R u112 (R Z2487 u108 108) 112),Z3775⟩,⟨(R Z496 u43 43),Z1637,(R u115 Z2849 115),Z3913⟩,⟨(R u71 Z723 71),(R u70 Z1950 70),(R u112 Z3293 112),(R Z4005 u117 117)⟩,⟨(R u6 Z1077 6),Z2281,Z3491,Z4120⟩⟩,⟨⟨(R u71 Z309 71),(R u29 Z1488 29),Z2690,Z3828⟩,⟨Z561,Z1730,Z2901,Z3935⟩,⟨Z786,(R u71 Z2003 71),(R u112 Z3310 112),(R Z4025 u114 114)⟩,⟨(R u7 Z1127 7),Z2337,Z3547,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1204,Z2382,Z3615⟩,⟨(R u65 Z399 65),(R u29 Z1537 29),Z2764,Z3873⟩,⟨(R u6 Z651 6),Z1837,(R (R (R Z3101 u108 108) u122 122) u123 123),(R Z3965 u114 114)⟩,⟨(R Z921 u51 51),Z2119,Z3378,Z4054⟩⟩,⟨⟨(R u6 Z255 6),(R (R u27 (R Z1344 u25 25) 27) u28 28),(R u112 Z2464 112),Z3707⟩,⟨Z457,(R (R Z1609 u28 28) u64 64),Z2809,Z3897⟩,⟨(R u7 Z694 7),(R u6 Z1914 6),Z3211,Z3983⟩,⟨(R u29 Z1013 29),(R u107 Z2214 107),Z3434,Z4102⟩⟩,⟨⟨(R u7 Z286 7),(R u29 Z1430 29),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3782⟩,⟨(R u107 Z513 107),(R u1 Z1649 1),Z2863,Z3917⟩,⟨(R u71 Z732 71),(R u7 Z1962 7),(R u112 Z3298 112),Z4009⟩,⟨(R u70 Z1100 70),(R Z2297 u61 61),Z3505,(R Z4135 u117 117)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1494,(R Z2699 u114 114),Z3833⟩,⟨(R Z577 u108 108),Z1746,Z2909,Z3939⟩,⟨Z845,Z2014,Z3320,Z4030⟩,⟨(R u71 Z1153 71),(R Z2351 u48 48),Z3564,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1176,(R u112 Z2359 112),Z3572⟩,⟨(R u71 (R u70 Z342 70) 71),Z1518,(R (R Z2722 u49 49) u61 61),Z3841⟩,⟨(R u29 Z596 29),(R u115 (R u107 Z1789 107) 115),(R u57 Z3000 57),Z3945⟩,⟨Z858,(R u112 Z2045 112),Z3328,Z4037⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1292 u25 25) u28 28) u58 58),(R u112 Z2410 112),Z3642⟩,⟨Z428,Z1544,Z2770,Z3878⟩,⟨(R u70 Z668 70),(R Z1850 u108 108),Z3178,Z3972⟩,⟨(R (R Z975 u28 28) u52 52),Z2132,Z3386,Z4061⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1412,(R u112 Z2476 112),Z3735⟩,⟨Z468,Z1621,Z2821,Z3902⟩,⟨(R u7 Z704 7),(R u70 Z1938 70),(R Z3237 u61 61),Z3992⟩,⟨Z1057,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3446,Z4110⟩⟩,⟨⟨(R u7 Z296 7),Z1481,(R (R u115 Z2645 115) u123 123),Z3806⟩,⟨Z534,Z1699,(R (R Z2884 u52 52) u64 64),(R Z3926 u114 114)⟩,⟨(R Z763 u48 48),(R u7 Z1978 7),Z3303,Z4014⟩,⟨(R u7 Z1113 7),(R (R Z2325 u105 105) u125 125),Z3515,(R (R Z4148 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨Z35,Z1186,(R u112 Z2367 112),Z3579⟩,⟨(R u1 Z370 1),Z1523,Z2756,Z3860⟩,⟨(R (R Z632 u69 69) u93 93),Z1817,(R (R (R Z3073 u52 52) u58 58) u64 64),Z3953⟩,⟨Z868,Z2060,Z3337,Z4044⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1317 u89 89) u122 122),(R u112 (R u107 Z2415 107) 112),Z3660⟩,⟨Z437,(R u27 Z1552 27),Z2794,Z3882⟩,⟨(R u70 Z676 70),Z1866,(R (R Z3183 u58 58) u61 61),Z3976⟩,⟨Z985,(R Z2142 u58 58),Z3415,Z4093⟩⟩,⟨⟨(R u70 Z274 70),Z1417,(R u112 (R Z2484 u108 108) 112),Z3756⟩,⟨(R u27 Z477 27),Z1630,(R u115 Z2839 115),Z3906⟩,⟨(R u71 Z717 71),(R u70 Z1946 70),(R Z3262 u123 123),Z3998⟩,⟨(R u6 Z1073 6),Z2243,Z3470,(R Z4116 u114 114)⟩⟩,⟨⟨(R u71 Z302 71),(R u29 Z1485 29),(R u115 Z2681 115),Z3825⟩,⟨(R Z552 u28 28),Z1707,Z2889,Z3932⟩,⟨(R u112 Z778 112),(R u71 Z1997 71),(R u112 Z3307 112),Z4020⟩,⟨(R u7 Z1122 7),Z2334,Z3524,(R Z4152 u114 114)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1198,Z2372,Z3596⟩,⟨(R u1 Z383 1),Z1534,Z2760,Z3864⟩,⟨(R u6 Z642 6),(R Z1824 u52 52),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),Z3958⟩,⟨Z898,(R u57 Z2081 57),Z3373,Z4050⟩⟩,⟨⟨Z188,(R Z1321 u122 122),(R u107 Z2425 107),Z3690⟩,⟨Z450,(R (R Z1581 u91 91) u93 93),(R (R Z2804 u114 114) u117 117),Z3886⟩,⟨Z686,Z1880,(R (R Z3207 u122 122) u125 125),Z3980⟩,⟨Z1000,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3427,Z4099⟩⟩,⟨⟨(R u70 Z279 70),Z1421,Z2560,Z3776⟩,⟨Z501,Z1638,(R u115 Z2850 115),Z3914⟩,⟨(R u71 Z727 71),(R u70 Z1951 70),Z3294,(R Z4006 u117 117)⟩,⟨Z1079,Z2287,Z3496,Z4121⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1490 29),Z2691,Z3829⟩,⟨Z565,(R (R Z1742 u97 97) u114 114),Z2904,Z3936⟩,⟨(R u1 Z795 1),(R u71 Z2004 71),Z3317,(R Z4027 u117 117)⟩,⟨(R u7 Z1129 7),Z2339,Z3548,(R Z4161 u117 117)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1207,Z2396,Z3616⟩,⟨(R u65 Z405 65),(R u29 Z1538 29),Z2765,Z3874⟩,⟨(R u6 Z653 6),(R Z1846 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z3966 u114 114)⟩,⟨(R u115 Z931 115),Z2121,Z3380,(R Z4056 u114 114)⟩⟩,⟨⟨(R u6 Z256 6),(R (R u27 (R Z1345 u25 25) 27) u28 28),(R u112 Z2465 112),Z3708⟩,⟨Z459,(R (R Z1610 u28 28) u64 64),Z2810,Z3898⟩,⟨(R u7 Z695 7),(R u6 Z1918 6),Z3231,Z3984⟩,⟨(R u29 Z1019 29),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3437,Z4104⟩⟩,⟨⟨(R u7 Z287 7),(R (R u29 (R Z1450 u25 25) 29) u61 61),(R (R Z2566 u49 49) u58 58),Z3783⟩,⟨(R Z521 u91 91),(R u1 Z1658 1),(R (R Z2880 u52 52) u64 64),Z3918⟩,⟨Z739,(R u7 Z1965 7),Z3299,Z4010⟩,⟨(R u70 Z1102 70),(R Z2299 u61 61),Z3508,Z4136⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1496,Z2703,Z3835⟩,⟨(R Z578 u108 108),(R (R Z1772 u43 43) u51 51),Z2910,Z3941⟩,⟨Z847,Z2023,Z3321,Z4031⟩,⟨(R u71 Z1156 71),(R Z2353 u48 48),Z3566,Z4165⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475458 ok2475458)
