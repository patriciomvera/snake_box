import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2298954 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 508967238280806448) (lf 155653) (lf 155653)) (node (lf 6778298403) (lf 14630920282) (lf 6778298403) (lf 6778298403)) (lf 140200551866551) (lf 136903762043033)) (node (node (lf 253969) (lf 140203706269886) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 84022336846697872777953286) (lf 3178813) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702701) (lf 129206509461699) (lf 130857454854342)) (node (node (lf 6241394717) (lf 14630821978) (lf 6241394717) (lf 6241394717)) (lf 101717107875993) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 17046839422) (lf 56627600613411) (lf 56627600613411)) (lf 17248526521) (lf 121510733373595)) (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 126458199326806) (lf 3288703019) (lf 3288703019)) (lf 118211393151171) (lf 53332690051105)) (node (node (lf 7896026205551422750854) (lf 3342663) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 14027432139) (lf 57731273269289)) (node (node (lf 2214846491) (lf 17046741118) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 5570600981) (lf 139104396091621))) (node (node (node (lf 1122439) (lf 141303956185273) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 1917024) (lf 12684992677) (lf 12684992677)) (lf 3837319128084159971336) (lf 57731139264581)) (node (node (lf 119309428007063) (lf 3228003) (lf 119309428007063) (lf 119309428007063)) (lf 34638441930775) (lf 5302214727) (lf 132506789404841)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 11658900734477227884572) (lf 423386199232135190) (lf 69826438291503))) (node (node (node (lf 368645) (lf 1153060608667254972) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 12214599734) (lf 97318121824421) (lf 97318121824421)) (lf 6778560579) (lf 1826911)) (node (node (lf 1946361877) (lf 3293473) (lf 1946361877) (lf 1946361877)) (node (lf 12819243183) (lf 16108044400) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 15906676901)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 8855486620552901755048)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 53332287348761) (lf 140203773485231)))) (node (node (node (node (lf 286739) (lf 141303419363561) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 15302008932) (lf 6778363941) (lf 6778363941)) (lf 140200551833759) (lf 136354006220952)) (node (node (lf 385031) (lf 141304358969585) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (lf 56630151012419) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3211583) (lf 100615582834835) (lf 100615582834835)) (lf 11879686313) (lf 1053955576194228418) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 15301910628) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 1080978823225868432) (lf 13429734148748914294828))) (node (node (node (lf 172037) (lf 2072825) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 109961363914776) (lf 56628003266595) (lf 56628003266595)) (lf 17248493745) (lf 122060556427418)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 7896134315035445444742) (lf 3579091739248066953248)) (node (node (lf 48932092846103) (lf 3260747) (lf 48932092846103) (lf 48932092846103)) (lf 4094058533) (lf 14027432133) (lf 66527500738633)) (node (node (lf 2080595991) (lf 1187975) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 48384015106068) (lf 139104396091565))) (node (node (node (lf 1122313) (lf 8389492828) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 11275075624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570650179) (lf 6510321693)) (node (node (lf 5570256915) (lf 3211543) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 17046683744) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 57731139018789)) (node (node (lf 7969822186296669536392) (lf 3342701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 7449731143) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 1106016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 122060287959238) (lf 140203907735787))) (node (node (node (lf 630829) (lf 8523726910) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 131953610063926) (lf 128104984289447) (lf 128104984289447)) (lf 97926681079912863791333380) (lf 53332690034719)) (node (node (lf 85771907383428) (lf 3309861) (lf 85771907383428) (lf 85771907383428)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 61029808365639)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 3825655833) (lf 62127843434569) (lf 131407546245323)) (node (node (lf 6644097059) (lf 10201735192) (lf 6644097059) (lf 6644097059)) (lf 11732696719070564040734) (lf 6510288969) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204357) (lf 132507057856689) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1917073) (lf 125905692565667) (lf 125905692565667)) (lf 12819341473) (lf 423388948615282762)) (node (node (lf 647215) (lf 17249050865) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 15705112648) (lf 129205167038635) (lf 129205167038635)) (lf 98531217785703672605851654) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 5167996997) (lf 66527500755045)) (node (node (lf 10805813397) (lf 1917061) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 679955) (lf 139104396091627))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 125354526933016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153025970829459632) (lf 1810525)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 436899747296051232)) (node (node (lf 3246879176145877778440) (lf 3293521) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3825508373) (lf 15906480325) (lf 66528037642281)) (node (node (lf 6375596055) (lf 11275395112) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 52232641470535) (lf 9298240007367613317292))) (node (node (node (lf 79791760605864921497911300) (lf 68726725247036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 8389369885)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 468429893160960036)) (node (node (lf 32437539397651) (lf 3342703) (lf 32437539397651) (lf 32437539397651)) (lf 279253966913847318) (lf 14966989007) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 15436144742) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429847708) (lf 122060220711062) (lf 132507192058063))) (node (node (node (lf 1679505) (lf 141304358887615) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 109963645616186) (lf 128105521160357) (lf 128105521160357)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 47830433718291) (lf 3195179) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486237360290627659) (lf 495453140528414790)) (node (node (lf 981871590655615122) (lf 12214902838) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 62128917192781) (lf 130857723322538)) (node (node (lf 11476967587) (lf 12215001142) (lf 11476967587) (lf 11476967587)) (lf 17114325179) (lf 5973286937) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 16644186232) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12819243169) (lf 414381199000682522)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 139651399532616) (lf 129205167022243) (lf 129205167022243)) (lf 127007083520195) (lf 1144036915530023070)) (node (node (lf 118209782210711) (lf 3342661) (lf 118209782210711) (lf 118209782210711)) (lf 417811) (lf 7315529805) (lf 62129454243913)) (node (node (lf 14832345237) (lf 16644087928) (lf 14832345237) (lf 14832345237)) (lf 279256166205636650) (lf 6107586627) (lf 130307900350669))) (node (node (node (lf 73735) (lf 16712016089) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 136349643374616) (lf 100617059377319) (lf 100617059377319)) (lf 1153024871049330848) (lf 53332555816989)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 6913024067)) (node (node (lf 88520954929289) (lf 3277151) (lf 88520954929289) (lf 88520954929289)) (lf 30789681315860) (lf 5436465227) (lf 128108608659657)) (node (node (lf 12819112095) (lf 12483354682) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 3468384250458863616022) (lf 62129856897071))) (node (node (node (lf 7379454313395251101828) (lf 141304224653533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837138962656239321096) (lf 102266795671606) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 4899512387) (lf 138553297944780)) (node (node (lf 1677893651) (lf 3178785) (lf 1677893651) (lf 1677893651)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 15638241477)) (node (node (lf 10404224882845128286226) (lf 57349) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 16040714443) (lf 132506789159081)) (node (node (lf 10805829785) (lf 16107233392) (lf 10805829785) (lf 10805829785)) (lf 69823216705591) (lf 8120901719) (lf 140203773485287))) (node (node (node (lf 1417373) (lf 140754603065534) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 125356808634426) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1026932878448541828) (lf 52232909938719)) (node (node (lf 30238650327059) (lf 3309873) (lf 30238650327059) (lf 30238650327059)) (lf 11215841098488869093392) (lf 120410282221763) (lf 131407277777095)) (node (node (lf 4093878299) (lf 13422862408) (lf 4093878299) (lf 4093878299)) (lf 11511308765289750265880) (lf 101553901350691461298487312) (lf 1941613)) (node (node (lf 24741763391523) (lf 13422960712) (lf 24741763391523) (lf 24741763391523)) (lf 17114325167) (lf 66526963769369) (lf 62129722695761))))) (node (node (node (node (node (lf 155655) (lf 508967238012370992) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 786449) (lf 3020234789) (lf 3020234789)) (lf 140200551866543) (lf 136903761928345)) (node (node (lf 385041) (lf 141304359002361) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 138550948364346) (lf 32438613270563) (lf 32438613270563)) (lf 47834058006599) (lf 105785658223678075989245982)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702697) (lf 129207314800843) (lf 130857454854310)) (node (node (lf 4093878293) (lf 786437) (lf 4093878293) (lf 4093878293)) (lf 136901614297257) (lf 941365585509941392) (lf 68727060930605))) (node (node (node (lf 873787397950718084) (lf 811059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 92369177608216) (lf 30239724216359) (lf 30239724216359)) (lf 12685025441) (lf 122610245001371)) (node (node (lf 1695903) (lf 3293443) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 15705227350) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 53332690018385)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 13758980293) (lf 66528037642341)) (node (node (lf 2214846487) (lf 139271) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 6241689621) (lf 132507057823949))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 109962437656616) (lf 127005875298467) (lf 127005875298467)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 16107044960) (lf 15906218149) (lf 15906218149)) (lf 3837319128084159954952) (lf 59930162520133)) (node (node (lf 6789122479188201341064) (lf 3309923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 6375989323) (lf 136904835915977)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 12685107373) (lf 122610110881991) (lf 13503521126143398363182))) (node (node (node (lf 630789) (lf 2089087) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 125356540198966) (lf 101716168335525) (lf 101716168335525)) (lf 5167980613) (lf 53332690034775)) (node (node (lf 204821) (lf 3178789) (lf 204821) (lf 204821)) (node (lf 16040468655) (lf 16644915320) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 15369543845)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 2885984291) (lf 17046683655) (lf 2885984291) (lf 2885984291)) (lf 11732412989545260630046) (lf 66526426882121) (lf 140203773452495)))) (node (node (node (node (lf 548883) (lf 132507192074417) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 136354006106264)) (node (node (lf 647175) (lf 17249067257) (lf 647175) (lf 647175)) (node (lf 129204361732267) (lf 13422559304) (lf 129204361732267) (lf 129204361732267)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3244351) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833321) (lf 1053962173398221003) (lf 130857387475110)) (node (node (lf 10537361557) (lf 15435874309) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 712787) (lf 13429788193594314162220))) (node (node (node (lf 303109) (lf 2040037) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 117657945423896) (lf 56628540137507) (lf 56628540137507)) (lf 17248493729) (lf 999920078253801626)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 4094042157) (lf 139652339056726) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 436900847076180000)) (node (node (lf 18143619751945) (lf 3342667) (lf 18143619751945) (lf 18143619751945)) (lf 4094058517) (lf 14832771277) (lf 66527500738601)) (node (node (lf 4228112411) (lf 10200743943) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 50583038361620) (lf 9298240007368016167116))) (node (node (node (lf 40134926082057) (lf 8389492796) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 125355600674856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6644392003) (lf 68725987057741)) (node (node (lf 3025491222364862709779) (lf 3227927) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 3162479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945638) (lf 7449862223) (lf 132506789388489)) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 122060287959190) (lf 132507192090831))) (node (node (node (lf 9887797121271134814212) (lf 8523595838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160359) (lf 136351656640566) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 53332690001999)) (node (node (lf 85772108734596) (lf 3227943) (lf 85772108734596) (lf 85772108734596)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 61029808365607)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (lf 8120639543) (lf 62128917192783) (lf 130307900137643)) (node (node (lf 6644129827) (lf 11274616849) (lf 6644129827) (lf 6644129827)) (lf 12819325111) (lf 8120967257) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 16107044881) (lf 125905692598437) (lf 125905692598437)) (lf 17248542909) (lf 3468402267056396386330)) (node (node (lf 9961593105864873607174) (lf 17249018097) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (lf 98531217821735768159698950) (lf 1144036915530088654)) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (lf 450611) (lf 7315497035) (lf 57731273498697)) (node (node (lf 12684894365) (lf 16107044869) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 6107619411) (lf 132507057873101))) (node (node (node (lf 1351813) (lf 17249018089) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 126454038577176) (lf 96218610196643) (lf 96218610196643)) (lf 1153025970829459616) (lf 6510321755)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 15705260122) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 6913040483)) (node (node (lf 3246879176145877762056) (lf 3342673) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4093943829) (lf 15906611405) (lf 66527500509225)) (node (node (lf 6375858207) (lf 12214255623) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 52232641470487) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 17249050861) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 136350717116456) (lf 26940786663433) (lf 26940786663433)) (lf 13624729795) (lf 105181121531399715726917660)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 119310502125705) (lf 486445941139210276)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 279253416822489110) (lf 16040730831) (lf 128108474212521)) (node (node (lf 10625473221738958618640) (lf 1916935) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564735) (lf 1777753) (lf 132507192058031))) (node (node (node (lf 1286277) (lf 141304358756543) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 117660227125306) (lf 128105521225897) (lf 128105521225897)) (lf 918844288368394372) (lf 69825498701855)) (node (node (lf 30238650343447) (lf 3309867) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 113813212455107) (lf 495453140528414758)) (node (node (lf 1286173) (lf 12482723845) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 12819292335) (lf 8120901657) (lf 1974385)))) (node (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 16912449553) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 17248542897) (lf 423388398255423514)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 119861129461846) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393167559) (lf 1144036915261587614)) (node (node (lf 6715326495144419672198) (lf 3162439) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 6241755205) (lf 62129454243881)) (node (node (lf 14832607389) (lf 16912449541) (lf 14832607389) (lf 14832607389)) (lf 279256166205636634) (lf 6107586579) (lf 130307900350637))) (node (node (node (lf 188423) (lf 16712016057) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 138548666662936) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 6241869901)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 139652607492186) (lf 15906218155) (lf 15906218155)) (lf 44535120437257) (lf 6913024035)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (lf 32988704571412) (lf 5436465223) (lf 128108608659625)) (node (node (lf 14966595743) (lf 13422362631) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 423386749323591702) (lf 69826572574799))) (node (node (node (lf 237585) (lf 141304224522429) (lf 237585) (lf 237585)) (node (lf 3837174991453258285064) (lf 109963377180726) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 55530236715075) (lf 121510666272924)) (node (node (lf 1946329107) (lf 3211553) (lf 1946329107) (lf 1946329107)) (node (lf 4058562945784431853606) (lf 136354877866086) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 128106595131529) (lf 15638241445)) (node (node (lf 10404368998033204142098) (lf 1105925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 14966972615) (lf 136904835670185)) (node (node (lf 10805813401) (lf 16643981319) (lf 10805813401) (lf 10805813401)) (lf 69823216705583) (lf 5973401625) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 140754602934462) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 126456320278586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1026932878649892996) (lf 69825364451407)) (node (node (lf 47830836371475) (lf 3326257) (lf 47830836371475) (lf 47830836371475)) (lf 11216124826914795126800) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 6241361947) (lf 14362001413) (lf 6241361947) (lf 6241361947)) (lf 12416639145) (lf 114912858317001) (lf 68727060930661)) (node (node (lf 2751766563) (lf 14362001425) (lf 2751766563) (lf 2751766563)) (lf 17114325151) (lf 66526426767385) (lf 508967238281003088))))) (node (node (node (node (node (lf 286727) (lf 508966138500743216) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 1187936) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 136354006221000)) (node (node (lf 647185) (lf 141304359002353) (lf 647185) (lf 647185)) (node (lf 1342097980676988962) (lf 139650460008506) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 84023517546408279781031942) (lf 3309885) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030849705) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 1089632) (lf 6241361941) (lf 6241361941)) (lf 136901614297241) (lf 1080978823360118928) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 679987) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 17248526513) (lf 122060556427466)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 131955757547606) (lf 4094009387) (lf 4094009387)) (lf 127008023044291) (lf 53332689952801)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (lf 3825623077) (lf 14832738507) (lf 62129454227529)) (node (node (lf 4228128799) (lf 1187847) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 50583441129540) (lf 132507057823917))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (lf 5570617411) (lf 6510321741)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 16643981408) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 7969714099905612644488) (lf 3178861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 7449731147) (lf 136904835915945)) (node (node (lf 14966579351) (lf 14630838362) (lf 14966579351) (lf 14966579351)) (lf 12685107357) (lf 122610110881943) (lf 13503584176538181550126))) (node (node (node (lf 368669) (lf 69826438225983) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 126456051843126) (lf 128104447402149) (lf 128104447402149)) (lf 6778593349) (lf 53332690034767)) (node (node (lf 237589) (lf 3195173) (lf 237589) (lf 237589)) (node (lf 11745452199) (lf 16913350780) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 53331750412365) (lf 9150666052579047833768)) (node (node (lf 6644080675) (lf 17046757502) (lf 6644080675) (lf 6644080675)) (lf 11732696719070832541726) (lf 48934106505241) (lf 140203773452463)))) (node (node (node (node (lf 548899) (lf 141303419363537) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 15436226662) (lf 95119098552483) (lf 95119098552483)) (lf 12819341497) (lf 1794139)) (node (node (lf 385055) (lf 17249067249) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (lf 16174686381) (lf 1679437) (lf 1908841)) (node (node (lf 12684861595) (lf 15436128358) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 745555) (lf 13429788191944442740780))) (node (node (node (lf 565253) (lf 2072805) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 119856968712216) (lf 56628540203047) (lf 56628540203047)) (lf 17248428193) (lf 120960977551514)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 14630518874) (lf 7315267629) (lf 7315267629)) (lf 8486466157489772093574) (lf 436900847076114464)) (node (node (lf 3246879176145877778452) (lf 3178833) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3422855189) (lf 15906513101) (lf 57731139051561)) (node (node (lf 6375596059) (lf 10201653272) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 50583441014804) (lf 9298240007368016167084))) (node (node (node (lf 79790579942186610048679940) (lf 8389361724) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447494) (lf 126455112319016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 3615931174303144902723) (lf 68725987057693)) (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 15705342052) (lf 4228259887) (lf 4228259887)) (lf 119311039013063) (lf 486445941139456068)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945622) (lf 14027448523) (lf 132506789388457)) (node (node (lf 53328528793629) (lf 15301927012) (lf 53328528793629) (lf 53328528793629)) (lf 16980091053) (lf 118761685827734) (lf 132507192090799))) (node (node (node (lf 1286289) (lf 69826371108926) (lf 1286289) (lf 1286289)) (node (lf 128104447402121) (lf 138550679928886) (lf 128104447402121) (lf 128104447402121)) (lf 125907571876035) (lf 69825498701911)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 56631493189671)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 3615787041520735256611) (lf 11275477032) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819325103) (lf 6510288921) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014928) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 16107315312) (lf 774711505958748292) (lf 774711505958748292)) (lf 12819308721) (lf 423388948615282714)) (node (node (lf 1302673) (lf 1157564759124410608) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 136352864600136) (lf 129204361715875) (lf 129204361715875)) (lf 113812943986883) (lf 1004422578034032798)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (lf 483379) (lf 5436448837) (lf 57731273498665)) (node (node (lf 14832378013) (lf 16107217008) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 5839151171) (lf 132507057873069))) (node (node (node (lf 1613957) (lf 17249018073) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 15704719384) (lf 100616656707747) (lf 100616656707747)) (lf 1153025970829394080) (lf 53332555817037)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 88520954929301) (lf 3195229) (lf 88520954929301) (lf 88520954929301)) (lf 32989107339300) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 10805829787) (lf 12214919222) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 52232641372183) (lf 69826572574823))) (node (node (node (lf 6198790635083801870468) (lf 17249050845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2066251531580122365960) (lf 138549740404776) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 111063963566275) (lf 139103053766861)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 128106595147913) (lf 15906709733)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091735) (lf 13893198023) (lf 136905372803273)) (node (node (lf 10625756950164884652048) (lf 1917063) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638576148527) (lf 6510288983) (lf 140203907735759))) (node (node (node (lf 1417349) (lf 140203773386943) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 119859250413626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412634141899923931268) (lf 52232909938767)) (node (node (lf 47830836387863) (lf 3178801) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 120410416455883) (lf 468430992672604198)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 101553310987325458780586000) (lf 129758144315562)) (node (node (lf 93469629776035) (lf 12483436602) (lf 93469629776035) (lf 93469629776035)) (lf 12819292319) (lf 66526963769417) (lf 62129856946257)))) (node (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16912621692) (lf 1368103) (lf 1368103)) (lf 17248542881) (lf 122610379350219)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 14362083414) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486189767) (lf 53332690051161)) (node (node (lf 7895918115861830975622) (lf 3211591) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 7315497029) (lf 66527500755017)) (node (node (lf 8117414157133615939732) (lf 16912523388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 270248416591036442) (lf 6241804357) (lf 139104127639757))) (node (node (node (lf 319495) (lf 16711884985) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 139648178307096) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 8389369947)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 15301640288) (lf 12685025453) (lf 12685025453)) (lf 3837319128084159971396) (lf 13060754226330580041762)) (node (node (lf 119307817394327) (lf 3342687) (lf 119307817394327) (lf 119307817394327)) (lf 32989107224596) (lf 6376005711) (lf 136905372803303)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 396364601467912214) (lf 69826572574767))) (node (node (node (lf 368657) (lf 16980484317) (lf 368657) (lf 368657)) (node (lf 3837174995301750325256) (lf 117659958689846) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 5167947843) (lf 138553297944732)) (node (node (lf 172051) (lf 3244321) (lf 172051) (lf 172051)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 1089543) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 16040714439) (lf 9150666052579048063176)) (node (node (lf 725166411895472272) (lf 16644104312) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705567) (lf 53332287348809) (lf 131407411994799))) (node (node (node (lf 1679533) (lf 1153061708313116862) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 15704997946) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 69825364418639)) (node (node (lf 47832446984211) (lf 3227961) (lf 47832446984211) (lf 47832446984211)) (lf 11216124826914660876304) (lf 129207314784459) (lf 128108608413863)) (node (node (lf 2214830101) (lf 14362386518) (lf 2214830101) (lf 2214830101)) (lf 12416639129) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 136903762043081) (lf 508967238281003056))))) (node (node (node (node (node (lf 548871) (lf 132507192107241) (lf 548871) (lf 548871)) (node (lf 6778331173) (lf 15301640209) (lf 6778331173) (lf 6778331173)) (lf 140200551833775) (lf 119311374549144)) (node (node (lf 253959) (lf 17249067261) (lf 253959) (lf 253959)) (node (lf 1342104577880981547) (lf 117661166649416) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 87421443301523) (lf 3162431) (lf 87421443301523) (lf 87421443301523)) (lf 16174686383) (lf 981897982156300482) (lf 127558852591782)) (node (node (lf 6241624093) (lf 15301640197) (lf 6241624093) (lf 6241624093)) (lf 12416524441) (lf 1080978823360086160) (lf 68726792429613))) (node (node (node (lf 73733) (lf 6577340466) (lf 73733) (lf 73733)) (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 17248526497) (lf 999920078253801626)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 136353804124246) (lf 7315234859) (lf 7315234859)) (lf 127008023109831) (lf 436900847076180048)) (node (node (lf 18143619768329) (lf 3244363) (lf 18143619768329) (lf 18143619768329)) (lf 3825623061) (lf 15906480331) (lf 62129454227497)) (node (node (lf 6375612447) (lf 1105937) (lf 6375612447) (lf 6375612447)) (lf 104466222637226) (lf 50583441129492) (lf 139104396091597))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 119858042454056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 6644359235) (lf 8389402717)) (node (node (lf 5570224147) (lf 3162391) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 16912449632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119310502125765) (lf 55531981545509)) (node (node (lf 7969822190145161576596) (lf 3309933) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 6375989319) (lf 128108608430249)) (node (node (lf 14966841503) (lf 786439) (lf 14966841503) (lf 14966841503)) (lf 16980091067) (lf 122609976533143) (lf 132507192090855))) (node (node (node (lf 630813) (lf 8523726942) (lf 630813) (lf 630813)) (node (lf 97318121824393) (lf 15704965174) (lf 97318121824393) (lf 97318121824393)) (lf 6778626117) (lf 69825498701915)) (node (node (lf 86321931657363) (lf 3227941) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 17047568510) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 102815008776339) (lf 10200743941) (lf 102815008776339) (lf 102815008776339)) (lf 3825655849) (lf 53331750412361) (lf 9150666052578913616040)) (node (node (lf 2886000675) (lf 10200743953) (lf 2886000675) (lf 2886000675)) (lf 11732696719070832476190) (lf 66526426882073) (lf 9372026984762366017742)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419347177) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 1916945) (lf 125905424130211) (lf 125905424130211)) (lf 12819341489) (lf 51133398278171)) (node (node (lf 647199) (lf 17249050873) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 126457259802696) (lf 129204227498147) (lf 129204227498147)) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (lf 16174686377) (lf 5436448843) (lf 62129454243941)) (node (node (lf 14832345243) (lf 1916933) (lf 14832345243) (lf 14832345243)) (lf 1116994424628641944) (lf 680003) (lf 132507057873125))) (node (node (node (lf 1122437) (lf 16913465572) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 10201333784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 855787295642878112) (lf 122060489179290)) (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 436900846807679008)) (node (node (lf 3246879172297385738248) (lf 3211601) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4094107669) (lf 14832738501) (lf 66528037642313)) (node (node (lf 4228112407) (lf 11274616839) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 1761367) (lf 9298226494919463764140))) (node (node (node (lf 79791760533807327459983364) (lf 68726725247036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 15704850472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 8389369933)) (node (node (lf 10403094675) (lf 3326231) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 486445941139456036)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 252231819058266134) (lf 14027448519) (lf 136904835899593)) (node (node (lf 53328528793625) (lf 15435874311) (lf 53328528793625) (lf 53328528793625)) (lf 16980091037) (lf 999917878962077846) (lf 140203907735783))) (node (node (node (lf 1417361) (lf 141304358887647) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 139650191573046) (lf 128104984289445) (lf 128104984289445)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 30238247673875) (lf 3162411) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 1486230763086635074) (lf 61029808136231)) (node (node (lf 837756402579759250) (lf 12214255621) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 62127843418185) (lf 130857723322570)) (node (node (lf 11208532131) (lf 12214255633) (lf 11208532131) (lf 11208532131)) (lf 12819325087) (lf 8120901705) (lf 9372026984762097385646)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 16643981329) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 17248542905) (lf 423388948615217178)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 138551887888456) (lf 129205167055019) (lf 129205167055019)) (lf 118210990497987) (lf 1144036915530088606)) (node (node (lf 118209782145171) (lf 3227973) (lf 118209782145171) (lf 118209782145171)) (lf 417827) (lf 6241787981) (lf 66528037642343)) (node (node (lf 12684861589) (lf 16643981317) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 5839151123) (lf 139104127639781))) (node (node (node (lf 1105927) (lf 17249018041) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 131951596797976) (lf 127004935774371) (lf 127004935774371)) (lf 1153025970560958624) (lf 68725987057755)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 48933703852103) (lf 6778806307)) (node (node (lf 119307280507029) (lf 3162463) (lf 119307280507029) (lf 119307280507029)) (lf 32989107339284) (lf 1695823) (lf 136904835916005)) (node (node (lf 10805829783) (lf 12482723847) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 423386749323591750) (lf 62129856897103))) (node (node (node (lf 7379382255801213173892) (lf 17249050813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 139649252048936) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 1613893) (lf 139103053766813)) (node (node (lf 1677893651) (lf 3277083) (lf 1677893651) (lf 1677893651)) (node (lf 7449468967) (lf 15705358438) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 14966972619) (lf 136905372803241)) (node (node (lf 10805829789) (lf 16107044871) (lf 10805829789) (lf 10805829789)) (lf 34638576148511) (lf 5973401673) (lf 140203907735727))) (node (node (node (lf 1679493) (lf 140754603065566) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 12483035194) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026930679425286276) (lf 69825364451415)) (node (node (lf 47832447000599) (lf 3211569) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 129206509478091) (lf 495453140528185382)) (node (node (lf 1946378261) (lf 13422362629) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 101553901283135817486237712) (lf 130857655943338)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 17114325175) (lf 53332287234073) (lf 62129856946225)))) (node (node (node (node (lf 1597587) (lf 9445818463007429755056) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 17046683665) (lf 30239321546787) (lf 30239321546787)) (lf 12685090993) (lf 122610379350171)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 127008023060679) (lf 53332690051153)) (node (node (lf 7896026205551489900678) (lf 3227975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405331) (lf 7315628109) (lf 66527500754985)) (node (node (lf 1302559) (lf 17046683653) (lf 1302559) (lf 1302559)) (lf 279255615845777434) (lf 6241804309) (lf 139104127639725))) (node (node (node (lf 581639) (lf 141303956185305) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 100066832859176) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 6241869853)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 15435874400) (lf 15906250925) (lf 15906250925)) (lf 3837319124235667931144) (lf 1876069)) (node (node (lf 119307280507017) (lf 3195235) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 7449747535) (lf 132506789404873)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 423386749323493398) (lf 69826438291535))) (node (node (node (lf 630801) (lf 16980353213) (lf 630801) (lf 630801)) (node (lf 3837174995301750308872) (lf 119858981978166) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 55530505150531) (lf 138553297830044)) (node (node (lf 1946361877) (lf 3277089) (lf 1946361877) (lf 1946361877)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 128107668906121) (lf 15906676933)) (node (node (lf 120407194837147) (lf 1106053) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 16040845519) (lf 9150666052579048063144)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 66526963769431) (lf 140203773485263))) (node (node (node (lf 918828892453732484) (lf 1153061708313116862) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 131953878499386) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 47832447049751) (lf 3277113) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 4093911069) (lf 14630469637) (lf 4093911069) (lf 4093911069)) (lf 16711622839) (lf 132505178595529) (lf 62129722662957)) (node (node (lf 55528357404707) (lf 14630469649) (lf 55528357404707) (lf 55528357404707)) (lf 105015911309471) (lf 119311441666201) (lf 4169459615997977296944))))))
set_option maxRecDepth 524288 in
private def p2298954 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2544d48121019a0e2c0a64cdf8bb216ea66ec5d919b7162c2dd4cd981ee16ea66bc14b19ab03b42dd4cd3817202dc3e487911035334623285a4999f1ecc40c4ccd8b161692665c7b30de1332605b80b3070631c2663c58b0b4d324605b80b306ca0dbc6484cc584861c2a661c2430e0d3306284862e997f02dc059870d0e5609fc4f64cbd8cda219a5d3c465174d32ee18d834c997315cc4024cb7816e02cc11e8274996b0f4c1ec8435078e27d2659c595165532c61918826995f16a4656c6491957163c2c88b24995326944b080a901b203845924ca786ca3296189834e9137255c44d4ca3817202cc3a38ca1893e1392597cb2f0125327e2b987fa993b0c4c1a64c85816e02d41b58c849937037c19b4bd581c62f5264cc9a512c202a407780f31611325e3a38700915f22bc0354c95816e02d41b2836b085e0fac4f84c9387e210d2648c27d047a27c2647c23d18d932362c58c8299171ca463d4c8986322cae44c8b2a990f121c2db4c8598fe27c2641c0e30b4d32063918a1498ff0fdc21b4c7d81c60cda63dc4650d9931e604987c3118624ec4a74c7781c6081c1b88338924725544914c7588a2148c23c4c7386f631c611e827c97570f3c5d54c6f8fa609043814c6d86f60d6a635c49f152931a643b887b07f62d9a623c4a7188d319e2528c670e0217443e987d10232029a633c021094a1c0438387d3048d3196297847898c701bc03880b90f5e207a630c37118bf012c0994c5d8e261c545214c5b8c5e18942e880d10cae05ba62cc5cb099a174262bc1b7038610d259fc657167d31562ac854d103921fe1fc87d710fd314e3ea857f103931461fb887a989f12743804c4d861e10c2625cb9112e52efe1b58bbe989308d41af4c478fa21c02622c7b310cd310e3a08818988308743854c3f8bb22f5a61ec21d069530ee1ec8be0987308741af4c378f922d9261ac7b510cd30ce04983e3186323044a6890c979f087437b4bad890e1bc2094c129179e265c1ba802b00520ce44128bac985f231c4aa88d88a7f14f429f493792aa24da616c303085d231649e88a78126229c4624c2b876e0e6a614c5730d5d309e2c986630c292f3e0948bcf130530965df896e9847113c2554c21906e0d725e6c02d00522f3260fc661174930762b98c1b8cc21aba094c5db0251305e0b683ae825304a460b4c198f4601fa4bbc78f103104a64bd80ed025225dc4b74bf78f7e219a4bbc97717ee262a4bbc5d30b9a127c4bb4bf78ba62fdc1c1896b1056261c38a8b9c825304a45df4c178be6265a60ac67110d9304e24f85cc98231e9c40f4bef8f4e2fba607c6b3104d30363da8c0b8d661bc2604c6b30de9301e1f5835c980b08f43814c0388020ea2600c68f17ff1f8c43b4bfd893e1c025fdc7c110d12fe610e836297ef25844ad85cb0b9a0d7c1ae81c70ab62fd617580a697e711f43784bf18ce21abc29fc53f10cd2fbe3d4807e97db0dbc0994beb87620ea25f4c31b069523464aa88d092ef17c44bb4be790d6152c4344be58d0e18a245ec09302b622f4469c95711a52f8e3bd870f16e12f86336886a97bf0f4c4354bdd8b6e15244334bdb8f76219a5ecc30f086d2f5e016802917ab162c2d44bd38d0a140c3174bd1878e0ea25e7c02d005220a44cd8bcd8c8e16b25e5c23d17930dec1b04bc78cc2219a5e2c7cf10f12f0e11e835e978319844354bbf805600a45dec31306712eee333886a97730c5419c4bb786f60fdc1b04bb58d1217425d9c38306bd2ec6282862e975f0e24187827c975b00b401485a897570f3403f4ba9930e2e744c54ba78ae6130a5d2c47d0ba12e8e3da8868973b1acc5ce4ba18eb21d4c4c9877b130d2e7e41085a8973b00b401586d097371a1c2e84b998c6e21325cbc4850de12e5644c88ef050923ae4a988ea97270fdc1b14b91862a2e325c7c8250b512e36015802906712e2e24685b70a961bc25c4c49f0e0d2e1e015802704bd2e1645f8b8392a6247a5c0c5930cea12342db4b7f805a00a45bec58d0b512dee0168027097e14ec2614b79862a0edc19a4b778d7216544134b7586260d9c19c4b7388ca1b425b8c6b30d9d2d9e2ae8b6696df1f942ae80a696db0a643bb4b6b846e1d143834b698f8e1dda5b3c2ef014d2d96444887696c7149c3164b61844e1bca5afc28907552d763ea8b5b910a21da5acc0ff01fa2c225abc0e3145d2d564168abc96a71014348888096a3063c1d44b4f82da18a25a6c3ef07512d2e07b834c9693175c2d24b47844e0d2a5a2c5330edd2d0e42a8876968321d41d44b23801e08245914b3f8caa01fa59ec403075d2cee1e58b1c96731dc43bb82c50a4e01fa59bc2eb03e92cd64148ac6966707dc0fa4b318fc21dc2597c8bd116301ac44ec89d11612cb644c80dd1657225c0074b298a0a1dd2593c0e5164b003c591c06b112e25544574b218e461b3a58fc8bb12aa24b258ec79f0f3a01fa58dc50316331a2c3124b1787b221a258ac49f0b912c4e2328a8a96231254587c4ff08a92c3642a887a96170e943144b09845608b4583c00f0126226c4ab88bc960b22f40494b0388a21dba580c38102952bfe08885cc95fb08f43834afb95f62a742fa8a8695f7177c2f18a8a95f32be45688adb0e1e2ba257ccaf915961c5c5674af98e221c8c56c4af595ea2bde2f585d915392bd655385d51589) (ReplayFast.packedGroup 6 0x32763e78a1496870fc4440494b941a226450e8cdf1432282460686310b1617642d2846513f221243bd8a15123f1cfc6bb48dd92aa252a44cca09193a226466f8a05181a162c2d78af5017202cc31885a511ba115c23289e90c1227e4271847d0b7a16dc07b866d13e2355c51048dd941a30342c585af19be2bd450286310b4a119423085a711ba19b45a18a2091bb048c4d280a90b6e16ec35386ab0a76068c0be8491123e254c46e81d29687226450887d9168532766068d5f0b1616bc66f8af5140a28645048899134a02a44b086310e221acc6c98609024632742d284610b4e1bc45c586f50b7a16dc16b8b59017a19bc6cdc093020223044a688cc993b11f464e4cb587a6220264ecd5f19be30342d78631113228645028af51b26181430486e70b1602e405a80b3193a288433685a50b76115c07684e50b4e03540a1837d070e27c465a875e993b286437380b9016e02d405988871b2e169c67985a501aa115c272875f070e10dc0a18c7f07a603b464e89f09b330c5419a4d97910e32126c9ca091b26288435987110dce162c2d789a5017202cc054809500da26a44b080990b4a115c23284611aa627e42718b8b0dea16f4257821d01da2d6400f845313e218bc0b78d9588020d8a6c9c58b0cda169422b8d530b6d364644188769b1f0c4c5a54d53817202cc23e84871aa525de05c80b70f8e25da606cc0d1432337e4148cde9aff1acc38a8d18981b303466f4d5187a6354265aca21112232d45108cf510d13306189836b069930364fe8cc1181a285442a8cf4998327f46608a211ac602dc05a885510be10d26b1c3d310d133066068a1519e6337a65dc0ed0ba1328e00f80d11981303665189f119be226405b80b5181a1744076885510be0dac189834d07a610d2606ccdf140a32ec2e9847d181a127c4fc872f1afd303623e8cdf141a1c5c44c8c0c9947337c44c8ca3141a1c5c6b1847d181b21544168c0d141228843598ccb10ed358e31888991abe32ec66f8ca30ba61fcc41885d10222182c6b18a110ba204444f4850508aa115c6c6c0e30b59358e41880b9016e02d4059896500e220b442a885f08f213943af837b0871328e66f8a051976174c44c8ca30bfe04444fc85d10e5e15cc23e8d629a93119425e4ca3997620c466f860b13d2174c3188375105a28240718cfb0b5a209422b8339194635226c5c7d910ed36263598d878ef631ea6c2c21d18d9360e3d987709b0311942d64cbb9976337a687c387085d32ee65d8a21113228142f58d0f0b9211f46068a0d093e27e46bfc5731ac7358c25e4c0d981a35826bec0951352046c6bdc0d1075132ee44c8d5f1a1e17242e580ed1af604444f8888710f6321465d4d7b81da11f404a89a9013201c44f48d5713e2046c1b7801f01a218bc284888710ee21ec3d987d907a628341a688230de1343e3978d0f13f133d605c80b719e932d605b80b5196935e63878c0c9a0717746814d77817202dc3bc8d5d103135d611b87029ae7012c12d4d0f817202cc38687171a1e13a26b8c4871adf15cc25e4d6d8bde16926b5c4570b4935a61a486f69acf0d345ac834a990b0d9464248bf917e024a6b2c4870b79358e2328d61905a28226afc06d00e2196a67ac7b319ea206a6aec7c7142133ae05c80b70e1a33aa6adc74d13d935663ec8a1099230ddc64889ec9aaf221c6284d55803e05b46604d5389c627e26a8c0ed0699353e2828a109a9b1dec3664d4b8eda14226a4c20713d9351e23e80ed0b7d35162c98cd89a87222c05b80b507ee0dfc21b4d3f9a7e27b26a0c3b7109934fe6398a0c99770f4c1f88cbb13e9213e1db884e9a7b2834113834e9a6b34d443c4d3b83e60a7269cc7791a6f206c69ac7c9142134ce3d98779103534c63f7876e9a5f0ec42174d2d8ef22122695c77b109134a61f589f49a4f0e140a54c7f816e02d44438c7e9a4b15cc2fa86a69a470c4c19a4d2188fa332a68fc12f01da173268ec7b310f133ce4428cf29a37081c5b84d1588ae138a44cc07100da226468a86870cb5346610386d09a2f1cf440e4d159442337c038806d0cb618743308a1110ba344e622876e9a231de43664d0f893e2832686c48f170b2e140494d0b817202cc24f87430bfa13a2684c0e30671341e3598b609a0b17a4681c5730d4d340605a80b319ff044467ec37d029533ee2f98c8299eb1e445084cdf80e201b432f48998132025434d807100da226432f4cd382fa1aaa44cc09501321a5430f861d13fa281466f86610c6202dc059809700de2844414882d10aa217442f8cd30c0a18243b7877502461f645a0829b0042077c0f881f319ea1d7c13a838113e217542c589a512c202a42dd85b70b4a331c05e80ff087a03940078897113223640e986aa99f311f42db4cf78b16321a67ac0b9016602644d4807112ca12bc23c84e499e7334c5084cf181aa051407189e899df052c4f44ceb903a207c3e787a1141a1c445044cdf93fa33ac50c85d919be18c46778c8d13d133be2ec80b50166051406a8cc699d727f40598cdf016a33ac0a589e90bb618c46464ced87622132675c9fd0c62338c1c589e899d3081c19c4ce7840e0cf2672c829143133860768cda99bf03b44fe858b0cc2338466f8a1899c318c44fe8ce113d2338e2ed8c8c99c302d4059806d12ca3384084838501d20532670c0b50166)) (q (ReplayFast.packedGroup 6 0x26a42ef89b49bff24fc31b89a897a32b1455385e11471279603d816e93c3011c022870a93bb1dbc4e487b093b329ac4d389d583e60d6a4e2c1f1138927461038b78939b141422a49c98ede0aec3bb49c5856e08524e0c20516e126f62eb8cf693731c445ce4023932a008a4dac97d137126c64b889b4935b26744d849a9930a26b24d3c999135126064d089a692b726444ad495792f2255a4aac96912a9254e4c68952929b26244a6494392da250a4a0c975128124fe4c0893e92cb0fac5e840a792ca029a49dc965127524d64b18934808300bc020403792ba00da488c0251221257e0198dfe80b300bc02c4055805e015202bc02f00ad013e055804e809b02ac026405181560142027c039009d013601c804c80a300e402840a792be029a00dc01b014d006600c80a6802f005c053402393b2008a4dcc9c1004526d64da80229363278401149ad9392008a4d4c9dd0045269e4f2802292b727540114957937a008a4aac9ad0045254e4e88022929b273401149439362008a4a0c9b9004524fe4e28022927726a40114935934e008a04ec09d0045026e04d8022808f011c0114045808a008a020c041004500de01b80229223256c011409f813e008a021c043004501ae488806a801f244400748fb922223ea467c911119d024e49d8092914724ec4514931927624c2470c93b11c122d64a688b4914b253445248a1929a2282494c94d125123064a988c0913f254c44f48fd92a623f2473c95311cd232e4a988ca915b254c45646bd92ae1af2492c9571269241e4ab892491e3255c47848e592ae2392477c955120d231e4aa88ee9187255446346bd927e1af2460c9410d7922e64a186bc8127230c04948b59182024a035c8b900d522ce459806a914b22d4035400f914a003a451c8a3001d2286450800e913f227c0074c318f6a30c26dfc5e31b7d31ee3898c7a98cf006c6334b5980762d62584c03d1611362638c8d8898d3011c63448978056225a6d8c6b31b61318e05b8c629c070e347014dc78e1e371a6f8c38d1be138061be8dae9a371c5468d4ceb910a33aa43fc88d10fd2dbe0238b6e820700ec08142fb815e0bea17ec0af05f9074e05681d283ab02b40ea42f9815e0be2105c02b0415041601d8104820300ec0804231807a08c2117c03d045d123e01f848e892700fc2494491807e1242234c02d08d115d60588574809f009c027404d804e01322bcc0b10af115de058857680a3009c0284dff856e37fa6d5c0b91b5525de39a89769847011c6114cc98e8a3322632c03518c9161e05c8586895f011c25744a9808e12a2256c047095912ae02384aa88ef00d423b4059808201622c4c0b90b11160e05c85828b0b02e42c240e9806203a2188c0b706210156020805480af010402b41dd816a07725b3c04716cd046e021811a823b010c08e411f8086047a126c0450499091e02282468243010c0904473806a11ca075c03101d5086e019821a84970114125424f808a093a124c045049111e601a847888eb00d423a447b806a11ea10cc0330431085e0198216842b00cc10a4dd1816a374266fc0311c0131d62918cde91c700d463a48978d661ae435d800f0416225c4aa88e29ccb179c66c4e6380a6052a730c4a70e15397e281876e9cbb076c21c4e5b8abe154440e4e59902e154c40f4e578a0639563ed876e9ca7140c2b04e5180a60532727c76b0c5939360b583a89c9706242194e4988da1152723c1b5075139160e083a89c871e4c3ca807e9c830a441d34e3f830a213245dc8bb012538f615d829c9c77121c59c4e398ac61aba71bc2b1066938d63268e33877e2132718c2d905ae0d2a717c3e11c5b19cc4354e2b81be0efc19b4e2986260dac713c3bf109a38960c28336916f01ac49d88b69c4719dc2c985b69c4320843664e1f8c16172a70ec8170a5a207270dc1bb086d37ce18980f71be538660e586ae9c2f03b41a74e158ef61fea65dccbb069d384e24f8c969c2322ac44dc89b001d227617c806b113a23da48bc953122d383e16682cb0695383614b83a69c1707dc6f04e0987620e9a703c3b101aa0cda48ac957122938161a788250b79380e3ad860310853806067818b01d137fe0f882189bfb014c0a14dfb839610ba6fcc3c7112937de0f983a69beb11f43804df386d20d3a6f8c0530c06052a6f7c6310d5537b63ec88809bd71ecc4404de98f661c026f3c5510b91379611586bb0de5378e4258de18ef21b92618c7b70f72024c61883e69bbf1d6c2fe8842963f15dc58f80929bbb199c4334ddb85320e9a6ecc4970b99375e0de83a89bab19842e44dd38d0e22026e8c1b50312077259ccb390de1373e3fe81f705e609d26e6c3b11095372e3bd884a9b931d6c4214c198c6e212259cc8210b791eb61d783a7031a2ce23d2c7a518311eae3d5807d0f59246e4aa891a9b8f1acc3da86f29b8b08f41ad4dc386360f641cd4dc184860d8a6dfc4870b7d36f607b85be9b771934426817f0d5536e61f0867f10d536de33586af1b6b14ec2db44138842104c1ad4db38baa33326d8c7110de936be1fa8dad821a0d726d5c52d0b0531ee3598c7a9b5316344134da788ca2a225fac04517e936963eb840310f1368e5388a7714ea36862f4858d19a1367e18a831314b13676204869110f5364e4ee80a69abf1acc56b48bb92aa22ea66fc4510a11) (ReplayFast.packedGroup 6 0xf4c78f8a6d14760dfc7784f2d90562b4a791cf230cce3c92795c7b5162d3ca60fd820319553c9e23e8d789e473c8c792c829156d3c8e43583d3072220a47498f1f1e433bcc51c4f1f8c6616347894f1d8b1e16445954f1b8c8a3bda78cc5730bee1a9a75cc31514aa291c4148a531d723c5e4168a4a9d73199c43583db07ba17ac2c689af12d627ac75c4f158222051a789c5ed19053c463bc8cb89e1f166c44f4f0d8da22c1428e88b09e171e2c03589489e1310f42494f079416273c5974f058ab6380434c4f038222172a780c599104d3bfe0e986b09dfb08941108b069df7158c3534ef98c6a3bde2b686a69deb072c21a4ef386fa3bc6088835c9ddf0ecc10183349ddb246c4894eeb95c215cc54843959d560e544168ab9158e277c50d8aa915e6162c31985d510d60f741ed8ee98b4e038c75f4ee78baa175c5454ee587b20d32771ccd914d13b762a78582872b1a4c1c883949dab0bd44014ec787ba0f6c597450f8a1e13ba6d1c0ed06b936462b984c0985f00fc1ed88670a922e142484539816202b43574395872a0f4c6d1853914ee25cc4db8a7914ea29cc319858d0baa198c2d2846508c2169c07280dd16ff185477186108a732dfc7638c2f15ea14e45568a9b0b163ad229cc58d0a72198c5538a4512f627ec4df8d909d8f2af454f8663155d30be7638b350cc63b12500ca010036005c00c893e96ff30bc57a8b7f130e272c55e8a9f155e0c542c58633104e16dc76086a696ff2bd45bf8aa7148a25ec4fd89bf15362a741b982070b1a3b0a5bfc58b0a72162c5bf8eb592fe270c4ff8a47156e364610383731d8514e618a88270a7221da617ced5185e2b4c55e8a9f155e364431983150b16209c3088eb50b6d3b46234800f12313ad631985a50a22169c06e844b1396261c2a08ed10d763ad2768cacb0fb22b32760c4470a76169c2d280dd0966145476e4c2f9d8e30bc76245398d6614e26d1ceab1da2368c4358ec09da70c544134ed19d5621ac5424da39d563b1c7628da310d62b526d1ced310d62dfc5644395872a21ec7558ed114ee25cc4db8a7914ea29cc319858d0baa368c2d28cc70c2a1844258846101ca0374771c5b70b763b2c0d4882702b20c5c44f88d49dc3068c061817502b13b7e4148af29d971acc35b8eca9da33b444148ad29dbb11a4489891b16561aec2484edb87b6366a76cc8cb117d3b467688ec49daf20a452a4ed19da23b567638ed38baa2cd2768ceab1d8e30be5bf8b3482af068c0a9815703a630bc0804ec98d6e1ad4359803f0b4a331c23280dd1d913b3e0e98ecd914a237a5bfc6330b1a0c544138b7f0b4a331c30886b30d6a1adc23280dd1d9616da494c1d309de24a446f4ecb807e1504764c491001e2482763c82915513b164148ab89d870c5441383391b321ad435b80e501ba0ecc59588af1d7b191423385a49d6b13bc44f8926872b21ec1ca4539957e1f64560439595ea3aac7608395158a294c5688ab715020c541038a1713b63a4c75e836506fa342451c43959d823aac57a85391d823aac57a83951d6a0d941be886b07ba0f6c18a8b911d86292452589eb135e291452385931d713b0e76180e30672081c55e8a9f155e18cc6634ec39356279c5178ebf14593b067558af515e22b54564899f13c6287c52b8a8515562aec10385930c660dcc18a85a5104e119c23085a7066a185435b80bf02ee0ecc5924eb595ea3ad45628a5313b6285c5688ab715023af6319820710d60f741ed8ebd06e23afe2c686330d4e1aac29f88b511be074c0ba86149d7b1aac0e584331d770ec46cc4eb59d6a14e653b89b713e629d453986330b1a37742d386150c2216ec43586a70d5605f405f81a902b214e416c88d316093ad675a83731492292c5228a47062a164c4d7896b13d621ac1ee83db1d7318cc41385a70c2a184435a86b70d4e02fc29c8b069d6b21ac43383dd07b60c545c88eb51492292c4f589af148a291c2c985b70c6618442dd88270a9216942d3843f017a3ade35b8b069d6b21ac1ed83dd10ce0c5475a89cb140e2af454f8aaf0b2616dc31988270c221524353844b0a1e2c1448384ee9d6b2e4418a886b07b60f743958207066a0ec41da83b3086610c40e582f304ae097c10e803d01560d840768eb1155a2a74759c58d0b753ac63558bf10c8a2cba757c37306d628fa1cace8110d629745308a3f14c6297c2c58373062a081c3198335072a1852755ceab1d5a2ab433b8a9c9d5b199c3368a9a9d572b24555866315753aa6347869100353a9e2a8855b09d13a9614c87ac9d47265c56289db142e2ba451c86ab0d4e07440e78ea18ae215ac5974e9f9d3e28fc1bb8a249d3f0dbc1b68a229d3b07040b84e9b86ee012c12f4e9995aa1cac52b4e9785d20bb40fa4e9584821c2a749ca6b15023a045784e919c861dba747c0a50aae1ddc4e4829a9d1b1cfc3804e8b8ab6155c22a4e89808e010c2e6411f838a047a743cac10c6e2aca742c1c102dd39ce7398ae09d07028434c4e8187b221aa73fca7b14ca0c6c1ec83989cfb157c3f7869781421a6a349c69701461a4a73dc09f01361a6a73cc809101e1dba73bc1c502392f467348bd09ceb1c9c3988ad080b302cc02c4e738ef62b32738cabd0bf228c2734ce69153a179c5174e6f822e0d72736c311057e39ae15a87709cd3177c2fc8a2a9ccf))) (q (q (ReplayFast.packedGroup 6 0x641244f9d87a60f647788a6c8727048c4cd8a1b13be3e6c6cc899b143617ac77789df02463e6c7b183db07ba3d847b88671160a3cdc45d88af11523dfc1ec8a6d06fa0f4c18a83b10726209c21881e905e609542d28463009d3e6e7778f6103f63e247c083dd07b621947b843938b162aa44108eef1ec2048c4cd8a1b13be0c547b183d307ba0f641ed83931ee229b4338837d02223dfc1b0821d03d916862d08394971b22b4110804f04b516862d08b8c9d73162c5554b8d94ae2e344148af0971b0dcc50f89e3133e3df475c45a1905216845c68a531d5e20b47cd8f9d10d53e7e0888c129f3b292c1ba8a230bd619843368a45022217442e5847d0bfe290c3948465097a1a7c2d285ad10420cc45b94f9b86ea288c2f5836507a60d740768111148a3e3e3368cda971b16841b2882906ce0dcc1b88f8f14d628e45c6886a9f333e4412185d10d0a3d72609c5ff18252e3650c89990cc219b45c68aa707e60fd408885d116ce0d7c7c88249003207cc57185030eed3e4612184a71eb93e3e51c8a6b07a62e347c6835d01da044466d8aa69f1b3bc457a4f4b914e22fc49088cb020203742488ec388ca16a25c6c66d1de22a9a2d0c829062a18347618f8f0b4217ac5c68f611dde0ce406e80e31e963e2c7c68f6307ba0f6c7b886710cda3dfc45d8b05001a22a446c88f5115e3cdc0e986b10ada15c402782fb04aa097c10e8efd0e1a20b454f8f7595962e245464f718bd63dc40e98eb09ec70c542f5833901c603747778f61171a21a443586730ce23d8c7bf88bb160a22a446c88f5115e234c79b81d302b61ac41cf856d0ae2079c02782fb04a93d8e16782d305ae09541cf825702b61ccc46a88ad009d3d2e18a8b8d0e563c847be8039007a096a790c0ab015e097a2d0c5a107a60f741ec83db14d628644cc8f8f1eea219c3d98f2117ee1eec56d8ae915c61e443b784fd1756218432b8b3f1e960c34075837d08613c867c78f7510ce285c4ed88bb1e410a0e141839c9e4329ac7b18a17132e3d847778f911e4222bc55384671b653dd6535866d154e3c8618a833901c63c822d0cf8f062a16842e98af50baa17a42f68a95147221ac43486610ce619c42e5811114d63dd45ba45a19f1e21a45f085a09f2f053c3144f75954e285c4ed80dd01c628e476c85ff1ee93e56232872d0b4a20845b945a1954e1ecc18a85a106713e4e16782d704ad16867b18a1713b6265c75a88210b421b44386872d0e2a2a545fe8ada9f2318c450b89db132e3bbc6cc8f3707622c1443087bd15c61e445744f8f862a1834015820703f6080c7b185eb1ec23e2c7c68f811f1221941ee83db1d623dc40e980e31efe14fc5fb86a70c8a3ca445b88b9904e16a422188b89eff17ac7bf4f8d905a272a7c4c5eb10d619c433988691ec207ec01583151f12080c0fd820700560c543228f371e5222dc58288270f820b4c45c844307320ccc2d44f8b905a281a7c4cf7b1eca163c2d28f878886209a7b2c8a1113e235c45f815b1f0d3d8e4168ad09d870c544f589ed12d625b44d78a53105a17ac5258f6306723b0c07188210b1616845118a450da21c3438887290e4629345218a510bfe127c74687070b92311c3e9868900323d727b1c5eb105a292c4d7896b13d60c543068f6304023e047b286610ce619c44328f730c623cdc3148b05029e3e1e169839e9ee708047b083151ef63e0c1998f729f07169c2d68f1d08ce22ba7bcc8610c520ec47bc4f6593d625ac4d785eb1ec620b452582011f023d8418a886b07a60f741ed8eb11ee2072c0e980e3066e0ec421a8f8310c23e143dd8f649f0b22ec58288af1e6e119c2d64f83935e25b44b589ed13d618c459f86a7061a3a845284f818bd63d8443388690ce619c41ed8f7f917622fc58288af1e6e11747bd889e9efb17ac18a82070e563cc47614f7b8b2203742d3445d8b1e11742d24f79829e0e6a7bbc315066e03744ed8a171db30d347188ed902053dd67818a6a9ee70e6c45e83989ee3236446d88bb1e6e3dbe29f86a69edb15cc5464f6b88ca1b4a5cacb95115d3da63fe87fb05ea3a827b3c28f0ee13d96527879114a13d8e1048f169ec30c541da80e5066d3d7e0dd84349ebb006c00b80449eb73bd43564f5980960972095c12b04b93d5e05f815a9eab087412b4f538ada3d4602584c29e9f1df47a6c5710ff53c3610386b31a361f047864f4b90ba2cfc3b787710c42140c28282b505160a3c4f0801718ae034a7a4c2071b313d1e10386d29e832bac3da8adc917b0b4c45e4b358aae31d2494c2c104290e561ca8929158e2cd47a08ac49e8b1ecc5e34f438d721aec5834f41955a292479fcb5506e616345018983138e0c54103872b104e3cd419c86b50d6e1acc07280dd157e2b0459588af0c76119c2d286d30bde1df45458ac31e7b127c39f8f3b8f8e1c0259ac92916693c8e55f87b5158524a6494899f13c6287c52b8af3157616344148af106e617ac75a8eb9905a2b5275ac2071d8524a61ca8eb91e4624a43338eb49e7320b45574f378c9219144584f3586e63bbe18a8eee92533ae42f589291d6b3ad45578f33905a2ae275ac3730bd620c418a82070e563ad4798c3391e5f20842d086d0925321ac1ed83dd0a7216343198f1f1d7e18442d285a70d56001c045851101ca24a2791cf2315722bbc333886b1d02) (ReplayFast.packedGroup 6 0xa7c1d98b3f1e2618a4796814f05053ea618a8f7b1dde0ce40fd8fa882eb038c2f68371062a3cd45c8833903f6038401d8039025d01861c9806114aa27ac4f6896d135e294c2f5901510d6219c1ee83db0f66224452887bb02ea293a80aca23135e27ac33086730ce219b452281110b9617442ff847d1486404443490151122294280ac5eb0ae61cbc3de88bb1152404e02684c0a02319b48038a4480c30e4c030886b07a63e3429c88670f6621ac1ed83dd20162bbc4cc8a1913b6224457487bb15c605d645d88d9062a1aac0e98173076a05d458e839d05021dc2805c86b07b60f741b98f35201a2e447b886ab0d4e277c0e9889111b6275c2b888b0a013215431440618cc20e4c804806110d2403c80540618cc24024030900f816202b435850098ba617ac8048af4a0171ecc3368661062a402c1da900d07320e6c5778a39154e0a040a781110c5218bc2e888590caa114c2aa87710a11402e306900b1472259c4d58f62a01719b4306900b154e25ec4df8f62a01719c433986610c1a04442e585d10bfe11f47cd8aef13b62a544488ae90f7a15cc45d900a9f370dcc5c88f630072277c4dd88910e6636444eb4f6386e63e6c7b14061a01e01827c6c5eb1f1a28e2807c66d201a28e48038aa6a01b0dcc7b0500787a63bca030c66d200e0184034900d154e2bdc4df83731f994036330900f0cc23cd44ed8a390222172c2ff83db0ce219cc45d88d903a61ac4806837315de2a542b9889115d1403603480611f99401e1ed866d0ce219cc8038aa9154e2bdc4bd89bf112222ec8068aa4a00f1984803900f8ba617ac804c5cb022228e2803d007005a00a42d6500787b619c4339900906fa26ac80388bb201b3a84805c8d91dfd40261e990091de226aa804c3db07a619c433988bb11b2074c3588ea11de2401e51d8891146d40161dc884b054e0e6276ac7bd1da9400e1ee83db1609120e2b384830981400635586a703a614647664fff8a7e15242604ffd8f0e2702772c31b1dc93ebe2908582825717ac3238b051176024c07088b111ea253c004800d0f02146428e82fb0f861ac42d6871f1dfa04aa4d1cf6f11763f7446c85191dfd0e4e7d7839313463fee5568ff98c7a35024d1cfab0725003e277892b00d6268c0074ff79056272a7fac6371a8106a60d480c302b53fce0d781a502613fc60d9866b16093fbe35987150da13fb616882849fd700644a14fe98032269a7f3cbbf12dd3bde3258ef69fcb078c15182849fc702f42cb85ba9fbb22c47ee8b049fc30c3440f4fdf8ace1aba7eec6711ede14fc3258ecf0d5d04a60148027025204ba7edc11102913f361ed83dd1f993f6601f803b13b6177c2df4fd79b323bbc7eac1fb16493f4e2cb80c30b753f3677788b1160a19c47e64fd193a21e227e7c8d702b53f3646d8b050a7e074c3574faf87263ebc7e5cfab15913f260d286aa9f8f074c6db4faf87263ebc7d58fc3862a0edc425839910d21de414087b30ee22b027ddc6011e053d5e18a8f611eae0cda7d7c39307a60f741ec83db1f5e3eac5028a4914c23eec1b88a2f1f423f0a7e2c21d1b8d3f0e53083b710562af46a086310c9e1944517837f140a26145018983138e212c3c38ac1115e22ec29b835d06b63804084869b0c4a1414021823f00313f06301874310853efe4158abc9f7b1d544214fbb949220ac4e88abc97bb19f45ee4fb98a9216da7dbc67d17ed3ed63c3878516493ece4158a309f5f3ebc7d58a489f633bc45224faf87b60f743068fab1306280c5628fad86e60c541db8d4110963cd46cc8f61066e147c0fd80dd115e2344463815b050a0e727d5c6471a813e361be8f8c9f5311747b7c6711edd117645d845d16093e9e232847d09793e962f588bb160a3cdc79685a70b4a119c23088af1f47036c44d4f9d88ca12fa7b2c73f17f903862f588bb160a3cdc0708f2d0b4d038607080d908bb22bc22e889a9d6f241c5824eb1893e17422d0c49f0e150e5635b86b511350e4e1ca8393158e2b245248829105a2af41038a031306271c18a860d158a0dcc7a483b1076a0ce406e80e3145e168443588690cc2152c75b8a9d1d62298476c81b106993ade2a5858b0cfe209c35b86b51ec93ac6700837d140a261408885d106ba0d7c23e83f3043a3e646d88abe8b432b143958a031306271c1e983dd07b20f6c530837d08620bcc12b821d06c203b40888af5153a162c2dd85bd104e19f42238eb687270e542d08a5515e60e4c7588a3a9f033cdc7898f2d8b1e164444d4eb19d622bbc5dccf2d01c60dc45dc4eb181c60dc42f6899b1436277c18a860d07223df47b08eef066e0ce456983b103f63e247c083d307ba0f6c3d988651efe3ac45fb87bb03962b745728aeb086a0c34183878f0e6a1dc43818edb83e60a6a75ac3dd1db50e4e52a839306e62bbc1b38a6d06ca28747d08aa917c2162c2ea866d07a633541ae43938c1a29541c98aef1d6a3cb61038f2c9d6b36643068a5507262bbc1c5899b1436277c18a882b15a63e8c7ce8be1155218044218eb5104e17a43598a970e862b727d0c38b0c023e844214f9d9336286c4ef8f9d1552175475a4fa38c1a29541c98aef076a0e2c50e899b1436277c18a858b0b1e1644554860110863e747d08a6d069621ac4348e2f043e19c47b24fa19c0204442e585cd06ba0d7c34286fd07e6)) (q (ReplayFast.packedGroup 6 0xa0a7c6c76f10b218927b9c37110ce1eec8018f731a093dc62fe8b149ec7073c5974f578a9e161279fc6610cda3eec5544f178aaa1422751cea30c493ba61bf888f14d901860308ee91e133eac5624ee980c23ba44c18a0314923fec3068fc307ba0f6c7d64ee99f560182766c6ab0d4e068c0e985711d993afe2ee8eb58ae6340c0c086ae9d4707043164e2583a622d446f4c6b8d5e145c3554c2f8e66012c7ff4b91848a1c2a5aac23f06b524e602588bd89823c2426148b9807e00e46c889ba8d7b2244534469d91222a4a151c22717d1022618a8c6a80c30c541c98061138e2b1c5018a49158a0dcc0448e8110d6219c1e983dd07b6224456187bb0f6a400c1518a61062a28bc1be8ef11406271c45f88cb15ee2a742c585b70b76209c22381011e96002435e408994920dcc18a80890547038c19c820716a90226524839301122ab479f8eaa82eb1ce45fe4089945e198452483731406260c4e3831502ea403479a808911222b0c398882d157a081c19c80dd0b3e168c41386d30d6e1ad428f8b2485070c5419b839b073203740d688bc82eb174c57b85ef15163c0c5308b1711222b0c3da8b15157d02263068a2f0cc229241b98a031306271c18a900d1e6a3dec4488ac3011221a45f387b30f7a2b040ba81ad0cfe06c41cf8a9d069a0a0453087711ec6216466f862882eb117458288b511a624e40ad8681073e162c0f58826811318345178a031306271c1e983d914c20df4044867d1de22a72044c3db07b20f748018eb508ba22fc45a88b1001a2e0c49c86810b1616f441385a50d76118c248406187260184044886b07ba0f6c0ba89eb135e291c529858d0c6617ac774417585063c7c7518ab70c9219140ba428390d60a0c31986490c8a25fc4e189ff156e0dcc2f58fcc850721ac1ed83dd10ce3a041418aef156e276c50b8a6b1472224457487b515b63afc2f48af51f3e2a52141c5eb0a72402a044c6670ce619c44bf89c313fe291c55c8ab70bd6022479a900d1e2e0f6c80188b51e6e237c44881d3156a3a843584061862a0e4c30680610d3a21ac43383dd07b60a0c52a89eb12d626bc5298649112229443dd8b0511a63cdc45c8375054522e64338e81147e27ac43583db07ba26bc3dd88b511be17ac1e98a2303a60df47788a450b16219c3da886b07ba30bc41342a387660c546cc8f5705460e72141c28306e221ac1ed83dd10ce1924322817515de265c4ed8a1711222ba43dd8f9a82eb038c2f6837110d60f6c1ee83151e6a2e4419c8539040e07ec0ba88b701162fdc79488b898d70ed4712428390ce21ac1ed83dd07a63a0418a864905062bbc4cb89db142e29ac51c8f8d11222ba43dd8b051e6e401c1d98203154e162c19d80dd1d6a16ea617c5b70d5e111c2b98c2e850721ac1ed83dd07a63a041b985eb1e6a2e4429c8f7113663f64141469d8c620c5433086730ce21a744f5896b135e294c314814f18d6288c1ba80e3066e0ecc79b90031f5131ae4d7896b13d619c43398c6b1f5321a47bbc39f07360a941698f37160931ae1ec9011147d1a7663583710d3a1a840718f77015604ca7bbc3710ce219cc306808915de265c4ed8f7710d2224457487bd1f373dcc5824f778112276c4cb83710ce2400c7b9ceef1e6d3d8e0888f730b9531ae34e869f0cda1984306831518d63d8c0558a17143627bc4f389fb06e60f641a68be901da089c50588911826284c2e889f70e6211f42604f638cda19c43398f6315de265c4ed8a6b07b20d9c58b8f7707663cdc4488b050f7a2ba27b1c671062a0dcc79a8b911e6e3d8c1ec89b3200531ae34e869f0cda19843188f9b18d602ac4f389fb0222172c2e885ff08fa27dc39984c09f3728e455381110c52172c66f8f738bfe0164088837d02863bfe20e8ef098d71a7433686710cc218341b98f3517223cdc6358f17007e26ac4df81110b9617fc7cd4c6b87a6400c141c9ab1de626fa030c393072201841418e811d2628fc4f785eb1d46402a141c3150ce619c4336828313d625ac4d78a53147e17ac75783d9162e3dec76c8be91c62038c7898b0506720784796428398d618342f6900f01122bbc53583d905062c5a044c6710ce605d41ed808898d731ac05880ad142e17ac3584c6b8cda19c433986610c1a3bfc577899713b629ac55383d906ce2c5c7bb83b50766224457487b50f7a2b6c45d8ea111b2074c35885d30bd231ac2e44eff862a17ac8068eff1ec73c5c01d803d06a626ca78bc37317223d8a77fc373172219c433983d907b629b44d9889111763f3453488d90ae23bfa030c3150726018478b886b07ba0f6c7518a5513d625ac4d78a5306ea17ac071889114a23d8419b86a707663a82751c37110d60f6c1ee8f7315de224477785ed02463a8a7c4c1fb06713dce2f6900f1ede05d278bc60d062a19cc3388f8914aa27ac4b589af14a60dd42f580e30b5a3d8419b8339076622445288fa910d23dcc78b4fa98ce219cc1ed8865200622ec75088b111ea147417c880099370c541da8c9a9f1318342f6900f1f5221a40448aef0507224457487bd0cc218342f6900f0112265c4cc8a1913b619cc3388b050506276c1b885ed01c6403c5828997062a0ce40fd8f808113038c1b886710ce60c540ba80891f120ce27d4c3711ec219cc33883db02ea265c4ed80e30bda0dc47d44283862a) (ReplayFast.packedGroup 6 0x5ac89fcfab12e924364b1895d004a4264486834ca25b0054009801121ae269c1b5831307f6067c431896312ba00942f380f721320d34896887b110e22344c289ad00463364335890d916a22ec486902d07cd44b63308e64a1af0fec00a80130022222c43d86610d2207140dd898512fa435c8648954a1af00c4017838b0285430e4b887b321a2067c89f83fb002a004c008887b111a008c8618953225a435c4c4513f802a004c008868d0d2244fa896c70f104a257400a8013004a0044443888b130a26b44d3877b06d634ac3fd864d21561ff47078ea0a1af01cc00a801300ee004441689ad0b1a44b449f89850cbe3eac314816b1281434686b90d0a25b005400980110b1a162c896514387e245061e383a6a27f24fc2c9897ca27b0b8c18850fd81da044487e4e2d87ba38b289dc37518f931a64438c68982b1eec60a51398bb2331a89bc1870306331a89ac5ff0b9544ce00a801300221acc4ad87d9131944c63dd867110cd44be1008f2ca25b26d4343893ea25719f45ed512986060bc2893c6631a0544963f280a6a2470edc425512184720fcc1b0511f8ed60eaa88ece311609446e4589119960a445e1ef8e3110d1445614b8770a22716d42e889b4a2231b0c424510f904e443636385a8a2173d1c10391098b460ce2361c8270d861692883c3390d9616b2882c57703a21ac2881c78f132143fe017803321fd440639582070d9d43fe187827ea1fb33744be50fb8fae1f5405350f98c5224fa87bc20712c62574012904521ce2dca87ac6b50d6e2caa879c5910b1e2c8a878c6611aae2682877c0150026004439e875712a635fc4a150ed8f222642875c7b50ff93f6e018802f1fb543868708022a1d3191c4c250e78d6a439635b8b24a1c71d0c4c650e1a14a254a86fc58b21bb176c66c50db8f221dba86cc035005e01dc7abc4e71eae13aa86bc7e1132143567478990a1a71d0c25450d1814e1f7c4c850cf87e2222c43d50cd8ef6008a865c46708c22c92864c5d5218f162c66c50c5806200bc0ec810d0285430e3ec8990a1831e6c3cc807ea17f089c35c834f01fa227a85ec48b091a2c1a85dc6331e2542e62c585db207142de22784aea16b0ea415c83aea167208c19a50b188020e9a857ca050032005c4d450ad8c5218bc0cd852500fd2c8e1008b22a1570ef43c3884aa1531adc18b8826a14b1acc38787b5214a1bc2853c03f215142963da88670a8e429c01f8869214a06cc38786b30ef641543fd88bb114e24b449086cd0a8e10f428a848f0cda15d2854c8b12139429e3da870f0d661dec3fd84b30d99429616a8dc6a147209c1a6834b0d7203bc0798b08a1431a3c3f18880a13f06f408d509d8a8e426e0d98b04a1330d3416a834ea12f08f41c1827aa12b035c18c8336a1271d4c02984e6a123006400d8042a11f19ec5fb4f4986e63d22846c7c70e05422e10384651fdd31862f88c60a11302c405584c313ed421e2c68614a10b0c3440d5083876e0c546a0902310d6193c32888b10736414c5f381ad160942063918a4aa0ff0794105507d816202bc83b90798e4e41e283dc0e3025d3f461db8d411096193c3288eef116e251c7e850798ef6201283bc82b140d0af615e8310a0eb147c75ac8b71d6941ce2238b2aa0e317644ce506f8e62097278ac37d1e2941b635c8826a0d713242278474a0d3413c58248c5918a1a02833c4530aaa12a2832c8210de1418e1c58a34a0c3219c3da8ad6a0bf20a4575505d81ba0e5282dc0d50b5141663fb8256a0af00e401e89cb040e096a82ac0b1015e200a829c3db205d41467908207140d413e1ca8826a09b00fc01d85bca09722a402750498aea411e0358932a08b119c3be8f46a0870ec42195041862a40ea81fc463207b18ec2d2503b81c633a281cc0e30b5140de2ee8487206b1bc4819c8210b6d40c62fb8938a05f1ef4434502da04640a4457902b8c961e0442450298c9a0eec4264f638ae617dc78c8ef70d5e19347b1502785ee2012812cdbb1dee22ba811c3b920431e0c425501f8f6621a280ec2b11095406e12e825b05520bea80cc9510f85405e093825c9eef17ac18d834d1db2164405e80c31eee169a80ac5ff1e05404635d82210de54036228852308e93df60308fcb1ef9402e2c686109efb018457988291ef93fee45688b29efb018452b8a1f13c6267c5648af106e63fec7be8ad4a00f1a9c0d386b09ff701844168af29fb315c428e87fa9f9b16342d2447f88fe3ba27e1c0bd02050e4e3598ade82270b3412e40618726018444981129ee70edc18a8f3e83d707ac142411382262b0c08980610726223c56383b710961dec7df4cf98b1633e2089cfab02253cfe1b88c7c9dd316542db4ea181623a8276bc8b7040e3ad64a3878897730edc6a08e351096192c3c388ae8227018476b8061072620a4089499d8b1616da089c89315d6266c50d89df0226198433986710cda2aa45dc8a3b1e7e180453685c906ce2c5c3de87b51dde3d845828add1d423cdc712849f0d6217a454b411391262bac4cd8a1b13be21ac740886707a60f741ed8a6d1dd21ecc3dd87b5116a2b7446f8113152e17a47b98a3b1de23ad45544113943a26743a187010e06126424e8243048a26b47ae811306b93eee48e848e9a4f04443008d269f5b3cb44134fa9888e124275ac5730d5e3ad40e94f9b9ec2)))) (q (q (q (ReplayFast.packedGroup 6 0x256c78887b30f7e1ed43b88b05132a0a043a589790bde444c35d86b9113603747bd83390c9e194410188b0a227257401288271e5a07ec0f64f1181da0054009801110ce1bdc330847d222515a60198971121a268465080150026004416d8943120a262401a8b2d135a24bc372831306d645244b1895d004a1cd439c802312f240842f78f1110d2219c1e983df223a191c3278651214e15a44588847160a0cdc29f85a309794476810896312ba0054009802500222124426878112b60ec41df83a9074e22c414b8b050a6e19ec053816b127d3c466508015002601dc00887b312b61dbc3b88297048e1c2c2aa8507014e12a41f7868902d60ea431483b1183b18c4426492f86260dac3bc88491096191c3278651077a15a488189948ad3258c01288b1125e452460e87fb0ad214fc2ba4c1d92c6257488e4b2d802a004c00889431e2224161c88c1d120a2404103872b06d60c4c19c833503060f0415582b304be3d1c23288a901c6013a482c2070e560dac189895d004a0ce419a8905165a4402482c18312c6257401282b30782241445b851d0da22cb635b86b5165945261f0834d036221aa8a2c7851e8e442e28d8848983b081c3958c1d221544fe05f8158a2170dac1898849067226142f58f2f0d8530761b5820706261cac19a884722150b6e16d90e9183944763dd911ca0430ef4810511b87c203cc1a645698e5e258c4ae802510ce21a43fd81b307be15a42b78b2e983b0b6c48689a112e226148a280150026004460e85f50bf2255c4b48759227d30768a2836b0626258c4ae8025109a212471a8e2f1ede0ef43bc8c1d13121e1488d51458626258c4ae8035002a004c01280110066008c6958989228a25e4397884d10920efc1de87790f021b9445788b30e76254c3da85ef1bca3dec78e906d113d451600a80130022008c6958989006a00cc3a98d2d0dc943b68818c1d806a00cc3a686e485b709444b8836b062632841c8890d134200540098011135a0f1c60e8955228a265444885f301c643b4318898518fa169c2d683391c5e3dbc15782db120224b41e0806702fe1ac409984bb0aed43b68768860a28b0e448a28984a28f199c435861507a6053c1d451458bf20dac1898963004a038c63e8339055e44cc8a286490c8a44b28a2ce2f055e3dbc16d88a9120245140e883c0a28b1ac4099857300a10b6e4b1895d004a3c7445d81e103c60f7c7078e3105b544ce07185f312c6009467d85a9030e146c896c3c1114a240a7d6c6c7104d3c464168988983b00540098011070e44b4011890d1342261465083c712e20dac189883112c601d40398031005e00940198fad028605240e581d90ba63074179841906060ea41d3829d014e20b40b885370a062624391913304f63c444a9875d0d661ed46e386f10bfe25f4336848b16b2336a788c7470fb625e4788876ea2670bcc01a802f002a004c0088269049e1f6c3b78779100a158c2b98957093a139260ec015002600448968023130a32841e3897100ea01cc0178077006609d413f821d06960f4c1d483a702e20b9414e80a7049e140c3a387db0dfa25e42c48c1d0ac144b665083c7005e004c019830f21fe313413a874107da093a626c89118993eb61c3898519420f1c4b8836b062601d40398035005e00540098011006603b41a6834f07a608741d483a704ea06f416e830f024205c414e80a700461a1428186250c6217ac7d681cb027a1ac42b1857312ae126c2714fad878e21542194ca192e224344d08015002600444ba8ca1225a269c7d6836b2266261289fc38721fd44ce1ec896312ba00945f08e2d10d22f9c7bb4fad802a004c00889a7135a2684416898901c60dbc1ec831b12c6257401283391d0221a45f3834d069607840d88e3101de2c141ca8faca25b0044009801521af328486ac8291359434623290b89d3b193c4244ca192ea3eac4c2490d921a328474e83f107f20fec053801321a93a760088013002a4344650890d130a3a74346868b014e435c4ad8297075e188c3bb50d78022004c00a913f13593a764c28011002600544d680731d3a37fc89f8ced075143464868ca1110e004c43c83f107f20fec86a80a6a18700c40178411081a050a650c90d19413f263378fc8a0e703fc2dd4ca18026004400a888110ee0fc44438975130a3eac4d6490d92e20054009801121a2430c86b89a707f6028c3d9896312ba009403b8313121a26d4348898510f6221c44689ad0046161465089910fb2254c6f290731bfe209c71a884d10921ae41de87811166227c2f58f7aa0e7005400980110c8e35044a0900182d640043174ca1806a00bc00a801300221c3438b872f131a32844ab490d92e24344861890c8c5705ac31590018eda0eba733c051025d24362d780150026004486b89a706d60c4c1fd819f00e600c40178077225a25a40ec890d10f6198434681c51cce050c1c38943200226b441689890cb644cc39582070d9e0cd43bc83b110c140060088015002626144b180251bfe36ec426884905664002486c1d90b5e0dac18983fb10c600c4017801500260044443888d10de261473389ad004624342dd85b701da03f40a181c9070e053c4a19073128205ac49f8dff0c2941ce4b1895d004a0edc6cc8827205a07ec839490d83b20dac189819f002a004c00886630cd624fc48680ed0392) (ReplayFast.packedGroup 6 0x164c33185baa1870b6c3008fda932326444c243258026004400a8365064a266416d90c313420fdc445835d22fe25541b8896d2336071443d517f85b60d941fb835b111643148cd8879224b004c892917ea1f70b6c86283f706ba222c03a8843027a21e421b90fb2279466e16d836507ee0d6c445823910f621e48ccc55f014d438e23290d78c8e3332861d0c30026004400a832513320b6c1f590d6a187004c0088015064a266431589892186250c1b8820712d243544c2862b1312438c3238f9512f1430e16d832513320d943158989002a004c0088dc52186254c8cc8023214a43528ccc36521fd45ce28187cb0edd452e017803304f60874315898905b6005400980110046371c8b950c38c56262400a801100260c9c4a987570eb6008c4bc90979b124352193c2db005e00cc3a29096864b26141ba896921860d940098011002a0dcc4b6862b13120b6c4b1895d004a26446e2914b12a6208c4128319062e0c94193871116e21b442d3851f08c2191c324889f135a22cc626877f0045264616d90c500e60054009801107a60fdc1f583f3134205bc053886b17c2199c4da893f17a626428cac3f71b89430e1ba896906ca0054009801106e625b484189ad078e25d418a914b05b600bc019840f21860d6413a514b8c56262416d8015002600446e2835d12a60444359897d21d3162c413508387623f46323884c9e23162c2de462b802a004c008882b134e45f484180150026004441689ad00e643a4051862b127e05c431e8d4122962132315c0150026004441689ad1e22004c0088015105a26b47e8802321d226448ca83bf0a064084315821d12c6257401a802500661de43c088470dca1dbc4598f7b0e1a1ecc37d89530de6465e35c86bb113d4656281884d109618c43bc91898c4a460e2af876ea1d343a48c15187a13a219a8c1c013002a00443159083105a26b416d8d41109a25041d8918707520b940538e0102d6462287cc7df0d162202874c0110026005441690e9135918ae84180150026004441589a705b60d8c1ad80ed21f200440098015105a26b431589a121060b6c1ad836506c603b441589a71fa2008c4b180250222255407185f3204204b48c186510c8e193c458919391b607548c8c1a5034e21aa8c1c0150026004441589a7105a26b47e8802321060b6c1ad83650be6038c4b1895d004a169c4268849104a0efc3c08c6d06723ca44a1462ba1060b6c1b180150026004441589a7105a26b48c1811112aa038c2f99169127e1a1c8418881002a004c008882d135a01cc03b89850cbe3eac4a0862b12b5460e00a8013002220ac4d3908305b60d6c1b180ed21f325f42ec8cdb0cc2460c00a8013002220ac4d385d9105a26b416d810d037a25540718c8d22d218c487c514d8dfe1742841c3d3002a004c008882d135a3f4401182db12c6257401283f707d626848418974a2071004876c881101221ea7e8c0150026004441589a7229a25f4881858b105a26b416d90ed1fa226143238f1312d20df41ae835b21fa0924330866d10fe26827e8c01500260044876894323221fcc41689ad05b6258c01283eb1fa225d28a6d14d2323005400980111056269c1b990ed12d945368a68984a313255449f80e322d1453600a8013002243b44a19189105a26b416d803500663eac71a8647128221247bd87790dca1d2c4bc914d12d2463e1be918d8222301a8a6c0110026005441689ad0c8e038c78985ad104a163c231914d0671462e2008880a31300540098011105645f44d35103806a00cc39a91030dc9461e0088013002a20b44d683b1076e0e9c4a0518586c6460e1be811ca3030bac124517f85da09228bec5eb130945ee18c8826a2f309241b15177911a45d61fb8878a2e70fdc4d05171863e45be2c88826a2db14ec2bc4b9f88ca2e7c645462b8fbe1f8431580a6a2d718f442651698b1a18f42d351678f6a1bda8b2c57310051c2611d8708a2c70374065514b8762452a8b0cbe71db1457e14b83aea2bb171c271515b9166239c10551598a8e1bc2892c7e32249455e1728770a2ab23ac1185153852e1dda8a8c55d0b912cf614b8b3ca29f20b44d6514d92c625740128fd584063f528a5c3a91281447635a889e9f6b21ac5f388c49943038c09949718cc63992486c5f11b010b6e00a801300220b6c4cc90d5121a262416d882b133124360098011002a0b6c4cc890d134225c465089690716438c4bc8fb512da2dd48894fb588ca0c4c4b1895d004a0d9c103872d16e633a47a386b70d6a039406e8fb4a1c70e2c00a80130022180c7de802321b242948714fbd91263ef2650c9710026004400a82db133224344d08ca1131a44745968942a23b0054009801107121d1487f911380461dec788d0e9109132868528995165a25b41c48b758eae43fa596c0e3040e2dd2497cf2d1609241612387028ad3091c38542db994225c403a8035002a004c008803305b6250c4828989165a26b42b4870d0e621ccc38f86e5132a255c4c687790f1e24bc3e987d1053a029c1f78e09109524be01980350dca1e3c650890d00e60054009807700221c043818175093a091c28480a107da0b9434d83af0cbe18940b8456992e224344d08ca1002a004c00882db128624144c48b2d135a0dac189896312ba00d40128033229224bc372856912a6089c1a7834b07be)) (q (ReplayFast.packedGroup 6 0xc4c4134fad88fa28143238a1d0c8a19242c585d9190a269405c80b3015225848ab85a913f2115c21e84e50e1a44942ec8c850b1616a450286450c9202a44b0831906720cdc157806b12323eb42345157998e162c2d48465141228143239133905a2872892d1250762218441687791412265459189ed16e21d1c5065125934a02a44b08337067a0c5c5918ed0a227066c0c783aaa1ff19dc43350fd831a05ba87dc7b30e1543c615b829aa1b3004486c50e1832a0772691c36b1a45426e29e909aa1b31ecc3da89e112a543161cf90c383ce08c27edc66d0d4d2c8e23384611645378e3e3870493432e2c24584f10899266635989a1133234bc6f14e398b7a151c2dd499996e227044cc4de39dfa2c1412b82ad116134be1128f930de52dd607a85bb034e04b24d0c205133307f459249958b1616a410382db08c20ce419e8823063244dc367889f056622ca4c2c0e306ea0cf40fb8de292d30dec1f58dc4864b0044022804306260c544d88d9512810b6e10083170671009607186fa802b04641ae40138eae210a008c0150026004416d89a722fa009216dc025130a0b6c00a8013002217b42ea8969136a0e14861402585b60094192837d12d126463ee911493131f6443c497d910a21e24bcc6470d6125d63e3876e92db06f408e462b8e823012192c62b1312009419282db002a004c00880e306fe0dec4d389430e56081c19c833d1046209418a86cf0b4e0acc42391328df71cb45ba40a78d12172a03bc4ab0ba101ce0768362806b38e4271403381ea19e466d4031876245aa017c11906c5009616d801500260044018802513420fdc1ae835b006601cc4d386fb005e21e443d81c5224900be10e82db07ee18ac4c48035005e00540098077002222340538953049236c4052847d12d9029e86c898505b600d40178077048a029c44086ff0fc625b62c284e4814f03b400a8013002207142e28975014d1bee16d802513420fdc00a8013002200c4019807306ba03b41ad862b12da22343af8985048a1bec44081c5014e42844bac68b12fa45fc49f496d85b600944d083f7002600c4019807306b625d44ca873f12d925d616d83f706b618ac3f9875f0df621e2039c01305b60fdc1ad888b00e61d0c4b6c24905da21e2039c88b05b60fdc1ae801121f6210c2fe91a080670b6c01289a107ee0d740188011006626644458e031bbe4682019c0150022004c16d802513420fdc6e28953006201cc011835b00660d72039c75921fd00ce31589890e224692012c62b131201cc01880150026004401280330eb21d1c8704963a14a008a012c0730c56262400a801300220094889495d8c8e2122012c01500260044012894280eb455c12440258fe601cc018832505b60054009801100ea25041f58c0706b603b410e895d134e261431589890e56258c0128207228a42ac71a8257116e23e417d82cf059a21a24aecfbd0bfa469c4c243278c8e338a03ac0730c56262419289d080e70c943158989002a004c00889ad12ba2684039832712aa01d44ba8315006640ec4a140338c56262416d802f002a004c008803304f643fc11e821d12da008a03ac01500260044315898912ba268419382db00ea0fac4b283c7074e0d6c172821d1ba210cc21788910622008c11e896d9b8e254a039c95d1342004c008801500620c9416d8327130a25b403983d307d625d47be87590e8e008c5d1895280e701cc0ee895d002a0044009895505b60d6c4c8897912e9264603a83c7074e10cc21782e5112209a41884979862a3df463e82691a5d25b64ae89a105b60fd41ae80ed0232469a4aec2db07ee355c4ae81c506b90c9e16d90c5064e257616d83f71aae221c1ad887905da4662193c98505b626844c8835d01da04448d340318c56262416d8031005e0054009801112f225b43868327134e11947ed897d199a2614302895d0c8e25a44d6814901da43f47c790f0a29705bc31450f385361dc27edc97912da1c3400a801300220c9c4d382db22963f6c4aa898512bb18ac4c4846512c6257401280e3173e16b42d4851f0c9220848798b72a2970c9c16d914b06ba46a6088860aa2af0bb48ab514b9322182a87bc63d0b4943be219842f1026225284bc59323510c9e4b68979064a004c0088015064e250c315898908ca1c3400a8013002243bc5ba8f470046039406e877f21ed2dd61038ce910462dca4b6c97912da26644c2862b131211940088013002a20a44d6832712860c9432385a50c5626240098011002a20942c5903b136a430c4b4498d8c8e34aa193c62b131200540098011064e2dd44a99097004525b64bc862b13120b6c0178015002600440198729131a25b413d8239047a43fc10e89530046371c6d886b32296268424386f306ba26d43d98119014e1a3c440498d92f246b4192862b13121ca4232862b1312081c00a801300223d1c7f78779131a256c3e38f3b0e0611f410e84bd04ae158c1798818a35b00540098011235a008a8d8c45b0d6a1b428d7c317165546b631589890e5211947a3862b131211943bf820716e620842d480dd01ca43da8d5c56309c930e60768c38a35319dc2dd51a79f1e25f28d2c62b13121acc16d8011043a08e43798dc70f6626844408661038a43f4053868f1ced468e3238db2a34339dc43d519f904a3c4a8cec67710d5466e442887aa2ff) (ReplayFast.packedGroup 6 0x1bc49d816d053548e622984aaa46f0784367523581a218a2919c829143948c63de8802a45f26940548c32a45b00740b7522b90d606bc2dd5229a436408459752278ca22132912c64f08c61692911c0b5016601b40a6814b019a03a2910cd590e15354e05a80b30bb2354c66385bd01aa03b40a2521f8c22212427692169a2f02e405b87cf1a2d48768888468a4371ef490cc3df10d13ee62a58fb8a42f1de43b752158ef6356a654c8210d6a1adc65485a8a42711943948c8b173e212c42486d30d6a1adc32782af1951484631e8cfaa41f14f42a587faa41b1414312520b81c62e7a8fac7bd16093d2e0288132888f162c2db85bb134a02a44b086b3088e219c43587bd0f7606bc582839523ea03c47a54afd8e762bf2904c70b0e0209ac3b34c7d8e522dca5c7c37518fa038c5c75207839e1aaa902c22d01c1480e0c38336a4030d8c135835ca3ff103443c51fb82da0eb28fcc77b142947de4b080a9116626948f98221113d38fe1df8e3f067947ce4d280a912c222cc457889f118e0c5c8f1c28703d942de0be9047a08e15da7c4c6610cc647ca6adc63d109134e60b6862c9a5302e405b8d38992702dc05a8c9299fb10dc1f883d099e30c4c18a8d2913e133a66fb824697b7177c2d780b50166025c04a80990b16191c2d380d5028a03b409085bb22fe034433091f69183176478845bf88fa3cea07ac5d90b7e27e407a91f908fd03d667480ed016a02cc67891f9216e33a40768d5b141a478c39d89ed17b61afc4d2896101ea33bc44f88c10b2e03144134cef862e3e2207acce901da356c50690b723c61cec4f680f517b702d40598cee81eb16fc4fc8d5b141a42dc8f18735142a2f6c8fd873b13da1c3467489a5015233f407a804b117e1ef417a886d05aa097267ec9f101da02d40598cfd13d147ee6ad8a0d216e478c39a8a150e7627b467480ed0b7e27e44d280b5016602a44b080f701fe03f44f4814501aa47ec8fc847f17b647f458351fb86da47ea8fec3df0f7a21b28fdc31d1f11478e67485bf13f2478c50451f5934a2584827c0fd068a413a8f1c0ed08ca40d285bcd5b141a47e443387b323f2162c6fa85b6a06b02d4059858b19e216a27e4c14d02960334090497792ee2842674d1f919b91bf61b98ce88b7f356c50689a5017202cc4b084b11f9228248fc90350e1a1d1c39f89ed142a1bf42df85bb10ce11f441085970b2a1eec271849108ae247436881fd11351bf66ad8a0d1f9240d43a389ed016a02cc07686fd19df0d941bb8cee8dfb03b4506873f142a1d1c4f6870d23f2282405c80b50166478c4f481450dfa27c407f80fd216e115c67c84e2a16f035485b85a88dfb02cc05a814501aa1d1c4f6870d01721bf42718457040e47c28f1c0ed141a1cfc50a874713da1c348fc8a09096202e4059807101ee03d407889f10dfa138c22b90b708f216dc21d8a0d134a02a44b0886710d61ecc3dd870b043a478a37ec6fd17be0d8a85bc9a501522584410859510ce1b443de87bb03fa2c1a81acfc9017202cc03884e909d6113c23c4fc99ab6283405c80b30e7213a423e858b23f216da6adc5af017202cc85b91f90bb23f246ad89f90b1616dc23e84e90e9630d450a4d5b934a02e405b80a912c2121c64385bf206a20842cb85950f661ed43df886b0dea285450881af0f1e3bf46ad88189f93176450491f50c6222645028fc9143942de37380b901660264386871d216e27e28fcc66d140947d6502866d140a177c2d788630132025434d91f4a3ef18a450051f5812e025404c858b0b6e354c22b88e30b4a18cc8f9c62514013f2633689a5015225846dd8849197a3edc5f087870f0a1f047e48b2ea3e31b444118338a16f13a485b84eaa3df12bc229876ea3db024c476822ea3d71e6423791e98ede157422a51e7861e205a8d9c73b236547961e78b1ca3c7124448e89211136229c0fe82cd04ad47862f78cd0a3030d7c8c0835ca3bf0a643ba51dd85b219b47c7858b035e16dc2a48c7892a3229c4a851db8cda219c2db854909212cde3b482c3166e1eb28ecc4030fc222028ebc297074e0bbc3b8502f859a40ba8eac849109a1e041dd88aea3a70f140b2819c8bcb179464351d18d1205a43144f0f8a66066c03f45998b323c3a8e7c18902e147361908826a397199c2f58ddd0b4a119c232908710d63dbc35381ab05b22c7a8e4c741238f08ec38151c5876e0ef41f188ef115d470e77b86a70d56159c0bf8b2ea3831a448dfc3fb10f546f644391bb8fca46e61fc8878a36f27c400c8017003626c28dac891061e207a8d9c7410f612e7e2f78b9ea35b00b401586d2a34f45c418e889ea34b147475a51a18d8a42ca620c3d9162e0d2c3d98c40a33327a400c801b002e25528bec313181d33ae2b886451fb510361d883d3016e02cc1e3840d07ee27d44f88d9f1b320d2c0fb8207043a09d44f64c8199d63202774c43d1dd142b63ec870080230044856509180224242860c01121813e460088f909ebb00447ae4f9980223e62752c0111d490276008809c9cf7004473d4e9180223a4204dc0110135010e0088042813f004404f404580220112744c0111d11011e008804693c300444f047a580221e923d6c0110f59390e0088e4297df00445f74bab80222eaa59fc011167d01fe008807e963b004458e4b3b80222cea8abc58b224b))) (q (q (ReplayFast.packedGroup 6 0x16f624f89fd0b1616f2223c44701be288410e80f71771111e06f8a2106d208745028447104a23b450c85f9244216f623e849f0b7a27f2223c21d088d2ee64fe849f2441111e1a683d3088d23b606f88ed1441111e06f8a21088e2864476c7431ab21c0a223c0df144228142fc8a110fb22204385866108fa127c6de89fc81bf40ec50c80df0e1a1c4469f924d141a27c44f48c910626342406f924d13d234fc4f8903b14321c8c50a872913f21c44506872b13da1c3405b80b303ee32fc13c821d194e03dc4fe8d5d17f9037e81d8a19088e27a41ba88ed13da081c06f891f904a342206fc0df141a23b44f682072076286450289a5015225845dc8a1d1c6a42ac8a290a91166326441183192202227c3bd91b1142a247c4fc4c9992c202a481d8a19140a111c4f48375177228748558e3511da27b48a288b32152081c4d28339104e035c88e4bb9a076286447689ed040e111c4f483751a1240ec50c8a0510c623b47be89f5078e27b4103844713d2269405b80b5015225844118cf106320c5c88086d1086a14744488a1508c23c4c3bf8b2b0c9222ba06fd03b1432281443188ed1efa27d44f68207088e27a41ba86bf134a02a44b086b31a3634bc3bc80df1772287444c83c710c2224450a8f130f6a35e43bf8f37230e21a25dcc0df11da27b468d8207207628647f7851d0d66111c4f48a050bf2269405489611c6a42ac85290a9104e22bc0358319165624cc21e91b10de21efc7868577039e19cc35740df91da27b468d8207207628647f7851d088e27a41ba86b31a5e218c7be882508820cd419c82b301be035c8fb48ed940a1afc4d280a912c223b41c88e2d1a0232dc64c89f11aa228745dc91dd117535461bd86e7016e02d46a8886b10ce0f4c3da8437112228526a8c899140a02dc0598097012a01bc03680990cc219b433389fd140218a4312816f003a045c10c85cb0ba209fc2689238993340ec50c88ed062a32dc3598827140a340422389e906ea326c71689a501520f647408b17069a2fa43338e3119322c1422088d311e21b440d48fe5073d32de502903b143223b4680844713d20dd464d8e2d062a09444d280a9141a32dc4f883d91d022c5c1a68be90cce38c458288bf11a623ac0d490c4996f281481d8a1911da34047168315088e27a41ba86bf134a02dc05980a900de25841bd8c73196e1d1c3a081f7043227e450a83392362077c82980d7160d340650280b7016619c45fb8e8110ce28344f887bb18e61d0450a48eda076286422389e9140a17e405b80b5015225844fa8d01143a38d485588ed011e02443388be717e23dbc5fb886707a6192c50687b30a921eec45b8a15121e1d041f18d771b7a212c4fe83b117fa10bc38189f9043a3ffc0938ca691db40ec50c8a05088e27a42fc83751a0228748558e3504a2269405489611aa244643c2806b116e22c449988ed1c0e27c41bd83eb19ea37141d88a0d2342477458281cf0ce61abc43585771fe612ec25c86d10dea080411751dd8f8221a416a92489c0f0dd44d280a91c0d44665028e3506ea26940548961109621241d8864b19ea22c44f88e078626446c88c4d51a07628645028375143a42ac71a8863134a02dc05a80a912c21fcc3bd8d2b112a212c32583b1116233d421a89f119e2446c90d8b049a03094481d8a19088e27a41ba80b7016a0f1c67a89f11a02354421a8891142a038c7034f2f8ad61eec3fd4e07862640ec50c844713d20dd419c820905b6446c50285f9134a02a44b08f8111ee381c07082f90ad61eec4014e07862647f43de8e0f0ffa200c34f91069aa30c4c81d8a1906ea446c35f8899140a269405b80b3015225841e984170696218410e87791a12038c0fb820904022e7c13c89f90eb21d1c50a8a0d182a4812680c3c719ea27c418980b7016a02cc21783d30696087413a81f71a1133d605b80b506f60fac2174447a49e111c4fe91dd024640ec50c8a05134a02a44b08cf513e20dac7178d01070e27b4103833901ca03747978827072a232446d810303a642645f88b049a0340ec50c836b249e111c4fe91dd016e02d40598d5103ee081c4f68275043a0d2c1a783d301da10bc703814299eb111c4fe903b140a218c35f80b7016a02cc037806d06fa340408881430bfe301c06a80e913f227d400e84651efa08641ae85ad196e09fc1e986470eba21a450e889119e9477667883131de627c2223d03b14322814336858b19ba2f844338bdd088e0d140d782d9062a48ba223c58b140a19b44d280a917c2219c41386b3088e47726a8c313016e02d40598d2306720ec406a842f1aa2050a927d03b249e2862926d03b14321afc037870d0e5627b41c3924d197d34fe81d8a19016e02cc386872b0e2234fa81dca05207628344148a1d248a257281dd23324ae429450a889324b20d941bf8389071627c44f689e9062640ea92cc0b7016a358c21b5257817202dc3d987b5142a224c40d881d0ef21d5463d89f8a4ab263450e52538cda2672925ca05012e025404c86610cce28049258628a4a3147c28c86b0a49f17ac5024fdf8ce23f7a926d23f0431492e282923aa4931acc37952478c661aaa922c77b142a1cf46bb4f8f8baa3e3a921c77f115d4906359871516c148fe05b80b304fe07bc13e523d84fe09f40f78218a4770254036923b003a0a640b7523b812e) (ReplayFast.packedGroup 6 0x69c4fa8d29144222543388e35109a22c41d88b05086a1ef46b14d29940a191c41883f111021f643b28ced1a2f02dc05a8cf5085e0e1c6be8e1e9a17281489889a5015225846dd86af10ce22c48c891f49a0316f467eca1d19e7037c6b04cf1817202cc2ff84ea99cb221c1e38c929993037c50480b701661cec6394cb781c60da419b4c9d87a210ba64cc67117ed2f9615782ab04ad096e3ec8a2081bf2f9450e80df1932096c4f4838b2445326606f825b13d228142e986010c0627f487189f897cb20a406f440d812e01bc1ae835f10e2100420641378bbe45fa06fc0df144204dc4438be4990b22a4027825c97e72fcc271448989121bc25f2ca05143a26345f24c818762111a5f2ca1501be2884446813697730a643b844478c8e214209bca1901be288409b870d0e4632045dc4137943204dc2234899847a04441af444781be28846428a1d04b627a444c8387088e27b244cc0b7016a01bc0368cfd0871111e64c80df14422744223884a826f286406f8a210d7e2694054896111322f9450a8c9d13f2321409b89ed040e411465b89f10626348c19c83b101ba03944308c930ef227d436986cf076611848724cb784b627a406f8a2106fa31fa09bc25b13d20e1c09b4ca9915e3c74413413781be288464286bf113232a409b8cb6997f08d41ad413781be288406a825b13d2281491185eb0bfe04dc4fe835f198e087411e8a0d1f5a36c265bc0d5012e02dc059806d13e20c4c19c81f704fe09d43a3824f195f00740744ca98132025c04a8a050d7e226412d89e9016a02cc6fe814d01da174c2ff89fd19b645fc3308a01195248d40904ca981be31fc5104c9d943228142fa8be5142a15cc35f889904b6037c51089a5015225842328c85098632743bc877f10c20ec48d08b73040e080402688a911563c74653cf370b493276232825b134a25846458f47173e1adc35a804d01ba38425dccbb91429326606f8a210ef634a450a4c918c460ea2631c7c9111a2c1e1f8887884b7096c50a80df144233cc5834be581be33cc5104b07960e28725dcc0df14421afc05c80b7103a1f246314b0784b6285406f8a210b7a223469445bd92ba281212dca0504b64952223c9f50762324a12dcce501be28846cb84470f66096c3bc85bc84b7096c506870f140a49243598c8b0ff61ff42b582cb160d16f650285f901be288435f88990b7a0ec444388608b7b038c5c786cb0679111e502825b141a17e435989a50152258407182db088e27e46458465121a1df43bf8cae888f281412d8a0d0bf2038c16d84471062037c510870f0d66048c4d280b9016602a404b809512c2026425885bd1a362dc4366820908ae3e0427188871156182443b80510d0e04cc50081d10c663e0a2dec0df14421afc44c8779110e47fc4304447940a096c50685f901be288435f88990e1e1acc04c807108fa1bd437882d70f6e284422385bd0962125c58387790ee2329c3b74b0784b6283450285f901c60b6c4d280a912c2346c5b882091f02038445581cf1e9516f650686b3013227e491c92171915111e4fe858b08fa281404b8095013227f425785b708a63e22150ce210b49096e12d89f9054216f450c8d0b13fa111c4f68cc91be627c24a5c0f71949111e06f8a210b7a28642238a1519220dc410387271a12208c36745bd81be288450887d901c628142f6825b13f20a8409186bf10620dd42de870d0e8e1cfc4f68a15040e41148f8833d1a12095c23082ab1046209418a831905ea169c32491f28b7b02e405980710e022ff424c860908f213aa22dc09700de026403887d90ee21dbc381870108a608dc76d84a91276141c0b68be484b7096c50c845b01be288444589891421116e12d8a1908b627b406f8a211a8627c41b483f1208227d222dc6bf016e02cc0378745071248fc10c827e881b3b6c3b8425b940a096c50a857308b60a8406f8a210b7a365c443840d0ff61ecc43c83d307ee0fc44f88be913e9103606f8a210d7e1b9c4a588871b2e1de44308a11081a26222deca1d04b628543bd921284b7096c06f888d1441096e06f8a21088e28643e7845b140a17dc15080b9016e207440d87410ef227b41bb804b04b6081464584651ea632a222dc0df14421ca43928a19142a111e4448d168543037c510821d088e27e4150870d0e4a327438142a18b7a27c41b48a05088e27e42fb821d17721c2c381847d19321d0439e89ed1432087c111804b098212fc2b3856d08b62c1c1508130960f2694054896101e603bc58342a1940a17dc02580df134a02a44b081cf03a22c1404988b11136243c10280ef063e3a6c097834d05560a8405f839d07cd329e2838687247618a264cc44713f228142fb8a150ae608745dc8fa70e15254635b92368f8b25443e24c91a48a48ca5dcc0df1ab228822dec0df1442356422389f90b7a286466489ed00961cb450285f7043a1c2c381847d0e7a364450a45bd9772087406f8a2107ee0d6c10382510b7a111c4fc87291062048c82089f519220ec421083c721662f1450e91f90d9d324606f8a2107ee0d8c35f86e712960254036809900e2324c85883a91af622340b8811d0ece1a1c31287031a9e352a5dcc9ed043a037c51088ed87ee31b22dec36506ee46544f64447843a111c4f88a0501be28844768a190bf22ee42de80ed17252ee606f92211441)) (q (ReplayFast.packedGroup 6 0x34f2037c5bd0ef22814323807113f2037c50480b9016601bc04c81f70dc608544e284e5004228443b887b3012a27a467889fd095e32f412d4095940a467c684406d8132025c03889f901be28243a58739142a28340368a210fde1ed48998a050b7a32f43bc8a11181a24e4433406d8256037c504807113f20dcc39c8a0d140a094441889a5016e02d405980a912c201b44f8838f044e0c4c1a7834b01da0f4c0d78095143a221c672843513ea0ec477783d51a460cdc0fd80d5017a05142e985ff13fa03947bf858b217a19ac2db409581be282403889f90e9628541b98739141a2814095806d13e20c4c113834f069606bc431870d134a02a44b085bd0f0626143c08c3120222d8437b86b91c6a01ac45988b1124242fc484848f01220f9a036c0df141201c44fc874b142a025c04a8739140a0944054806d12c20fdc1be89e919e628742de87831c6a26143c08a1113ea22cc50c842118060e9c14c824906c635ec08e893b02e2125c23689cc943328142fc80df141201c44fc83730e72283438689a512c2324c43c83b10f664254808889f0d721bc421e8b8e930b3eac502412b81be282403889f90e72094405b80b5012e01bc036812b0492261450c89f118fe327250cc98501be282403889f90e9628541b98739141a1c344d280b7016a02cc054806f00da25841138313069e0d2c07683d3035e10bc21b83b1110e0cdc19a8a1d07a2035405e820303f616f41c881430f0230c44f48b611c561ae4592498581be282403889f90e96285439c8a0d04a220c45108f7d0f6a27d46b180b7016a10bc6fc84368257007401081df130a28144f485f901be282403889f90e9628541b98739141a1c344d280a912c2038c50c85af17b604ac21e8c8d00d23f647c087b71f753236071807101be28144d280a912c211a448989191e3a2cac78983190c920ce4101806a82570dcc06f8a0900e227e43a58a150e72283450285f90e1a33cc50e86470256419467d4bdb940a269405489610b5216b441286450c923ca419c4a19940a27a42fc8099012a20c403889f9017202cc4fe84af0c12047468a9034930b007404a807113f2281405b80b5016601b40749223028617fc076812113fa3e3c51083f718fe10bc8418a1c825716f43c18a050c8e269405489610f6e1ee43fa86a70d62069c0e8812a88b70f645f4407181be2824415807085eb213435582b32322470a129c66701eb18dc353407199fa286405c80b70b7a1de422d8071142a223469b40718b7a1de407a84b100e2284412987b3160611ca129ca051a5216f4508872f0f061e045028573100638d43978a050ae617d407a8457097a151c23e84c3134a02a404b809512c2026445b88af116223a447c88ab05ea22ec84e82f90cd219bc0d883731ea2094c50089fd06a227a44f8811117350bd623e872f01be282417a82cb13da01341ba8985141a1cec856498581be26944b084810de6208c35d820b1656035e06b833888b7281450c85bd0bea26940548961144238d422d8a150ae61e043c1872f2262342c4578673117625de817923088b7288422d85bd0ef203d406f8a09017202dc36c881888b7281407a84b1012e025404c80710f6632f44338ddd181a19845008625081b114423940f581be28244158a1901ea1cbc38e8a1512ee283207ac0f501be28244168a1d0b7a1de43728a050c8e20ac5ed89fd096202e405b8d4113ea103450a881f103222343d98a2110d20f4c4268867076219844c2440d81be28244168a1d10562864502864701ea16f43bc86e51a8227d45ed8c0d13fa12c43f98d251422198422d8c8d07e221ec2068985874e345c4e2440d81be28242de87790dca07dc1d88421130a348c4f489f102221032646c097013228843f789398ee2492c3b7445b940a037c504882b143220b450e85f50c8e34942b986b1034e16f450887830f021de45ed8c0d01ea12c44d280a912c224e422d8a210ce238d466488af13e2486c45d49398dce281406f8a09105628644168a1d0bea191c69285730d62069c2de8a110f061e0407a87790dca07dc5ed89a5015225844f689c506e61dc471f87b30fb201ac4018a2112420bd4338893913452f6e2d784b101be2824415860501be28244168a1d140a191c2c5882b143201c4036865f19f627a4911837d17b503d606f8a091a7e340406f8a09191a1cd450a8a0513fa20c425880df141220b450e86050c8e162c07a8a111a0633ec51087d90cc227a443b8881082e488a646cd0113fa28142ee84b1191a283264ec3f7193a347e200835a991b20c44fe80df141228144168a1d0c0a191c2c58c8d1aa627a2680c0df1412340450a87490e9a28644f683731a02285406f8a090e92286439a8a0d140a17d43a689ed0e1a269405489611a6a27c44168a1d0c8e3eac7bd89f507d63bcc4f48d1f01c6012c789847d026620842c786f50982073c2b38efc9a3f281450c85f5096227a430580e30096347a69ac0df141228543a48735141a1d344f6822706260d3c1a581af07a628146798a1d0c8e350c4468d349a87281450e85bd07a60cfc4d280b50152258451083df1c6a21341d882b321de268c091838e9a03037c5048d011a7f20ac50c4d298c8e3492680cd0119e6287450887830f0228142fa88310ae61fcc25889a5016e02d405489610c8e34143588d410cc2) (ReplayFast.packedGroup 6 0x1b47874c6980da31a2008c06d002142460369090a18301b48604fa180da3e827c8c06d1f213e660368f989d4b01b47524e9180da3a4200cc06d0031005e0368016803701b400d4ea980da3aa23d2c06d0f491eb603687ac9c8701b47214c6780da319a5f7c06d17dd2eae0368baa967f01b459f405580da015202bc06d00ad2d9e0368b6680ff01b403f4b1d80da2c7259dc06d167547de8fa8ad310522b428fac82d10562bba8f9c58f0b222c228f5c06d074e0ea4148816500fd472e388820916e20acc19a51c98e7e1f4424e8704a38b01b404a8017003600640238704a3871acc38886cca34f164c3318c869acb178c6b2519f858208628cac3811de13fa6036801b1fd1364e036868b0d1a364a8c3c87918820d8a08fc5c7023d45465308227157d4516336858b0bbe191c65e8e350d5633ec7b7886b23220b644f8513f80da2c743b851338b9217442ff811a9fd701b400d8fea992b01b41af8707192a1c0a890c559223b18bc5cd86252233063c6c34e45838e3912878c2ed048d439600f801d08f201f410c50e38bba321a862c7750ede0ba414d50bd80da006400b801b128142b6173829a8e43089c39086f480270e24449801282a31554229850681b70084280829c819722c444d80db02a2032a5c4c7471711427e08b8362a13b083c74b509b8fca220284acddd0c6616343da91ca9b0f06f46c350598e6a1c0a6a4c5ef0e523522822c16507594106036885d167e40ee1488770989f1d646275035838e06fc3144fff80a618227fec6190c2206b489f4faf8faa21da7d6c281058d3e9e2c58f289f13045404d4f838386034a7aec6471a593d4e77d881c9ea30f6c5fd4f4b871a3942794c31b104d3c6e2a68fae9e1b041c04d4f0786fe3bf60e281c706b93b6e11c8c6c9d9b17a42d24ecb8bfa096a764c23704f53b0612287029b2f17f46cb4e9b838e1c0c3808e8f8ab6025a73bc67f10d606bc2e04b3780da141427e816502da01fc59b809c9c7f21ac433861105b2151463c4e258a0a12a2710c4870e26302a70fc5250a11385e2ea86630d4d384653f8a7914822dfc53d4e0794f2081c5204df98c5e18940c7816e9be701e432f4d978b92172c6c8c88b1af9363e53f877b14f1361e068816e9afb01b443d8c9510ed35ee5478d6f8e4a11942f48d6e9aef01b400b90909ac3191c31e8aac9abb042c074814c8997132c267853498f731ec5494b278b1e08045934099911602626acc293074d354e6a8862f0c4a063c295865e9aa3153429085849a9f17546a1c70f090e11946b74d1791c618bc312818f0a5e197a685c23906b5179603682970f5902664148add0bca026443c87c915c934061c183af03e60922649c58b22f902664148ae5106220a41fb8099186e1f240e38c9307f23392649c661105220ac5698d3f0aae2aa43b78779137a34022f2c82915ba2b1c5758d0b1a2e29b41fb882b10522b4c6858add158e2bac68b8a6d19261c3c43c887b0f661f7c2f28d3d843a492269bc4071a6d324e69f8c9310f21f8469e4d17905220ac5698d17155234fc6a18d4b8fc246e26a1c8291a5234f269fc68f0fbe21da69ec82910f632343488ce49a6f1f8443c4d179a2e34d643d887705de1f7c694c3fb19c9345e2ea858b0cc216dc246848b0cc2345454b85d50b161c3c3598a1b1336336466d8a3b16b2380c3798a5506ce081c82c8d1a9a2b175467b4d0b90522b92680ca9721be28ec7018d1b14a933f617787ea99eb126c2e44cf38fbe2b92678cd9f104d339603680190036005c4d645e580da19844148aa90b162b74415835b06c60e0c41e883b070a015451d8e770bca007c54b84af1993139c274852908f132763bc876f1ce532560e18b66992701b42048407012e006400d80171d12424441e835e991b1a3c43d8881106a454263fc05304fd313e029827c98830bb404ac06d0129303603686911d52006400b91b7008a010c1b14bf5863631025edc8211d812e3e2c58ec896ff1dec68d47e984a201823f3c3691b1d19763f380a50fd1196632c807b0cb92dbe2c98b7e964714e47664a219046469a50ec3bf238928661288f7c942b1c9464f4a118be62e3a506c7251b0d28260158b22940b1c7c5b049fd807e42f24fcc02b1e510186431806093eb00f477e44f389e647aa4f8c0ad1c4927b64c58f0693d31c9c82249c18bd23c6a241c5dd0905269638a89c08897112c76549858abe3a3a4b6c7151ff925863e991c8927702c484d4939807e4272371c7d90e1516f61bd912083d70a9c0f5442185ca3b6a12dc555247105160f890f08257034484f40df89ce153c27540b980da006400b801b12a502de62780a8816b01b43f18b6f012e1c1a059c0d112d902a60368017003600644f0409994da20a4535409780da2fd204ac0191eb901c65798f8f155101b606f8a0900da34fa037c6471e2501b606f8a0900da27b48998a050bd6037c504807113f21d4c05b80b5016616f4323877900de02544f88313012e27a41c3827f04fa07dc10e833901aa385c6fe409781be28240718d090b5a07dc22b86e4812b35044fa8ced19e901be50286471a8227d46768c9480db28141b9806d19e628742f58a050b7a1de4323825100e227e406f8a09017202d4059806f0dca115c5ed8db30b4a035407189fd104a27a42ff84e919fe051424f89f101da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x299a9bec68526f7006c00b8e88a6f335dc08b84a1008d0476068811ca6ef135c29485829cf73a2473d45698e8a15a29bac01700454db62f48a9ca6cf0e849b3936d11c64dd29b6c8e326a22c649b65375a61618929b9d36f0c594dc64ae8a76a6df006c00b89e508f14db600d936b802e256a9b4c89110354d9e471862507f24c2a9b2c1f704e94d260679348a6c70344095934902994d86739884aa6bf17bc548535d88ee11ec00f89e4a673135c294847a96671324227847688e7198498443a18742008499c8b330dba4a0c9ae801902d6071c3138c7509fa0a6423987710e721d2c3f7535d85d64d6e14981f4a507100c202801896674ce41d0802108ae238c23b84c90c4a071c94180191d2a2cca999ce7315c92cce0e380190526025c8ef8b3326654ce636c9338a6b321ac43493150f6a4c7a9abca812276289a9aac2ef05ce1dc29a9ca5715e20dcc52b8adf168e29ba99cc02108f2238c03d9338a6671c349995339a6724d460e381bf0c4d4ce600e9338a69f018453e534da68a4d2e7be8a8514f229ec8528a7ea693062c0b753478ea24cf29a2cf7d15054d0e57d8a95154e17745625341862a30aa1d0c6d9074106460a4814b032203a299fc58b15494ad695a8ac0a2a34544524533d9efa29f299dc58b14e50e861d080a311c60074010847900f64ce60b7862ca66f357c68c5335840e293a999cd5f0da22b32998c7550e9211da1d0c6d90742008422b870d11c611dc39f875923be4cb2997c6d115a94cb66af8acd1a333464527532b94ae346456a5329939e2afc56d914515414c9e570906115cd4c965698add1afe2952991caf3155219b45635321a63e4294982d305153d4c7e55f866d15414c7652b8ad516fe2b7a98acaed154a19b456143a1874220ac98a531b890e2a4298ccad9090e2a4a98ac3a1004211e4471847700fa1d0c3ad93149abf357c56653158c5a0e9410d80a526294c5e56485d515554c560fa83eb04994c4e9898aaa87431b641d05313a3462b22988d1df0cba1582987caa70cda2b12986c309058d4c2e33083d3261321ac57343a18042115c23c88e308ee01ec26c84db07414c163368abc8743477c00e86250c5a1a141d08af5260a2184074841d082e0534981530595ca1c3498253078c8e2af2982ce7315ea4c1456086470b4a20842c58d4d153d4c164ae8ac2a60728d45ea8aa2a5ff4bfc980c5d50bb628ba97fca9d0bda28aa97ec31306954bee1898b46a5f31b3456652f791c6189297ac6d908f14bce1e5807ea5e314a423950a386ca0dac1af91b69e87428c41383df1e854bbe584834a92c7258c4a652ed8a5e1152975c07f25d313f474852e7838606f41d752e5837a034409052e380f601f41e852e18e22492296fc5eb15914b761ea83d716094a1600c9284a5b71dec36752d9861e1d0413e52d580fa160c2a9854d25a92c9e5b98f7b0b5a2c9c2d252d7967e0f3432b896507d605ac218843506fa077296ac76f15cd4b4e3e587cd1aed4b4666685a50b1a2a6a967c46b09ca148422a52cd8b26198c2ef85b6a52f08dc94b52cb8e021c2c39d8246a59304542e852c78fb22ff2962c5c90b96129c0878d76a58722ac02643e98126243c1f452c182fa27c295fc77b18314af64168a6ca5771cec38152b985d6091a95bc8e309c94a8e34892a2a56b191c2d252a38d1e025294dc88d10f11e3603589490f1949760e083af1c8a0ae414e4ea9a4ba1a3c754887310de3034936c24506c64a6c2e38e949d53497434786911d52045c00b8407230d3aa692e868f0d223aa443c840701513aa692e86910fca1f64754926d12b54976951925d18a14a8e00e92812546101c2049270a5474a0444086ff213d4976951888124ba370494f85d0a547101c204887124da49c4054809f25460d6438552b382d602e280ad01514654ac61fb92af911a21ea956c8d102b14aae08892a986fa0d824bec7d712f94a9e11c88eca54b0fdc8ca52a38036128492d52a1821a0d8294fc4a5008d497608c925ca53b006c4ad529b805e0d8c84f925d2526010a017c409005d4a666208706a52f1cec383529582320fd41b1527f894e0fd41f9927ea5271294385529186f62f0a947c3eb07514a3611e837b0e824a22945cbab10c14a2664a8c8ea50f0b8440d5285802e006c4c052838abe071c1778018a503045c2e8527f803249c293ec7dd0fb635da93dc7d10fa635da473c8e7116549e63488119229949de3e7888d10f949d628290c4a4e71f644ad5271894a129c937c017008d49b612180190fc63982935c01b002e00644da5269848a3e442e84f978c623e5a8b6c4bf22da130a933c7df110149961bb804b025d35ce1bb8d72a4c71c0c12280b6a4c3153c254525f8c62169a92ec7e30fca35da92dcea90ba1496616f8310a4af0df460352559b4a21e43ea8d76a49f18f430c48139026203c163524d8c5218940b2924b89fa01fa922c38507060152720c3c91c81385e3198e16a47f1cc43fd523b955621a458b83d314ba31b450c8a44a4731eec33d8866a46f1f84551523580aa138a14ac295003148ce3f28878a4630f141e1807ea45f1ce405b522387960f2403f522187d60d6a90bc86917ce31e2909c28d074d48161d290aca3ff1f2c3e68016a3f347e4525871f159547e6388872b149947965628633156d01b603691e49e1f) (ReplayFast.packedGroup 6 0x35c656e8aa915d62b1c6b88a96a8cf04346bb5465835e2c12a31d34321ad518604a8d7706c1517e75c85a8a8bb2c5c533545b86ea28d2a2cc06114fd515e0688042a8ab3df453b54539506191c53b5451a61e2bc2a10d42110cd513e65e8ac0a86f2b7c54c9437155509ce8778273086946262819188a89b0a2c180c301058d4e9e14a93a6a897010c0228bc8a307140c8c1544994ee19b45394fcf9b3e2a145768af314de4fec7e780bf066d511e05194150d1218a29d3c77118824e9c3f754458c5218b43458c74a8870e64a20c1ab02b550fe2408b08a87b29c453b8d7114f54bde97b8aa2a877200c15687fa97ab2a745ea8a2e9fdb0e747f6839aa87329cc9fc8d40a86f121c37b540f802e058ca0754358f9221f27e7d023109621341ce83990a3e0f5c4528fce9c970634725543384d210ba86bcae51546435c560543180f2058c04e829aa85f14e450153f98c8e2a729b7c431086a0e1c6e853038b5206142d252f799b228d274ac0a91d2a278223acc6508ea028c7518c7509fa4bd226dc0fd13f911d626d8474819b033402144db98ca238c9fc862488eb20bc63292f70cc211d41d0936f0eba1d7c26d847911c601ec3169303264d50b69ca8866a60705bc22b868b0d0e202c8728af5110e0c0c43c82ed04ea0e1c981536fa6de11dca15c74726794dbe4178c6525ee1a2c63a862d237a4dbaa14c647157d509e3b782e90ee950961b583751449508e53c8b1714c5503ea07807ea84335343da8a69283f3a0453f4d4d94f63a045324963802e258a1c9cad5072635324b1cce5017200644b19284a7f3319423c88e300f601f49fc541d802e339405c8019129a008c3bd91c2a8372aa45ea8a3aa8331ed465e5417841a07d2a0ac0a10fde4fd2a09caeb15ba2bcc9f28ba2a823350453f540f8fc250361458770a81705a404d54098ef6448a9f6cded1cae2624346886f0dc61dc417280a8823b4fb411c835b06c60e0408e54078fca08ec385540587624ccc9b3540391024ffc31252b5a666115c57a887515ca4c1c36688212569500653190a514d14ffe2ac8c74a7fb1d6423b53f79efa4fda9fdca8515e64f761db839ca7830a543b8447598ca11d28ffc28f0ee911d69e091ff27ba1d6403d807d0a4611d49fcc62d1d0a007486251ffa7820e844ba873f23fe238c75153f582be05a49fa807ea3ff4fe43d987cd23fe1f2c62092d300323fac05c894d06c649048db53498c4a4d243164975a01a25d43b14f49876e3d229fcc8e30edd4fde53c8a411c0e3fbc53d53f59ece026a9f9caa915ba321c54b53f186ba0d6c021823f1aed4d260e09348a7df122c2db53ed802e424404a8362a7834f0423b875926794f9e9f38ae6a7d72b142f68a38a7c74f8c43553e994e217d453b53e7a7c64c229f2ca8307b229b29f1ca6727c30f6453e4475a01a11d42978624a7a3361c90053c188ee135c1d0888d21da4e743eb93a9860e206a9cec68b0d1a4ec2405c01702dd11ce7e88ac087431b6423993d1273a202c1d0852f0c6211ec3aa88292741202e36c847327a2202c9cec4510eea4d5458183a50c5e071c9ce480b874214bc23d84d92672202c9e8844f08a211cc318845727524f049f0865d10ea0fb400d86850ac14f869e98874a78321d49e085c8a7bf18c49d0481386d6298a405d3d108a211cc1d08813167e202c985c2910ee9202e409847307422cfc1e4852f08f61d6499c93d1089e114401093a907da4eac00d855f042e18bc1d2880a90274c2c68b480b90260b1c943880b0ac2006a985c47327a21144227933927be071c985935516061f2c00d53df8806101400d868b0faa15826a6cad515da353457953dd8e9a1d6423a53db8cda2b029d4c1c727514f667578ad7149e4bec533535394de0c4c9a953d78256173a9eac01926f94be699992f8a7a71a1c2e453d187424f3e36c8c64a79b4d5414887710eea140c3f753cb838635da239c6d908e54f269c58aaaa78f18743b7855f0fdd4f166a08a80a7870db45a353a5803e14149d253c1838e1a1404b801b05de1c2a9dfc58b15514ece05193b2a77b350453e53bb94e603dc51353b995ea3df499d85a4a74f07d404e539d8abe006a239c47307424e9c30e939d038e3194010898500350a8e5418a6d15ba0a8c52a528785de4a1a9dbcac1276b19b455153b3814a102a9d8c01b26d700649b553af8e16357a9d6cac70bbe2aa29d4c0a3037e31d4317536790962b92239c3a108ae238c632801f26ce11cc31793a926154eae1869368a75318c4343882910eb2bd46668aa288e70e84632933911c60f4c43a8473274f0e8463288e3003e4e969b3862ea747162c2ec85a490eb007c9b386310c5e071c43988750d16006c170881b27434ccc9cfc84915c94d9e0c781bf02dd0e8636c83a0a63b4c7457643a187424d9c4718775074a18b29cdc7550e861fba1d0c6d907414d4600b939a87434d9c1d09350a6e72a1418a8336a6a3238c9a8939d26e62614312537391c64dca9cec2ef0edd4d9e36c9366a7372f044c05385969e4e143125399802e155c69c53979a72256a9cacad70f6a2b829c9c5d10b92180409553918bb249aa9c7c7ed01511036291840ca71b2a040308af0a71701845395319954a4c642e053898252259a9c3cf7d15094e1663a8451013d4e0e1b58a6ea703121c605537f86d6)) (q (ReplayFast.packedGroup 6 0x4fdc1d094050ad152764198430a80b1b74419883b280a5212990c64714c11d463238ac08ad3198400d855f0d0a15a43a88745264115a6010856906fe0d6c36c824915ca1d0c23d807d053a52722b4c44f004215a499354959e8e293aa42c3a705ba10c236ec6dd08de0c06918830100fd518e1838434a65b4fdc39e874908ea11445998757265950ae9ae862ca83b219c57353f788ea11446ac8624a56b0deca198c6ca2870c3c1bd842e9ab311d4228801f1ab24ad43168ea3166643f443086d9110e115c751862d26ba450ca1593778cc24c9a8a1c70d0e7e450a95ac47508a21c3459993f70d0e4ddca0e92b4a6ef4fdc345937708ea114475193a900354fde23a84510c5a35645998ea307424fdc00f8e85031243f499e889504e54fde22b83a108ea35642288ea3166618b400f90fd1d0a062436c939d8cc24e7439f875927ed4e769ce874126794e763b1830f085e0dec9f34d5988ea114431681651ab21b6475183a1273a1a2c00d91bd12fa1d743af846b00fe0f2417f886110de09929cec47508a2356436c8b33089e00841d0939d00fa11aca31875d078e0e9c14e947385ca0ba4385539d88ea114431681651ab21b645998ea30cc2113c21d80210742115c03f847b053e0f2425883a70512006c29b855f0d0a2bd4a31887515ce2b8c9ce86e70e8e1c2c1238aa3285e30fc66e858b01da16dc92b849117aa3cdc48e539d8ebe1c349ce8a67154648040768cdca8c735641e38d5911222182a0ec45708da518a9cbc2df058d4e1644a936e86030a2418048dd8f86237481253318bde2a2a97acae324272a4456b8aa326be33da132c28904ca0b1a6acc6d9105d324615a83a6966b15442af881a96673a8c8c49427003513265618aa514d2432451b4475899211d431244d795ae2b9c5488aa3272a2eb2264c3931ab2135c59a8ea309920e845998c910d16006480686d928e620cca4a82c108ee1d6c10d500d91123692648c4c909ae51cc3308c91264d356626b84c907260e846ac93852426529a6accb351a723a8c806868b12b6356400c500d966a3a8c3309331166637dc1d382930032156c2af870b264d135e26b839308ea500a648d3310991135e2648393074220a426b94ab0c49135e1d083931bb6115c26b8687272e521226bc4d707420e4c6ed84c90db2324469c947328ed135e1d083931bb613243a483930eaa403469c894d0eae250c39e895308ae35fa264c4d709920e4c1d092f50db25284a5684572806148c91194af27fa4e5ca0e54ad89921b64a5083a10726135c97a94af08ae4624a568d3928f21dbc4378861283952b61d0839319224bd2a50d4a107420e4c26b94ad25e952be8ef8623291152b6a0185232806188c1d78291078a01faa50c4d707260e846ed92f509ae0e4c1d094a10f9232443b754a18cc25284a55c52323d54ff6a018623291219841d78291052e01fc0cb94ab27fa4e62a55c953004630d44c054a9992251e2a50cd3929421dbaa01c62d07461dd29fec1c501a54e5e346816d167a4e6226bc4d70db24ff436c84c9265b1c3497cc4572659450e3ac932c89af132436c875f09ae0e4c9cb83a10e1a450c3308b351d464be41d38df712be4d6c3428af515ce31b4533939da72a357c551886d19b60d24a4952f987260e8436c939722862cd475183c725f14d8611a835b04e207d297cc45715ca4d841d883a705260064342947ea2870a34a5344d7a72e1b641c983a1288a05ac8a184d70eb2403458c80190fae0a4c119830505e1135e8a186d909921d8c26b92f9273a4ea63eb888d27514be61d09402a2870e4ca22816b272e1b6426483a10e1a500c34580190526450c6af845725f1529e31286290a46059403f428d851a52961e183a6a72f0e4c9c28b33966a4e5a4bac043008a0d941b58361136113261c983a11666395c4c886d912ea132414c801927db05ac1d749758e7e1d044ba44c99666132436c839325ea19849f680231302528e86c8866a5eb189429192f4a94331144c053ed91c634e2264ce5707424fb43ec84c91ba612a2a4fcae3159a293c53382071a4552761d383b126c1526e2ad855f0e152cce36c83930742115c23c847711c62ccc03e87471a723a8c312821b12b65264342855f28fe1c2c1e38df6a9334d6c1208018a92f0a340fa549590f621e43458e970fd5099613282f0a9271bcc56b5491840e2952a47c8270626299aa46c09d013e026c9c7548b851a01faa44c299075d521e6af92f8a90b26b44d491a31369520e5608cbd1545520657a8ad3153e4c1c666541d934e027404f809b283951fe57a90d6a6b74d6c00c547d8f924baaa3dd1df013e51e63b794270fdd11d636c88e2872711d441483928d2f029434b532195ce2b945709321264d51de04e809f0136258a920c7b5248151d68528a78a8e309141ad536d96fe295a1c9c4750db211dc3a1875b0eaa11e403d88e318ca4db41d084570e1a51d41c9947100c23842a3ac37f06ba361c316547195062b745758f2b14d934c6a1391891a614db6a38936ca8e71cdc3a18476a8e320a423a536d874211d436c847908ee01ec03e87550eb6222c43d887925c61a3489e8431086a0e2c0ee4ee79dce4db4543546fa7f22aa2a36caeb0c8e2b0aa14d42915b911d636c8474a8d72b145788be1154d51a69e98dd30aba12aaa1ec3b72879) (ReplayFast.packedGroup 6 0x2c4617a90e316224d4e0b59351a16a4d42871d3951ac52c4636d82f50d7e2c425afc3c31bee525a588c765272a0e4c6b18b5f26a2059403f8b1121c64d6c988cdf708e711cc57250e3a72a15ec27a93110936520a588d3951ac64d448718b10a6a300441d450e3859212c49ca816d02ca027403f843b0a1a13e422a849728fe11a448a942d10d2283c4e98ac11fe22a8a588cb11053a305a5afc765072601f403c8301272a358c85a816d051a2c4694e84519622027a17ac74d0e960bd48b9939716be4a1456f8a9908a219843448ac915563ae48714451a2e64e5c942816b08a2400431483a9216a066c975445187a60ffc9a94215938a114410a4b5f96be0bd433093c705224d4472288670f660f149755351a2e64e5c9e382990522006c5e387b326a21dbc97583d30c460f141d453c79e8a1dc25afc2f50e961d349e38b5ea773070c9ec4b5fa2e64e5c9ff93b9285645cc9cb93ff02d618bc27e8b5f002247ac1e9946a96bf0a445af542b82d627143ba942b09fa49344e2942b00fe066c1d6542b85820eb29ffc0171fd14f660cc80d2a78f0bd49cb91730e964f1c57d93d8a7ef006400d801724d6178c4ab53d9a7b205ac314862f09fa4fdc554858b27e74c8c9f953f78c6221341d883ef23d54f6605c80190036005c93589570b16321c33690aea79f0d8c4d853c78e964ee68b9939700ee05ac317825b0b924e762e8810f0c154e5e9aa9330a673096c2e853318f9a179203bc01b1aee01da17ac2f515cd4aa61f592a88ad30fb4a3142f58ad219843a582f4a3530ef442642f595c641ac435886705b250bc4e9898f15ca2a44560864705ea257236ec8bb11ea0bea2b4c74b0ad22b9c5718aa3158219b490945698ad22b9a0f6c317044207b22b4cae30e961d341c985690c4a096c36e85c92352174236ec74b0e9a2b941c985690c52189412d8b4f0b921744305813d0db6050436e90ef08e70ec423946dd82d60fb41d2824d0db94cb627f809e9d0b13fc00d45698c6237cc7428ae5109a0ec41f5906b074e4cb46fb8568a65b0a74172856986c64aac07685689be701f46f94e858c6241ac572884d27b20f4c1d883a9031e197c03e850d1d0941ae2f593309d0b0f4c318884d07620e9c4e283a902d618840b68e8503be37dc9ad85370c62212442682b31582283c4e9898f14ce38bc1ef83bf1efd3a16424884d05660a74164809d08aa11f47428a65157e0efc7178f6f13d93a16424884d0566283c4e9898f1522293c5338ac10e4238bc7b783bf1ef61aec22e4b0d86ce1be61898d088dbb07d46bb84ff008515a65488a4f146a038c93244d79362254c4d3894308f30db497d4475a2722a8a228c2c107550e4e23a852f04ca15a41c943a1a60a2b521c9c4d708ea0e841c9887b10aa0e8413284d7072637b444093ff0fc61be484d8451223a1b72228c62f02d64ec2227c01b02d618ba1c9c26508ea4e5c29786d908f61d1c23c8393089e195c26b84510c5e361c00f816f176a4cb223cc475272e2cfc26b852f0c62115c36c906b11c611ec98584d90b9221d217fc785109109961328829272d099623a84d7272e0e8458686d911c611d4297847909ae4e5c3178657003e11ec26c906b0c62115c13285c902de028c17f947910e90bfe36c84750a5e135c132906b08f613642e4863108f61d6474242658db2238c23a852f08f2135c9cb862f167e4ce483583a107924c2c0b5939d0ebe19742b0801b05fe09929cec6d911c611d429784d7272e2cfc985847b09b241ac31884570e1a1d642e48af5266e333454f53978db2135c68b5377a72e092298dd31b0ded173e02380430b9d4d1e91882911bb6085c5afc30d24620b1a2b4c7370e8611ea26bc4d708ea1874330856916be1a1c34293470e8651e4993534788ea14bc36c847aa5f348c41d54b5f89ae20a45af513d94e233dc53d4b5f96be0e8426b856908ea14bc32f8079032a066c36c847b0eb644f25afc4d7105215a426b84750a5e0e8436c869708f211ec32f80210eb61d0c03c93c7053a444c99e4841886a2104217456989ae11d429787490eaa11ea26bc569273a1a1c1d084750c3e4d1c59f84d729422d7c97c844f26ee198457393e310ce1ecc5c853a18d161a34919801aa73b11d42b4863108ae21d29cbc2e5272d4be62b484750a5e1c3436c847b0e7e1d6497c4b5f87922d7a9a3c56908ea18c49a386d927414d1e23a852f0cbe066c0ca85690c3e0e8422b93470d0e1b641d4939c9347274c5608a671c5e268a9a3c5690dbb2bd422b90d68ad3135c01084750c3a14bc1d08b292306509ca50801b0d1a06ec2b490c505720ad436e94790db211ec3a3932d8c623a1622b93b88dbb39e421a4569852201fc0cd8e4489af4f3c23ac47508a24fdc4148625265a11d42288b3327ee007c22b870d0ad2135c36c86dd1d0944f64458435227a21e2742d4451d0a01ec23d5319a67e4c6226bc569265a198423a845116664fdc26b86d9268e1d0c9935347814250aa26bc70d29424d1c99e875b09ad528634286890035135e3a28d5f09ad521e2af87eca80b29545698c7714751b763a194868ad311d4228862d02ca3a8c996866116664fdc1d085690d161a1c445801b24661b743ad87619dce2a8c2c58ad7263616da36ec6dd0042085c3b0846b060115a623a84510c5a0594751932d1666))) (q (q (ReplayFast.packedGroup 6 0x4746968adb0af22ba43da8f4106f62764a28886693b33d0469690fd067e047456d857915d21ed436b886910ce0f4c3308e6f230627649b0944aa30714144d1920d1f3718bc0c790c09e83047456d857915d21ed41398a811b072c5c5354d2d823a09cc0308a809a1b042402144bd8d721bc208ec2730af243f408e8753268a018438684b10ea612f4a2c86d714f61ed443386610daa1b6c6968d0d271632f453b4d0da02613462e884d10b9512f6a2c8d9f1d5e01844db89f314f6290452c87b5140a089c90d914910ce1ae41a786f70b6a151c686411da1fa15e413986d70eca12f47a086d50db6268c19f876504a21c346c183d3240203b48098f9b023a219498c87b526510476128833f1f36360c1e988670cc235043188625231218a427e94150239404e08b811900864e9c28191831bf13e6e4ef8a1b15ba2a5c5758aa90f6a3edc7cd4d83862a360a7a0c6d70e1a29c453d8a7f0f6a1b5436d89a30bde21a443383d30cc248040768e3b14e6045c08c89411bf2140c9d34d2da41a268c3188d2c897b15e43b2825121fa09cc38684bd1b3e360c9f283d907b626cc4b789ef14d2299452d90230f6a0edc8918d410bde44ec32888670a3e3b1c45990a70a7e22b48094d8390d23d041db91230ef2360a25ec2731b3e15e43b282510e1a25cc4db89f3150629c453d8a7f14b21ed41b5886720423794434921b229217bc25e86510c9e22dc45888f912764cb617c8802897b40843da8f7b109a21241df878108ba22cc853853f113e1bc422184bc9ad3178c2438d691c7543f61398579269e4cb453e939510ce198443483d324022b946a086310c52361c06881bd21fa062495a532d94fa4e54a2e51ed86d6296a2bcc2730af22a143a68f7ca0eb058c314457984e61d342bc938c9cef061483a4d83873221a450ec2811b0515e6139932d0f1e45cc3a5874d0fe61c342bc4a1983624e622bcca1d0af239dc8f68a19149947b619f860d143226bc4f58a55148629141db8d41062a3edc7cd87b30ee20a0473f839d10ca400c0bd8dbf11a606a27cdc48710d22eb437b83db07ba1aec8f64e7f876e0c541cc4e778c1a4ee43d98771050239dc56e83b71cfd39de9dc8eaf0f7e28644d789eb14aa28fc1db83d91f363a022bcc9b713e62a0c5388a7b148229cc24385e31f6e4ff419f942b0f661f043b785052676230473b88a7116a24cc4669445228a15e2a22c33f0202289c05d8e0127822502a15cfb70bc6121c71d886910ce1bdc0d8822518654ff67db848706e627cc4db89731b3e29645a391490e420f7c45f92818d7642fa50ed345143a307e7be8a7a943b307c7be833f12e627cc53893fd0f661f043b8876f0a0a096c2f792810cc221ac53b94530d563bdc42681a514394a0694085d11282046414a53fd948229c44f989b7067e219c43483d314ee4ff47798a26a7fb19c40d98373009630cc089c2250225307e7be8c1f14f54ee658b8a19147d307e6cf8eaf0b5e26dc4f98a4114b2089c5a39149069e0f7c0768c1f0f661efc3b788b50a0a096c46685cd176a4f044a0860b0176048c0814c1f81da219c60f86f6a733069c0984579809612fc26085150af14e16520836d14b11b5e36b8264a65b09cc3a6933ca5eb0edc53e42738daa09ca94ed231251d42469ca886885770f0c15d83a69fd347a454b4b0b8e961d3413990910db64a741e984030802101412690ef08f23fa43458b0b03e94a7687686870cc24bd28f4c647151543be9cc8b4e9fd34a749968b1888f346dc05c8fe908f23faa848c2731be622346d28c1d07e243b430f868d075e006414e4c1d8d163eba27ac3a90c3e43b2139c82d04e50bd61d782f102d60062139c39305ea09cc87784f5134626048489183183a4d540e39284a2274d540e393fea1df477c14c8b1109fa140c3b8821100fe1fbc0b29355291113d613982f509ea460ca3c861d0a0a30749aa81c701724e6400c802321c71ed45e34c1da30651e4282861d09fa4ff4a5444f587260bd413984f513464244a3d8c1d09fa140c14c82110ee2493403f87ef26aa444a848c16d278e2d3c31793cd26aa13f4281807f2772005a60ec3931346027c04e947b12a6008c3f784fd0f6a1dc44348291138a0f4c926807f04e2066c0ca90ee9347141422a876f0aba51e227acb11134613d2588d1df053207d4281877105da1fba4d1c16d278e18bc9aa850307de005a27ac4f50a0647a404f44f5a8f21414023809b013a010c4a980230ba21ed44da8cbd215d09ce1398ae68877125c22a427385ea4e548718d6304e50a36314862502ca13e403f427395c61b6c1468b110ea60bd49ca865d0e1a4d440b2816b00fe10ec13983a703ea0ec410e8233003213d431286310a56158423e884d0dee2b72139c16500fe05ac14983a303e6006427a86250c6241ac572939510d22254426884918da09cc1df83bd14ce37445df83df0246283c4d1443b82ca01fc9e3843b074e0ec4572895b09f2307221dc29d07460b749c2428d96221d4c17a828d078610ea60ecc1d0c4910ee85a816b02da1c341d3828908764804848804309fe37cc312443b82d605b49ca8867272a21a40d98ae120aa274c4c78ad726be256c533843b0036486c6f2853709fe22fc312889f27b318c47bd53c782da2d3c1d4862f0336149432f4b1185ea2c44871c6612859) (ReplayFast.packedGroup 6 0x348628284551a423a42a31cd4114ed0a3e106828f058d517602684c2a88b35044a0543789fa477aa15c64713513e0e9e38f83002d4e662829173272e113a9c5c1650c5d4d1e3d98d3ca5e74e5c00c4fef858e47ec0fb820d18fa255a143c287023a3fbc3bc8ad114a6346c56d4fef850e3fbc57150fd967e0c3496b4fef823a1d8c95983931fde0a1c4488bab10c245cc59f806121fa2a02974c16d278e2f4c1d78689052e005a959c11d105d44168ef8ddb09fa48c287ec96b268d25e63df848d0de125ae1f683ef27fd10ee282843a8aef48c48f54287850e04743b189790aee2b2c4b5879107263fbc43583d31efa30e453d496b95ba262c4e78a0b09621fcc55f94290bd636ec4ae886710d63dbc3c2878705b241b22bbc979023a0a1c3b1896b0f220e4c7f785772209404e2f586310b4a1a9c28a90fd2025441643583d3175647ac9b04feb802e3faa2bbc79107261c342bb50fd8f7e14ec37850138c622cfc2d386ab0d4e0a7c85b45779fde12c481d86b310ce1f049fd85769fdf1e4427e85810caa14d22bbc86b07a62fdc35987910fe63fbc2f585770c62224494545778d561a9c8c888bb125a15dc23385190d993fbe5d591eb28a930e68f58e4125e525ae4bc811d0ec612c43f9896b130e281c4e58ad3157a4c1c2f58dbb12ba21344338bf70d4e0acc3e0851920d925ae4bc811d0ec612c43f9870d187225ac4d789eb14aa29242f58dbb221625748ee8bf70f0e41b261cc979207630e27a0d0291d8d37be7f78461128930e63598979023a0a1c3b1870d10ce1ecc3df87c1173a4fec4359013187237bc43583d309621c347a08aa90d0a1a2467293452462383261cc97910ce1ecc1438c391bdf01ec9744c398e1a04743b184b112f21acc5ce93fb10ce1f043df886b20260f4c14387f31e822b1c2f593452922346c7f787790a3a11849a38c39249a06946f74f418d664fec7a0503ba85e26662f58a0292f3047414387630cc24e2c4bc8999183e26963c8931905220f248b991d725660eb24ccc661133226945cacf7d148126963c8931905220f248fd917323ae0eb40b58fea93330dcc38693b90e1a505435993fb173a19842588b9500ca01a414f89a5040a0ab47f7825f08c240ec33886730bd6266445d85911152013c06c85a70d42209c062812ca0773df498c8a76972b1c3435993fb173a19843c884b121fa3df453b8b9526321ecc81d50159c822cfa4bcd38b0cc204743b184b10fe61c344bc8a0b139e262c5268add157e50a498f895d0ce219cc2f5884d0f0a1e1c88281fd1f260db41bb901514c93e4e7c98869059a0b5412b41fd83fa1b2c2d685a5030632aa882c9cf141622ec9cc89ec92f34e2c08e876309621fcc386897912d626bc4f58a55149219c433985eb0c8e442c4ae91dd0f0e2c1445d942b116224b48824979a71604744bc8762a85719c433985eb0c8e22ec7ee884d273324b40bf8fcf8aee1ac24bcc70d282a1acc9fd8b9d09621fcc4bc8a1b158e19c433990fd00d2269410286d108c230e24bcc97912da442c38694150d664fec5ce84b10c1a43f49cc8be71f9d43f6a0a86b327f62e7433686710ce63e9487e88be92f302c40568a030bd625e2a0ac2250f8249229fec29100fd442e3c2910b23854fee01f803d0de93f3e7e78f418d6634b44b68b9d040e460c36888b1115e22cc230891d1e823c748bd889ea7331acc69691dd173a21940d992490de200f42a39398a7730dcc82853999f9e23129c5c661023a0a1c417932926c33df453c53298f224c6414883c9165247ec4a68ddb22e64e5c1d681bf00314c6659f924ca44f13f429a5183877e489a87ecb831e8141b603588b112662c142bb91910d5d344638684571a220992809ccdd0bb243a42c581af018a16dc1a2809313fa243c19083e29f9f19fc2ec8b05116219447e74fa58ce63e927e7d13710993d060068221091e1bd2696c4670f0a1b3268cc5470b6211142474287823a357c3f9870d050e211450789d3131e2b345279101040e1de4368851d08c222444a2829f1e6a2cfc53e8c89878e21824a2c3730f1625144a388b701ca33bc644833898730dcc45d89450f1601948e5831913312e5610383730da2118469790110de21bcc43388690a8e06cc49c89f51e5a45ea143cae5023a1c346af8a0f13a6263c5668ad7149e0dcc88082070f0e1e1468c89d11a5e118456081ed8bd6191c71a8f7b116e22cc479889f050e07b24ecc3eb074d225e5258b6114c515e608b8497008d0476416811c84e72b845608eeb0ff5047608e89d90ea6225c5798273150a15e45768adf13c6267c50f870d15ce0c545ca9023224635043bc878106f630e43d987b90f6e1dc414093fb1cfe06ac0bd8b2e98732a6456f8aab15e2178ca1b8c391c752e561398579023a2b9c4ec889715e62a1436b91231a821de431889a3231234c427e94470db6404c94293552401276608e82730af22b7c52b8af3150a2bb457889e3133e287c18a8373076e0cdc07280dd109635043c0859f20da3f5a44bc579023a2bb45798273150a2b7c4ec825114de0c6c57889e327060edc19b8d232046350406e859f112e209a4ecc273023a15e4578860d13b12de6328864f115d27665768a8515e629bc52b836d20462b7c18d8b4707aa267c50f8d41076e448c5bc80890f0207ec5ca8fce823b)) (q (ReplayFast.packedGroup 6 0x2fca5c2c7bd170938261e98e089fdf024c75088f926593f2e55f85df15413eb656385f914753e8e55f85f914653de68528ac29e63172424b837b128b39bc65f9476879314348f5422192be09d20fec64b109107b655290a5155106b608e870d035a2b7c5788ad50d66088433081ed03fa1d64187889125be25143428689250a34845428ac91532278c4cf8a1f19161de41e4850d0b062b9c3e6936887932dcc10483c89a430f1c1f6936f0751251654c8adf19ee2aaa0fec1ed108a04740d68ad515be1acc57889e3133e287c3f9870d14ae22444a241ed823a06b456a8adf0d662bc457981ed0eb22a6456485f50c8e119463e94a7109907b60d68af3023a07b45648a850c8e07f442641ed835a295c5798ac9072204740d68adf15e2191c1b981ec98b7295c56a8d1b15bd088608e81ad15aa2bc469088911ef21d6454c84651e62088434e8ae690bf2244430843903b62fba110c30f159217ac4488631167e217c42e8d8d25aa28f49d58387189a10e494381d9250a2d9c2ac8c5b04413cc61e38f309ef306b45788d211122211408e8ad515be1acc4f1899f143e1fcc3868a57128b081c1b98d1b0da21de423384611ef23e8c5428eef12893e8e1e383eb10c20e9c59f82b525ad3de656a8a57040e2b7c3598a6f06260a1a690c1ad1a422a147afcfcb15e532c665888ae934326845954221999a2aaa0fecac90e1a2bc48148ad515be1acc696899f143e0ee4457891b109217ac4f1876314ae12c40fe932f08c232c411083212022302488885490b16123a658cf1d19622caa690c1ad1a422b9c5a78f5f241a48c44c08793286d348631881ad15e633b431881ad07222bcc08e8ad515be1acc578870d1592344457381ed27060fac9478ddb031e05b4690897483db2b543868af10d6634b42f589e3133e287c8558b2715321d6452b932b040e118469781ec9e632b9c3c88f5f27322cfc798862102da47fc4c04f5f969e48344c082991bb60eb40df81651c8651ea798c291075932b60e38f5e90130b9c1d4469d8f2245cc7bc88610c5a3a8ca019427079e202a2b6c01b215d0a1e7988826835b06b457181ad023a0a1c56643c9862a08045938cad104d0a1e0d68ad72566047414381ad1abe1d6412887f30e1a2a445ce8845141e2b0463e8c8b05620f2432486451e150f26548906b27f62e7423290890b4a209423285ad15822c9c071869d0ada0b4e455945c835b06b4959828705a60f243c8880887932cfc30e88670f662722169c1ad25661e44143875910ce1ecc448830f05a621849b483c90c49202643387b311220c3c43093690ede0f262908baa835b06b4987811d035a2b4456d92b30cc21e44143875907924834314862509fa096c7d1880927ea51ec4d380d10ba13e8e3128f7989fa1e4494543c98cc2195459f83c915023de443483d307b252c45354f798cc22cfc56286730ce21acc50b89db0f822c141e48a810eb22a5423289db132e1c3418a869c85a72cfc32a879105a51a76413912f0da10f26185879127320f24a5641ad823a4acc3c88393050e1d6438681ad260a2a342f78acb1396281c4c38661265229e455e86711ef218c459f8fad053e208435c86bb0b4e1694231869d10d2400c7d18ec69ef319849948a790f2248347bc83d310ca329ca114f79862a22447bc4fad8cc24ca432b8d210d3a21a4a1183d3194f0dec4d2ccbf1cde512a34ecb3f0caa1e443d982d3a75645cc2c141ad8eb21c3416993430e1a1d64169931f0e1a1d640d6869c92730c54539492f862a29da3c5ca870cda2a2a34ecb9d0d6624bc34e88690de24924a55938105aa2a7463e893904123eb20d6c7590e1a18c40d6869d08ca4e8a169d06b0b5e329c4e7898b151e119455f867105a6208435a85a90b4a1a7c6a4849320ba2472169c6730ce2119433089a514f6262c4e78a0b0f221fcc63e8c8b05620b4c43490031e6e1e2a169c9cf141619843d98865242e0b241698fef241a18a431284fd0a064fd405c4fef8c6216942d6882506660e62653c6b320d64fec5ce85af0c1a1a740d6892f10d21bc492481b305aa151ca59846518fa322c84481e105622c147968ca6925f198431284fd0a06160c3c88629241a1a7435993fb173a1ecc2a587c127ea24bc339846518fa322c84482b1160a3eb679b8fac925f42bc1829368835b1a7433086b31fde4fec5ce8631035a21a4378924903660b542a3846518fa42242d281e1125d52ce50188c4835b2cfc18586310d664fec3c8860d10ca152c3e081ad0ce6403c31886b327f62c147d6c6b327f62e742328c7d0f1744bc2d241ad94ee280c462846518fa06b42d281f7104a0e6c1cf83b11f591a7633086b31fde4fec3c887f313ee2a2c53886710ce61e2c18a88270d3a21941ed86f1114e248468c469d862a1a747bc478b94e2195459f878b10d22c5c1e98a5b29632eac1bd8c4c8f170a7c339867113ee1acc9fd8b9d108a1fcc3e088a7160a24844a48315104e34647968c0903c22544368851d0f153fbe3c8939926320f2418582911fdd52ae05880ab13f6121c260537d8b7a4df27a0d4ab1e810bfe32582fe964f11945934cab8b5a16940728caaa95b0a448fd828f134d52ae3c383b9109552a66458a90a94f0ccc2d654979092448ca29547ba2e651ec00c5275804249d2a3dc7cd278151ae56993071a81) (ReplayFast.packedGroup 6 0xed444f8a091166247e32285ac86c32eac43091eb23ae105c04b93cd003243bc02090f2819f1acc01a92b3023a06b43af870d0c62195459f829f019e39a45ce93fb17560c241b087b51af2415426a88671cd2151c48f8a9d145629cc33980e306ea414c7b08f84923f338c3368a2e89ab0a4459484d489bf35442c285530edd033e9598b3f053e195431886b3072600d408e81ad0eba1d7c38685af08762eac18480cf0ba6137c1b087b509aa247c43349799e26289a48fcdc7043a1ed482a8d790d664fec5ce8547123e07dc100827506f61ed44bc9053162e3e94530497994ee29641168fa4923f35e42a387b520aa371c35993fb173a12c4368843d091e24744908f7b113608a443481b3114d1356184828f052223dc163895503ee0dd448f8cfa86c33dec26a40cf835a0d849598655175604740d6875f167e0c24147875d072610ec31886b3006a1c342e780bb09aa033c6f3495386ea289a47bc29123f5135650989d7146e2b0c1ba85f901c633ec41282870b5a07dc50482c719360a4453f43618d0a1874a3c40cf89aa172201ac035019e2b8a07dc2e503e6093a067c03515b61acc50b89db25662b1438680cf154e03ec3bc879d163a05cc2c58ed31502059494e8a6b0d9a2dc450480fd1f1d03ee553811d035a1d7c3ae92b300a60e4c07d84dd0b163b4c54083c704de489c13291eb0a0625aa137c3c7167e0c244d194ac81f72a9c98780fb15ea162c2db847d09c635441328ed31501099669c91df1346269a07dcaa7261e2b143188af50b1616dc23e84e30ac63f6a067c11d035a1d7c3ae92b3070e014c2ff826f035a04743af875d256600d456d8393019e17fc9458ae8819f10ec2ff8ae90f6a0e1c0298655167e2eac184828f295a269c540810b0292052c66f81d917a6005c2de8d82806b04740d6875f0eba4acc07d8ad7157e2b644e78a0b070e048c25880350ba6137426c85ff263e2a842c585bb06c203b40678b1d03b637f406a85a908c244c49ac886723b606bc5c240cf870e489c5d59189019e35341af8e01012e4802067d1eb23ae0fbc05c4035957e0e1c02980cf263e2a847e5803504ca344458e882103b6335a01accdb0b1603b42db814b08fa072c01a4361931618c459f829f25ad033e1c38053019e09be3ce8b1d0cae076c0a6814b03164572067cabf070e014c38683930876033c1378295878e2eac1e784fd0c5a4d246c3814884df16bc4c589cf1416048c698918909fa511c05c935523ae3bc453d8a651a9a38b41b58b1707b219c47bb40cf870e18c432a8b3f17560c242f5828f12a6042c0a4814b01aa033c0ec85a717a6208441280b9289a16f40fb8a6506d60a1a07dc26f01f61ed4359811d035a1d7c3ae870d052a2e7482a8dc71af208745608aa30cda3e3c4bc848b10da03b45ac83d31792299a14ac0530bfe2b043da82510e1a17ac897877f173a41546e38d7920ba11f42b185c91006198416582f90d4e3cdc47b426f81f604740d6875f0eba4acc1c380530e1a41b42e984dd09b217fc6e3821d052a1de41378bab0caa489a137c7b50e1a371c10e8b9d0d6626a413742958f6a373c5b8426fa44e268c8c488610e1a371c10e8d790d664fec3da9055173a0e1c12889b506c201fc0b981db21e609bc4af829504ea067c0af82f30c52200c3fe86610ad61dfc43682d51fdd09be0fa877104de1fbc177842ea1e7086413a830308361fbc61c90f286c31ed41c38123053e0c24147827512be1dc41b087ef091a4b5c3368f8f05923cdca32886c936b2a749ac858b07a63b4c61c8a7693530e1c0918631167e0a7c3cf8309051e09d44af8b2906c24b5c4d44361936a47ec5398b1726b229741e9810906c14b5e3368f8f22721aac0be8b22935326a454e91fb0b164b567698a76a0db03ec08e81ad0ebe1d74029906d0ef244ba8aecbd30b0a18b431488e322b941b683680fb023a06b43af875d2517014c1c98d311aa23c9c27151ef99fe044420e9200a0db03ec08e81ad0ebe1d74959838700a6195459f879f0612371c82e821d1aa2161413a855312be1dca809cf0303b24df26f3cd7920ba11f46f385849ecf05b404f40fb823a06b43af875d25662b8407d8bab00da195427e839317e714d458fc57b28f103ee07d8b1f0bfe4c544334b1f81f62b0c359838700a61c3458f879d163a076c0a6814b031603b468886f11f1e11f455284e317a6161258fc6b30e1a0e4c58f8d311aa22fca58fc6b30caa2cfc18492490de2087423e827509c6257c6a885850aa61dca07dcac313ae264c50986b309621c343d987bf0f822c7c2e984dd09b217fc98a8aa5267e404c75e8f8f1da629fc7b38779163a1b3c8e181730412282445880fb16093d9e91389a30ee246244af91eb23ae2c441f79374963f1f043df87b31586275c4c98a130d660e1c02984b10e1a2c7c7b38779163a05cc0ed814d01aa17ac36782091f0a470c339846720d93d9e3868393134634c43b891891aa213f44af84e308fa47bc37a9447043a0a5413a80230606005a58fc9d7142612c43188b3f0f3e3d9c2f58393163e03b47c78aa50876042c0114b1f8292052c06a81cb0b5a1aac35884670ce62c7a8ffc8250b4d411635987b50d9e00ac8e190550ffa1fec6e382a90596145444e4e4f82ca393c822512f8f6a1c343fd856320bb1c3435987b51a22)))) (q (q (q (ReplayFast.packedGroup 6 0x33c3bc8b1d02e6019e3598066835b014c1c385ff0321033e1c98035159206b4576811d15aa2bc456f89e3133e287c959875d09621d7c128870d0bd6033c51e80e306ea0b6c14a8265150a4dcc18a8c9b076634247c081f71156268c8c48d3100a213f4097836104de02ec07889811556511c9d343618efa0d844574295947a0dd407182db13c6267c50f86310caa2cfc67d85ad17560a7c26a8f1d08ce2a1464d88ae819f0e4c08e803515e24acc0d6875d0ebe033c13282950b62218214ac0cf052a4e0c8c48e01250a4d5476d4295950a0c543868ad515be1acc4f1899f143e3d848e582950d9e470c100846708c232c214acac90e1a2a1418a8adf15aa472c7b080cf0bd60e4c57689e3133e287c3be88af06c2035414a88fa92d713740a648fb9d722aac5768adf01ba2b2418a8ad52396287c4cf8f61115e248c2f586b313c618344b588fb0b4608044d04295870e014c21d85ff052a05340a481db085a042c6c389810c5a0a3c925436185b60ce478e86cb0b51033e1c3870d07262bb456a8adf0caa2cfc5d5829f06120a3c1b08a85019e10e421881d926aa268c942840b1302140c08489c9268e0d7a067cac90e1a17ac3188f7b02460e4c56a86b313c6267c50f896b2706262c2d285a708c2035407280cf15562e2c4da8ebd04de22c4457866f13522cac5828229249126d65918cda93531ee43fa90071609033e21d80cf1301262e0298eb90bfe47ba4b5cac90bd63dec56a89e3133e287c7b0826f0efa23ec10086cb195523ee18a8ad50f3f1acc1434361852223dc594898084e3037450440e18efa32aa033c26f063245ba01ac11d006a2b3401a811d035a1d7c9598ad1157a2b2c56787b51396281c4c382510e1a019c7388a3106ea038413887790f3a2c743cf87fd1e5e05cc1b08a7920a638b47f783b3055236621b0c1730ef21ff41ba89cb140e261c0b2924d253a19845318313223647f47f782ab0552348a138c70d023a06b43af92b3006a2b3c5688acb0f6a2af40338e7101c228c41ba89cb140e261c128839304ca29e418a90531c5a326c8988fef076644ea132c9a31369038651883751396281c4c386310caa2cfc5d5829f0f3e038c26a85ad14f23f6489888691ec23b1a033c035023a06b43af875d25662b2c56787b500a6019c58e81db0f3e219c33093050bfe33fc98c942280cf04740d6875f0eba4acc01a8acf15a22b2c3da8abd00ce2b2c56787b510ce2b2c56787b50cc24c1490685ff1e0618941b0942280cf0e1c0298123130e18c432a8b3f17560a7c3cf8309051e17ac1c992d7153e17fc21d894d021623dc0a59013284500d60338ae300ce2b6c01a8a3925661c3456280e1163a1e7c32b806d02e61de43598a1713b609945408ed30b2209be359826e84cb17b40b2924d251e19845358265218e2a9a132cbd30c5a25ac88f40e18726019c56d81ad0d664acc08e875f01c209945408271059509be5b88a090d990996132850504dd09c60d6806715d203841c98adb0f6a00d4959811d0eba1d7c21d827100f60f3ca238bc7170909c695981ad04e216c66888baa84e304740d6875d072610ec3af8d31231213f4a23807f03ba2e149ff830922265134138842e84df0d8413240e1806a019c1c98adb035a2ba43da86b3256604743ae875f0caa2cfc32b80eb17560c24137828f15022c5c53580e105972a9c136c58b1da5038621d89a7019f045c268861f01a5019e0338ad70e1a019c01a8a33035a04743af875d09624acc06780e1157e2c741ba8ad91316273c50580e305b616c458f8a7a80cf1c3408e81ad0ebe1d742588035019e1de44d48ae1272a1acc128904500ce19245ba406784da019403387fd0ff635e46e382cb0a7615d449988fb05f126a6386811d035a1d7c95980cf0ef2094458e8173208a06b408e875d0ebe4acc01a80cf0d661c3425880e1163a26a458fcb3b1c9d09b63da8b9d16e2470c82a87fb1af2082428a853b209103861288631167e1e7c6af8b7504d9033e01a811d035a1d7438680cf1abe2b5c2588ae11b8e4fec5ce8a3515820dd458f80e305b64e5482a9061212244c434f867305aa50ec0704b7595c22c7e5ce93fb1af228d41ba80e319f60b6c7969061123a3462067c393006a4acc08e81ad0eba12c43af8251019e28cc1368b7515422c7c55f8ad91316273c5058cd714f60c5487486b70b61335e91191eb26aa40d48c480b896eb04740d6875f04a21d7425892b3006a033c519837504da2b644c589cf14160e4c21d80e305b62afc2d88a7b136b4624a3c836189fa0d822d8c375062a38b48298c9b226244ec68482af1efd09b651983751316273c5058631167e0a7c55f8fa301c633ec16d85ad1e5a3c7423388ab115e01440e88132819f0e4c08e81ad0eba033c58f870d023a06b43ae875f256600d41c980cf19ae1acc4d1918917a21614257860909c609b45ce836113521ed46bc8dc720aa26d45ba8ed3247616c44334b75944e29cc99d895301c619b47c78b7505b621b407882d513f90d868c48bab23d60fbc1b04b1f89fa2c7c9134cd7819e00d4959811d035a1d743af8cd71a2313f46984cd7872610ec359870d288e2eac8c483611352438c5c2d1890c5213446e8812b1aee4d5495a49a99426264c4eb8a37158629fc1ba85f301c60c544138287066e163c2c882010412) (ReplayFast.packedGroup 6 0x48347cd927488f311e45728479006a0c847a78a6d100e29541b68add044e1d94541831b158e286c4ef899b1ca62d1c57b8aa907ae0f542c5834f01fa209c7f7c6b90d76226c4fe8ff10b6d201e23c803506423d3c53680670e1a09443a98fef100e23ee54b8add1552121c5758ac70ae617d450d89df1336230407f80f701fa35c426088fb08b201343358b0911521bd465ac6bb165511e68248067208a1d4c01a8f4f196a22041fd8478996b140c3bb876f05021de465a88490c62514c99086270636053c1cf4e53900e126c6a98e52a08b4114824c7512779411603386d7006a3fbc40384ad139a1b54440935507f6404e00c801728565112403c80700693fbe28186d50edd201e6e98807170a0fe426880769f4f140c4e44f4f87ee2202679c2ef173b0fec4c5d0bd0172006c00c926b002e46dc4a6831b09eb162c607406780ce0c843ae80350e1a13d4575899b13be286c56e8ad315062b1c35988770f663d3c92486f119e62e74536831b1bca08b44c08aa90b1612342458b5919ba19bc4c58b049303260443d4b9d90f60bbc5ce4d8583ea026a27ac067064200d443d887705de13d43ef83fb003636125d0cf2f0c4926061778b8509a22d9c8908d76837306e40e1814a80cf019c572832100ce13d699987511091019e19084f50eba1d7c01a870d13021ecc3f0887117422bac4cd89df14362b745698a83158e339435992491e9e067c378821d18da29b4033831b1bca08b47f78aa90b1612342458b0516b2262e065877f0d9e0aa615487fc80cf087423e8c6d0d66262c3188ac70bd62a0c50d89df223a174463684fd021e29b432f8a3b063605cc1b7806701c6441a5d0c3210eba13d401a89810fc221c43d9875f1f4a3e9c9068d851a2a3fbc5d0946d200f50249834ba189621c345d0884c9fdf18a40de84d09b0b005c00c90bd1f9650ac4274ba187760ee44248ba11b0a281c56794810f0222cc48b8469088610f43784d858d661dec9248d851f013f2e00b8019219a25327d3c6311a82345653c8a7f131a29da4c0c4f5006a260468a4fa595b22b2c53d94291f471dec4274f81a67e3ca45344b4589fa2d12797c6311091260619084f50ebe00d43868981110134c61fc88809a5306fc4404d15910233de1fc8d28990f0c242174b0b86f610bc4d0c1b706b926061fc83fb0836105c00d80170172025400c894d0082008c359936525b5201e1fc8b851aed13d619088071abe1d7c01a8981134213d444085590c5e2c640c793d09343357c1fb84f493172a0c5548fa714d92606190880726661d7401a84d1093644742e485590bfe22041fb812b0c5218c49cf4807864200d43ef8503100e2774407c5330c49201e28180350fbe1dba390cce315510c86190872115b600d44c0874b0d0e4d0c553866119ee2a52390c3210e9600d44c5882d0e421984345868d0d0e484c3a5878f1a624bcc00d926b215e005c05c8d1512ad1c86190898b006a440c3a5874d0e1a1c844078b0b100e21da407c80f16151c863e4878f23b24e643b891730532268473493f724d6005c05c91b7126a00dc4ab89431222121c113836d0b16230464381b10e421bdc41186bb217e38c42a588be9cd310149e3809a93432d4c03b498b806a2604190874b0d0e1a3434586611cd2484c3e4878f131626843b893c1210a4ea414d447987a60fdc1fc8478930300d44c090ec901706d40c4880a930300d4734898107f60fe47974f778a4a18ba797cc1d276139c61db90bc9cd3223401a4d31a72e390c0b28b3c89af22144c04321864200d44468d3109ae364c01a888d1bdf1f5c43c4d31864200d41fd83f927fe223460e4cb19c8645ca26bc87d0f922b8a190c4d706422b3243acd5f09eb2a8c53e8fa714cd0c8601a888d06420fc443a83c709ea21e4403886090eb00d419083f1111a335c69884d70e1a22346af87f315ae283c4c78aa315ca2b043a890d710ea34b42c585a708ca1d645c58a4f12da32c433086ab216e1a9a658cc5110fa39a45334321806a223466b8d3109ae0c844228d5f0fe62b5c50789d3131e2a8c560887514fa162c3ac8ebd149e44041038f351bdd0c863868035111a335c69884d71abe283c4e9898f15462b94560875121ae29f4696858b1092118481491110f0e0c846584e698f662d82727ca0b295627da6f3c0190036253223cc01708f121d65668ad715822a445519213090e11946a4869f10e934c63438de71a61373e6e78a8c868f1bd41a388268ea31d445724de78b62134460e90ed0fae4f2a6e7cacb1b0733dc54f4d318d0e16c460e90ed0fae2e1403b4d11880e21e266bc5d315ea4f4c3438d7d0b952e762048ce4970b1a1c0e181bf0c5e2cee268933889af00d43e484d7101e1e44631803509aa1de443b868b23722cec6724b75870e10da59dd12321792cce2018ea501392c7ea18816e89af00d43e484d70eb22234187881b131626864c0868b0b05262e03d807d28f926063e4887691f733dc56e47638a0a2cca26bc0350ec623ec3e4888d09aa51ec4c0927522ee307443c83d307f2135a4c0c7c9111a1354a3d90850afe45dc43c83d307f2006c26b48fb98c600d226bc01709ad16c6343887689ab0fec346887c852b042c021426590e64814317411d87620f1c9b940cf862a2a1201ac03515ce00d408e8ad515be278c50f92b30e1a)) (q (ReplayFast.packedGroup 6 0xfcc4b147af8c06014c68b8d5309d513d658684f506ca0e241bf838b183e1ebc5638abd14ee274452447af9b3e1ebc47d85cb025618a247dc5d30bfa50143238c768f5f3fbc32390a289eb2c343d784f5157a29dc55f88fb153913d658687af00ce224c42185d309ea29ec56e8acb28522a8418a858b222143be3d98cbc8f5f019c44988430bfa18a43128d8904b6174408c8d8700f601e472583f31aee140c2ac854d0f5e205227ac067161a20c431490ef28a60c5427a510387a62f8227ad46f0c8e13d48fb50ef9126210c87787211ba241844498d4114e619b4435886707a629f43d984371c960c3497550ef8ba6180c88190ef1a82394a586c8931619444ea318ac6a2072aa499189bd152d2c36033910307120dfc1c58f7d1c0e29045138b0d14b1440e42190ed061e307c2e98631220617f43008c76a20718c47be8a73150a394c30190f399c6289a877cd9115a937365378a5b1b9a2972876d0e721da197a873c53321cd43b60cd81950871439e295881e98ef3df463b8a78a1c72a746718a2ea1473df44bcd33b12f13fbe5548d9f09ea2b4a7f4ccdf02851d260718a3480cf019c414874898ef3df45208a71144e119463b88250b49364654c8eb919a1359e5518f8f158134d606e90e68e931d245d0ca7b15ba50a46a0483f9aee005c0c8474980ce20ac3a480671ace2e8441f84d10bfa36442e4483f907e019a5d0d0e31ace1d240338ba11fd234d45724fe980ce3fa40338d9f1fde1dec359875b21d2346c5224fef8d663e0453f4ba18e921c348518d6700ce2e847f4cfef15992e8638687491ace019c44588770f663fa43bd887b21c633cc2ac8ba0a1c7359c7cb8066a19b005c4a64fe9954a4e045494d6780ce3fa43ad87490e1a359c41c8d849fd31d248664d898c52189412d93929acf359c8518fe928da362498350cda18e4d147f8806126da2b52863d45915d931ee9998ae518f62b3285fc2eb049d42de57587b515e51c863908a3aa15f14cc3d84d679ace428e6b88ad29acf359c5768d2b15a941b65288acf14d22cb451b5061955641766718a3ca0930c4421b5045a8462b525c2c01926e920fe6c2883f10f6328c43b8b851a7e0bbc03b4c7b95ce429463d501388ca2a627f8cd83150935c65638aa90baa2a5c2328d709a6b222c69a4fef911621ec43b83f907f61f7c6f3c0171bcd3e5e4458c509b0751d453f4d679dce359c54693051b05359e43181ed214a2a4c98a89bc8e931d240338d67186e29ec7cb80669f3709b455447498e92019c5418d67186e3e5e3ab8f7c9e9f1acc7694e4f83de01123a4ce4f0e91394e5398a711b9a29da6c2cd850b95393e0338d67186e1d5c3aa870d1efa25cc4f98a41136e29dca298a7112db25b43598d2d0bd22c9a3a4c0670e92359c61b875726c138ee5738aa31582373633689bc9b0b172412d8c2a9acf019c3a487570eaa1c345668a9108ca4cda66bc3fb2761328e43b8ca310f5135636a84d4994711e467e4c2b8c4a4464317416984260b1a033c169105a019c59dcaef158a281632393c482d3019c5718b3b00ce00d43ef87e127fe0fec0b489a7910e21ea0b4c03500ce2cec3ef87e127fe2b44190875f15d22bbc3bd8a05241a18a4312816902be13f43b489a700fe0c246e6828e940b019c568832114092cee0338b3b15c509c60728270967700d45858067064200d44408b3b163618a40df83f927fd2cee5688a0595d22bbc3bd8f2e90eb0fe41fd93fe80cf019c416887493031564284487586421d745028067006a2cec44389811aae21d259dc067161600d2592c407110105be051801f09fe05bc3174a0580ce20b4190875d00ce00d43868a050f661f7c3f088871aae335c4c08d9f10f60f4c1fd8c41002e006400d8d77017242bc85e926b236e428c49a894d006e2444970858b1bca08b466086b323963d8407f8b8b1efd2c7e5308f1314492c2e4438876940b019c01a8877110221544298f8d0c52483458d90350ee213f4a0793c1163d23ee359826c8db70c549de8f9718551b5e2ae855908aa027a36ac0a301421faa257c7830f022c92256c7df1cbd019e03382a288f3157489042a3a0922b9208ac0d1194618bc292862880cf11e43d980670dae0c8401a870d0fbe1f8425687530db6354c08a8af511f612bc58586d51552266c4ef8a1b15ba2a0c5638ce514aa067c700858b06e6367c53682a3044e28141ea834f01fa3fba36acaf50fc21f7c3d994390eca380412686d50c621894314876d02d2361236aceaf1b3e5044a31884d1092415472982b30f02350461f89b71482296480890e9226e1b52585c6092469045621d84d11aee06f408a8119008618bc126876d03e923ee90688079be6201a3b2c01b20251b5685f88b2895b11e401a87e10fbe1ecc03383210e1a1d94128906b167612b455488fb15ba339454b8a6d1c7610247a744ad80ce1b5c23c80350fbe1f841908765167612b44e686d50e1a161c3d9901328722c2c3188fe9285218943149227090e1db40af81690dee01fc04d821d282d2c2e386906b2872393c426941128c60ec445c8b0b1ca650f46a08d669ca73eac53d4d67805a367c8358a71227a296422c866b06d635a46b34b0b87f623b41348b0a9677394c03b8df30c4a18a40de8b3a9e9f03b49004e53806a01dc5c2880709564e74a3448078a0a) (ReplayFast.packedGroup 6 0x224c187875707124cb48769359249a18a403e80790f2a0f0c0b59397103e10e404a8583189e07726e6cabf15962b74a148a650b161754a014d919b223c4c9978a3c9927324c6e652838baa298c56a866d219228c49978dce9a8717542c5932320ba4cbc9f94c8190620b2c1f5837f06b60d742bb807b00fa1e4ca1b92eb00ea4b4c3ab932d200106464158831059606446a1888b07e221ec43c868b0fd60ba44148ac126660fc404c8c81074d417653690df147506464158831059620a46a1888b07e221ec9b78b33273a4f2c3309283003615b46bb8d95002e26f4864804112ae46641c586030321350e414882b10620b2c79885d527ee191ca008d43263a4c3c82e540190523cc4a00940f86fe301ca02c0ed1f1d5006323858b0baa50045658a6528070c4c8885401a80250646498acea7ef2b74579932327df42dc433530f8eb64c3c3d753dd8a0618b29beca352192299a73ece7d0edd39a69418e6924d54a0e599801925064df29e8cb4500fd2d8e3d890af16c54f361728276a2cb1c648b253cb966643e49be80b89b2b02546bb8d95236d09961328776a75742d414e539f99c642e4078939e897b122c25e53a7915222bc027820304bd12b63bc8ac1166612b49c0856ca74b28dc8068889183a4e748cc539f8c8a3b429cec68d080a21ea7a6c7811e994e2e32481d10d554e06202937c967b43349be8de716672ccc0b68b3ca6fb05aca448e68a19b100c941840500364332734c0a10d1a39a49bac505089d2cce3f0829716664dce2828776a6df1a2c87c85030fbe2c643178df3215e0e943b9536d9be642ba9b2c4030fc21792680c35d1a020d8a9b1c86b10ce0f4c3d98ea4a6c309c419a53598a064e2c65853499abe209a9a3c1ed153d4cdea008a6c89b703fc26d4def81fa2cac8164a0584fe09ec16f824e9227101c6f742cb92262b6c16586b315a22b144168a0515dd0b2e48982ca9b930e246e44913922620a45d086b310524b6c359882b28d54cb64498389061e396c34d81c71c353fc641494529b5720746d588169ca7005c00d801910562532489c913154209b453d491392261984729932d1fe22aac61a8aa49fe34cb4729826d10522a0c4158ff0a65b1a34345932d217a222c1fc88790fc229f2996c68b0d1a4cb291bd26b07f248da996c88b265a15b41fc88790fc22b02996cfab0131394e414932d267629dca299337150a3c4c513932f1ca54cde345868d265242f2996c82926594cbe1c586031f794cb6136932ba8722aa2994c3f91bdf22246f7530f8c06014c3ad8ea70d3607140dd8df0a5e7167c19b4957802e006c00c8956a46f48dc43c52ef9ef609ba296c52d0b094b6e4158a78a2bb0c241098c7ea24311c403f491389ea2a0456d912125b5236659588d91226457428a857308d144863598ad1105a448296dc4f505970b2c5404c118b02304296bc0e50c92169a95acebd251622c479b92b381ca169a945c77f04122dc28ead02323a935a638e8d68a4db218c9ac52658bde3632909c407242549762fd92649ae71ccc6b95205838e4812927c58d249d458e18c91628b631f642d88989180221dc34880970e1602a4173877726aa149c0a8524b869a03fc07e92ee86c31dfc1b0499597ae2652141c54b050526d62ea89b481973cb40654f69a0aa3da28edc5df23b530be2fd8c2e9f0705b47c14bdb807e2f6a690c3031a412f5697f8bd48dbb02bc36e523b87da521291ac1bd26c5258e00d8962a4271f9493652058142497259bc76b166d30363478c0ca3bb1c448ee4ceb8baa33aa114c6bb04513f2e00d8fca98db0fd463652018e2a50528f7c72325b54476343911ca2c716448b14f99848a3e6234ec8910d392cce3f08b32a3b30594a1851cf862a4f728d3d3a5241917762ee91a699df0dcc6774f91848a3e4206dc0a501b546ae0da91ce9e1f0b14787516f916222bc5828229165531fe1c38c7ea2bb162c78986a70d6219bc0e9514b915e3dfc595866f27dd44f67ec846889131c5c8e5826f04021df47bf88af0f6e1224595512f81ca192489c42298f7208a437944f18f6e2c12226c44d0b6e19ac2785121a1462b1288fc78f22e544663888ebd23963c2c13750a39f562bba27ac82909e93b2e2e58ecb0ba13fbe23e91aa9f4b03dc7c74ee3a5fe4cfc5528a37262a3b8a2bcc5fd0b9615e42e44d4395da2b545558adf1592350c54c4f9b903e39642c144f5905613d27bccc4104f932ce2cb8cb281b303645954f4b8c063d2a708c38d108534563dc89f099e7509c0a28774986f0e2c421402586e2009227ac4f5013230dc67983891a2a51b4a1493070c8e1dec68d8a489a2b35047084cf3986e345427a888b00ce210c43d83f907a621dc7cb9341029e18bc2ac8cf30bfa01dc0df81c3267218ba61bc4f516ca1f5c61b8889183a21ec1fd88fb802e006c6fc898100f614948a544f589ea31dc27a88fb1e632b1c55e8abf1ef22b2263bc389269923ee27a88fb164f3e9456e4b0d80de28f247dc4f5269a2c345418ad315e62bac85b86b30e1e23ec4a2cb1714d923ee27a8a831f3631dc51d85ed15d62b4c50d89df133623ec5728a97142a345c6a987790efe1df4593920d0c4a489c4a28503288e0fcc6724b278c622c9a63bc0670c021ebc6c24b0d89ea191c4e8cd411fe123ee2fe85cb0b923cc408c849b092e))) (q (q (ReplayFast.packedGroup 6 0xbd441480cd00ee17f408586850d1220ac0fa8893265e1d5402a824b1bb2006414983ed060e0e9c91883c30b8a3872125c6890d0a007c0b68017199220242e3940083eb31ec560410b832201dc2fe8829019a15e46e685c90b964cbc087882b0936125c08a8d77266651dc1f68293074e0ec49b34077819a20a417a85790322016403b86610d0a1a249938893105607d4125810b003e52841f68307049a0bc46d58839107648ec21b9231078a0e8c0ee84f901d2052431685c725d909363d9941c821712ac085895a83eb4c7400c83ed05262d541d3410b912605b400b880907da0c1c1e283af05d236ac41c883b0b9a10dc08581dc80ef20a417a8579032236246f9882b043601dc00e842707de0fb412681f5074a18bc765825b023618042e4442780ee0084066882b05ea15e4414931d084e224c0c88d890c624d440b293930cbe12ac2ae854f0a662054386843b15ad250e4c789d3141e2cba2e7c9871396281c5974077905206442bc8d891be603342e783ef07da01dc14e894305763a142508d3a928705b400891fa8b9f033441582f50af220a498e8427112606446c48df3278e113c9a882bb02ca4e4c32f84a100360c1c873883b16aa48ea21dcac1131e274c5078acd149e25b454844279052033470f42bb808e010c2e840cd905215e40c884270bfa0aec99780cd0d0a1a248a9894312aa3a22066c5cb19ea34e409580cd26a200741f7811a8577064421385fd10520bd415d86850d12250c415896307da0a5c2f28577188201f427e821b0eea4d6c298843b1cf50aee2fe85c90b96126c24b80cd05324b9c415896307da2c442f282bb0b8b086c74b40cd8b9e033497483ed1f05109e41482f50af2064441585c5084e1a143449153128619744aac01907da4cc232ece7b0c0219724a1c6890d0a4ba41f680168cbb250c4a689b1165a2552213c1911b1237cc992842700420a649ac821b095607d49c9824d00222022213c191084e13f43c98d3b2732011a2e2c8291056064488288291345109e0c885c51b110bd60c88829071215e44158b370d0a1a24213936f0bfa1d6c7de865d12c60fb41818f4b26fa0a4c11982f4a6fb37640b690b5075e08649e64f4b80a631fc13e895f03de3d2a9b7c3891766004c18787570c02015c13e827f012e025417282331e97467c1d3442783222cdc3448685105620a41c4857926de17f43ad8ddf1f7a3cc44b183ed06060a5c2f283a70aee0ebc62083b1084e13f466f82771e9651e40fb8779088e4fda9b7c191166e1a24342882b10520e248828013061e1d5c8a9860100ae09f413f809725d2393a882c6890d0a3cc44b193d507da17949ce94ae966f20ac0c88829071215e48828d89166e4df2882c82b032220a41c485790bfa1d6c67a8fbd0b961ebc095935107de0fb44b14b37832220a41c485791b124dbc4d1c82b0322268c59b829923be44143b8850307da1fbaa00c0d3078a03aa9fbca6d062629b451d93f386d234229eacf3112c60fb414b92e928ee14145948777273b1de43d9939ca74b2b74a148848a73b25745698aeb142a2a5a9becbb326df224c187875721d9113e05180a102d6026c227829d0a4a4be24d1c1911a2e15e46c4936d134651dc992d2e902da0fbc1f68bd300ed171632f81650c5e3b2c28280428af30fac414819106fe301c08c8e6f06b63bc441585790d0a171ca308c4127e20b7c17285e5074e0ebc91886231ba2115421b846b11262eca2bcc5c507d620a4415837f03223bc460381190af24c941ad936f26a237445d9889308662d561d892d28af317f42bc8cf516aa00629b7c57700fa13f4926853323be01d22e2c19106fe301c08c83eb1cde0d6c2e28d0b197e0254a2584ff094218bc31281651052197c295852f0a6615844e6865d11260c3c3ab881e983b04441c28c1c860b0c1411c827c983b3074778480990120eb28a9c50529421f348a9532594762b4c52a8025152d4c765698a9708ca4c92987c1191aed3766744811b1bb14b4e3a8884c9a774e4c31745c58706342c69d83831a161712941c58f0b5a48de0359103923211a26e6c5c90b9634e424d8dcc9c7717a42f68a2889cf13a427385290b09387e4158bb29b9b04ac6a1c62f1c3e18a263dd33312ba2b925d9cc7b15ad171634286890b8a02545d94d3b8d0a1a249ea4d0b87fa342a69cc5c90b96114c095862e96232c448eb8c938582086a59bd36d0c5218940b58503166e01da640c2c516c531260888c4890b7216c91184fd1a71307604b835e83db010c022835e832320c4165819103da222c1f8887b273a1a2c91b4697886e10c40c981dc83db0644551819103da2a844158a9f0d6620c41658c8114ba0c4c9698a45040e1c541b3828683db06444158a9f15562a8441481ec8323064444987f310620b2c34b83f12652307443d939d017219846ca856d137a43244ab932f27491a5e6a18ad71a860644415869715824a0c573866d19264cbc9be469790620b2c0c88d430d2e373471d8a8a8d2f0fac1bf835d06b64cbc0599351075e42d434b8d3a9b9b20c416583eb06fe0d740768d431f1e2b9a6a1c191105620a46408dcd0b16350c6c8cabd22fa29826a1c58b10620b2c0c8882b105232046e685d51a86191c9418d910c8e1754449866d19261d5465e87b31ea60c34975807b078a440c8f552d39052) (ReplayFast.packedGroup 6 0x28478384cb0f8e522448244cb80ee090420a80a105121a240b581c70e7a4cb478384cb1a2e19842e18c77075e1ecc0f9870709524cbc43389548b87028462e44cb8e7a008412387030f8e317220ac0770512090439e8d17082a109e6378018882b01dc120873d11260a2468b8bb30d36170c421837f1056127c21384a508e632dc69c865c84830a2412081c702d601dc0dd80a1082a1d1485a88331076412220ac82b0512090434484151052028c33084cb0f5612a42298ea30c6237cc857876f0f661fb23d5c28904821a242658ee7038e05ac20a948900ee071433087010f661eac04d8c1701a61db406a8ea30c62219c6638aaa8f57141422a87ab1d45132e14482410d12071c0b58415291220a40e286610996026c0698577216a035427e8b631d461dbc31887b310ce2aac98b8cc68fdb219c5558ac915da340c54c47ab8a5e11ea265c4150a0a0a241208077038e3a8c24c84550a5e15da20ac2890482071c0b58689014201dc62e80a101461fb4010841521a631da23bc2b5053909061208829051201dc23b87371902132c3d78018899701dc1448241105211dc39b8c81099615b467286470c473f2c42444cb90521cdc64087452936155c2af8e571f4e091c3bb8e6d16c60fac1bf83a3293911de68b847317661a6c25285c325d23a244158c8100310906414807704821cdc0fa424180ee0a2468b8473271e21044f08bb319ea0084a4c8241075e0e9c415861f0c4648c43d58c93071209f426584770b0e14d267ac0770512345c239938f1082305c67a4d3b94ba15e42db4d399082305a68bc55b0abe1c02640c9910fba0a5c3bb86231902202267ac69b253e2eca65bc69b24e22eca62ed3ab075d2db600b86d693c30b8c16f870290830b9417487028fcf2a7c53187e71461203e14887950ee11056010801d01420fbc3f68c5c874b05b44208b4e851301dc1d2873d0512278400e802118de203c05187d1188e2cdc05b8701046e090c0f9926100b20484449881d083210542078843075a3fa43034b298dfe2062588cac70baa2aa24f0c077074a1cf440787d116aa1c0431784a31ecd203e1d2828900ee1cf440747af8a062c421d2c829074a27843d74b118fb62db24f0c0771056395c281936d0c4921067bb8d54874b0a241d283ef07da0062407c3ef08e50e96144807707de0fb4239938f00ee1d0c39b8829051221040b5816d074a203c906936d1651210603b87430e6e20a4144862f0c521494282936d0cbe4d540cc8f830136203e15d8cb688e72ecc04b8b670e05113e0cc88091f050a4e17787ec85130a2441493c700ee1cf414987d1166e2d5438084a30a9e027c6fb88932462203c40a429380ee1cf4420889310524f1c03b873d05261b5c2398df3089e2ecc00d8499060e1f4c6d5484198de4d4c00c46d7808a011c38344738c4a18a40b58bb308a6011a149d3c719ea1f1c72189e102ca2ec2144c07710524f1c14482930146129c2e485d10c02046c1bf835b105620e41218d170dae1c02149c07710520a24415884116224d440b5938f052611cc1d34c7b98f62b02588c07710520a249e3882b1a7221069e380771d2e4db4312920d0ed23a9415d428980ee20a49e382891be62c4405180a51056387c69d8d89166e1d141888473108243841c5949c9b1320a49884d3b80ee523468b8b0f89462c3a588cb1110520a2441593de96230a2403b8829278e08e4588936d19ea26443a18d3a962320a439b8cf50f3215da144c07710520a246c487af905607d2146d32320ba2aa2144c829169e01dc312862902d63b2c9c78289291a1424a4c807d1056086c3a28b1116d61ebc23e92ff15ce2b049298aa285130a24a52828c9d9718a40b58829169e01dc906924d0786376c022804713c20274383939b0e6e32da74bd3c70472264473dc01b00320aea69cd29f0b9220e469c4e1f9cae40549b64dd9814a028c74286249b9b0c4c5314d89969e1f6c9068ea5013d33d69e382391322006c00c804719e934ee00d8cb69a731c1c38082ed0fd933d694c8e94996f12a474a87dd003215b46728de7131a008a63dcae1152235bc5664c778e0609040f993ed238931763858e9503e64fb25d9c70718821c02588c74509522dac5884b558ab215543804b378e0615743834b118952011438349d182d6070c9a849a3887628ea4b6c45108da027a4b1c2c3043125565558a6f21be28f234bc78f272d0a265a7829305120a3404e45c5852243043ba45798b16297227cd347154113d61898cb6887728cc51b90a514610936537933714c908e60c8816b278e522404d41918142028c9ba4077832201dc34390cf09e903361f8887a80ef064403b84f50cc21a143448829049a17f411c8893265e1d5400980cd1efa0c1ca2a9453144e17b453e87cd1ea508e641588290cc231dc4b182391e6250845428fab15e508e62fe8c1d07e60d741ad85c704720b7c02a84e710661a5a126c82b1052064403b84f50d121a141268427183e3df421d8c5d14f110ee60f93451efa51544b989b713e6514c5388a4112da29e2213c8930712004c18787570c0236ac02b8f78849b20ac414819100ee13d4344868518ee258c5d9824d07e639bc1ad93f105ca0bb49b942f5840e0a1a126cf312826191c4e88b268497038c19d410b860e0fcc34b40cd9efa42f203bc1910af2)) (q (ReplayFast.packedGroup 6 0x29f4814904d1fb2408c7125119a0ea2b5a794ca77157a29843598f28a0eb1f846984f318342100c79887d7110141ce3888acc9faf2afc38b8ac29e6331bc59985af15ea0b24560875115ca2b84424884d209a1e043c191371c4b19bc33589429b2719bc83945b5834234e2226c66f0d66162c2da80fd0dea11345844c6f83420fe44d34b938342100c4d3444d88c21132346c66f114e2c1448c913d27461a7ca1d8f368d171f5c5ad46879aa24ada265c01f06421c2a20ad13f10b241d2190c4531bf10686345868d034231bc04a80170032011c19084cb00ed0c86346868b0342006463780170ada1a1c93586611b2610545c98ce528560c846ca8fab21790c8605c8019002e011c49a8911006e01040ff8023064217542c589bd0b4a255c22b8efb09c907fe2ea858b0e2e34942d28ee90a2a331c66e899d19b23f8c35580ff091a05f44f881ff04523b425c9c1a10d161a3420a80b91b2615b46bb809517262114345868d0d0e49ac2ea801918de005c49a8911006e162c33091b71c4a0dac18992d719ba03f441691191bcd3896345868d0d0e49ac2ea801918de005c49a8911006e162c3308cdd133a20b46f392d703ff03f4246848b01fe2c2438b85d50b161acc75e81ff0f72492220ac1a10829340e04a8cd38dc64ec220acc6f0d1a1a2c140c017003210520d0ccd3034201dc140888b13112cee3a289e0850301dc3f0868d0d161a1c17582e708e61b8c3bb87431c4906866698b330d0e4c949958cd303422ccc3438b3b05962bd41648661050241343308cd30d0e2bd49928b3b16660b2c0d082810b161f848bb82c915d6286c56e899b13be2a0c38b8f310962267466e847d01da08fc2de931d14aa0c5479a88270b164b5c4ce848b091a337435986bb273e452c3228b2285031f848bb932516662afc4c189c714062b1c53b8ac3133a337423e848b01da08fc2de931d19ea518c5248781108e19441b98fd68343334c599868716764c941fc8af50fc20b243309311153a29cca378aa914ba06846818aa483430c6c4df897b1b76212481186a70d561de4750877107ae0684140839ea623334c599868716760b2c9928af50cc24c9c1648ef5209b191c2c58dbb198e267466e904d0d4e1aac29d93109deb286c56e899b15063bd4536532799a62ccc3438b3b05962bd41648661157e260c5018a6114ee3bd618d84db8b16209c35d899d09b63372681c88d060e0c8440b881d0ef2158c77a4b3b99a64c945998b3b19a64c943438b332656334c3438af50fc219846818cf91721340e2c58cd31a064c943438af50fc22ccc164868d0d1619845eb899d19ba413423e86e31766501c10e82e50e1a1dc43bc93272662257466e858b15d629b452a8cd901fe162c82692d71e6a3a847b486af1f7227c2998ccf5158d4c9e5eb8a7714fe2a0ca298a59270a290442586a701fe44dc5f28ea0a64b221c6a5531d8b1602ec7f1809d0b52115c4e644898d66122298bc60900aa3322960cd6f1529334e66991bb80ee222c8dd4cd395c61a1c5518687262e2bd41fc866119a625f43eb888d060e0c8440e856315821d443534193886210dc91882c503260f4277ac84b0d5e0ec477a4cd38d0e4c5c57a82c90cc2334c4e98ac115ae1d446638cdd133a1aac092848d03464b02669cae1262e1984164868715ea20b457c8cdd01da4c7481d899d0b1641345eb8d5f15822b5c5668a6717163af40ff864919a6331a98ec88707f21a343459186a62f1a1c551868715ea4c5c681868d0d1619844ce847d176646f439c81f4a62f46f4681866119032b843a88c80a623068c09289f0a5db2afc38e8a8aa5d33a5c5478729159527062c8858f1e3a3cb444f891d1382123c2b586a72876191445949c18ae62704a1d88ae83ff122c07f80fd22de27f43bf81ff0d9d1c263a38708a5cf3b2c547872f15b14a266a08a58a4e70c3440b52618bbe1aba926c13113cd43868708434a3f7223443b5049a09218ba8e3c4051101454e8808a3e847f101c11f8362a20b0e040298304a0a341444f550e78e56294286ecad318162b724a5caa9147629b41ba894aa1a7028c2818df8a19f2b748918a7aa16b2a048918aeea0bb374421750498aaa114c6a14e63870e398a81bcaeb076e29fa7e5c1cf1d41145628d85150d4d1d7e3af805509c93e0e9c093fe9c4329c453c8e2114e53de690686250c5213f40af8e4327e93dde9068629095606f45cd4f67917640b27a5d44107393cc64ef8ac7152e2aa45759037090e36fc75f85730f6e130435781a3024e27c2765c7170e3a2a4a694c6d51a51333e2b18cce9d2f1c4438e8a8c9a1f2be46874413882642c270fc78715990c2e185827f058620626c4c3fb015135563978a8c858f1c945684263861210bc13182c69a730fe484d4d0fa66609ca681c88d237533d68918a76961f2c3c00d4cb783b2343a649c23b257532065718ac11a4a2a4263bcc2b0a12350c03d8d8698df1a2c346801a982f1a2c5ff4b6391161a348df49e18fba471a1c1c23d07064a224adcb5508a62eca4aac5051bf12416539933b14b24374513416f8c5e18940c7816e8cbb090432e868d080a4d4a3f6c16b0f5710142e1465d848201dc44583f1219e48cc9d089890d164daa265c6e312b5105693980a88513100c84d42418512105403b82410e7a1a2499681c702d6) (ReplayFast.packedGroup 6 0x2bd4593868b00ce12f42c582a906463eac57a8af919ca2b4c86e8d71249211f410e89cd18da380498b43238b162f5c5018ac7157a15b456186b3033e408c6958d2d104e2e2c328832322dd0aa64c68a768197064408a8c39173a02ec0c888f7187206846878b27019651bc5548a7305522a7a065cc3911ee068405d81150322343c57a8af9164e1a2c2c58bd71e5219ac4c680cb1316191c8d1884d2052067c8078849077214744588b0505522b3c53189a904520c6c96e822d097a37bc1a942a98d6634ac7c040cb95ea064447b8af9164e162c794898d0cd62f5c34581a10c1a286c5758a6d15a6364c75e89e51dea229c582892b089a23042458deb06363794065877f05522dc24f2c7b913c926364c68a829a1f2234a1a498d94f2263453f4c39817604540d08b599bda1f646c44b4583e6091a47bc0bb11ee1f7c0d085031f1a21da47bc8f7022a49ac4d3c3fb0342269a59ec3fb1bd923de47b81a11aad2c666f687d9081202a247bc82d017623dc3ec87b30342135c0c88af5022a2be45eb89a707a60fec8d391b7217a005c00c856d01720dac6608be9126a19ac25e8b58939b48344e686311ad524a6113825c91ef06845854191817604540d0819104ca135647b8f8284cb13549ff84052002471a0c8c0bb022a06840c8885b04ca39a447bc7df0a062c643178df302ca4f4242dc33f080243e411c8d9490b31f7c5a1426587e209923d7cb450cbd09960c881a1278e02ec11c811504ca2bd49e590f9110233948db801b003215b43d987c9122200dc011942b0e2e12f46f287af0d7e23623d7cce5131a2cf20c8c0bb022a06843d784d5032249ac202885889ab1f7c26a887690b343e4440900124d51ebe19f840121f2390461c8d95167e13f40b58626832320b405d87af0fbe1ecc0d084d7022a099457a8af90322101442d80b88323068408a826510f621640c8885b897a2f5c2c5856d236e005c00d80191bce19ac6c989350d6649248b88b0890b302e40c8c19102d6522404d931910b623da3d7c82d0342471c05d8115110221dc3d784d50b160454866917d236d1ebe8e38265017213562818b1926322164148877284cb37b43ec840510ee02a428187af1f4e099205dcae301762a8c151892909aa0684628888d07ee220436a80bb278e343c10e87b31a622b5c0d093c7022a22043f5821d0f662b045728ae10e2e4c6c4b690831bed34c66af8af92925343e1fb91851a3d24a649480bb0545328e63f81ef049d24a655181a107e224a49578ae092532bd405d84d515ca2b04323858b179a44e456b918320422124494900f01ba299c1898781104e465c45944d589aa328c66b4cfd9a562b3266bcac10c8e4ef265ac36b14b9328e0d08b430fc606841f8811526a64ec2640c36b14d131d645988af113e1d4407e909898d3056c1ce4981866e0ce41d9915a91b344bc7bd88d9199923ee3e791fa89ab2b9405dc1150342221c63780bb15c221dc43d83fb16ba23ea05dcaa3022a2bd44c081a11aae20b46af88870fe6135457c8c6f05964ec429b806715ae2b045338acd14fa162c6a7831b1b262a4443d83d32786293c6ab8a6718de283c4c7882d110e31a443b8c810f6612f43798b09017637e2637c88701992e4e18c90e896270adc14e466b891a19aa4f2c22d2491260608a81a1110e21ec5ff8cd692ab08f495d4929807e00ec78889be8ea322ec59580fd1c7119ae335899c8d1700fc01d85b5918226fa20ac72f0e62290a209c32115d2439c56743219cea420452942c7858e2ba4567872915250b1e3a882c715290ba654a846515a10b8e5898abc822b46ec0d0811507f222043f08ae284e7214c9aa423f803e31ba09fc5eb14ed04560d09075034221fc0d080a505d216d42098aa3014234e4698806719fa310408a92ab213e37e463a813f014a31dc11f809c827f354c19085c90c1613944768054822b2b841748413034234e453e85b5154634c405287b317262b5c38b9055158204fc05d8115173611f457286f70de22f34816803d0d7232d209fc4150342029417485b5154634e40508d3118820b8c3d98ad70e2e33f46fc8c75027e350c4f28980827f06840338021064231bc5cd85c90c1609cc09e813f02821de4217827d12521b9220ac413034216d45518d310f6634e405280a115ae1c5c6af8d0f0de2045423e8b9a88270684174868b08261f8443b84150142029442993c0882b10544aa4c8191c635443438fff09c110563f0888110ee0b9c20a935492ab02844aa809c899729dc53c8d6f14e1104e17484130342132c63dc88719452e4e2e9906b27a6172c24b8c768997104c17480a1014a068484d87e505d6132c599cc77173611f424f882d18f51d463918d54882716d455142e98b6a2ccc20182e90fae374c55142e988062ccc2da80a1014a06845518dd310f63104174841316662b847988b930342100c2da8b331c4a2a8c6e980a10f664f1c38b85eb095f415453387171bca2b943a889d3131e06841b583131ef6320435c9183095e2122640c98f0de21bcc23e8b9b226603b46408a91069a151c0d9943e9a1f1c5c6af86f108fa44cc6874f3196662b02712c1a105122ccc56b4c6f892e44ca2dac5af0b6a31bc1658b3315c531be0d0887f034241d40d08c6f0b6a3cc488c82c91a621ecc5728ae10b5e2bd438b8ac121ae)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c258ccaa723ca331a585c38700a6328c13e46958d2a010c34d49cd83b639424e0c043006926364c688ed934e23b42d349a78b1a162c54d498d95862b1c55e8d611a55262e11d830304f9260624e89718af6139247bc66303fd2166319866310b123b66b086331571236605280a1060609f404b842e90df13e45554107820e07646fe485b9b8a08f464a40d786ea0c6406b48598bb236cc96686a708ae3fba3f6c58d15751fae1208a8510523d7a3d7ca090b511e560218a748ed3164c4b8476590de21c40e44705843a1c123afc5eb15811b6e75c8d931555135e0d281a3069913568098ad4898f081c56644af8f2a39ac40b44ad80362e12244c15b1fd911e63f08b248857483c6da87fa87071e0474e43238fca21da132c58b06d6472c8978ebd0cd6364c59741a183b22dd205dc7d71a21010e02181a100ee02ec3ec888b10ed045622984a881971d141c140bb80862d8c021888b008601dc08a81a117fe4ec2033cd2b1505010e021806715022b14851804300ce2b1405d81a1108a032c26b8ae90eca140c88e847d09364b048fb4211a4f200ba033c043022a068403384d50197010c5714067808604540d0826515c5010e0d080430176032c23c806704222f4c58d90d302c61eba108c0cb00ce068405d804308f2374c1e98a7d0db62b92065c067008602ec08a81a10196216c200918b278e42843ea85590aba154c312862f17361724318814f02ca03b408885d30cbe182c286852f09620c8c35f845103be08444eb8993146e038c2d38f7b085508460ef81a123161ecc08a885b0d7e2b5c10888f7007e12245e69163146a33ec071842a8913266c51d8cfb01c6458c215c58f1da216b2191d18b0f661d7c698821d11d9032e02181a110b2010c05d83f11ba61f5457080cb0176010c05181a100ce0fc49e391331ba61f5485085c90ba62b5c76587b3095d084656384ad1091036639a87008197010c0d0855d1685019e02181a100ce1f7c585406780ce010c05d81a116ba31ec0d08c6e80cf010c4438c16808702ec08a81a10322032c3b293810fd6019c0218409023221ec5cd85cb105e122446c84c706ba0d8c1bd842b049207240f7815f21821b92021c7eb0eca032c0d081150176064406c84890552068405d80cb022a06443b293810fd6036424488d909620fec6e987b31a1e1afc033819f0b5e0844964911d176a13f4282876901da06f4021862903be18c432f817322260c8c3f68d4114764fdc0fb80e30dca201e22b85ac8fdb00fc8078d9f12e629fc52c8a8312a6289c53d935721321c5c1de8f131efe151c4e0432386461fb2108c0bb034204540c880cb0eca4e043f580d907f6343c6e987b30912236425886bf00ce11f43f682110c620c8e1918807222623de38b86f10dee208435c86bb007a16940168fd91ef63b42403cd4115b9084624b91d10c523a8c02381bd02be13f43b485cb00fe131c10886e48fdb29dc53f9453144e29ec38b90651e2512269c0810f074a2e6c7bb8807095503663f587650196068408a80bb03220fec68787ed01b20aa62f985eb145d036605d80cb0eca068408a819127021fac1fd8d0f0fda374c3d98af9033e2c9c06c803f08fa44745da84fd01da06f431486310cbe05cc6cf82a90646350482a899b158e29b456993f706d642647bd84888647504457540d9964e1bc486e86f70646208435986b90d7600f45678987140e4c1c518868d01b2169a46cc60b1b091fb69c0810f074a2e6c7bb84ab1be642bc93a47eb8196068408a80bb167a06423b2c1a1017604544d3819089972b646bd8aca874b043c89a432394f2302c53d42a3899629fa065c0cb034202ec08a8191074a0c8c15143a5838606fc8248b9a8647045405d8dd30342466c3f580cb1666045405d8dd30342466c3f5887b032212945da81bd2011064600b8e7a819702ec08a81a1074a39ec0b587ed0042350a05dc1a1017606440658ac505961f6443b87650a06395c7d383230eee1de457484210e1611f424e8a9511b2257457748d99ade1d423b2c0bb0322068406582cb022a2d623a8c84523ed1c869b085a48647140c5b48fa71cf2108438140cb834202ec0c880cb0fbe43e42818fa70eee42b400e90d2819723dc0c880bb022a0684065832316320fdc68788810f664cac57a806717421c843a886471f5642f4879837d1b591d462b6946319ea24bc423913b1c0228ba390cac71506339457587170e421aec80886f314aa087463647218b164b5c18a8717033e277c4cd8a1b0d7e1c843228e011476506c1ba80e32276342422b8981076607dc6f08f688e433804390444d81aa37f2191c8f703224cac08a8af50176064447b80cb089a0c8c1fd876486472bd405d819111ee032c22681a1022a2d645d08d0f0646191c6a08d0f14b229fc6f586470e2e26dc4b986bf1bca12f446c43238b16260c4e38a0314ee29842b68fd715860c6c0cf88270d721aec34683230f721d42346d02316f24752226c1a1022a2d6467b8d0f03422e845638aeb0cd61c5c5418a6d0636266c50d86bf11021ecc25e844d06d6492a226caeb0e2e12f4563866b14da2a0c4ef899b14360f546b4868d1de90c8e18d8de5097a32cc3a88b2b045a0f5407e8352819723dc0c880bb022a06840658b1907ee343c44087b3064651bc5548a73154a3e8c54f432395f2) (ReplayFast.packedGroup 6 0x6b62b680190036005c0208095008628040d6870d199212b4187827d070e334a0d6c0950032006c00b80470c4606b437c8957008628042b68cd31aee010c500856d03da4ffc00d8019002e01047318387028617fc06a926b0c6644e20d6c6f912ae35dc04a8bb7039636cc8cc801b0032005c37c8957064a35dc04a8bb7236e15b40f693ff107e24d448880371b5a253447b81ad0eb249ac13289e5004536ce8db8043140215b40f693ff107e006400d8017008e1da493591330cc2491a6d6c043140215b43a988f719a73c7c8cc48f78dce35dc04a8bb7236e010c500856d03da4ffc00d8019002e24d44888037161606b4187926b004618cc47b46f9808628042b681ed27fe20fc2ee926b0c6616342d284651bce06443308d25095a0c3c3a686f8999307b49ff80190036005c02380950e1a1c5c38380b896db1d046f146f98036006400b8041012a09f413c836506f60e1c0fb91b70df246623a7cd6306c5188e66980b883db07b42b642818cee30d20f6cdad03da0a0405c41ed9992255c0f680190036005c02380410c46139c6d68043140233244ab86330c0646645b6926b0b263c4a311ccc912ae1d3c3738dad008607b404c801b0032005c6ff86229b5b33244ab8019002e006c0f68023250a36cc05c87b51b5936ce3a186d69b5b2db49358cbd25090a0600d82809993006400b801b03da008c2b98b6d24d6385c49f8043250a19b4a514b6d999220e42b680190036005c0f6802316da01dc5008633105233946958e52999300649bd41ed9b5a07b48db926b1b66255c2b6883f0b16332430191991f4a4a140218db51401332600c801b002e011c0208db312ae1d546644dad9b66255c3aa80190036005c02380411b5936d63318cd89b67006400d80171b661cf403b8a011056253486a858d08ca20fc87b4db38032006c00b882b129a119441f8db31402163441490f719c936ce00c801b002e011c04a870700ed36b62fe8cc8975f1d5c5d74d9b8e7a3cea0f6c01b0032005c1bf81ec907f174c00c801b002e01046d6926b0bb6466441f8d9b1b5a49ac2ed838b233136b600d85d3002e00647444d9b8032005c00d85d31d124e449ff4cc9905633225b6c01900362db26c4c079052244fa6c2c01b0032005c4358be10cc20aee15d926a985f3bdc6dd90251fba30bc45d4d7b890e35e26b8c64715e535ae5ce8fcd157135562e381c51765354e2fe8d4f893e1d0c69cc5c91a2e2ecc0e285cc9a63199c6824d2d8f1e2aca693d0f10e0d343e6098f65021e49ea59bc82506ea0cda4c6cafd094a08f439d8b3712aa427c36b8dc1213a4c3a4a4c9ff0086287a060c58d22d621242d282b303061474457806b1232252468780c10656263441340c18016030490e4d0f8b1a169428e84650f1133de3708b2a8a87002c05f924f210e150c2774cf58cda198c670ca6f0086297a659ca6514de328e3da8ddc98f72bcc3338ab898e705443b74c6fa64229b2636cf3b15c931961718b250b4930e62c58a9c982f3ae402189a697432fa49dd8350973b2a5c2328ad297373e3c5394b85a7de2bca5bcc227090a1edc37b4b7594fe29e46bc8a7a96e329dc5388f1914fd2da607b85e122fd2d8e87a8b598efa490a5a1c0e30be216a259eceff1a4d2cce3fd86f10ad615cc21e848e96532b3c56c8a1313ae2ad484a8ac2964f358455c8633158d2c9671d8a8b0be228ba58cc3131b51263687a87888dc342a43c4450995b21424534859322f9142633185d5071a1424670835c8a13175433180cb15b226f466d8a9301da380c20e8df0881f2d5428442c1838a1a52109c8a71242162c66d85b71b36002c2484107a2ba4482022c053070e262c08385d30bfe0112083c4e90372126493740458426014c1c3898b020e098404a81d9008a0c2463f82c108710116083821918fe103c02983871316098404a83ef0536070c0ec814301aa06fc0e383fb0426380c13186e1008a066424c87010d0e13943d9862708ae3aac1e9886d28bd1b8606a81bf038e0f4c03f80e9003e1b84417913f26123aac59f90348dc31bfc34384e50a62319443086271319098613e827b06120862083c10707f611ca083d15d0526014c58d838713161b848e283ef038e06fc04d8261020e01fc23886e52182350c59246e1a2ba0a4c0298b1b070e262c37084e508ae11c403f804504f6098441683ef19ca15b48d1926a808b025408380448dc30a4c1c380530dfe2d9c13e827b07de0c241304293980a2bf41fa8b6684c307dc1098e0300a62c6c13183871316367c20581d90386050c06a809b01ce01fc41683d10872098437092bb0526431427e8b1906720dac4768a60964b3aac9f3421384c6014c1c3898b08361074639827d18fe02540dc81c307de0fec0e381bf0ba6180c2ff8143028a2254109882d04312c6e24c846d09c9084e06a81f700fa01e410980e9003e439427286ff227e14246cf862f06724dfc58c426380a60e1c4c5830f25b231fc04a81d9163601e416182b70582084c13184390372070c0a180e921ca2c9437f84cd06152c96272880d1d192c6e029830f070e4b6463f823716360764639898b00fe08640838e4f093211b42728b25034210e40e1819702852c9640692ca820f0e1c0738106963701ec03e8581043211c43d28b2909c925c644383fb08651256235801b092a)) (q (ReplayFast.packedGroup 6 0x28ac5228a87004a2a7a1e4c86715e10d46569872714a90c4615a8310868f179c6a2432588421dda17ac955131a08f457e8b6703860d7a0d6c6910d1e062a05cc03b007a32944d940a990ce0b644354095870e2f62023c5df0d5501062048016806f119451440238ae6385a00dc88b1a9634fc00cd1c103d9005e01192850032006c00b80470316340c05c4023a7620bd4433866100820c946728019002e006c0c580b901521f1c0119021012a0bd44348d77072606b41ef886703660f4c49a803721fe19f449f8b050aee24d4488850d230622c2192c0351fd6006c00c8017064a005c00d8019006a20b40f6818b01724ec417a8d7710d2219c1e98661063e1b5c3b384d11c8249ac98c90ff14010c7e0c580b90032006c00b80470f8e3a5218ec339066a060c159912c85eb006400d8017031602e402387b31d290aee28a85a483f31ba4874418b8032006c00b82bb128207b49ff80351fd60dcc6bb809503164bec0d6418b83da4ffc01a8feb0e3e005c00d8019031626b41b98d77012a0f4c0fc8313279d0aee0f693ff006a3fac38f8017003600640c589ad06e60c540fcc82d129a1acc17a418b83164a141c982bb0032006c00b883f03da4ffc01a8feb0e3e062c9428935122200dc0fc886910d62f9c3e084ad06da089c9e183510322208c18f831d14420d1c0d8843d13fa229c2d2893d0c7a15b20fcc0190036005c6bb8095035a062c94281ed27fe20fc1e488670f82006400d8017126a24440fc8cdd068a136a0fcc1ed27fe062c942883f006a3fac38f83c917ee219c3e0801b0032005c49a803707c22c14113836d186a0aec5c188cb12221a0437a91710dd62094796858f069e123c081804b1ae609740fc86dc8dd720fc0f693ff006a3fac38f80190036005c11386f5122200dc4138a21087a50ac2d24681922200dc41088230d761ae41a7889f017a50ac2d343c98576006400d8017107e07b49ff80351fd61c7c0c59285126a244401b8865036640441e484ad06da089c0c88b61018e0adc41186b9114e0d3c44f893d017a45a42d3856d8c8e1a02256c01b0032005c6bb809503590f2641f81ed27fe00d47f5871f03164a1480882bb122e006400d8017122200dc6bb8095240208941ef86f31362208435c92a9113e46641b980dd1ef6044c2d4864f009611a215dc0190036005c0f693ff006a3fac38f818b250a24d448880371aee02541b9918307260e4415d83c910ce06cc256822507be0b3437989b104ae20849548203233222cc3278cfa895b242c45f83e3044e0ada1e4c18b250a006400d801707260aec49a80371aee02543df87c1117e0f840d6c1ad13610e4e01a8feb0036006400b83258fd2250215dc18b250a006c00c8017126a00dc434886b17ce1f0433088bf0cfe010215bcbf70f7e151c37b426190460c5c18c889f13ea22fc3e086f2835b0fac1b14191904a208438f8b6110ca4f0a0c5c01b0032005c0c5894d0d6607b49ff80351fd61c7c1b9832505e9062e00d8019002e453c0218a010c7a062c00c801b002e010c500883f03da4ffc01a8feb0e3e45ac8b481830c7a21241598911126a16342d2851d116e251c457892311a222cc48b86bf072236547fe843f08d21e245bc84ee8317006c00b80192889031e113836d0e3e1bcc411834f069606bc35c86f7202235a407b80fd13fa2cac8258112806b07b49ff801b0032005c01a836b04c226c201ac261236e031c01a83b109e900d60638035035a4a1443381ad250a15b4330866d008306449354035a76215b40f681ad250a09848db83131c621ecc00d80170032062c15b8941127e446c02389350082244401b809505760f4c37584ad061e2db41c980b9006a33943df82791c6a22ec0fb8335077a0f2445746eb835a4a1400c801b002e43621c9d0410d390aee5a5926b10d619840c842b78626446c00d8019002e24d401b8b171dca0f6464d8be90f6638c45f38b050152234c47880b9035208ac152c39f1b860a9414240c784c246dc18980170032006c0208d77012a4664063838707620cd419b81f701aa09d4211814284c315b40d692850036006400b86f92895031e00c801b002e0aec4d69199070e062c49f81ed035a4a140208095018e31343758b1712820e9c1d491d9056e2cfc14e807f105a2c7413089c10e8e0e4c2c392268dd706b49428019002e006c8cc8387018e313437540c78626005c00c801b031624fc2b681ad250a20fc1e980c70ce6135c43686ab276218c434e86eba1b2008a063c3d3035a4a142b6831306960d3400d8019002e24d401b886917c22f9c3d98ed90152031c05c86eb104d0aee2b681ad250a0aec37cc3d31b090aee0d692850ada006c00c8017126a00dca2591b70626452415d89411ce21be458b83d918760cdc05f9160857746641c3801b0032005c0208095074e0aec14e82b786120adc13a42bb8032006c00b944b236e15b40d69285107e062c49f91eb0a1a13f415d46f98036006400b89411ce2370a15dc313229238d449a8911006e50ac4ae884d0ef20ef43b78fdd0f6648620c5c56d035a4a1441f801b0032005c02080371aee18343338bbb0d32219c1e982d9289646dc18991491d02250415d9199070e1be44d683c7075246ac0b8818b02851be633386370c4738d47b789f10d550aee0f693ff0032006c00b87690575) (ReplayFast.packedGroup 6 0x90456c838d14d20c4c4158acf0b631acc6d4438d871a14261c5888b07ee0d6c43d88791c02157c620438d905609041c6838b10522bac57685092696301c0768ac31f1e2a92284c38b10520444603934c871b20ac56782411c06222c561838d0a11138603b8ab4848313841208aa50baa2b0a2a9c0ed212d1386476888f15d609042d8931515860e2c5768aa528da468c663845701aa20ac56784651526180c3a18f8f133a03b423e81470e0213840ec8553176523b61208aa5071620ac56788291f822a4c2328aeb23462b0a2d8d05f1586090455285d50086211455a8aeb158618dc50989d71326030447642419aa609042d88d53111609065ec8a69183a29441b38240983b0e34561424190562b3c4148aeb17b229a41898a93183a0efc81b90ab1426275c4c9824108ca2ad431e858d1ab616ac41387851a6930768558a1313ae264c19a884b109a0cdc100851f2342061465445b18b622b825ecc3850c023c0c57f8c1d1cde2f6260ec60115fe129c78181c7183939ee93f83f50e0e24fc1ac926897b34a7c2e38dc0967b071c239438d9cf60e344158acf014e2ad42c68bd90eb6377c0298b3d1b6a29a48be8ad897b3029c55a86330d0320ac5ec40a7905601dc05387eb0d022cec00b4e7b946e20a4575946d1e3e2ad412094108a1314245524cf592c6086403e8f9a98ef298467a8a5c90172f8455140a78c02043c05347eb9cf201dc3a280430482202c30087eb01964f8c33085c90b9639ec2528c769b6b36d45fe480b905239e40fa80770e8a0e34021824111260c3c876932d0c4a18a44b08c551016005c0df80949cf301dc3a28829008639e41c48893061e2584744932d21da18a43128dd118aa10dc0df80169d1301dc4b080cb061e224c1c480130e8a17f462390ed00ae005c6d58baf0d121bfc9c986289cf7010c5738a6700ee090425387010f664f844344e79905207d273ad3b727c510162528700864721ec5ff8323080a005a5b1c0dd16c539c63de943a9c7729240128abc806f38ec78985a5006e28c215cc30d057232b24d1c9a3147939ae3478fae9cd328ec7898ac69cc31f7c3f080169ca72b0451a8f1f1565393e11b8b889c7329d478f8a269c4b4a8ca434e05860e4da26d7cdaf002d37fe0e292549be737cc52f4df9861a3e6a6f9caaf148e2cb45164df1814602843f84def862a29026f3c0d301351c1623e87049ba721e40e3887696cb005c34a87d716c9370e17682df102d36d62fe8743093e3dc46d6c55f12ad25d64458b068d3721ec1fd801682170284085410986ea288c757836502121a6c523897514823df41fb8fb107ee29242d78ff514aa36b46ab497594923abc1f5836506ea288c7788a450bbe1a6c523925712db03b48bf469b86ea288c757836500863df452083eb1b86010c7578f7d14820fac08489750d364a3c0b28db512da293a6dace43149d1a6e4ba80431d5e3df452083eb06ca0dd45118ef1076248c41e38a550d36212a5cac819084a205234dc69b09fa293a34dc779008618943168ea30d36157c1d18773149d25d60218f7d14823abc1f5810912ea29541b2837514463bc45228a57149226bc8a24975912243f2084c37514463abc1b28b951b6a010c7be8a41021229541e3896502ca05b45278e41167e2c744b6cddb0ec625d2084ca4906ca3abc1ba8a231b6a010c52b8b951efa29047788a450cda294461a8a4d28e2380492b835b002e042412186471a4a34ac521896d149536d65ca8ef11492291c52286630bbe2e546da8a551bc63df452083c71ba5378e4438d571c0237866bb88789ba7259464891ab1b8704241ae4db58c6e1aac4268d4103960ec45208c91885e324492c835a972b0fdc1f58b949b670cc42d44dada2ee1f54160835c9a4f349c3804da58d563f2c353415382a60e6a6cecd3f1a6e367400b4807900e13926cac1c70d29361626292f09aef157c34a4d69838a005a6aac381254135163e587cd002d2e3638a88b3171a432a1b0c5f301c60dd43bf8d450b52284441283609a8b038c1ba82db0d96035c19e81872195117e44d845f116115663b885590ee9340e3ed8e6099cb1dc43bb85270a0d334e43b88791b4a071c00b4cc986f6301a1fec3fd22bd3006387928a941b20842c68ab515722a245068aae97b32a4c6d08ace880730045e884050806005a5e8cc0110f648cc5dbc691002d2e162d2882b05c52de618993f296db19cc7b34b4fa41a2d3c04d4b4b970a2b724d8c299075926b65308e8114ed263635c8f0083170fec1fc818a92af17346aa85c8929b17cc51b42a985524faa4a0d27d0ede264427b8016927f345c5d943258fb20c94371409d813a2aba49ec84915e524d68d6898692231f6c485c7dd002d23de85682e711e30fbc00b483f9d56219a04fc5d10b96127c305409d8e462ad204dc09b013e027400b478995921e243bc879115e635c442447898e820c3c3c987c114de1f1c57888190f120874380847d0a9e160c1318f65147a2f44555836f01ee38123c9c7c70f262064290876e8fa7057c3164361830e0d823e0c23d0f131d0484647698716180442146f98c0204442e68f050b951bae3e987d1002d1ba61be8d6306b91b5e33b8ab88d032f4c28186850c4a063c3ed8e57139232c458e90ae8adb127474644d18b7616dc080808f092112b60218a9a887b))) (q (q (ReplayFast.packedGroup 6 0x20a454085eb25ae25cc75e86fb041222bc4db90f50f5e0cb619688268df72a0c4168a7910522a04391897313e626dc37d8b210da22d64230899511862caa4cac31901ba0ce2461ca83105a42a453c46fb905a29e44148a810e4625cc4f989b710461acc19c8d0914f60374513823d21ea0e045ac835b1ed632543a38a7089a320b453c882915021c8c2f58a5912e627cc4db820706e627a46ac8a8516c64b5c6d186fb14e626543368f8f01ba13441ca913117c202a4a3244d193d20dcc1038723220231f4368877f16b211845c688c3123613425b1c821104a0a1a37dc37314f2081c39187f30bd625cc4f989b725ae368c5138b7514e23dac37d8b6316e5368e1b982071a1233ec411836122012dd608885ff1f3e173423e8b749ab30dcc4f48a5912e627cc4db804314ea163453b813f0c664b5c78f8f950b4a3dec2308d5914e630a453d8c01171935663318b6e86432a0c189882915020dcc128882d0642381c53c897313e626dc6ac89e906722de40c180dd1b462c847a38f6b0d6e36a687a90cb05564e9a6d1ca8304a220b4703882915020dcc1898a7913d225cc4f9831c9ab320b47038d2288bf0e5436786cd0402117a2d5ca630e4629a225bc4690b5512ce25984b70b493556563857315d534d69fd916e9a53176426d42658bb20992141cf6105051c3e38792b49a2b208c9404b8f97ae2e3a654c1c11a5130a619f8ea883ff17bc0ff43258fb20c925e9c5f5185119ae2ea866a96db1f6405b45c382ce170a5a7c5ed27152cce2ea925293cb1f1c74849d18e1e27920b6c7d90edd05860e289d08137058404d416782ce026a08bc1170135039e073809a81d305b404d401f803e03a20b8c01f02e1007600e81708237007408d4121803a048248ac409012d0fa62f99038859b083c13a82770ea6015a0ffc58d207d00463c7879710562bbc0ff85af15d62b740088ab91436277c86081730ef21afc2c68ac7164e17ac2d287df10c62d3c1e982cd0f721edc6f586611a4a1aac28a81a518620fa4582831b122a263423442cd8b1a17ac38b85a51436277c35f87fb0ffa15ac1668b330d56069467d89f096671ff416687fb0ad6327c334893b117e24545c1913d0d722cca5a7c79700222c9c55c858d21822d3c0ed8e68969f1e5c0088ab90b1a2bbc563878f218233ec2c685eb0b4e0354575871713be05cc3bc8a3b169e2a5c6928573193e152c3348d150d612d3e2ff8f1514da330418980ed2786398c52a41ff8f2e004456381ff14763c7c55c41ff8f2e2aa43c78aeb10562bbc56e8011109e2d3c5638a1b13be266c59381fe969f1e5c536879710562bbc3c78011169d11e605280a10d2a11e25a7c37d275a2b1c5548ab90fbe45fc1fb8da29603014c5804b4b8cf22bf607f8cdc911f356c54d484f95722b1c3318aa88fbf31ec5a547d380c229d23cdc38d146d0bc614b82f083db222c6a5887710f61f7c1fd81ec8ed730d456e444f9ae22b220b1caf3216e21a2008c01102c647d2094c9e10a65004602187970f1e20c444a812900221e6c860879902c62bcc5638a83268a0c548d9844f15fa30144f0855d006a1dac51d829303ae0dec821913a8ed708f41c082f515522f841e98d54889f2a0c57993e514da0dac4348be90f66087495d41638f2e00443bc94968253010c3cb878f002243043cc8779089e058c0b987790ed6433c41882a90e2e525c57989df158e2a0c85b90531c5a1fec51d831506ea04a489d83b31d411dae3bc93a50ef21dac3e98a85159235c442747d38ed61c5c41888950ef22e8c1e987d3070e3df49b847d38ef2064c17990ea8ed71c5c41888950ef22bcc85b93450ffa21a4179838707a6064a228cc350ce2414c5b6444f8f2e00443bc80772169058e57590371095034e0b1809a802320ac069801121821de4425816507621de45f581c71e5e4f74404801681a71e5c3c7801121821e645758ac715de277c0218af3133619840b985eb089e034c536836b23fa114431886451436266c1c881730ed60abc896476b94da0dac18993f706720354447445186261aac35384d70ad63a841578b7913e1034e0b2844f076226c433080d2889f19840b2844f0fa629b4069c76b17a64f745548631033233749d18d2501da115c54b80d308a11f4e2f589df00862bcc0b9831306d644ec51d833723fa035444786310d561a9c26b856b13e11dae0b283fd002e39141ff819b075e1dac3e9444fa46226c2008d0c102ca1e6c22780111361113e860816517621e6c3cb8b4f1952026c787844e99532d3c2818b298c5e063c0b6807f09e6026a3b1c58b0bb22f72299c0170fb602da23dc825056b17ac2d340d1862a29fc1898a69057e221c57683eb228225941e38ae9105a21544298c0706b603440de8df705ca005c04d8533053a01f403c82b502e210bc6ec8dd11d1604f409c847b1ab23a9a299c7630a02395459442bf87d645044b283c7247610c42198e4b06220ad403f8c07197e034404d829d23561e7480a8762832b14cc2198431032a0afc03f44e18b5e198c2709314864b27241924bb3a52e4b2a436c3df1c6221b2476c5df01524132447c1db23a5061e0bf8187008d1a061de8e3710950ee631b86630b26177c6dd884d1b263be402383b91d9d0e36414824100ee2ad4575863d071a1a0456144e180862ad21c6c24109c2) (ReplayFast.packedGroup 6 0x3043ca8a731506164c37d4b4789b61d643a980670dce270453a8d8319062a0a2a1c54311db0cfc01a454389b61c340338a8106e61b9c4e08a75096229646cf8227168e32940d788ed14fe0c845bf8d590a8629cc0608a8491db019c54083730e1a29646cf8b47044e32940d78251136e1fcc3a58a791c0e1acc8e592e11b6234bc12b85490db91e5603384db0dce27046418a748df7363c359882717c60ca442544db8df629cc4768a7b00ce2a0453b85df09b62a140218a750cc6320c5c644db80ce2a0453b8035067e19b405484da8df723b453d84b100ce2a044b989f3136e16bc0608a8514ee00d419f8cf70df629e43888d9f0d6638bc64c8827165e163c8f98f2d1f761bd237dc035067e019c5408a7712e627cc4db882d027e367c541945312ba1bec7bd9183109a38bc7b783bd0f2a0f7c7ee89f124a11e5676c88688a87460c19f8a7b12e627cc4db8a7f28421ed490d9021070621a4458922912760adc4018227113903065fe804314ea00d46418cf700ce2a0409f8a77006a16345418637067e25cc4f989b70b4e03042a1838318322e6433087950cd20acc0c185cb116203b45828d9f2131320e01a833f14ee019c540897313e626dc422882d1b3e29e409f836b0d661c442c686330b4a169c7bd846701ca09c413791cb116e432c78588f3045608a48f14bfd808629d42e985ff14ee2ff451341ad831606b443d4bfd8c66163464148ed91da2c546d18a85258e29f258acbfd093e36b458a4da391da2ff424f8707043a1ecc2ff803500ce2a04513836f10ce198404f80ed194933de033836b150125b6363910891db33dc542803514e6019c5408a770bbe19b44768a7912da29fc4ce847d188a3a32476c66d00ce2a0441688ed150525b65428a7700ce2a04539866d23fa177c71789f3136e4cec96b8cdd21be25b446d8fc7160933de5398a7719ee29f26acc59300ce2a044b989f3136e29e44168a830bb218f48ab85a727460394221916b109213441de8781246d33de0338a8100861f6453a870108fa4b32678c3f328e12e6e11e8c8f06f63252033d2db0c0629fc7f8882900cd25e62ab8d948c07180c5cd873d1126004c421882b1c0e0e2c1bf8a2716f22962301cff119e2180c2fe897914ed33c65388cf10c0229cc96d8a7710522a0c23291a299e3289c53880e31fe2243496d4b9b90562e6a646cb4710462d825cdc03500ee29d453c833f14f616343598cf0971b150c5414b7594e217745394b2f84022d8c85444db8bb225cc4f98a591b3e136a4b6c9b712e6413c5f0442b9f7210aa3cac6710cca1e54542454392e6163431985a7109a060c2d288490a3a27cc15988af12462344308843f0b1a1854308854302b2023c277483d87ee0dec21842ad8c9e4e8c28e8848848b442c8ee8b2e806b0ab45408a7714b200d412287f791163e5c1fb88791e0e35da122c3f7191a09141ae883d106e172c3489186848b010c0888e3882df4afc53f4035806a21141568a8128a629dc52c8a850fee29cc461837f12da0d741ad8e39023201dc1228243217a045c3428e8502dd25b61e9886b0cc2199c53a80771cf649fc41c85c891870e145ec860102223bc403b85cd1e06156c0e386988fef2a145f083d319c6289c1c2940506b91ebe8c881d28dd319cc8c886aa872719cc90342ad806a29dc52c82ad07261ba437dc1230bd6191c4188845105e254c07185a7104a38e42d688491a12270422b8e0a8dd320c4422882f05271cec14943938bd6289c32386fb150a38044248779136e4514539919502220f4c1f986e917760e4c3d98a7d1cbe29d2149c293191d0ab65208373006a0ab452c44d1818245a2156ca770bd62114520864713e626dc15688250b1a4ceca4b8e3514ea1de42688a2701c634242d6851d13f113460218a8506fa380408886e906be1ecc7cc918114fa07cc3b842ad8bd6191c7bd806f0b4e1694513884d12ba147419982ad0bd61bec542873109a11bee1be804307ee29d4778835d12da29ca268c37d136e25748a28a7302221ba41af87f71ea90ab632385a525ae25cc4f989b7109a25741de832b115e22dc4138947088633da01aca7714b22a0c416882914f22a042f584d1006a2904703872b06e62d8c75e92d706e61cac4ca897313e626dc0e28465063e038c15686cf0d6e36a485942ad88c211944ca897313e626dc78582b3055a0cd48d793a6863f0dcc6778339067a432c41182b3220107161b9872b1e8e1b4478582b3234100d653f8a83063e2a1444280bb22ee0dec1fb8c510faa0d740e28034863f2a0c4148a8114ee29fc4168a7913e626dc1bd8891061e4a3453d909514ea270418f8a730df646541ae8431086e04641e781dc8df722441f983f5002e29f43c88e58863f20b453c8829150227cc4db928d14f6425453a837b1f1e03b453e85bd06ba1e441fa9173063d13465418a7710522a042f5882d14f229644b989b70e46134452088c30df620942c6933b16c629d4104820100863c745428901150620a44168a7906f61ebc0768111144e4d5c07183c102fe04b2461ca7709a229044148a8114b2254c4618a85254e0fdc4438c51181a378a461c8291502254c1b2882d14f21ebc076811117351ebe948835f1f8a29ea37dca83105a29e44148a810bd64b5c52086fb0f5e0c6406e910e8f5f27cc541882d14f2)) (q (ReplayFast.packedGroup 6 0x39cc3a088450a1203e422f8ae707a605540868a670dce1fcc5078153039d05560868a671c5e2b020a9c313222d03e61e98e730e82293c422850901ea043453386e70fe629f418d89d3141e03e45f4822302a6485c5734153959a1e1c1e985c300860fec55980170a6e250c1dd815281f32b343c3898f14fa0f4c53385c3033e102c0218ab302aa023c18d839b073e2fa41a688470776079c07c81b10c2e1854224800e81eb211473987410a12043453386e70b861fcc16480f507a60fb41fc8ae717ce29f418d914902f90c9e5f3886b0b8639cc3f9867302fb27e402d81ce81eb0b24739873f15221d04527870d021a299c2e180f515ce0c9c560867302fa181e71489f88c07199c56043279ce61d0438680f515ce0b2439f8a91149e043453385c310d60f8456085f51b7605f44fc40f59ce61cfc5488779008649dc9d48ab30cc2158c56085f501e9073e4e9921682fb17d4042808b0ce22dec4338e1f185d0436086817d1546073c573832711ba2b8a193c37f19e20c9a2f0d18313f10c9e0be8327021a12c473987790e7a0dfc449881510861c042a780171c02181a2e1c7851599131e32e8ab2839f0c9c8bb8e7282fb0c9c2f0817d15ce220419f9213181905f60e784a50bc205f408c8363047a293c6e087e90b8629f20bec4c70bc2073c253847d021a39cc7c8801706c60d6c16480ed17ee04441b2870d0e7a1d0451a8ae3149e17ec025925d098204c47f985190a7e05f2263c5e1039e129c23e810d1ce6131c7c8801706c60d6c16480ed17ee04441b2870d0e7a1d0451a8ae3149e17ec025925d09822f9c43581310a3228640bec17d13f1131e2f0811906ba0dfc57185e102320d8c11e8a4f021a087470084c68bc349fc0e743599f56180a1abd16b1565073e1938cc5021a39cc42285e101da04640888117146a1014315870b17221c3439e8a4f0a1208741ab8359002e2b8c02585370bf60974097813105e6072c0be8437085e22341d88ac115ce21340e7851f0d42201e05489f88bc3174456085e107a6251c1fb868515ce1d3e5dd8ab28bc30434948835d06c6293c1bf837d043a2b8c263ca35098e35ca193cac11ce61f3c57386eb064e2a8c08c87b31bba2acc5da86ff0e9d0c9e73987cf064e2b9a086ce73152204342b6c7d10ad90c9e3d9944e85c33eac560410d95220b841be810d128e0d72170ca91146a0b845518327158104361708e730e7e201c23e849d0932043451a80b301da2a8c56082c10bc2350c55986630b2616e2086c10d084e3432403c2e11ce61cfc38087b30f9e2a8ca278ae685c339cc39f849f19860b8408c8c8285c339cc170873f093e3e7c02a8a350ba2173433085d31582191c353856301c6201a267c41b10310b86739877906f608f48e4873f1b8a2f0c0e180170dd60b841828709099e20626d6c78513a6283c4c78f4114f936a6559863d0b1a368e2d284651599363e0cc865e9b071a2434280168fe3205c72c87f09ab3010c32e87eb19ef3df40334c9587f649da641c6eb080a045a5fec6eb002e0c1c40b4bf7894a129c08c8427022d22661c0889897c717342e4810f127d2d262958582960f1bac40c48dd8bc64f6c560942f1b763bdc5838f6f11b92c1e422884725a523762f18867015221ac73987f313f206bc6df8acd0f0e263c46e49f9959a1e1c4a148fb8f0e283c1228ad68df319fc9154509949e23ec999877906ce0dcc5338ae31126142439e8e010dd6205476087010a9e005a284cae511f64ccc527837315c6224c1b38a67265e2a4428480771566269c31e8acd08ca2d2455145099f42142437c494787e60fd400b48fb946a0dc452748ed911a1f3c40a855111f51efe39f857f1029117e44687cf160d0cb619681bd00390cb6a2b81bd02e10c864578b5904121b4a0f4cbf70f7e4562060cc9506b500d60338a8112e627cc4db80c114e217bc01a81e9105a29e439484650dc216941f485a901ba0b4c19689b713e625cc0608a7100ce2a042f7803503d220b453c872908ca1b842d283e90b5203741698845041231f43698a7d0d661dfc1598a7b14fe07146918320865b22bc87a832d0da10b4e034851f0a2e117c7a382d28dc3119439485ef10421b4464582070412080478e88a9115e147c28c85ad0986038c02641e9950600d40338a81018229c42f7897313e626dc417945311da29646cf836b1ef6213442483bd0ef227e45f192250b4a209c45988af116e1164465889f11a2251c37081e90d7629f41a5834f14f606bc081815917fa2a14021816d14ea13b49274bfd8ec648a25f1ca8300ce20bca2988ed14b22a040608a710bde0dac424877913f221341de8d9f006a26dc2c68a7500862a148a4911717c6146453b86b11ede27c25f1c043150a00d40338a81018229c42f7897313e626dc7ee8a7693f300d40338a81018229c42f789f3136e038c5bc85ad22d2169c0fb845708c629d437289f914821cec4e04035806a29e44169183150500d60338a81018229c42f78465006a03941b58313240616b25cbc36b062645225c6c7bf172d2d1e44687c910f221dc3b7855703151e563e386fba11a12bc21045438e820c3c26dcf1b10310c8652087c114b1030626d80c114f61cfc53f874714821ce4033882f108a0c8401a40c189b6150c520875914fe1d4c53c80670dce270453a8b47150a) (ReplayFast.packedGroup 6 0x19a1b7cc17104d0d6651a8f73149d0b5e0718a2c84470184033417d8c7a13420aac49b09d103d637a82d70de1031656080c515c6055457380f500ee2acc2c68e731126357c7d5806712ea40341f880cd0faa00645b282c103823404a474155818a2b8c07a80771566163431e8e73158205543aa8a910bd2368a0aac0c515c603d403b8ab302aa39cc449877910ce1ecc40a856304a6174c2f69063108505560628ae301ea055457380770c062aca0aacac11ce603145718661112603341ac40c585c203d46af898f0b8639cc560817d0cc205543d9822300862234559887d018a062c7358aa2844705f40aa854b05c20ee45608a910bea170c5738acd23ba19cc4fc864d109a060c6c0415582fa03d46af82e107723a5c5608a910b861bc4242822315ce2b348ee867302a9088e021822282fb0e5c17083b91d2e2a4407a8d5f15ce2e3417083b91d2e2b0454885f51b762b9c56680f51abe4fec4c788fb02fa28d417083b915822a444358e2f07a606bc5338dbf06fa3bc4551417d81ea357c17083b91d2e2b0454885f527f620c44c78e730ef22b34263836f15ce0eec4338dbb10d61ecc47d817d07a636b48c8839314ce1abc743856313822e5440a8819074e0c34183842913aa0a721ddc2e107723a5c4228ac1152217d4566836f15ce47742638a0f01ea357c9fd8831131e39cc3bc86670ce62acc47d89c10c9a0744814884d0d62060c2b183bb0f6620641878a4f0a12317a1ddd3fb0de221a425c8bed18650dbe1dc8a9105c23a5c56085f5159a131c3c385c31ce6010c4468ab3072e198433480cd14fa40a41dd89430faa21f41e983f714ce0dbc1168be8872f2b0402183b9152217d4743884d1ce622343538563072e033497a44c795820b8407a8d5f171a12142b38ae70de2010c2a58e870d4d0ee61709073077111262ff8053220a33fc0ec8f031d4e005a1dcc2e101ea357c9fd8acd15820ee457382e1193212c44c785c31ce61fcc3c38a0f0ebe11248c882450c9a05fc4264449a3ba32642248673048a22ec326892d1f9d11266dd90470d5d0ee656080f51abe263c2e1804315660ee455180c58cc618dc06243b99ce622341dc8e6b077739cc44682e1031621ea1dccac100862acc31b8e73111a0b8433083970ac615440c583b91546061c183884d07623d6a1dcc6610bbe1a9a1cbc6611582010c55986371ce603d46af898f0b861de49d481871546031642682b30189061e3478bb6818b177c2c985bb030e011c80788270c2a068c06288af072e4ab21a6c6431c650b8607a8ad684472a442f78da88363163467d410d8b26209a07ccda1159900669948e6b003103d60d8810d14ce39cc07c87cf15ce1ecc07a8ae3162e079e32e8066836304345338e7301f21f3c57386eb033e1ecc2e18ab310ce21a433d83df0bc103e607a8ae31ce6224c07c8e7301ea2b8c39e8779102a158c1708067158206c46ac8ab3186e03d457186011c2e2a8a0d8cae7146a2b0407a8ae303622a442fb8253098d06c6560810d14ce03d45718d5315464f6c86440f99ce603d4571873d0ef2222440a8ac106b22224191855119a503d65608e7301ea1f3c57387b301f20434533819f0b86219c434867107be055671a89f881eb2b0407c80f51ce61de4111815515ce010c4468c951566205433086371df505563238155156603e40d8884d03ce0ec4193c3ef1c9906c607c80a301ea21140868a671ce61de4284836f061e28d440c82631e36160c2958ea282ab088c0868a670cce18dc6dd8f6f02f903e607a810d1ce61de40aa80f903622a8a07cc0f9002e39cc07a8c4681f339cc375877901ea2b04111815515ce03e455983071032158c12942239ce6177c2fa8aa31eca2a420aac88d11da2ff207cc0f5021a010c07c8a7d02aa2a8c0218ae7044639cc3758701094e258400b41e7821a299c53e831b07b22b0437381e6844721140868a6714fa0c6c1ec8ac10dce14240f3d117064d073e2bf801682ab2b9c5608c3b14cd03e602187791ce603d437580f907da005c6238aa302aa2a442bf84cf0f7d03e602187791ce603d4375810d03622a8c07c83a924622e542c08f1b0a5618b20d8ca6706d62b9c56085c327b6177c65e8bbf1c5e36ec05480b90a7227e42a48acd1b7a1e1c7ee415591ba2b9a07cc6eb080a03a4623842681eb21140868a670b8639cc3a0850901ea06c40218ae702a603e400b853702aa181a07cca0f03ce1984422810d14ce39cc3a085090362010c573815301f21b9c3f9819f039e0f649a98a7c83cf21140868a670362010c5738e730e82142407a886b07c2219c0a986e70fe6274c50781e7002e14dc63c41e78362010c573810d14ce39cc3a08e8114fa03e4418816b17d6527a0d8c0f91ce61cfc54880f5106204345338ab303ce005c111834d15ce49dc22f869114fa2b0455193430a7206c21a6c22301ea079c00b819f156639cc39f8a910b8602a4433834d13f214fc2a48d4915990d3602d8643109a05e430b86150892151427789d31d6d088e07a81e7002e067c4228ab301f239cc3a08509021a299c2e1866124ee2b9c33d81530c0d079e55980f91ce62b040f386610cce49dc57341e7958239cc39f8a910bea2acc31b900f0a6e03e40868a671b7605f4573927708be1a3c53e8aa303630d1c4c783b882fb170c717880681f3)))) (q (q (q (ReplayFast.packedGroup 6 0x56c04681ab13a912260018087000a271c5cc84888b2b0ac401586c51fda209c47985970b2a228a3e0c2d10df60edc18a87c115d244ec51b47c18ff21bec3e08061076e21348918779030a07dc13888ed0dca115c46348ed8f820edc4269123030a4c1c36588c78c8e284451747c18df63c2213bc37b04ed0eee35a8826854f4bcc413424b830a448c15883b7109a147c01582d10f0a3d241b980891d6907ae0c2912305620edc426851f00561e142cc83ba830b0c541db833b00520b443c29123109a147c0c281eb0d7e3ad418a83b7067621340c291231b32239c37d82a7200a0e740d580bf0c7a092c0ad88d511fa1f0457883d90fd20de23e0c315076e0cec426818522460a9c1ce80bf200a06ac31e815b11a6092c323879b1b32239c3c283730212167c517864707a621145648ac1138e1f048019429232a3edc9fc459f86d629820f5c315076e0cec426859f062a209c89180c5076e0cec42681850a3e1e6c0148d9905a2239c37d8785118e2b444e58ad51d6a0dcc40982a7200a04243e0839d159602fc35d86b91142228c46b88f322d607aa463c3b7109a0614891851f00521e1418a90ab2152229445b88d711e63fb431e88ec8f370b443cd468d908a51b442642d18f0a1bec49b899711ce1a3446388d123062bc47fc83b7109a448c18a87e905a20cec2cf80dd11da209c0f5839a926f3fe449b42d18056448c3bd83b7109a147c8108785062a229445b854111ae23a4479882704160b4406489f8926f24dc01591230ef60edc426851f20421e1418a91830d1a22dc46888c711d20b44476833706e6082c00489f983c6510a476d183076e213489183150b3e0374413815b035623b249bc3b711ce2134891851f20421e1418a8d9906760d941b98029030a042445288b71166235c479859f01ba209c47683d303d6278c9c18dc5232e2b7a0f5c3db07ba07ac63448ed9cfe4d0447681ea8b330edc42686432246147c3c283150b3224da4eacfe51cfd0b461db83150736473c1688fe4926f1504413435780860d5a491c6b3153d246e3a691e68b33183c2cc81e3239d239e02187f88a830ac4473854091f7345c59e48ed811a056a37dc6fb1f563efa37dd4090f36224ca0486fb0f372114a368d408df70c541db87f900ee50243cd83b7108a0e4489192d30ef21f1c37d87708f371cf43a2879b1e7e29423fcc845164e35023f6c74123cd1ee63c789428f0b35043238a028d2f0dac4f74293940e0a4c50545418d8a41fa288c043138511062208f868897110c308899d0a22112c2a0868388d23bb42484577819601da2b5c06f14ae0dcc578444f865611ea11cd11f0d2e005c1f78e45047109c63a089c0839b15ac33286a680cb2bc4576872315922c84366868300ca158c2b986491532115c5788ac9143e267c4f182070402295c230912f04e2169c7bd889b15561fb44558051039a28f4029844e839b07442bb406595e22bb432487230ff620141678065143e278c35886a7039a483c04988f922020be2341caed15e21c8c366846715e22bb439186cd1642287c4cf89e3040208244578a091e3a45ea2bbc3750265113e2ff84e309d6127c4e0416195da2bcc3c2816083a70efc326885082c3058447d8ae715da2b24578844f09622bcc3c1878115aa287c4cf857703a62bcc3c1899f0f02287c5648af115aa12c42278577147a460c457891b0bd61a0c98985a5234617fc41087ed0b1e1a9c476856b0ff21fd458a848f0de22b7a341c99f143e12c42bb8a3d230622cc48b85eb08d2163c2d380d5136a1aac5918aab03963b3c2ff8f15034a330453745778bd6038c2d391832505074e3308ac90bd6113c57987830f021de450f899f147a460c45788d112461ee46a081d30d0615dc00b850323124c2c8ef8b288aef0fb4a1384fd0aed1a0e5798abb0fda45a43328ffd0b4a10fc27741d38cc20fbc1d282391d55058647d8ae715da2bcc3c187810ef2113c5648af1153215cc2fa8af3143e267c69286b10cc2069c42683b102fe22bc452893711be074c091860b0f723c4c78f8ce320c2475c3f686830b9614dc0b08016925b39140e448fb889e24f2476c7391381237635b91cc84ef08f413b40e181c20a8243ec8a51166235c44f843f1ff9201e103873106e644b426882ab21ea4e9a3dfd47128ce0d723dccd4115091e1e3e6877105164baa3afd0a5156101be4158ad500de1d7c76f8ac900ee2aec95f8aed159201dc3f6932f161901be3af8d530ebe2b54037932f10522bb45798785889e34aa037cac9147a20a45798c1700dd1d7e4158829089e2b545798ac915321d7c6d08aba8ebf1974315cd4100cd185e8918066881331cc3804289814a028434a8288816f17dc76080b7106e102477e88808c0f2aa46958a9e8c07222c2fbc8791d3621da2f6c8d702b218622f0cae110522b942f0863d15661974033882b2666448a2f0c82915ca20ac67e45c3a16e2b722b3c6010ace35842ddc65d19ed159e6b080770c62159c3a2882b12c2311c73c8d83002e1f1c7bc4567908a358432e806728da20ac80345658f8e1dc22a4c4610da114263e6877089e30ef480e90b2824b17e4331917f024a011a268c77f1641133e31b91a8898f199431a85650d4d121660985ff093e05d439c810f0b92157c94c43bb8c8622ca1dcc7b909e10e5e1d883b7074e) (ReplayFast.packedGroup 6 0x167c78185ff17a627da2cfc07313d6167c50f83651de201cc4f581110b7a360c4ff8a030c1f0f4c5dd459f87ee355c43c81a10abe35dc62092aa8acb280c1ba89e706d627bc2b28a1b0b3e179e04280830102017c02d80b100ba19846ab8a1f0cda27ec0888f03105a17442ff85cf08fa35244fb456586d627bc1ba89e714060d942b28a1f0bce19b44fd918d0c8e35044f945e794060dd44f3836b13de167e29c859980e627ac2fa85990eb227da2ccc07313d6177c2fa89fb089227da2b2c07313d60c3c431888d107a2524257c3b11731122631b900e87370dd44f342938f6601cc4f580ab01621ed4505823d0e16301423e8747098227da10dc07313d61c8c38b8292842f27dc3948488826717644fd4073895e285c1b98073095e285c4fd821b13ce179c071813280e70204041805d010a016c02f821713da01cc50787b3015e02ac2578a170e3e15941cd8a1b04ba089c4f7821d04a24144064878f13e60fac75287ad0ede4a541b18117052e140400b421b8102020c02e808500b6017c10b89ed015e02ac2578a170e3e0e6c50d825d044e27bc1be821b13f646342b3c0c913e5086e10d856710d619b450145678102020c02e808500b6017c10b89ed015e02ac2578a170e3e086c12e80730dde089c4f7821d07a62194955907113f501ce10d8073197a280a039c21b0102020c02e808500b6017c10b89ed095e285c38f886907a602bc055825d044e27bc10e89fb2556279c2f9808101060174042805b00be085c4f680af015612bc50b871f04ba089c4f7821d015a01cc098456584360204041805d010a016c02f821713da12bc50b871f14261ed482a439b895e159c50b421b895e285c1b9821b1436287c4a48a030c6612bc50b85eb0102020c02e808500b6017c10b89ed0e3e02bc05580ad0162097435482270cc2355c4f7421b8436284c50f808101060174042805b00be085c4f684af142e1c7c05780ab06e603241cd825d13e627bc10e840106c622346ff80cc8437287c040808300ba021402d805f042e27b42578a170e3e02bc05885651436086c064821d044e27cc50789ef0802200c40283630f661de43b8876f23160a5c2ab8d688acf0204041805d010a016c02f821713da1c7c79082071f15159650f808101060174042805b00be085c4f684af142e1c7c05780b1110e200c1cd87b322ea27ba257c4af0a8320a450d453181c63182257c4af20fa284a257c08101060174042805b00be085c4f682511056173c38a84af13ee4cbc4f3837120a112be040808300ba021402d805f042e422c4f6439b8102020c02e808500b6017c10b89ed015e02ac1b38928842f0214041808100be016c02e8217128504ce05580ad06ee04ca153c5eb0c8e403a12cc5d31406287ca17900f0cda159c4fd4255874e0a5c6ed91eb01d205ac58780170a62395a10bc4af143602bc04280830102017c02d80b100ba085c509825520f2173a12ac21714260a9c4158a170e62086c10e839b0e05086e05780ab06e641ba10bc217095e0a9c3e3825904aa086c503878f0dca416479d88410ede2c0c0f985231b0a054440c8239061a0a6a161ce4b0659095610b82a7010a020c040805f00b6017412a87c70f1e1b9479d8b031b0a2e5212cc05d00be0204041808500b6165412ac5cf0437086c10e8207015e02ac12a825906e60dc43968a1713ce4cbc4fb421b854e423210bc251010a020c040805f00b601744e285410b9e085c10d81ef058616642b28a128b3312bc50d82a7015e02c43bd87270e061ecc3ff454184a227142a08a130b2b1e3c2b2454183ee15044158a168a830dcc3988f20895f3e2c257851f9052285a257c4af14261c9c35f93b8895f0a9c448839d8f8e1e443b8876f102e205425782dd0a9a148400b8bab00fe21840c78b4d0f290a9e04280830102017c02d805d0e1a0a9c2e7839d2772285a244c46521110e76386873d0e8620a450989f714361dec2328f4687371ecc82a4379823249f2153c2a70e6a284c39b8a170e1a02bc055837304ba087487d9054854f1ce44fb87370e1a11f450b85ef04ef02ac05884c084e340bc17c424b9572388c55441eb81922a120f1c12f034604ca0c2c38911260c3c3ab8baf04fe07bc67a417b87624a3a064c6fb11ce022457880c9076e0c542b58337030a295c79a8f4900560b443c291231cee2132064c1eb04a2239c044818500561e141db831515922e64891884d0562147c452854111ae209c0bd80c90012078c7a541eb91ce02248148ac882f70edc42681851cfe4d040f1860f019102261688089030a00ac3c283b722462134158851f02f607ac73f81e31dae448c1db884d0a3e0614158802b0f0a22cc37d89db062a15042cc80c9104d07ae0c2802b22460edc426851f05621e143e0808902f6229447f8123062a0f643f4854106f20a9a0bdc6fb0c9a2b12044c7c1030a07dc16886fb076e0c54891884d0ef20ac428f879b03d61934321817b0112092c1cd91cf06ca04241e981e3061e167c4e38aad04e23bc413f8c7f04ee2a740248a8b15f64bb42ca8abd04161b944748457126245b20f5d123076e213428f8185056200ac3c28315114a22dc46b88f300c209442a08827091207ac064800903c60e641ce83dd02b503260c2912305620edc426851f0f0a00ac45b88f3114a235c18a8fed0192)) (q (ReplayFast.packedGroup 6 0x438a20cc7450e0608dc1208499015e20a404d8b3b0a66028c065877111ee108432e8167164e0ea41d8884d05190e6e12083890e8a1f1c7de88931e760c3c266881c84831d1412087c711263cec18782a79b56153c40e42939a5628c213bc6d71551090605788291056026c0378241260a4c8c75593150ef6197430b42419052026c03780cb015e1d1412c87b30e0211f4435882b0482019c37d93e484833b9c32e89a7164e04cc12082678b6e181a12cc83f0cba019c10bcb1703af31dc43340af871220a404d882b00de2cec3a28db5015e1da4300889317c6029c2538017021e07642e5814b0cc22cf44338b270f661c0c1338cb7076228344268ac7152e2e7476640af8e8a36d406588291056026c0378b3b00ae02bc25284a7002e06140eb865d0d12085c12c87b30e0608dca05862f0c52379c27e8d8e84b320a4033894504ab1bec033421790561d146da8057030a02bc2538b3b002e032c0eb86891052197403384a5071204ac7c48629046e18c413d81f71a824fda040c08114d9075e414882b02672c9c506803718c902c613e827f046e467a057c7451b6a20a4065882b16762dac79d87010fb6005c4ab85d3015e2c9c5068037170902be5da868902562ec47c440ab98ee34ea04dc7450fb2180a042c95f12c61dc2041cee71552213c4ce40819a56298a039c77902d9017e0c392c4804f016c0138ffb00a1016e04d8a17015601dc4ff805b016101763198da080b70204041805d010a016c02f80ab13da026c50b807313d60e240578a1f1056222c50185cf1bbe27dc38984650bd24222057c0af143601cc4f5809b142e04cc50987570026224c3b485fd1056015c0c241338136285c040808300ba021402d805f015627b48529076816327ec0588e17140502ae50180ab015e286c431809b142e09640578a1b0136285c03989eb0c8e0214041808100be016c02e882b0026173c6958a12815f026c28f40ab8136285c2a08a1f0136285c03989eb0e8a02ac056c8890f9e17da055c9490136285c5018637142634ac83b409b9406017402f80810106021402d82770b9e026c3888a0b0e5227dc14980ab015a0e6c4fd849f0bd614e433085c90ba217fc2b2409b80ba017c0408083010a016c4a180af14260a4c02e805f0102020c042805b04ee173c10b821d026627bc04d89ed25c21ecc0eb89f308b62fa450f83d32535075e1498217043a04cc4f7841900ba017c0408083010a016c13b85cf042e087404d89ed25c21ecc0998ea50bca093a04dc0af1426085c10e813313de0a4c04d89f308b62fa450f83d3111a2f1204dc07313d61d0418787931e761f1c10b82370476203c918807f14060e6c4fd840524e2026c1f781d71f1224b2057c05d00be0204041808500b609dc2e780af0162166440287b30ef21dec5078a1b054e282c2578293026627bc10b821d143e116c4f983c70f661dbc27685670b3e21941d4814f04aa27fc2c6861a8b3f0a4c09989ef042e087497e4567842e087409989ef05261062257c21700e627ac11d821d026627bc14984af07a62fa41f889f2895f085c44092a30bcd0a9e02e805f0102020c042805b04ee173c2cc87b3042e04cc373856684ef085c09980850106020402f805b00ba0a9c50984af04ee27b438b8a0f20aa1ecc2b3c0fb0ee109de2b389f704ee17d45014277854e284c2b389f70e5e01cc4f590550f661cec6fa82768acf0a4c05580ad0b3e12142f344af854e284c05780b10ef212bc50585670e5e27dc40087b302ea179e4fd839b1405159e3bc82a7142602bc0588804895f1de41538a13015e02c438b880488330f4c97e42a79406106444882a71435106604280830102017c02d805d0f72280c03989eb061e20b450d8419073627ec3a682171cb2479c6e1881f1f3631042b38d83195a12bc4ff456798b2315c918856688330e6c4fd807313d61d3410b821d026627bc14987a31c3a370c40f85810a5227dc37285f5041e14e412786610dfe0c4c65d4217940610644fb85f5042e281c05880ad0d62191c4168a1a842f085c20cca030832282c03989eb171227ec1cdc5df073516663919054883302bc05680b1083227cc2cc8a130e2e200c3d987b5143e25241f888791102221c3308a1b140618dc356459f93ce17cc650459980e627ac24489e70be6279c14980ab015a3282244c30f0b31106624480af010a020c040805f00b602c402e8419105a173c388859f1426200c3d987b5143e21dc330903a8b3f017402f80810106021402d80ad0162280c2f586b10c6218cc4ff869d1285106644888871426106450f4599870e313a20cc0af01621ed438b88028437026c03f4133843627ec099839b140504ce099821b940617ac03989eb06f60a4c05580ad0436286c3c289f3180e46342b2421b9406106410d8a128acb03b492642bf86f60afc1e38c4c8913032450d421b815a02c410d86af143e19846ab4419815a02c420c89e70bce16643574419852602ac05685f919410e6e29c86630cda2522149c5651426106450d839b110e287c4cc86970437086c14944198aca284c501836b13de086c2f58489052625221cdc39b140601cc4f5837506d6279c4f785e70a72174c2ef85f513f627dc088919508322c021cdc6970736280c05680b10bce167c93089fa85270a4c82a459f9406179c2b28a13015a) (ReplayFast.packedGroup 6 0x16c45343278006016c45a40938006016c049431180b6229217ac05b116d01ae02d806a85c3016c45942dd80b622c215fc05b115d0ae60018b6e856b016c4fa42a58006016c618428d80b62c220d4cd4d15bd019656f8ad50d6601920bcc17928e62d120bcc7770aae1a6467280a10042091a094c747025102e6681890a800b223473580048113016c001831b162e3a041ec8ee5222e45242a58ed90126030c47982a4810f0b74188403f800602a4311403b87320e7c0bc81a88073163431982b4800f425c1a0919c800b21fc00b4003800e276c0018004801f0dec17a40038006273c00789af057209644dd803913960e1c17a803a8073001c4ed85ef007200fc043403b936602e4003836b13b5003e00789ab01120a32007c00f000e276c39989bb0e62275c00189cf007600fc68785b48573001c34589da8317380437592628113001c1b989da801f001c4ed868b000e276c1b9800f1366415c14689ab231e26dc0c589e301120c9a146c00713b600e401d85f320f5062e14689af031626fc00389db0006273c1b98c2901710a364e38043138618cc00389db031626fc2c68003139e33ec4d5889913660dac05c42598e8e127c2ff8be28317001c15c40878e523e72003c03b007e001c4df89c70b1617542dc8f8f057e14444f140078006273c4158007105202144ef82e10fd6270c60c89c6800f26bc00189cf1aa626ec41589cb0e5a001c4d5837120ad001e00189cf000e354c4dd882b13962f6430089b3010e26bc1b3872d20ad021e3a28e10800f20a4003889313ad001e4ef882b13961dec4ae89c68007001c001828d137e062c04389cb0e261c544dd89af0bfa37220c5c00727f61acc7fb408b90f221dc9aa8186810f20ac003c9db00060a344df800713c6021c045403d86fa0fdc778400f807a003a043c9d30f92021a045c00713c6275c38b828d137e000c01e803b007e1bd437b89d310461ecc6ce887913660f4c1a940879a7e062c43c4007800e26cc1b5803d000e26cc007c03b1949001e043828d137e00144e3800f07a6001c8ca89ae801f022c4dd871d001e00f401f89d3117230245dd89d71396447c4e14007801e0dcc003408784b2021c4d74259811626ec38e800f000600f401c803f138e130445c8c090dee158c4eb89d313961ecc3c7874d102908e61c08c488117001414689bf0bfe2bfc24d8087135e251c8ca4087801e001414689bf000e0d944a38ef0801f17ac4e340078e3e000c01e8039007e09741cd8c090dee0bcc4eb89d313961ecc3c7881710361d2c4dd8563098100164d585f306ea00e401d907a800709644ed823913c6000c38b888d13ad000e02d823913c6010c4e1888713be271c31b888d13ae022c0038005010e000c4ac88e71832133c71a93fb0f02003c45288210bd908e612c89db07360e7438889cb105a277c06489b700b6277c8c189cb13ae274c4ed8959138e17ac323895d109a0acc1d88eb50472146412989c2873b016c12c89db073600fc01e895918124fec4e58821105a277c8c189c70bd6191c4ae884d0b4a0acc8d2439b807a00fc38b916684b320ac4e5839b13c6224c12c89d6873720ac4e58043110622244e189df138e4afc4eb4327905a277a165c32f10990a3614689c30b2600ec01f85c1057f198c4e3428d851a0ae64ed803b007e2302146c6e700ed0966852882913bd090602d8cdd01fa1d8c43580a9068a41a20a8c633153903ae14c829102ce057427d807e815f22443c88751015e0904075886102a21dbc3ba8d4504b22cfc146832705720b2c6158c5884b322443c888290ea202bc12c4151815e20a456d879111221d4412080eb168e2bc4430863109da0544792858d158a199c308415191221e443a880af048203ac4308b3f0cae32c43c3828d0c3a0c3400b8c57064e316416540af91221e4405787c70ede0afc430852502a2395c59f8583210905463c887c70ede224415f88610a4a20a4057854314a61dc454a875102a21c2c01281f305ca28e41238e0127fe14042a68d0d210a495c21042bf815e1f1c3c8876f0a8601644148a530ee22a543a88891078e2eac1e683cf084213ec27b852110361c2c183841f08460094254829b002e28e4657810f0285090641488910f22090443082bf138219546fc8b3e857f20a43c8889104b309044308f250b1a0964189831514d62a04947939707d6063c6ed82bf065a45e2146c891105227047f08b3e84b3303c56d424190520f1c5408bab04823c942c68f4f15b503ae414882d15a220a45d583c715020904792858d062a03ac41342418caa1a7208fc75923cd02be44880ae81d7224441486b315b62b8c057c73f0739021604d806f16761d144158829019602bc12085330736021441a82590f661c04381847d093208dc25784cd01d6047c59384d300fa10643bc828c89a705444ee411f8cba502c6f3811f185618a427e865e899b09043a28b3b0a66021441a809b105620a406580af073609643d9870109321c0c11b84af00f601e43d88418895f07647868e6284b3096403740858136032c057806f0e8a02142578700810b1d141c488430482380c04d80cb015e01bc2698085095f1ecc12c4085848211f4057882901360e6c3a28b3b0a66032c1c4882b00de1c0c11b808504fe0c2420c8779215e1ec42938ea3164e0a36146888f1666))) (q (q (ReplayFast.packedGroup 6 0x1da13bc65d0aee088a125c09915e62aa45758083004a09dc1a8875b16220a0456e824b0aa711f41c5cde910cd0d4604c8af3004a2aa4575882b15a629541a8838b1476176c2f08add0b8623fc536837f0aa6213a2f0c08301320e2c51d8aa9277e176c57982770b6e11f43a18de901322bcc13b88668717020c04c8af304ee0094554838b0be2230c3a1822321fe21ac3d985e11bd20f4c75285e5093a1efc12348c395d602644618af28be302645758af304ee009455485f111870a0456e45f19552020c3a18b1119f21c1a2ebc167075102de054839a8107020c49683851186016405b85d70c0204447788aff1e060d7c0dc8e8e8baf2b942f88a9701322bcc55482770bae26f44ce8add08fa366a05bc099152e17c405b48c38106032c56e892d0be2020c54b8099158e31ec4de88c3155124b604c85f1004a16344158b9d152e2d0c51d45f18132020c2bb85ba8107020c32e8067125a02647be4083926217c404c860126462aa454b8083137a11f456e80b70e7a31b2496ca97105602644998057125a061405bc0b715d524b6496893790561faa496c933147624c42e9882b173a24b2499c931152e02643008aa9264624cc4de8adc926324c449b893314a924de49885f1071624dc449873d108524de49b865d15d6026405b8a96926f094404c8cf6926329b404c8077004a16344158ad322fa2b72496c0e312611fae04287ea8be329b451d8a970be220ac5ce892d01c624c4499c08515c924c604c807716fa0092496c82b15a62cb452a48ff95ba170c68345758aea01ac49948fd978e3c0a05bcac7164e31ec6824099816e0262396c027026102de39688fd11fe2b943ec80b71253010c3ec87030e02127424c8ce512470b945a248ff91fa1d0c04c42bd857a10ca47eca97158e17a40218b27105635aa0f6c8fd0cc207b40378eab0cba23fc03b490b89c22b0a3e2c0dd01ca1f120f3c6fb03cd23fe042822291fb2b04551866d0cc601bc0218388854f0c3c3a082a70e0123de1fd81a091db12ac2ae876e8743514498a87230741231e3ac858109d521be1c389cc9063032453b4509849e03ec284475f85ea23e2256caa9153e2a9443792bf0959052e0da81bd02950e267628845164e18ac55980250ebe2ad41c48a4710562abc4ba87d916fe2ac23afc829157200945598c6311ce019a012c02515590b0e1bf8c0707d60b0c94747578f760e6a012c8311e4a009238ac5e919a100964158aaf15722c9c3ab871515363aac55c802514be20ac55790c9145a4cbc6d391a28e2b009452f8389148e20ac5578313040e0d9c3af88c715621acc38a8286918f224c1c4882b0e7a1da46f9475f95722c9c4158757155d00960378389148e20ac55788c710522ae44618a2d004a2a241bf85fd1f7a2ad46a7875e918f01bc54d83891efa503c033438990522c9c1c448c5915a0e6245fc3d311732624559438990522ae445c83b1076e0e2403347579a562ad21c4c389157220ac557884910fa1de43bd8ab50eae0c3c44991e7086222ee1f78d44917320a44268ab89167114c45948b5916a362a45bc87912f21dba45ac8fb131122ce250947891630294050869490eb362c4c483f110ea155c2ad8324845f0e64475822e915f2eac98648a797060e62452c06b1231228e45184ee89c3138455248a3920e0e6a396c09b15c9101e718872c8083101c02048a1988e1bac7608016913f1784571489d8f6625549ca489b814a0dec4a38c2c9107080c1de8d2290ff4dfc571487d818a2122427cd3d06bd20fea128334906b2b1455394510cc6010c55b48179d5e294c1b38a6a8acf208c1b680c70ace38c41cc48159ef63edc1898b77021a2f3435d84191b7202a41cc480788320e62400c4a911ad1ffe4918aa08ff3485456547c5873a0afa3e0c353057d1ee61798241a46210c2001c0030481016e02d8eb48f63016c76740e180b6000c07047a38006016c43e479b80b6000c40346e18006016c37042d38006016c169417d8006016c0be432180b60c823cac00300b63ed21dcc00300b60ee2228c00300b611420e2c05b03890c7e02d8003063d1e36001805b1865091602d800304890d86001805b06c11e1e02d8b588f0b000c02d92ee8ea3000c6d2474b80b6000c7ea40c78006016c063426180b6000c130472d80b6000c3e242138006016c10947278006016c865431d80b60c72390c05b1a511c76001805b18e91c4e02d80030e410996001805b04c91c3e02d924a8ddf016c38746dd80b634d236bc05b11391b1602d8f0a8d53016c3c6469d80b64e9a34bc00300b626a2137c05b000609ba345c0030db9190e02d80031189188e02d80031955187602d8003242d185e02d800325b9181e00190f48c07000c02d8f428bdb016c8f945e78006016c71f45b9800645122dac05b000642522cfc00314411666001805b1411160e001893a8acf000c68a456580b627f22a6c05b214d152e001805b1ec515060018f2c8a73000c78e453380b63cda1cac00307290a0e02d80030505149e001805b1efd148602d80031f09147e001805b2005144602d80031d8d13ee001805b1fb9134e00189f088bb000c02d845c899b000c75044af8006016c76c44a98006228220fc00311351066001889e873b000c595439b8006016c58243998006016c45f435380b6000c45d43418006) (ReplayFast.packedGroup 6 0x7843bc86e50e762ac437a86f3096a078c1dc415987122adc07185ef108a2c9c2d641478bde11942d4890d0ca21b8208ac78317ca212a062c3771eb102d61038649038a168c18f40ad8fc2061a053c663008d026e18990988133024c47c4085870e3972041d3951052026c3d98099010620a45718ac1105a0214566409ba72a20a457188910f6602b44308bab014e0c3c8f3811f103627042b18ab315824d7c04d86671c3102b69ca8bef03b6026a053d3951122029a04dd39510522b0444887b30136293c1878387012a217c1e98bab1c3a27043a7409ba72a20a4571889104a2026c053c7a710c20f1c9a7409b91222eac43087790f422b346af910081334e544148ae30f422fbc56686571582021656b85b51565020e44889c124e62cfa02fc597051901665aa8114803f007c14a401b89de3ff200cc1cb028d004e415801900b2004c02183890106017c042801b159902162c68647257e1c54549405f80b2004c04186471b2e061c7d5806726ca21f200cc0590026222400c405980b2004c0218389010621140f6882b00be1fcc25692bf1596261c2ee808480bf20ac04c80590026010c1c4858d0136017c1c6882b0132016400980430712020c05385dd0c8e368456540a7814e4cbc54740a7a65e010c1c4858d151a45f452d409b94ba1ffc89240858baa163432391830b4a40841c18611087e0206452846880bf017c009804307123c7c041405f80b228cc04c8a250026010c1c4858d22fa3eca02cc0c500be20ac04281ed00b2026400980430712020c05680b50991017e415805f00b202140f680990106191c422873d0e86132421e80812192191c1494085810a017e04180130136017a042c0131116100c033801b06b20166041801300b21d0c04c80a700bf191c415887c80b3016400980430712020c415805f03da05641c680b50e1a20cc4c48d1d010905664448bc4816b1634323817708fa1c043ec887c80bf0164009888b17a1016600980430106191c02c860100be029405087e505d60b9c239929319ca056202cc0c51056004c02183890b1a020c32381ed00b222244388833071a1c0423e817680b3004c041864700b21d1447d83230c5501660628ee703da026400980830c8e016405a883b107206e47e481cb0d5502d62fb83fb0169031641580990026020c3a180a7018a25720bbcee7108a099a0acc73710f9021606280848267484c0c340f98baa26745eb8bdb1c2d026600980990fed032e43d8efd1bc1026604c882b0026010c1c4858d0106191c06585fd006d032e0098043108a032c07c85c91afa22246cb813281f303e4009804307121a3c0c3804106b60b941cb916a81f3004c0658043108a20dc41d924506aa21ec34781870b8e244c27381328197172c3478691008230848c3409980260e1430081111e063bc41af868f1229004e009833f010601bc32386fb00ce19741c4858d0cce21ac04c8866817f199c43580a9193218540d5878c813302a43088615035615143c64085993e2a42009c82b002501de05f817702b1004e0098077071201bc041866710ce1ecc2c68647243e03e4548407780ee1fac2dd40139056020c009807707121634323808501323c4c51840998106004c04280770712163432380991e2628ca04cc08300260214041801300ee0e242c6864722fa2c7a042d32f00de01dc1c48667105602141c68c350ff10216422858d0c8e3c4c4d140138e8636d44158743002601bc0f680850132088c32e838b093a126443393630f661c0c6728297048d021641587430026020c03786471efa019c32e808508fa127424c80cb0ef203144c8908d0f8e091c0f98ce481972ccc44740859e7621f2009c0830c8e20ac009808510f9026642281f480270264041806f04aa19741c486670b1a20ac42286470026093427c83130baa20548888aca8027020c03782550cba0e24333875b0c8e004c18788930ba631147a94099813217f4041806f04aa19741c4866710561d6c258886710d61ecc1e980cb26c606142f28c1d049e1ed495f8f74830b17f400940cb802650b204cc5fd0eb62c52041c82b157a020c03b8d61013234ac561408381060e2404c8ac3242a2af2053c09b1251020e0418d53008601bc32e81ed04ee26b204cc083013217f43aa882b162a2af403b8abf0d660e242c680a71126020c04c87550bfa0dfc42140a7a24a298204cca9d0106026499793008133079c1c48083265e2d5c8b440838132224c41582e3157a020c05386010ed2004c39e8a491afe2afa053c09915822a2c7738a9d03da032c39e85bf1339026656180991586020c05381851539029e32e80670086029c7be41858cba019c021806f10562af43bd8a8b0e4a0b8c4c185af1a5607b489586510c9e21ac4d685110aee292410286d28197032c55f4083810620ac0c240839586020c0f38388830b015c5178a8b030a38ea065ca9d03da26f2041c63d010502666b080839a563efa012c09904960094041882b15a64cbc4498a3b1aa6038c554932301962954a48837121be29b419c8823062a2a0c32e82808197020c012824b1aa602649918ac715524cbc51d80cb219229b2012c07701322b1c59380250b1a092c0418f13265e28ea125c0830132092c5638d5300ee1f7a140c099004a1634769833d15060ec4161424b8496197404c9345126e)) (q (ReplayFast.packedGroup 6 0xe6446988eb095b430c01d448d82b22ac4330848b1d5602e605c8ab28917221c8de8bff0d350a0611e8d03128e323a096c15915622ab4756866107122adc05c8a5f12d20a048c78a47145a0dcc416809f05ae2abc076812d0dfa339c350844e81730f1c0ac8ab107122adc189836b036a02e425384a5065902e61b585d101da329410e870b1bae02e2196cddb07520e9c0b38297140106d61e98329187a340a0acc389156e2ab44bf8159157212b42f581b507a60fc41f583291576297c29b831306d60d2c115822d17be19cc2f692d70a4e472c79c41b595660cb455a8159157206d40d68abb186a2aec55a8f390cc21ed45568389156e1c5c2f5897f01c235e4544847d0b9217442ff80ed145a0b5c1ba812d0d421a9423d91070ff50cb60da8159157212b444883c707122adc5598791105a376c4308aaf07520e9c0c7871101b60cb43b787b31a8a302c7228ba4836b06d41c48ab702b22ae425684db09ee3aac54d897f07a60fac1948a5f0a6e0c4c1b5907109161c3a0dac159157212b426d83c7036a0ea41d38ab31bb6351406d90da836b056455c84ad078e0ea40cf8389156e056455c84ad09b613dc55d8eab11222a6c1e386e712fe06d421a8433061e0d944168a4723f241c45578207091612343598261050d13de44883c707e213dc8cd44db956a12b40ac8ab909b613e455d8eab10d513e61e3888707e2033427bc8791aee07045a044db87122adc54d8aad0cd61c5c4d385eb02b22ae4256839112fe088c152882d155e492437782d5073512fe37986f70d72123a256c4db155e12b42328aad07122adc2fa86b30e2229d44bf8b730412080424088a9115614e429985a489031c443598b73040e1194240804d06ea0fa464d86e089031c443598b730402082464584650bea130c25f85190902188c3e286490dc216a2070c4650bea1acc388857318fa470c10382090402038426183610a664b0a273c9d104c912b653a831509b62abc35984ad134e209a256c389156e2ab45598a8909b62abc359871114ea056455c85af035a2aec7be8ed31ea238b464c84ad0b1e0d0455a892111221e442478ccb023d06b64438d3f1a9606b2256cc351ea238b464c84ad1af1136e0ac8f32895b229c68c415982b20baa24cc64b08e7134c358428d89b61dba11fc23f05290a065568389156e17e457b918f145905662738389156e2ab4173864708e617ac24c8ab50dce25fc424884d077a12b44d3800502b20a041468a5e89cf0e2455b8aad0c8e17ac24c8ab51092213428e85ad25a20ccc002828187122adc1738aad0bd61b9c0ac828089330e0c1c48ab7155a1c5c2238845164e11cc2f5897f09ce291c4ae9183057e0b7424c84ad202214e2223c3bd0f06111a273c389156e2ab44228b2708e617ac8c1871712fe25741c190211a560b7415f8081070e126425689a70a7246346f28a5e895b209c2d386bb0d721f1224cc7b70d2d11ce227884c88bb0f7c5fd443d817a107a002c88d000a061c3eb91b8800b22348df8004880742c48c58297030d0e5e6ed94890382063400e438d83821eaa1c2cea51565011e1c68b27008d04ce8558207057e035c30391ee808f0e2455b839714ea100422f8ab5070a04cc1c68ab911622a6c3308aad008e34940e58ab315121f642018ce31459100e647837d1c0232440a3922f0762155c64e8850872f0e344738ab8871b0fdc44388b8871722145e2438587ee37b45594223835e088a1bfc7b52256121c5d686f70d7608ba1afc5fb18bd0d661a0901886ab11f4838435194ea1794559414786fa1efa040ca2d07122adc4bf82d70be6169c2c781470b5a460c04040eb874e376c075876e867b208c4b6421b81b61dba075c3a901b70a5c14880eb002e13dc06d821a8657486c1cd432987da23c217cd20f0c850b3e2b9877b1c2a32e416782f8864737448a142e787122adc1ba8a2d06d6297c1b282e7231a0baa18fc2d50ded0bae0648a7485cf21145938a9b07122adc426832f22710b0e25488de8083466c5ae8040851b0ca41998d61019229d48c1897f10923dec16185a70b5a441c2c7851d231e0b845168917028e11a2140ca5f051a032453a89950502211c161918f05ae47fc19c42c387122adc8c1897f1536269c96882ad198e0b84195882708820a4e35d8418851b0ef4140cd6110990566558831304ee1a041c48ab715760c4c88b8b97230625fc140822b051a0e6c0ac8f7b08b90a361468aba850325fc1c48ab715760c4c88b8b9723063294140828d99322ab2140c35307360c9c15f8159119a0ab44248f7b0a3a3634081427787122adc2f58aac84cf1184363859f104d095656f80431561092e557804315a9088e0d98cdc841f2f7415687c082870e1c0738142840b1ce424f8119022e11b44ad845483eb083c39d8ec883db1f1c40c41e78dd23dbc3c641e387c61e344878fdf11c21eba0f0c6e9007d071631b8d2481eb1acc60480f5045d06ae3bc8c18830b021c1d5400b9bc23142000c00b000202020bbc51d00b5056631e897f0c9e0b720a3c97f07122adc0718147155e0dd4412858f0b2238ac19c8177156a056423181850e961d34523418583ee115c69686e482ef038c1c48ab706ea209419c81f7166e0ef471585910b1e20844bf8147155e17bc397838302b21d2c16e82e108ae167452384191092) (ReplayFast.packedGroup 6 0x32a41088b5281b309243e780d90e6a462c2ad920523890af615e81110086394a15ec277154603b4021804722fe2b0213bc01315e909be071803884d7004c417421b84361dc2134c0e71bcd095e25288b2843f004c5714215857a10da0fec4db0915032e1fb80cb10f600941ad82ed030d009643b8d11030d004e4148013004907c6021804683a718cc69841bb86ce0c4c652911b0136087c40341b583e22c4a0c4c92325720eaa0a8caa5153a05446828a8680cf019c540406f80de2bc20bcc20722021bf419a81830f0d05665c98564826736ec63582be822b49440fe408997ce0c6c0448009095d03ae410910c816b126c00b409d8b2209ba040c3190831011e55980b5164e02740ac8ab1008e02d455c82e704ee032453a80b701022ad43e38aad1c6a2aec4bf86e9109221347b7877905660ec43b7877105ba0a641cd80db251e054c52f409d82b22ac402380b51572032453a80b701022ad43e38aad0a1a192c17f8849155e1de439a8408810302d455c8aad20560564558809d1d562ab455d8673016a2ae41c48ab7204244c471a80c914ea25fc16e839b2436297c4b4918f148e28b43988ed502661a7c040409d816a09dc5568abb013a2c9c374409d816a2ae413b8abb015240845568e3512fe027426682dd0c961a9a05bc3f11bd902765568abb226202da023cab302b22ac404e80eb016a2ae41c48ab7022a2aec34880c914ea2a6c02381c70382028433094890fb20d5496540eb816a2ae417588630d2602d404e8115033e19841c48ab902b22ac455b8aad12fe03ac55a8e352042219c05491310f660e6c0ba82dd1512192c69240eb90c61a4c559809d02b22ac439a8115038e07043c794890f8e3cf43b7840d0a860854372409d822a071c0cf80a30cc20e2405a8ab905ce05645588aad156e25fc557809d019229d40bc8207156603ac55d869305fe21ac7c990ab1c6a219c0da82f50f661eec47c890f05f60f8c12b8d23043a0ec4949832c81d72abc05a8ab9071205e4559820704a2032453a8115014219840ac8ab1156e1a4422f87d915362bdc55a80eb23de11f48194179816a2ae40648a75155e04540ac8ab1148e05e455d845f156a1dec42583b11c8905e605a8ab9019229d45578115038e028c33081591562218c3498867036a1ecc3dd8ab3156a0c3c3a08793080a48c4196409d955e0e2405a8ab902b22ac455b809d0e522a240648a7508be1a4c79e8ab2822b19840bc818915761a6429b8115155e06d60ac8ab1071202d455c8ab7155a25fc435886705b2032485582ff1c6a29d417a82dd129e0e6c7178a5f12d2463c5238a2d02661f0a08ac1890d32157c0bc81591562129c29b80a5016a2aec330838915720b9c55b8aad12fe48bc06c949b1a2e2a2455a821d0e1a1cec5e98d2510d6219c5238181034a192c16c81150f81062605a8ab9019205645588179030e1f941fc835082f30e2405a8ab902b22ac455b8aad12fe1a4c4588d770d2a011c2ad8557019229d422f83f1156a05e4557809d01d642ac3bd825103a62acc09489dd151214343af82ce82f3156c0ac8ab125960e5c55940eb82b22ac41f88047070a091c1bc40b582b22ac405a848d1536136c07580a51d0503ae41680eb156504b618787411cb503ae0968ab51122056455880b5091a2a6c26d87c70f223cf486d82a70aae3df45008a7507de0f1c075412d82b22ac405a848d1536136c55d87f3025a1f4c1e38ab3036a1a64253855f0aae526c736876f02f22c741f589650312214c21a41b582b22ac409680b5091a2a6c26d8abb0a221f4a096c159156202d42468a9b09b62aec0968389156e15143d98ab30502297c189836b1d0229d41e381b51bb609a405181bb04d60cb2134c15915621fcc5568389156e1a649388129127e526c544920904d237ec5e94545891a2a6c0ac8ab1016a136c55d812d10cd14461e38e4484d71294385840504d650ca26dd1bd030d123605a8159156216bc3498887117e056455880b50b5e1a4c44388b902b22ac42d78693008e297c1c48ab706d60c4c1a5821d07f61a542ad83798dc62aca05cc3d3191d02d605c833f016a2a6c0ac8ab109162aec13b812d155a0de4412831517c202a437c8bdd0f190de60ac8ab104ee02e405a8a9b09162aec0968ab306f20f1c1f58965074e376c06d8d1307122adc0ac8ab1017204b413b848b157602d454d837912d2291c55983eb078e0e9c14b896512fe1de43cb8b1d155e057437e9101002e3f8c4108537072a02a437c839a86f305645588aad0fa6219c5f0823d0f660f4c3858d47179102e605c8a5e85af13343d886ae81730564558848b157602d454d8aad07122adc717812d12fe269c4168003155d02d60ac8ab109162aec09680b514be3a0405c8a74816b0e2455b8159156209dc2458845155a25fc26d8a471efa29d48c783790fe620b416b8aaf0dfa209418c847b1d7a02d21bcc15915620e2424584db1efa29d48c789651ba20fac8a083c7010e10d45598ddb01b6214c04f83790edd04b60ac8ab10cc2122c755812d02b22ac41c48ab706d60dcc1ba8a5f148e28b411e8111255649fc2e8412d82b22ac4330848b1d562aec2468a5f09b63df453a812d1565136e0ac8ab105022aca246c15915621984556848b157619c43398313091a29d403083d908b63b9488b82510736))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ac304453d94c20fe42bb83651ca237f42ff80ed026e188a0d3c6b3284a188c2ff857700a612c44b783650bd630047bd8551034e1ac42b1853d0ae2162407283310f0a01ac36887f5124211842478c0a8b13169c2d6858d08ae07c42718f270c09069e2f5942506ca072c0d3814d01aa169c2c7858d03e218147b78585845235e22a8c5eb0d56072c0a680d50b4e163461a8ce08a5b224418791b50f4e2fbc5d5808489bb04a453244a982ca011a172cceb0cda177c39785731d7e2f4c2fb912b19b6068c3d88e7109a500662bb94250ac6354400c80a30b0a161c295805305ca07043a742e5a84a177c2d784dd25ca14b200ccd510ac63204a1283650b5e1d5417285510eb612a430585890a56385c0f885dd0c0a337c336801917a51d6e17285510ac635443aa8577284a177c02984dd86ca385c0f886050cda3f6c357863103963fa42ee42e58ac635443aa8577284a0d942d785850b0e005c34a807d0a56014c18182e5247a13740a48cdf0a5b385c2ee42e58aee005c18194250b0e014c2968d5106ca1d4c13e82ed05ca1dcc00947558bbe16bc076836b18ee336a3a7ce17008d1d2e2c985df21fe02a437c91db1f72229a38dc71b0e2e12321b9c37302111d1639f8375147a28cc51b9419145d1d0e57082d114f91cfe1c2837514551cf619483a8837b06f41b1465186d20de2229c4531e2d00964438d5707ee009432892aa8e4f117c15485e904ee12141c4440f8bb618a4292840e884f005c21388410e4d1bd637a8c670d1222820a1c1db02851cde2b2886a8e67184c31443018cae0c0211fcf030b960e9411f472781d20eba23bc3eb074e488491d84311bee11da30fc661013d0c0632a807e827722441e3870f22820ea432b865512be05ac30f807f06022d7c186801701d210c421a84a103ba04ec2e8472591220c3c69087f08e2b05ac1d446cb8d961c4e29c85a88e1f2244644470d87021722309c6890d0a005a2abc8910fd9105620a8a510e662a4a29dca2f026e28aa287caa920e20e32248c923048e1dc43bb80210f3a155c28341018a76164c248891d1242241c46781011fa6143c309470380ba07c2114c48f123a248420f8229068102ee44280bb00811bfe31e858d243d1a866ad80108d270dd430a80c914750bf62f5858b0cda44e45ee86f9015214cc1cd40c184860302169c7fd0a32200a167c821059d03e633180f880c7018c169427184e20bf2132c31304c91a3e1f586a084372ee410d465b99261a3a27bc00509ed171603c85c48c1b183432d401d8c1a00720b8c60d02e1196630686588a0f1834283462d8c1a1a4a023c62d008d18a631480468df7502c02340e981d2011a069c0d3008d13fe27f80468caf195c02346218c42011a0afc15f008d187e30f804682cb0594023416b82d6011a32ac655008d1a2634480468a07140c02346858d0a011a282c505008d13f627e80468deb00842528d268d8f1fcc1a842cf90460b3a07cc63301f1146e01487a285a7146c169469d970e1a7235bc713066d054e1b581528d430df464840458e8e0112264c90b0991002e1fb800a8d330e44a10418b8e7e062a34bc37d1b5d066e0cd8b5086ef252c1c640c58e6603121afc37706bd1a4603e88ae88931d64224468f92aa2eca083c753020d098e3a382628d0300b439343f387e63b6a0a3c947028d19763a38b9a832b3c3c0ca465185da3892327c75322b9193639c8b1a8c5f1d6488242999f5a0e3206dc29901b518ae7f384088b5716ac1fc4627929a0eaa288c0430a2118967eb845e8c4732d41c2413f827e019a30ac95300cd182e8f683888c13204c1ab4605a70601ba300d3e900cd17f674c806e8bf726e42044109821212322fbcc3f081117c633080ed1d6517b66928bd30c9a192c81080a9232213ea05dc0bb030d178631280468bbb189c02345db8c5e011a2dfc3ff06b912ae2e8854f18b212aa2ddc3ab00de0d9c6bc83568b3f1dac575459d94da4c844244269852a09a2009c01310fd15de00988168743004c1d044138026104a2b2c01310691556009887482c3004c0b0409f8026027a2a2c0131d250196009806481a3004c068451180261e221e4c01307910b1e00982c68553004c15442e980260ba2285c013293d136e00993c4895f004c9c644a980261812246c01314a5117e0098ac48813004c4cb4401802618221c7c013071d0fe60098a6a8757004c5744397802622521c6c01315dd0e260098a94870b004c55343818026182a1bcc01314710d9e0098ada86b7004c3ae435780262b421aac0130ecd0d460098af8865b16f47be42fb8d662c6202cc0590e01022e25488cc8087022c021826a85d7306453b42e7830e21cc706408b8f2222143e48b5b011622da16cc4ed0c210b3e35a86b70e390af66cf8c0f0fcd010e3e491fb0f921e3c3b784ed0cc220b40218047164e402a108cb5317720a5c00b81870a02155414a85d0836b004c41780d9859e42c420082bd06c60b946fb835d008606d406c83811ca506d616790b108020af41b18df705ca0a740da8e3d042233249bb4211859e300c0a78401057a0d8c85882e515ca010c02388630422005c85087e3182e462c3308d610c29084620082bd06c60b3c8588df705ca0a7403e80431806028c2eb838d0422142c8c586ff08aa115c009947e859f0ec41ab8ae48423) (ReplayFast.packedGroup 6 0xd940068577061e2984058885f14da07d42fa83751c6a0bfc4b790ab05ba236c3d78fdf0372055c5ef41f59c86004a0efcd45002506e630483f90002182ca128365001a15dc1878a610162217c53680c914b217d41ba8e3505fe25bc85582dd11b61ebc7ef82bf11de055c357886b0152158c1f18819035e1d045328dbf0026188c1d38291052e01fc30981a789fa17820abc96f07f2198433985e1048a150c53240b18c120fe4000860b284a0d940068577061e29842fa896f0c6200640e581d91fbe1aac35886730ac602c46268a6d2156212471a887d0ef209146a28c4314c902c61fc942503b618c42bb830f07a610740588bef203e4da2058ca6d10d234cc42440198c120fe4000860b06ca00342bb830f14c217d41ba896f085e10e41e9889114da2f845f386e910d2032417f90ab109238d443e862309f61ecc52c8779048a0b245dc83ef14ca49c43a08700801b18242bb8019001a29a43a08a61034e0f1c52c80010c1602c43818a6e81630fe4000860b14ca25bc64c8e2d1ea20d4c4548480801b00641d880010c160fe4304872906ea15dc12887f306b61b9c53085f50ae600341e38d9f14b202c42d781fd0c0a44c4716905306a60e644548b83009a130c2608441092502c652c83f90002182c53083750c4631dc5e98ebf016229bc0f88593259a04dc0ab847d0c36004c2768324816344c4716905309a500661fc8609003202c46408a650002182c1fc896f01c22982058c6090002182c1fc8729284a15dc1b2830f037214b41e68563247a298402485f5016106e653081a794da0ec400980c9109a212c52c86310c6e1de491884fd008e05ac1d18d450ee5006600c860914c2069c0dc8577061e0ec400081df1f362eac3bc884b14d9077e2bb830f0f26004a0dcc0010c160fe42fa80490e522e9c64041a787f20ec40d38c8110ae00320d3c425112229b40648a5900261e4c91840b188ca130a00cc3b10c120fe42bb8365131602c4179830f0612320400683c71b3e00640ef823704f607dc000860b07f21ca44b791b10676039406e8f6b073a1e1a00cc60907620fe4640800d078e0f3c000860b0e520a6c530857314ce200c3d9913e801b372c536400187f250942bb836500a6069c0dc8a650e8e000400c8423016100061fc94250aee06e4532825918ee188c57b800d19022984000860506ea20b463788670d5644bc3de87bb2322134a0dcc1a707f200346408a61000218143da81f50c1237740dc8623042e16e452c83c714d906e6a12857700a60d942ff814b09ba065c437414b821e07640dc814b0d1207220fac6e714c212c41fc896f0d7e1acc12683c71b3e075e3da87170de2209c61a858f0b1616442a386730451069e1fc800d1902509453080010c0a15dc02981d7039607640ed81f504b217fc53287170f6a137430486b3034e115c378847d0a52138a0d3c3f9284a15dc0fa825914ca29840068c8103ae07640ed80010c0a1ed426e86090d661c5c2d7896f0bd6069c36891c30c920cc410087130f0d14a6a1285ff0ac617ac60d85c889bb1c5ca1285ff0aee014c1b28753020e424c06f847d002e0c0c5e7827c83eb0fe4a128c7703ae07640068c81000218142bb8013186a13720ebc3f9001a32040008605003229943da81d703ea0fe4a12857700a60d942ff84e99aba398a00fccaf003d02ae2ff8e63021e014c46c8b0b002e0c2406f849b00fe14a4274401987f250942bb825915ee006423e80aa803300041fc94250aee096457b800d14c21814311874700a60d942bc80190afe3e3a0fac3f9001a509453080010c0a15dc02983650bd607d429e874704b2188c2bc80ab00323e3c23e857f89ca03b422b905b1bf914f600083f9284a29842bb800d19021814304805306ca29941268cb30f6a35e432b847d03ae146e2ff814d19be011c4718d5109c507d61fc94250aee003464080010c0a014c1b2875311b2146c0fa8a6516161c5c3da82f31006158c29e86230bfe398c274810f016914f61fc8a61000218142dc92bc83eb0fe4a128577001a2984029836504b207d431180190c9a039c0a1853d1e1a005c009927d0ae3140c3b7451b87f250942bb800d19020004302805306ca1de428d82f30afe29940fa85708aff1c5c875457187f2509453085770bd6003402982590c4631dc2bc80190c9a33540a1451b86ca10e41cb827f8f2e004a006c3f9284a15dc006836504fe1e843bc859c84ff193c18587590912014c187827f03de246c40c88910afe16045368c6f04c601fc85f81db085e0f14944400d8aee0fe4a12830b06ca1d642448053061e09fc0f7923d233e257c4b1800c861712243ac830f05da2c2c3e88262801b00342448053061e1d6413f81ef061615fc13190bf14da0e9c223c0c914b1025e3ac830f014a15fc5838b0a801b1224029830f0eb209fc0f787f30d7a313421c811f217e0764375400187f250942bb805306ca000418787590912223447b8c5304fe310470e809703de479c0c987a112c500061fc8a610bd60fe4a128a6103e2162453686370ae2076c6408577096225bc69586090c9e01fc286858d0c6e34ac22391830b4a01ac0008919019211a42d3800d0a3516261fc94250ae2072c6408a61105a18242d581f107f217ac31986ab014e19840d3848b14c915c61fc8a6103e214f406a80388aa3)) (q (ReplayFast.packedGroup 6 0x15dc0fa838903a6195c32a807f06122eac036815706ca115c139806707a20a2c00b81d910aa10e21e8c001227e1ecc58b427385224c2c194862125f1057e0fa832b015a181402c806d02ae00042bb836500260cec22b815f0b0e21844168bab09fa011c2f0853503824d720afc33b00ce0f6442b845702be0c0c3ee8273281a509c21784fd03b601fa0afc01703b2057c5e0862882bf07040af81bf0bc2321c1e8433b878e053629489910fb60ca40a6432b815a181402c884503ea0e241d5806d06ca0d9c22f832b00ce0f1c19d91f71af6087c1c291d709c618cc30985e10c52140c3f7821a89c717a42b987b522ca0bcc68286b10cc2199c0e585e1085e140c194433b8ae61ed438c857704a218c4682809910d10cc6324864507820c44481432b83ea0d9c795800082db3cac03340ad83e207d402c845f0c660e242f4858d108a33448fb4059865607d41c683ab00b218243bd833080b30cac27181f500da055c2bb8059002605a4056416782da07c2056c1f1071a0e241d580ad070a117c31b9126819b0a5c59840ad819a061c0569114819b0fc40f880cd1102499c730858703b2043c3b2815d00fe4ce48ef816708de05b632c853480b30cac27183f103ea01b42bb833b0e76087c3ec816d1bda061c02c44e383ea12661e7838c8787486c433858310d105a618483c3052205a2195c60503ea0eac000815708be126427186730ce20cac0fa838d08be191c0fa838d08be0eac20488490f021e0c71a82dc8a7b264429487db0652005c0ec810f02d60722294c99117721dbc281850509fa0ca400b92310bad138e1d5838908be15cc1c684091c6a1ab432584e320420b72271c3ab0982117a26ec7bd0ead130690d8e2f0eae219a24cc45f071a38d422f83ab0246126433986712436134a24cc45f0756048c249d21b1c5e219c3dd84d288af1f6c2b8444d83721ac435786310cc21782131c3d10edd025e13180a3012d0f96269925087c71dbc40783d189fa01fa1cec16b1a8a086a1b5c30b023d0da63b18db9073506364338ccf0d4d01b60fa845f0aee055c036800d03190c961ef83e109f500361878bef11220032162c043043d055e00094250ca101b60ab806d03ea0e242f4845e82af055c03682c703ea18243bc82c510420ba436642c583ea055c03682c7071218243bc82e91b663daa0f1c56f100906760fe8367035a087a036c06d0025065e2c986330baa336c2d380ed089901b60fa815700da07c400083130c12065c44385550b1a303c1b3419783ea055c036845f03e20eac30492bf071901b6009819d0aee00040ab860903ea18140cb8365163a01b4162865703c50b1622f84b1062610243bc858d0cce18cc607836704b20e1413b8f7b0542112c41341e383b6014c07381e30bfe0e7428d923504ff171c31441e380ce117c61d8384833b15dc0ab81f5032e0eac363825903c60672122c1db0cae039a0cec57702ae1b1c12c838500020c4c3048365104e087c3608b1d00da076c13b8ccd0b5218c406a8dfd25ca06720f1c58b0709065e22f818d9eba0e32073c165136206740738505008d055e000836b02ad053638a8016803f17fc029839d079a053400b801f032e23620abc24500020da41bc818d03b6055a0c6c27f064a0e5c1c686050002078c2bb8365031a0c0c00b82c5032a10cc1e883d907ca019a1e8c45f10d6087c330866707c64302162c7790652448c033418d88be10e421b8f0f058a0f4c194886b07a21984333818d0c510f961e2815687c7057c31443cf8192019a1e6c10f073b17fc7314325905a0e340f8877906490cee3f28c9283c71de40f1882d00020dac198c38d03e20c9660c845e83c707d412281e30ef20d9400990c10f2e0e341cb88490c6218dc28184a9008e4ecc72541f586d600020f1c00106d6117a0efc5030bc1055e8608012801b0f3c042400183be29a40ab8001064a15dc00681df14d21d3418781e30f66206478d876f0025078e0fa857703be29a41b281e31ac60cc20f1c86907f250940ec80010c1629842fa81f514da0dd419d80170592032471a81e30ce6219a19dc32514c2077c5348ddd00261f2c2b84331861e10bc1d88a6d26422132192c1df14d20034122c78f0025077e00680010c160fe41ba81df14c2091430292bd049b0fe460a85730bea25bc00c8e35204221a433987bd093213ea122c3f90002182c53085730bea0dd44b781f103ea29b431b81c51c6a408460c86b10cd21e043d841f5905a00320efc00d105a000430583f90e5e0dd44b7857704a229b45308573019238d481080190366026453783e503e2242460c878105b900661fc85f512de07142f68ce0801b0fe400c8c8103be181400680010c1618241ba896f0aee09441b28a6103ea06061e9818083eb0fe4000860b0032320453085730bea077c30286090e520dd42bb8251182a21ac3398465098621a402687bd118906062b985f50e5202646928bd3039606040d2842f05e62014401877f0efa1ef416b40998ce619c44328803287640bc04c827083bf0004305860903e2017453040198032055e53780b18086004a00cc3f9284a0d940068577061e02c442f8a6d02ae4c8400c415787f20dd4a128365001a15dc1878a610002182c2fa80b110be29b40dc81d903b6077c0ab41b98cce18dc0f041578c120fe4000860b284a) (ReplayFast.packedGroup 6 0x1b340b9859884f3018453d427599f628f2131c0cf104d08fe3a3885a846f03741ca421185a60842031c063064108ce2f7858b08fe336c76188dd087908462ba8802841b005c0b5862883eb1634233903c83b711948f084c3260615bc32941c78cfe2bf20e1cb1d04c506fe1ca882683332dd453d4081862e02020afc6e30fb208dc1aa870082af13f41ce80468297134c3d88e31287504d607681368243289c5b48a7281f743fc43386671539039e6a28e91227e140414580168163198c3338aaa812f2eec8ce8a9c812b0d6c07d827880fb0c5419b83b50f0e38b4829913106a501b6334839a808b020c433402180420294279829c807f1ce424f8d2680273c7c1bc400789fa1dd2000c57702ae01b4003830f008a000477380970eb2122458582330a12004a000c1f50aee001c187806d02ae01f40fa80450aca00fc0f88605188a000203dc1d9061e207c7cd80950a56071c0df85dc8003004c01f81f103ea001c057838d008a159422f8605070a10240368157024600042bb807b0e9a182417f8dbb21560c945f0403f83ea001c01f838d015e004a01fc0450aee001c187800103ea01b40ab8123058a181401f807d812e1d642448b0b0466142410f403f870a19dc22f8ee70c6e38bc01f4045800e02c40fa857702ae01b40038045002601f41b380af071a1814204800108be039c03d874d0c12326417f8e3508ba38bc1cd90ab05b9041e282876e80f70c3c03d881881cf02bc22f838d0f6635143e580c903b2043c033832901ce07240b586670791039e33083c880f702bc1c6830f1e36039c03d857d079e0c3c1948e911a8a20340d040e79e363e6c406876e80fb0c3c3a08f3b0f263b740f64059912210449d9840b10c22d2494340458aee001c0fa806d02ae025c185848901f61dc410f401f8eb2193c03f81db003d001e0fa806d02ae15dc1b283ab00b2014c003838d00fa01bc0f8845f008a096495f83570ea602b410f8e610ee21dbc10880fb04f609f41818144815b07641e6407d802607d4003838d00fa191c22f407d83ea001c1c683ab0aa201f4003805903ea01b40ab8577015a09642b240ad8ea6193c1c683ab10c6014c1b283670f6a3504033886907a6117c1cb85650cce17fc05681db020e01fc06f84fd28f102b621983c504e901f60fa83ab00b2055c2bb804504b201f2055c58d131a12da03ecc3506cd01160fa845f070a001c1c682770b16191c16585a6800f055c2bb805900a607d4000831300da0d9403e8bab015618240228861110e181400980ad02420e1413b8007026a10742a280e700fe321c1488559065104d622f833b0655048612c83670b6217fc029812103b621bc731851b19be09fa090c5ff04b2014c03f82750612088414781350eea05242828294815b117c02986610cce15942f086290bfe052c2818cdf047e005c43791d72459011603e857702ae01b402c81f506ca02b40228604815b2eac0f888870c1a021403c81db03320c0c4b884331ca237f400b83f10bfe048414d8559043d0116055860900fa07d42bb815700da0164029800106260d94056865700fe0c2402282590bfe0884348820d02be198411f415f8aee01f432b807f06ca055c02c8053061202ac0228259044217fc0a5806d10c607d4009854502be156400b40458aee01f432b807f0612218c0558bab02ae01b402c805303ea0d942b28013051e01142a28221032f1564139415f8cae01fc0528272808b014c3a3898b08ae137c00b8045196d02b622f858d0c1a303c0ed819906ce39446fe82590ba603b48bf8384815707d442291f480fb20b40ab81f500b215dc0558259070a01b42b2874702be01f422f805306ca48f42168013032e01f419d84fd015902ae0e1815f110e18140fa845f0156198433385e109fa004a055c1f506ce070c0af88870c0a055c2bb805900a60004189806d06ca02ac3a986090b62108c1e8846b0a46136420e821f1f92398c2a291df1e19108e443821f09fa2fca20ec88703ea15dc1b2841d085a08848a0854487a301ec0298275083a10b411091411d02019a110c0fb044104d609a85cd08fa16ea13ac5ff00a613a2055c82d04ea057c44381f500fa01ec2bb815700b2014c1b2923d0836109421680ab070a09dc2c585b70a8a11f410f83a91bb64b3c074427583ea0d9c0af807d00f615dc0ab805900a600041898365105a182491e8c0f084a10b42c980ab0709070e42a815f83ea15dc0ab805908be014c000836502be18c429782750e8e09644c58981070a09dc00b8cc703b203546fe81c3058210cc24583c70c0a0cae61d806684eb057c32a858d03ea0d9c42280010626303c8fb415f80da21841e3807d00f615dc0ab805900a60d940af85230656004c6798775218a03ec657827b04ea13642118e50865707d42bb815700da014c1b28747015a087a0afc15f03ea15dc0ab805900a60cac3a3825909ca0e142b2827719f10cae036815f0a6a07d41b3801309da117c27e858d0c6618443338565035a01ba0afc15700da01646a8857b02be076400b94270025057e02c857702ae01b46a8807d06ca057c0098861078e01f403d805319e61dd486280fb195e25ac13d415f8aee055c03680591aa221841e3805306ca1d1c00980ad99e61dd4210827a80b307d422f80ad0c0a07d41d5832b00b20e240e9815f0026))) (q (q (ReplayFast.packedGroup 6 0x16845268acb040e2de4519415b99d20b7c82e8188805704841c0802b0c6234145468a29165a290a090cabd14c228bc5968a48812f0e440904095872a05e2024cf2b08b63b9418d83d9095900de01b862b012a025c9f18ac10cc219b43338ae102b60124551415b82b64f8a04bc09505520e4456080970cda2b8455182a9012a0e4456080970cc200dc090862b0092056e9ca8acd05362b5a024c00105521d1c24f809f01da04ac2ed8687009228d43a4812e812f2b843158001108a299c51a831310da44ec6848b4f055e0cc43a84095855200043158037096209440e18d9f012a03f404b8ee3082e414c10b8e2d22621ed41cc88eb1706056c98283a118ee21945d08b2f0461056e1818a2514ba15e485c8ee923b5025e15480010c56070c6cf8037012a03f404b86610ce619c40e8820d050a414c10c83271ec2053c46b862927b2056a142c0010c562b3c5348ad90507054c1e54219800218ac6cf80fd041a0d44338867320a6024c4798219208a0a6c58b8a64843321943da8283073e2b2c1d98b2f0509083653c8a7f14f61ed414d41d19c9e3ac4094812b1f1214142ed40978386074401b40959b3e12c404a866703a2025c77140958552163404a41d1a842219c3d98e1283870e441e3812100f3065c14891d70352184c7228d7700f236240e141a983be0832092c16b002d0486154858d012a18cc33386e907fa01dc43388d309b902560008abd14c228bc5ab8313221e342201bc121012a18ac5608381083608640928631006e0f441614125824a06a433081d088372b047718a911546299c33690df05c908663158ac1070208643188655006e0b0c330809f0b9204ac22985da858720840e894a9159908663158ac10352074433086290256027a0e8ca9115c234945668361146906a65668a910e922e7a04ac2a900ae0b1c12880010c56048404a8d9f03523b8c10c82c30c62105c10b905301fa44c437487f506a63f6c3588a9f145607443c34417a8922412161c057024202540d482c3006a085c34c886524d9086610c84170f6a3cac71042c383523b8c02b8121012a18ac00082c704a21b9c20b80350586298c5128a5d06c2338a20bcd9f0002086418193052892483c829845b22920e644a8915486073a0448241a980ae048404a8d9f055218ac00082c7035218c432b865500fe0a7c181803501fa1ba47b7822114d2298c8298b2f1ec2149a181c121035218c402b809507020c0c1e8c66106b503f655e8ac314c203f453b435b8b92172c12d812b0bb50c0e34c8b71144d06a60908057012a0aa43158001035200d41dd8e2d0442298c5128a5b01c63b0c7b086e0844316bc7408b1707b21984181421994c628949058a5a835318ac1c081250cc226b434c81a914f229fc0708a70824b1784314825b27ad02561e381970522218419d8095082e106c19482210ab102561ad83c71bb639048a08219140a10a404a4079878e01e40b284a907a2140c0924291832e214c58e8d2108d612a4281801680570f1c139802b163a475c30985c904b61782015c3c700f2059401583d0832f195c32a8b1d00fe0a440cb427389ca195c32a885d00fe115c13944e58676214c235891100590eee1548abd158628bc54582e316ae16b41b08b9e8243048451b8a2f03a628a2090c58d1e3e0b8c1f440fb9a060ca204bc0fb012e1ed443289ad0242298c52e859307761d2a090ce810241138e534890b283d137e2f78a9289b328cc518917d1449130e26185a889af119476184c38642037430344b78e923b0c54844b3908a03744ca8337055e0f02133c82707360d4c1cc83950642099c4ca423787e6005a0e3c6b30ec6299490d81c7046e0da2205cbdf191d06fe19f86770df2467405483d30f1a323c0304063a6060374303806280372d2c13e81f50626209c59786b5059e08243bf83350672265436983b30b46106420588d5124e19d400d40fda0a645241ec8e81162e3b943ca84dd01fa16cc0df41c78626071c39190e924362cbc35a8399170610647d480fd118111ae1e383ef10c20ea40ae8b1c86bf03f484b42c39d022fd433090670bc103c6025835f025e075407882c2887f148c283443d80ee3dec400442f8d7610b620f809a884b0c4c211c0f921d1107633484d70d55026e464839b0206026a149c98d0526209a15dc633039a169433192cd224e3ba415d8682882303e455e406d8cca01b2092ce450d29040631985a50b4e198c96681371c2e049477484b30201102e7bd858d0b4a1184854880100ed0ffe31983fd8cce163437485e70576169430880a9211e10fc45141458b2a25840a240818d661c440f48b2f07960e640408526875b1e441ce83ad0caa055a1d6c3fd24460ea41d683ff0522005c03f85030cae12a21e8c2ff0c52195c03f43cd8bd629821e5c6b30e22326459788270a820e6a1e4c6610ce618a47e1925e810308242a4808086870eb432b865527f90aee32282ba862f234c03bc58d0b4e01dc843430981da027a181cee5011203b4091809e85ff19540d342cb90ce0a6e0708dc70d6619cc338886903ae0d0c16a83150f190a5624986aa805b36240e1865707960594314802b9012184a001c58b1c5e000a014c02d005200ac8f8428f8bee25ea11bc2371d850a2e29c82be84ff4e8c3188ebb10c109f62c6863f256509ee3bc8bef0d9e) (ReplayFast.packedGroup 6 0x29ec1068c34832f44c409f8123067e1b9c0cb944914e621ac05482e50446084a0cbc111032e1ecc3ed89111bba251c344914d2555065e7cf83551bea0a8a03ec97300fa086453d40898bfe2bfa03ec123113208fc53982e514e1018e19f839107d625948c7803722822bdc6ee86670c5a0a5c06d87b30f7a1eec3da886b0f1a067c8c881af002e2f4c3578137150e158c550849d0ac10126014802b009229dc7be80630ba609dc1408f2311f9018e1be8063157e3c8c3598dc710d23b4c10e83d3255630e2031c7231306048c44c823f18722a2c1718ed31d86018c8f04049a31e00dc57b8a9d0cee164c61a8bdd037e2afa014c02b067e0aa40148abd1462038c01c804914f200dc566404986ea038c4c387e920a638b464d831522620e6c1a983992276342447288a911960ecc10585cf0a660bf400485ad020a118c733403787d625947209141052e036c0444029806e2b040248f7d0e460dcc01488450e92293c37e8ce7040e208c23d84d10661012601b945b05521c8c01b802b158201f40ad942d17520124106415b86f60f1c1f589651ba2450444d8c87197e0a7203ec2a912d229f4a2d80498e4638b489890530052065c51a40378e4600ac01b83731efa00a4024807d012f0f1c1f589651c82450414b80db024202260b58165002e2c7403f876f0abe0bfa03ec3731c0e29045138d0901c6056a024c72306e600a45178a4901c6081c37e8b631046025c67d403780561c8c1bd804901fa01f42588089175200dc30a8375062a28cc35981d6806f00ac1bd804905521c8c89880fd01122ea401b8673041a414c18a83cb1466065e18a8f6101c644ec1d98520806f0aa43919131011221ac61a80370a3e28cc18a80e3165e150478985a9067a209a03ec72306f601240448ba9031211f41c0808900fa19b43398dd528924c7c515893920a60dd41e5407d811230d403e8375146506266bc84ca80fb02244358c35006e28cc54780e300fa2e7a07ec3c7024201e2044c37b047e0a044b4840b0cda51243c58a2b01c62e7c4bd837500f901261288723067e260c5178375165e0eec11f8abf1e461acc5d192e1186a07a416a81b3045d00de898833f017229ec6e38c3505aa19cc3c6402b806e00ac00084e314d229fc18d8ac31d0219cc1108284805700ac531803714f20f6455e800117462b2c0248e810ce60882024d3051d0100ae0158123006e00046cf8723005202240248a591ec2414c7169131165e149c1d982091b3101260158123006e00046cf87230052022442280491efa381c520813f1a462d8c4ca8ebd25ae025641384d70f35012601b80010056048c6cf87230052022404a82510e4600a4898921b22920d4c1cd83991202234c4758049027e065a04ac6671d020252044ca6114ee03f48a483d9162e16bc04440fd935a2a7433b80fc806f00dc5708037159e29a401580010626062403c81a9082629440e182070f3e2b620c4cac300d317ac1ff4037806e01a456641818ae60262034c0370002299c1c881c7158100de01b8a630302292c1b68413157a261c1c8802b0246373403481a903862b2c0c485eb0f6a32346f2822710421ae406383df07c20adc96b842d06a624042594181806e298c03c806983022af201bc001006e1c8c1c8802b00d200a40ed82170352070c53282198f6a0b2a10bc667177602a41e6863303cd076e015803700d20e440e3c723005244c490d8e2f06a60e6c2f58901032d070e58e833a83530f1c122419786262cbc2a092d7104e12cc1ca418187220252034c7230722048c4228a6113062924189820700d21eec29f87fb0efa0c72034d21b0e4621141898b97040e1bf41a98d23030624041e082ab0f0e01a412f88051e8e12ec34e4037800201e4015838704a20f1c1c88123247200dc4b78a611966199c5dd80a903021e3452d81af04b204dc52e403780f20e4401b80958bd6025203cc3c700f105e630981a8812b199c0bc4037a436260c0158313172e00dc57b8a9d22560e6c04a8291067630e40e39156812b260c1af8395021900de5cb831313061c8c2d7803720d617bc12c8abf0d6635e4413917103d2111411440378e462cbc5cb921b13060f1c422803710ce198404a81970522475c0d44095972e0c4c90d87230cf607d413e858d04cd00de4c182510e46048c3dd8f2309ba0d4c12c89250a8222a454582e3009a478498183210c76076a015c02b006e431c0158037012905e63198e2f062e130204ace9f1b3e3df453b8a7912e629645208a271c0e446c06b913124360d4c04a839a824316343199146805700ac533803700562b345278b2d146900ae01b906d006e0aa40908e9f271200ac5318a25147e038c37e815b88f6208c04bc361220100ae0158037024219b404b9305148a2cb45154097805600dc15481210cce3a7c9c48391108a025c6e68a31149609cc79f8d0915960abc0c88178812f00ac01b84130242199c74f80971446081c1398b6309b1025e90d8b2d005600dc15481210ce6199c74f938906260f2c1398a4c805700dc83682a9006e3a7c20993890242025c015815b1456000c518415ba1be29145968a9e812f3a7c5318a25147e038c1038b4f0dfa0b6c06b91f110461344340402b806e025c1e3815b0055062656587b5112d05e61988f1282b70e3c9b1886710d630d43d983d302b6)) (q (ReplayFast.packedGroup 6 0xba41638067165e47c448685a91ec20824322828a803720b40118029110e035400d83f710f21b546ab81f11aee0094560858d0c6633ec51a402380460354014801b1aae221c1fb88790abe1ecc0f888631b3a34dc1608c170d2e03d4070cabd01c228c207ac41301d62fe492440eb957e28cc070c63319f5035601481fd15ee006c6ab888707ee21e42af91bd002e067c4c486e7067e07c45608aa30b26040200dc0d515c2038400d40d581c200a4443809509f2006c6cf8acf01aa1acc56c40e18052008c0f888630dce07f42458af70cc203440708ac114ce2a8c1a385f70b264b5c5708633026e164c15d877f164503862098ae115ee2b04551859301c2208c6e6831322a50386566893506e6525428a8a67149e2a8c28586fd2202364c0c182cf05ee071a068c48b237a221c0f887d91ba61244a4d8016804700a401180cb910e0dec065402380462b3c534831301a22b643598ae101ab00a44438863012a0dba068c0290046019457040238046006e014801b06a22ea40688d5f03e21634a4740d18002221c0f88863012a2bdc60b84f91b3e034454f8411104d034678f863303ea1adc0688a5d01d62992068c633039a3dec78f92d7083a03440538aa10dde026a068c4d30f6227441d98a7a812b34fc6a581870d35006e000802903e22afc2c6801b035a2b02011c001005207c443181fd0916305c330801b00ca008c3a3801b14ce2bdc55192f700a62162011c15100462a42032c48b03fa46f444387d9116a13e46e98747002e156c0af898480372bdc55e8a6113062a74391801a805320b40148ae700522b24068809500ca4e1c01b8965231e18cc0a78c27155501960148aed15aa2b2496f809501a20df4091899f01aa00dc06780e11532022411f8aab182e2b7c032877901d618c470083f3002e140c73e81de81d71c8c3358c010d663af48978f7b0b4a26d4230866f0db903864cf80e103122b7c8978281155503561be8123133e017413e86331532022411f8aab01622b7c60089b481a300a45738029159228f478f83750bf202545768ad5133e00dc5429387019e326c1bd817f01ea08fc032409580522b9c0148aed15aa1c8c53783130002267c42280d102464b7c06a8a571efa081c37e89e9066a26545b180e5012903560148ad501a24b7c075812315da1c8c537831300022b244cf838700f22a147b081891532014c0a48aab182e1b6c2738ebd15be1d1c4c58197038e1de43bf878708ae1ec40df80171b6e03540ec83531bfa03b484c41c78856101c3fe419784a20bcc707923d053e1b5a0a4c053150a3d841c3831315da2b54564899f0bfe096456f8065239627443be878705ba06fc06a8e510292065c0e580ed0c62330435585830d6106fe5de82db0d95065e02983870246052443780ed1b0e330431483d70cc20b5a0c4c7230dc2209c75e84d681d7048c0148aed14de0c4c0008ac9133e21140758a571efa081c37e833503064b7c02e81f5132a1e6a075c02915da1c8c537831300022b244cf92df00ba163401c86331532037420e81cd01d6006c55540eb8246267c2d7825901361bbc56f40d180522b545378a3d01a22cb452b40d181a200a45648a3d0bf22bb456a872314de0c4c000899f00f22a1464d84f501c634241d982db01d603d40bf80650d9a03f423084671556305c36d871c82ff038c1b0910681fb07443a3849f0d1224fa07acad5133e135454c86e107d103460148a3d1e3e2b22014c82d005102d676a86b103ce134c18980e502fe0cda040c06114ed01f653e8315146a0dd489d909107660ed41ee83db1a12312c898852703ca075c56b406386ea41ea015c1b1145d00a6014802b00c60df40688acf1586264c19f884500fa104c52894591efa0dcc10383c7231e1a3c57b84e1154a072c054886b18d62fc43c6831d0df22084367407d80522b84014802b00c60df40688acf158601f42708aa501020df4567899312d208fc53f8a9310d61d8c119851e80fb0944567833f0502463c088835115b229fc2de85b50d66184c2e585d10bfe11f47168c99152603d41008c7c80c700a451b8ac30056018ca2c8ae11e3e00da031c02915c200a4015837b01a22b3c0318aa500fa020656c86b3267e209a03ec02b06f600a451b8acf047e4344549406380522b0c51b8375159e264c015828115b203f453f8c9b1ea238b4040404987d64502014c049159a018c0248029005601f47be80b5272a06249da942c831304442de8ddd0173184c0c440b5913202e4405407d809200a4015807d269e463c92b80ed1acd01f6024802b00fa29f402480290056463c56b8d671b8e03b410e92a880fb25a453e406395820126015802906fa012455e806314f23df43f4807d06a22b2c3da8c350cc24c1408888690b9602642ff8f6c80fb2af40918899047e2a7c1728a8c80c7012455e802900c600aa024c0290056012403e8f7d032e09dc83580898222022405685bd0169065e0cb872302460cfc5d490531c5a44c40df81c70cda4c7c3ff831501c2075a0e3cc3515420b9410941bf831219840df418982223c0c2e885ff08fa06220dfc86b07a646520cbc2510e460df40918899047e2bdc8298e2d22620d4c454804d032e2e9c3c54197847a21ac43383d30f662f2c38580ed08fa336c6b78a8680fb00ac014804900c60df44b9807d032e) (ReplayFast.packedGroup 6 0x1ee012800d03e22b9c1bd830f112201946a283f51dfa10c417f8baa80b319dc319919d0dd202a403b81e711a60da2006c025001a01ec041830f1122009c73a8d2100b22a8404b87d10ada0a9a04bc3c7026e0ca4723801680b3009402c808300f62b5c3a08ac1010b19b42a9907080f701ec04186e71abe0164006858d104e37342da8ac080f7020c3738d5f004e0034431802500f6025c3ac80851545025e1e3830f11221c945f7885d0952059462a873c810b1b9c560866d0ec101ee6cf8035104e01ec5514083801a01640128097010629940138025012e2a842ec87f3157e4c7c7408a7b07fe01e2041c025012e003402c87f3004e2bdc07a8059004e003400080791b3e00d40418c390af201ec4bd8a9f1d0219cc141408380f2009401a800d1b3e016401380970f220c3c44880830eb230441b58bab10c218c415e83d9163d020e57b88270d664c146e7407b987230ec2bc400d804a4a3403d837b00b20c3c448800d0b1a020c5658abf0c664784547875918222eac3078c4c8107009402c807b001a2b042da8acc801b009c57b928d10c602740068085159a020c551858b096d0276013805d006a4a346af826d154102163738d5f004e01744318035001a02145438a9d12f62a7c49c8c7d104e080424085411155021637392e91abe32f45d68a8a801b0fcc1bd830f11221d6460887f1175600346268439128e374472d8c550bb501ee012837b061e22440328d4507ea268421b40658f220c3c448881b023e3c6c86d405d86f60f1c1f58c4c80b30094014c0af043d0096416801b00520094065806e804b009c00d83ab004a0d9c3da856510cd00a6013801b06ae00941fc83670d660c4c8748384804b009c014837b047e3b9c163801b12d2019c22f8357070a10241d582e90b160c5401240298036087c032801b00de0fe4013856508be0e142c58029008b006c3198e8100ce0f1c8a3402980f20caa013c82d0052001402c8ae700522244013800d00ba021403d805901060c3c0228111231e16f404e86130ba238048ca8b67002e153c9b4409d9bba042a022cac1159a020c04e92e900022ea402288690ce60f4c09d80351b3e2c5c1ed83cb14c902766ee809c810b016410f405d81120daa02cc02700f600a4002810100b202145648ad500ba2a62042c02900f6009c02c8101015e1fcc08e405982020e1c0068005061e224403c812b0c260bfc5d5885f010a10e4626830103b201640738d45022212ac9b4411da0d603d48c783ff02172af455f892f0b6103d61ff809d957a2afc17d8a60804f00a400280f502022b9c014800500f603d4080810b17de1ea41878759112230445d582a9004e0c040978149043e2b346cf800117de05cc3bc8d5f013a18ac413859104f61c44532811d1465027655f92d50e2202720a4c37b07e610e43098dd10c5104be0b28d210e65047618980e309ea0ce416d82af0d9214e448f82be82170c3c3ac889118222eac08f87f110c237c417790e0804f00a407a8101061e1d644488c11175612c4154810b00f6357c01480050b1a009c1bd815b189a0f4c5dd92d4804f16341288001023a009c55e8f1f1461009e3888abf14ca009c519411d8b1a357c4138dcd1b3e1c9418c827a821700a407a821f02030c3c3ac889118222eac3c8811f236a351462b8cad18b103d603d8029000a2244080806f15aa2a6426a8a3d15be4ba41f4926506ea038c35985910c6203d2080c381055201ec014811d0202087c097889106f6056c08586130b96172412d85e10bb6195c6c3412f959a01ec9748ba91abe0004014889106b6184c6908d9f006a209c59782871ec2164429c82090b320afc3668ac10e9219148834101823a01ec080821e823b0e0403d8029023a04ac30985cb0b920d6c08c825b1a8a436a095c7910f9a509c78d8e04823b01ec01480af0203163415480eb01c216d45458b571d8503d613d811d10c103561e3847680f700a43a0830f112201ec12c849f18222eac06a86eb103a1c240e740d598ae32b404f402781c63c4c32286490b522de41048599004e03bc097407b81aa00a43a0809703fa224407a800d0a5a155c78d87b30dd601ec5738ddd158103d6835830f0e8203d404b83810202025c095410182022af41378a3082571d044b08d390c26129404f812b081d04de1e38329086904062c684b681eb0dec44c805718e10356014821f012f22443e387910fd900a600d819d0036087c011c82d0046006c22f8029003601bc04b84ae8053006c011848d06ae01bc1d583f9005202e692083668053006c0378023095e117c1d582730cce074c2c6863300260e242ff849f0052244408785cc8053168449182d90eed008e416801b00de008c22f828106ce0d5c014803700ce0eac06a8111065a02e206ac01b0046117c037828106ce0d5c014803700ce0c541a883ab0b5e102406a84b1181e16442c78c991c5a161206ac01b08be01bc011828106ce0d5c01483ab0f6a0e241c08a150ef20fcc30985c904b6095c47640298036328c1d5402380360fe4011882d00360eac037836706260d5c2d8807902d9008e000882d00360fe4189806f08be0eac2048357004609641c482e9058e074c2f4807900ce2cbc0128f61104214e43c386cc804b209c75e92d70985008e00d835708be10241bc82a901c63c7c07e80790712)))) (q (q (q (ReplayFast.packedGroup 6 0x11742d680e309a501161f5918f0089018e01280158bb6140c39e4009802a002401d8277062a032408080eb02a226740fc8866807703842dc8a72802b20c407d4009801229f4064800c8013006c3c7830f0e9a1afc3f98035062a032408085eb07fe32647168f5101260c9c1cc88e911ae2334456803b06f6002414687cb1a8a251c00a400984a212c402880088077048409d8ee5162e287401d4009862a16bc128833f0892047489d80631a120ecc0828009041506f63338637177602a40f341b58f1e0a320d6c2d90edd06a61f5918f251e0e9c6e880870869032e06581a1909230643188178833f08ec3ee83ed052e44a20b3ccc907e64c3a001c00302cd0676001850e832f000c34941938006167a0c7c0030531062600181b481b3000c06c4161800605820c1c0030b85058e001816282ff000c6aa4173800624f20b6c003277d057e0018d7082b7000c0c9415180064c8a0a4c00328d9050600194528277000c9f2413780064d12097c00325c501c60018070825b000c4cd412b80060e5a090c00314d9047e001838c823b000c51d410b80062baa080c00315b903ee0018ac681eb000c57940f180062a5a075c0031551039e001865e81cb000c52a40e180062a0a06dc0030931020e333808281ab19842ed404f8bea013a068c6130bb5009e0018026819f0c4c5de81830669032e3ee83ed0bc902ee0018ed51336463c53683132292348c5de839b03060b7418e9026817329cc4b48a5c816329f44b48a66815f1e043208848813b032453f409780062aa45368a3b06ee1c146de40958a222b9a041cc190c6e1de40c6407b8bae005a03cc29702f101962c6829280bb459425f4059812240bc1084049800219741b9404586464a3a020c45f0aca43241c2402d945e463c53b40298552112413b402780862b92012c1651c860e72011c6f9041d0076315817c8037000c135400d80062b92005ccef08b203c2001c82d0006003400583f906ae00740f8858d003603448be8366803b000c1ab845f001a123400583f900de006c057802307560e142b284af1f4a0de400e81a9038602e200ec58b0089006e10f8003905a006c006801d03e2000c01b8791078e0e741a1870e800700740f88ae7001600945608acd0c562a8c533866d0005009600d801d03e200340128037005a22ec0134025801a002c00e81f1003622447be8035078e009401383290d0a129c623856d0b9217441c0813d028210e4186881106021c3a013c3c702760ea40b28bee804b000400691f91abe2b34a478825266a0a1a00ec01b0016000400e8af70b1a009c01284f70086367c9a4848b07161f3c1e983fb0d2a14dc2ad8633104e2a8c9d792cd043a2e3c1a58a62804b009c00e858d15ee006c448800b000202c40128ad51556267c5378ae7062618cc3c893a30d6e44e402c8ee908ca44dc7f1839105710096013801d15ee0092013c01d15ee006c448800b0002003455e898314922a74530872b040e0c4c1438ac1165e1ad485980430f222d2c1d88ac900b2218433b83910c6210f200ec01d0bd600a400e801b000a009c57386330b1a3cf426a85a4804b009400d4029803a17ac00580010036001400691f90fe621145d4802715aa29bc52b8adf062609f40fa8d1b23961b12013c01b003a00963f983fe803b006c002800b001a007455f8ac10f2201043e38991078e2ee410d824701f60ea200ec58d1b22002e41680251122003400580bb00ba00a41e383eb12ca01248c780271ba2257c2b48435061a0a746fb929526b600740cd870f0ef2204462380650242316a032cabd1492346c55f405d80160094006879100520f1c1f5896500921c3c6ed80db052e063c86d89e51a8a092494a404180822b545648a570bfa2a1406792df0c66163485486c3054209f47bd8f350d0101063f9945500c204fc1ff4029804a002c05d800d006d002e01288910082002c1e383eb12ca012406a837d016637441b18569086a07cc186829c80170174020802915ee0094448800d00ca0fdc4be917700162f142c687b30faa067c6af91f90d2e038407585fb104e24e46f78319097a49245c582b480cb003499e405d8082009400681f1004e00da020c029004a224400680430f22010402c83c707d62594024870f1bb6036c0c790db13ca351403a81bc80b3163457b800d00b22b54555899f159215ac52b85fd150a033c33182070c6609fc89c846501ca037414386c30f0a112a02cc00d28aa2bdc0068f7d00b229ca020c025008600341d680379efa00d2014c0290049009e44883c707d6259406a816502d60df45f781dd0e1e10d41868300804b006c012821f1aae221c1fb88790abe07c4431845f1a6e025434b8c1721760de2012c01b043e006c00684af006e01bc1e3812108bd0036416800d004a009c0208aab00862a8a020c025001a010402e80650b262244013807909ee367c9a4848b071604b46ca407980820094006805d15ce01964488027008614443c88ac915be18cc0589061137a0dac54c405d808200340f8824b14de000457381f1004a2b244cf806f0a2201e412a8a8504ca08b41ea8be880830034012830f004e0dec0208aab001a009c012830f06f60104946807b0b2601946af802500ba164c1314041912201041fb8e1b001501961878891015e010c0328ac91a8a18cc1fa81a104e9) (ReplayFast.packedGroup 6 0x2bdc3f98cd707d600ec1d38c5d246205ac24a80e880432bdc3f9802101ea011401b40218f1e0dcc3a6830f18fe014c244864f15ee015c07d810100420e44013863300e1008611a87f308420ffc010405795ee1fcc00f8045804e00ee147817c804f0fac3c78045004b38046a24021800e33cc03f85051a1a050a00fc0c9007629da004c0050002002400d801f06f20dc424680250042087a012c00908be006c00f8025000a00041bc8371091a117c08f81411f56185200fc01b00120014000802708be047c8c7801e804f0d94037918f00ae019c013806080af04448c7832d00cd0026004800501a60dcc187801b0e9a0dd451e8a2f023a0aa40414009800a0d94000801b01a60dcc18781450e9a002402b8381060a184c2e485cb02324de2004c00500020dcc1b2830f028a041c0048119022e035427f8236828b08d416640098012184c2e8414187d6073a083c4970936251c65340d3800a00048c781110012006c1b287f306e61124835802701a603ec4c1817c81a741ac3f980d307fe03d2069d06b000a000419f80c9037a2a12013c239061e1d3408886130ba23bc44a3855d0942153c40c87a501a609a2004c0010b7a0dca002c009058a00140138008800b1fcc00d86bf001207c4021800515ee2b044c78aa30c6e198c2c98c191b76133c308851300b500160028008820b05040d88a2681ab125c72440d18192066453b40bfa2460baa052c58d070a03ac9088a2a8143338c1bc4079823216fa034cf3501c9018e238846d24624a744ec8165291603a201bc1eb01e9009608f801f8c6e136a004c0250012006c01b8025003e117c037811f0036002439a830f043e1e3c39381c6803f009400d8009003e00de7be8067012a087a00fc01b003e087a012c009006e018c4c180fb00361fcc012817c80c700dc07d801b0012032453b8063012a2b02031c01f158100de3f9803701ea01a401b801b0012018c7be80e1012a0032031c01f001900de00486e700361fcc01b802500f6267c0be40378036002403c8037012a1cd403181bf15cd018e62386f50652109c050868900c5025639a87c70b2a1e3c294876f138a2d543728b03087d00de03c803680f718dc333886701521ba47b7835880f3002404a801b004a0c3c39a8083003e335c323895d0b721de44b0818d0cc22a8c031cc470652005c0b585db0c52066c29280e6803f0c3c39a87c70f1e07b400f8529028a1b942628c96804b09dc83584850551007e39a87c70369002600d80091efa007c037821f00ce1e3c22f811f0c8e0d9c0388063004a0e1439b81db1979018e2c6866710ce1ecc0d64025804a018c1e2923107c613f43e680d080c7018c0524071867e03542c680be80c7018c1838612803f002400d86bf003e03d4564899f02be4e1c96f8078803f00247be801b0fe601c455f80fb130629dc524871f23062b043c7801f02fa0354530915108ba2e5c44182b700f60d4c15f82ad1539007e55f8a490e3e03ec13b85f30bde00b4530915108ba2e5c44182b7003d01c6004801b00e204dc08080e5001a1c7c2f58c99025a1fcc3c7810707fe04840128313044e4f0c5cb9117194a0f4c1a9839b06820c9c02288f5124223343d9901b018e404443386f7097e150425a83e9079101c6004801b0d7e1fcc4ae81570c8e21341d882b30bd62f3435f87f31c6a01c435f81051c6a191c42682b30bd616e45e681770b5a1d248c78aa282ef1afc0bb41578bd6191c426895d05663dbc3748bcd1efa290460f871f1c6a016c28e92510b4a16b441080e3066634bc269401f86a61a2c6424009801201bc00d801f01b6087c187845f023e1d343c7802907f20c4c0e381570aca1cdc43381db87a61ecc02241c78cce05ce323818c82af1e3c05283b124620cd40ab81f70a5e1b92052c02500c626c434286130a120ca43e682f080531e3c187845f023e191c3a680210aca063200fc30f08be1d342e982770bd20aa41c48387091231fc029802903de093c052801f08e2231a004c01b0d7e002407a8ac9133e057c96f8fab150a01e68c18173109a0acc1d88ae700e31fcc02d85190a3a1a9c2d286610b1a018a004c01b0fe6002403c8277051e01c455f80fb153a30e40be81c714c22b0406ac78f01a9071e37c918308ba455c278820e81ab0fac0128045075e1ecc3b680d510cd01c603c8009061e006c3a686bf0fe6071c0388105001901c613b828f0fe61e3c1ff81db020203ac0a8807102422f8405483450e41076e323884d031a0ec43308062838f002403c82770036041c00681bf8b722a8a083c3eb0fe61e3c1ff8045004a1ecc94e886709fa035203cc00900f22b0403c80fb157e006c3a687f30f1e06fc0108a6108ba2e5c00e807b8b5e00943ca83d3008a1f343098179038e018a022c02529121dc43b783e3020e0a5c28183c500f500863c7816907d6059c0228ca70ab2008491841bf87220c3c2f9906b055200b4585830b222901e6187801b0e9a1afc0df80790019073e0b38045194e48c427f84a108de115203cc5eb0fe61e3c1ff802500f219840318629038f176c292923080f3219c0c687b30c6201e43b841c386f60fac0b3929d09e626920dfc5eb061e1fcc041895d0c8e1de4426818d076219840318045020b2574323884d056617ac7b786e923062b5c2f58bcd0c8e016c533851d24a2)) (q (ReplayFast.packedGroup 6 0x379419b80bd01163f0a032c5af03e206bc090831300361afc002810b025a048c0708eef0bd6019431c80cf076a07340fd8337017a10b2032c3d5025a13340328635098e11ca032c3d5025a1aa416e82d7241e185a01ec37301ca0014080810b0626089c1a780ed0e3605840c188670dee19845d28150804b005c07d837d007a07c41fb8ef3004a03aa01ec009000a005c0b08183026e219c8c78150802f00240918005002e15dc01e886303e201944c18abf158618945308a4922a202bc441831327860324713898d05ea01ac1a7890f124206bc15283e7018e1bdc0488e0f0226123c25c8802800703341f88ddb030e22049338e6103b2043c1d285d70392496c12d85871846000c0ae85c500fd01960048017024600f40f8863700ca020e42683b7077e21243c180af0bd618ac038c1cd00710196091803d00c300144c981f100a717ac0be403d8aee00147be8161007a260c7918abf158618945308a4922a2219c5d183131106031c0d983df1c4e1bdc15b854d015e190a01ec577007a01743da8cbd00a501765328a4d0626486c71388831c5e44c402bd02b13d9014e38d87b51746219c33986711c6a40847a680450c5613ec027c06b205e0b54490805c808b19c433987b50bea1a8c4bb809907321e341138b83097d00f62bb800515b2264c5348a510e3e0c4c11393c31106389c1f083df056e0e64269839b0d1622b416e825d009e045200bc009002e011401e8830808b0fdc1be8189231e347c23c8e0104923984752403d802e0fdc0f8837d007a03245398025826a0d7200bc00906e600140b080091efa0cfc091801713063c8c55f8ac30c4a00b4524886717462a7433f867d0f1a3b541128113204212f437b84b904c2389c02c4017800a058400b918f15ee00240918e35004e408401280438b722a82013c0050292242c0f04025a2621c6c3da8c35197a3d34339897b148a13ec0358ed5044a24842b984be802f00140b0800928b2307c3da8ba3197a0f4c77993c88013048c00280090002006c35f801703e2009409680fb0202042c0908313131a17ac2c686331ef6209c0e6841d084a10ba012c01703e20024000801b000a00944c18abf1586298405783131c4e408417080270c7a3dec03240278626389c0f880af13064084035891905c21afc2f7863d015603740324025804a0e4400b81f1001218dc01385eb0c560d3460c84cf109a07343c0803980d60c4449588d70b1a00e422785a51ffa11042774027802e07c400485eb0039009600b81f10012048c0028025004e29dc1688ac2804f16bc6cf81f10002001431b85eb0c5602fc064834d099e504452c8a7b083a07343c0898d00d60b74495839b013613bc84c859b0186186200bc00904a200140b08017025a060c07d81010216008c090871717460c4c1f083df10ce19c41cd80991bca1a7c3518f7b03ae1ae420f401782460024013800502560584000838704a2005c4c18f23157e2b0c3128a6117460c4c1ef83d31c4e408401b850d0f720b4a01bc2dd0dae0f0c40140178246002400281610bd618ac71a80170b722574323803714ba1e043749021243613ea00bc5eb0c5609440918005002e4b9c01b8e35204244c40218a65243638bc269811513d9010e3da8ba3186a3d340c0832514b5005e2f58e350c56006c091875300a617fc0568647109a1ba41de8037070613ec3d882c90d62005c2b18154806f191c42683bd1ede1ba44ae8e350c56006c35f800515b229a422e83e500b5009e0028161004e04ec0808ba30215009e4188d9f000a05840008027088e03243158a7b14fe1c5c3da8ba31c4e3d348108324804f032409f4009870e00240f883f7197e4a9401281891a16495c7008d0d1cc2005c280876f0ef21a8400d4025804a03ec08080e101d60c542c988270d6603e2012c005004a0344418875300a6032442c8a72804b032453c816f14ed008e080800502161c5c07d816102fe058c04c8192801300140b0801b00462274004918f29050026004800c804700140b0833f04a20094004918f00464b9c01487b3004e3c8a014d26d10ce4c7c0d9890b0f16060454e837f090e0c7a011c0050012463c57b926d07220cfc2589183051e008c2dc8647004e2a940f387b320420e0c16a82dd123a2a847b78717097d008e0028af7051e460c7918a9d1586189461c902100b2008a013c95d0c8e1de4426821b02f5009600d800502c2060c080801102162e8c43383d30cc20544653811104ae1742004c251000a002497380c914fe29dc53d8a711746060461a40098112007a002c025000a0024000928d02120dc41bc801b043e002439a800500024a343e38595012a42343c789c508421b944e4818b08190096004800500024a341b940098012010c10f8009000a00041fb888d008606241b2837506e60c3c41e812f02b628d4187888d007a4ac447b8b350d2900861f582408013006c004802108be0d9c037811f000a00040128f7d00ce087c3238070804b01bc08f8277043e00a41e7402180122bdc0028375003600845158a2f147a0014a2d866d000a0dd408e83730e9a0c3c3c7817280430014004802115820034323884d065e11d2010c01b0f1e0084002800106e61d3418780250519008600280010012006c010800d000a0dcc000862f091208d400d864f0012008414e80530e9a) (ReplayFast.packedGroup 6 0x32439d86bf000a1b9c561862714d229fc71a807b06262b8401789e10342005402d4023800a058400382590036003c39d80c9184a008c81080370e5e2a2c52d8a71226238d4717815307362a4416e89e10f02068201bcc2504b2048c1288025172e054c014ce29005100ce91c80af0f8100a681080090706137401b402594c2296c2b9801901320932011c0070036032412c873b000a1b9c5618a9314fe17d4570807b13c2068430987790a790046a1d8271100500362c9808f0cf203fc75985c10bc63ea2004d0210706460c16e4007800a0024012812d01f6040408e810b06ea001c0908313001a03941138ca501e603bc008803501e9004661a8c990322180a006c025000e0484004818f023a03ec1288035000a040408583750e2e03ec0b0818302c6008c61a83e107be326404c866d07321a944568b8300a200cc25f4007804a002408e80fb006a00a400280250202042c00d80fb02c204ac0c18137186a3774330815103520034918801109fa001c1d185da80530094004811d01f600a401acf1f03e100a612880250012006c002810b020203ec0b0818302c6008c61a8ddd07a603c40a88ca7002e0354282807c804b00240028025284a00a401a8983157e2b0c3128a611492454451783130192220c9e18e27069e03cc07782a516c2379435c841905c21e044248517247d00d600480250052010c0f88637010600d2021c035284a00140b08f7d00ba011438d87b5186a2e8c31583130ce619c41ef8e27073640847a682dc806b50940028ad9132629a45288a37129a0c4c441803502c205f40f84035844e0d3c07780f327861c7c15b83df0c060d4c3458191202e04ca014c009004a509400d86bf000a094401481f1006a260c55f8ac30c4a298451780af06262634713902105ea0b8416e88e90086082c06b8418808708ac6f2834f01e60ee201ac0250bd618ac01a802903e218dc0578849109a1e0c1df83b700e100d6030802880670d240984029800a05841288009004a509401492ff0c5600cc7918abf158618945308a2f153a379418980f72436446c1a78b390dda0562019d42525fe03243158e3500664084898803514ca28cc98f921b1c5e1d4432589ec8067001497f862b15b229a451b890b154a326418980f71c5e33645bb805f069d00a6002816104a2002401294250b5e00a44c18f23157e2b0c3128a6110ce2e8c18981b307be389c81080370f0202bc17c4029800a0584128802500520e443158e3500664084898803514ca486c7178056806b1c5c3da8ba300f23d341ef80368067001400480250bd638d4315801b15b229a422e8c99062638bc570839b005e0b7432588490a32094c00a402f877a212c158883e802b1434325923110921de428c81690d4e01fc3308165002900a6002816104a218ac22380c914f629fc38b87b508ba38d48108f4d006d0096004802503e20fdc014802f005718f4015402f86e607c40028637005e4bfc06484cf1c6a30644269389076200cc3c082bf11a20294613917f1dc2029a019c1f10c6e02745528c03029e309a017c1f10c6e21244268779076200d40c48ddb080601d40178e60805300940f88009000a00a41ba8a37145e259c31b803325fe1cfc3318dbb18321e0c591853a8067002402981968053094401281f1001200a40218983157e28bc05780c920420d3453b82dd1992236c076805325fe2a742c980331aca0754396405386f6342c0c483f702ce061c9334043804a07c400486370086032442683b1020a33240598c02808700941fb81f10c6e21341d880350312059c6ce82e724cd00d60f88637109a0edc01a4029804a07c40028ac31326014a012c00502c20cfc004802906e63df4012806525fe4084936938900863c8c55f8625149228bc54e88670cfa12f433f82610f1a389c02c404380120cfc02180458f6a32f40224065805200947be8009000a04ac0b0833f00ca260c7918081157e18945248a2f10ce2e8c33081b3158240840d483b12462213431881a724720d343c68059a05e0b54062805880cb16bc014802500123df4002812b02c20cfc0228279009f420c0d4404586e61c6c3da8ba310ce19cc3388045204238d47a69389009e1e32012c00502c22b0c012803d800a0584a2c812b03520ec43464029800a058400480290e8a0dd451b843b146628bc4b387b5007a114430a403d945e377400b402984a200140b0833f001200f403292ff01924084936938901163c8c55f8625153a219c014867d0cfe12c43c682d500b21bcc4118e268117002497f8005271249b481080c9067e38d40218079a2621c5c3da8c351e9a32f4339818105ba1e3448e82d5097d01960028161007a006c1bd812b0012019455f8ba315820f4c0648ca714ee005c0e180791c9605c2032c03d00360cfc0048065146617e406481bd002e29ea032c01b04a2001438b87b51746377443383d30192005c0c08ca70e8629c428280d4807b006c19f8009000a2b0c4a680c9037a29fc00b80258b722a9200bc3eb02ce329c34284ff0942035438640098012005c096810101ca0dcc01281210626089c9e1834f035e00f40f8806515ee03ac2c98b810ace209a032c017004a0484189800500120dcc080803d03e2263400d80e5021600340088227069e4f0c0d7871b01f604b409185af00ca0e4400182a50762))) (q (q (ReplayFast.packedGroup 6 0x3408e8035000a002c07d800d000e063c19f810b02c244c400a80eb02a22f84054840b1efa1e340b686f8802b0014005810b01f6003408e81612262001c1ba801b031e1b9c2d7800f01ca1cc400a80f102fe012c4bb903112420d043398ff310d500560ba8f450045003600380050016042c07d812d0246003407885f5002a07c41fb8c2901d6198c8bf8bd31df23afc07681a30f62495c0708bcb00d1005600580fb000a042c00680f10e5e05fc091800702c244c44bb801501d6054475f8be117a6069426940159132463c09b400d800e0014005810b01f61b9c00d86bf1f3e1ce457b80eb02da021407a82bb03e1002e003800b03e2003400c801b0d7e0054592862b003a00a400f802a803b002c00681f100560064006800700160054592862b03e205f478f8026802b000400d81f1000a0aa4064801d002a132200ec73902ea127c96387e50e0e061c10e8a670612329200cc01915ee003400581f10076032400ac015005500660058c29000d003600581f1000e1b9c00c802500361afc00e8af70c5603241a68029003e40845308a9d15160c4c2c9810d015e01ac15f89211256234400691690c7a35b403b8ffd08b219d42774029800a0d3457b8ac31526242c2678c191df2016a00ec007004a0064091800b03e241ac31580c9069a00748108027015e0afc8b4858d0c7a23447fe884909da01cc5604027800a40840f8834d019218ac003863718321e0416e8027059202340c387b10d6215cc77580b714e1009e31b81cd073601b435581c5164606946608a5a803b07c4835801c804b001c0058c2915ee07c400d80c90076007c53b8a9d01b2495c2f880b6803f07c406480148033002c0f88863000e12c400c801b0d7e121457b8c170c56032401d834d204200545308a9d0706455c31e85a500d6110c8814019801607c4003801b0e723e7c57b80c90076005453b828901b2051c0518b6c802b0d3431b84cf183221340e68781179a00e2005c00b0002001c1b98969032e20c4003800b00020dcc4b48375000a012400a8af702c200bc06480448017005457b800502c200649c4800b00522bdc9c4800502c20094771400b802a2bdc002801927120324003801b02c200b40138a2f14922a7400f8a8b18722f548c180e30df2002a00fc007000a058400a801b019200b4013801900aa00ac00f40278032001c0028161002a006c57b80c9005a015419f9389037a007c20a8027204244c4019803d008602a44bb85730f1500f604686730726152c8f44033945228ac33685ec804f28dc5498a5112162a94025886b0152120c7f9878c803f1ce400f840100c63d5c27580df1aa214ac2f0804703821a5200cc015000a05840918019184a00a46128af7004e009601e85b914b9006600a8af7000a0324003801b025605841be801914ee2a746039221028e03b412190971a1a128c27f845508de1b7c918845708ed0066002800702c204ac00a801b15ee00640128123019200bc019804592e60112019c00502c2005457b802f024606e41be8007003604ac1f58c072442051ca388243042a34340e584a309fe113422a85730db20214543402586fa1ce400f83eb180e051ca3880c11a1a0854236813d027226047ab40198246005400280c9000e006c0b08251003200b46128025158629845458a9d20420c4c90d8b970e5e44ac7138093073623e416e82710f02078a012c015000a001c0b0801b019200b4612812300320944019803d14b61cbc012404595ee51242f68a708067005457b800502c200be0918026805b0cfc4b48955017243bc53b4019802a001400381610cba309400c80299586298454e800924360da200cc01515ee0014003865d184a058406480270b72191c004913101721ba47bd809a802b00541b98019002a00140b08029164a10549c4802d006600bc5308a8b145e29247148009232614c2017c02f007b486c5cb8042805f44c48108a25147e00bc52d403380320054016838f00522c949c48005000e006c35f812b02c21b9c56190c714d2294471a8313222e2e5c441861d15c20f4c065877900b6264408a81cb042900b600c802d005600547be8a77000a04ac00381a907622134425863115821de44c88178805b00640148b25005a4e240028015082a3df40958161009e44c48108a27148229c4017c5731daa010c339854a805b005401e40298032001c00d8015000a04ac0b0873902ea127c3d9870710d2219c17683d30cc2008c1c7803f042a027c0db811a8047127c39c8cc3040a174200cc0151efa00140b08123000e006c0028023184a121420a80292042006490d8b971c52010c53b8a490066002426e83c310ce48fc33087790a7a2b0200cca61147e296c2b98019049a3b540d98042805300145618a6909be294471a8313110638bc88b84fb0c9604547b784d28047048c0028007231e00b4a2c8a4112e61cc47cf8a710c0215cc2f68ed50ce6010a00ac007002a000444c828128b5005600281610046001c00d800f184a00bc00a831324362e5c01b804315161cbc0144043a04238d40214029a43609440144043a2620e6c81582dc806f2e240ba821d0f660d3c43380ed0c3d005681080c9000e003c5308a59144a38d489885f9037a00dc52d872f0ae625dc2a5867307360b7400a80b0806f003c07e8a66805f001c00d800f184a) (ReplayFast.packedGroup 5 0x102408f800b095e00341c28565043e32f400783f900121302007c3eb0002047c32380050f661eb404380a106fa495c70080210f322502006c0050002002c257845f023e001c00d806f075600347e883b1043e117c08f8647001e0e240e988490ef20532007c175007e24441f78dda801b0014000800b095e04ac22f804f023d002e000845f023e191c003800500de0eac006856504ee002c1fc804123060a52006c00700361cec000845f023e191c002812b00de0eac007800d0192019c008884d076200541c4838103a634e42538329074e0ea44208124802b117c10f837902523c7c34481d08023000408f800500de032403383ab04b20e240e9821f070e067c0bc86130a7a358c0ca400d8e76117c00283ab0f66227c0ba8d751926196c202838924e2074c7c486890df6027c31485db04d213f4073400b823e25a41e740078002117c002806f07560d9c3da800d000a000400384af00de0eac1b387b50256117c08f800b0c8e004419f838f109a21a41d883d3086610c46e881848023117c08f864702560fe467681a8801700140008007095e0eac1b3806f08be102408f918f0015001e000806f000a0eac1b387b508be001c006ccbd0709001e000801b08be047c323800d06f23504033800707f23c7c00b40078002047c22f8647000a21341de918300de0eac1b3840907060b74003400d8002117c08f864700de00141d584090246460c00683890ae634142f488490ce61e043c187b10d610036000811f081200141d5806f08be0d9c044800b87f20024003ce2f243632641cd4001801603ec006812100360c4c35f801103e2000421180ea8003004400580fb000200d408e4001802207c4005800d02420c4c00380010036001408580fb025a048c24280f10bea05fc397863303fe09f40e686b1083a052a008c007001a006c0058121000a042c07d812d02c2004457b80eb02a238bc898921b10ce0e643d98b83002a03c45e9847f1d7e124c09180f71cca025c2cb873b0376039200ac0eb0dce12c40ce8fa922ad00460028161001600340908313000e000400d810b01f61b9c2d78015031e0474898921b1c5e0e641a98b8311ea0064078817f0e5e40c445e80e500221ecc95d821d194a0d2c093818117a50066002811d02c2000400d812106261ce40ba849f006e1ecc693870701ca04dc79f886903e6382200ac5af000a0584003800d0002002c090810b01f61b9c091801501e217d40bf872f2262486c7178399115a2e0c45e804d01f638bc898921b0732232c1cd81230b5e088400c8f7b016a040c660401981c244c409685330c8a080c05d4015890a006a006c00b01f6)) (q (ReplayFast.packedGroup 2 0x2405b86610dfd000e00d86bf0002001c0f880050756047c22f8637043e000c1c2912704ee15941c2858d023e117c20491a325ae30643c0878300d6246477484688007001c0f8800108be004c000811f000a002400381f108be006c0d580310005002600080da800f001c00d80050256000422f806f0756) (ReplayFast.packedGroup 0 0x410f800700061f640f88001023e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2298954 : (runProg 6 (evenMask 217) (s2298954,get4 s2298954 0) p2298954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h26 h42 h53 h58 h59 h61 h64 h96 h112 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2298954 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2883 u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z854 26),Z3998,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1573,Z2259⟩,⟨⟨(R u7 Z285 7),(R (R Z3263 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1749,Z2404⟩,⟨⟨Z495,Z3598,Z495,Z495⟩,(R u96 Z1191 96),Z1890,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3922,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1409,Z2049,Z2767⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z4014,Z902,Z902⟩,(R u96 Z1626 96),Z2311⟩,⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4126,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1783,Z2439⟩,⟨⟨Z526,Z3651,Z526,Z526⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2657⟩,⟨⟨(R u7 Z688 7),Z3938,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R u42 Z2126 42),Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3096,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4034,Z937,Z937⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),(R (R Z4142 u53 53) u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1824 u164 164),Z2544⟩,⟨⟨Z563,Z3769,Z563,Z563⟩,Z1328,(R u7 Z1971 7),Z2680⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1505 u32 32),(R (R Z2196 u59 59) u171 171),Z2824⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3208 u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,(R Z4069 u112 112),Z978,Z978⟩,(R u42 Z1701 42),Z2382⟩,⟨⟨(R u42 Z434 42),Z3473,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1144 71),(R Z4158 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,(R u122 Z2585 122)⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,(R Z1373 u123 123),Z2005,Z2696⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,Z2230,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2890,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z863 26),Z4002,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1579,(R (R Z2272 u106 106) u112 112)⟩,⟨⟨(R u7 Z293 7),Z3295,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1032,Z4104,Z1032,Z1032⟩,Z1758,Z2421⟩,⟨⟨Z503,Z3608,Z503,Z503⟩,(R u96 Z1200 96),(R Z1901 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),Z3926,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1419 96),(R Z2063 u112 112),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4020,Z911,Z911⟩,(R u96 Z1631 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1794,(R Z2457 u176 176)⟩,⟨⟨Z537,Z3666,Z537,Z537⟩,(R u26 Z1274 26),(R u70 Z1944 70),Z2661⟩,⟨⟨(R u7 Z697 7),Z3942,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨Z947,(R Z4040 u112 112),Z947,Z947⟩,(R u1 Z1658 1),(R u42 Z2342 42)⟩,⟨⟨(R u1 Z386 1),Z3424,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,(R Z4146 u112 112),Z1110,Z1110⟩,Z1828,Z2557⟩,⟨⟨Z577,Z3817,Z577,Z577⟩,Z1339,(R u7 Z1977 7),Z2684⟩,⟨⟨Z735,(R Z3964 u112 112),Z735,Z735⟩,Z1516,(R (R Z2217 u105 105) u123 123),Z2834⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4073,Z984,Z984⟩,Z1716,Z2386⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3495,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,Z2606⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,(R u26 Z1378 26),Z2017,Z2729⟩,⟨⟨(R u1 Z808 1),Z3980,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1559 u32 32),(R u42 Z2234 42),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,(R Z4006 u53 53),Z878,Z878⟩,(R u96 Z1616 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z297 7),(R u96 Z3305 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,(R Z4108 u53 53),Z1039,Z1039⟩,Z1769,Z2427⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,Z1212,(R u6 Z1912 6),Z2649⟩,⟨⟨(R u70 Z670 70),(R Z3930 u53 53),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R u57 (R u42 Z2074 42) 57),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4025,Z921,Z921⟩,(R u96 Z1635 96),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z552 u140 140),Z3694,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u26 Z1283 26),(R u70 Z1950 70),Z2665⟩,⟨⟨(R u7 Z704 7),Z3946,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2181,Z2805⟩⟩,⟨⟨⟨Z164,(R (R (R Z3184 u58 58) u64 64) u190 190),Z164,Z164⟩,⟨Z951,Z4044,Z951,Z951⟩,(R u65 Z1673 65),(R u42 Z2348 42)⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4150,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z586,Z3825,Z586,Z586⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),Z2688⟩,⟨⟨Z752,Z3968,Z752,Z752⟩,(R Z1532 u90 90),(R (R Z2222 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3246,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4078,Z992,Z992⟩,Z1731,Z2390⟩,⟨⟨Z478,Z3519,Z478,Z478⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,(R (R Z1876 u5 5) u53 53),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z628 u69 69),Z3910,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1389 26),Z2025,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3986,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1564 96),(R u42 Z2238 42),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u90 90),Z4010,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1621 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4112,Z1048,Z1048⟩,Z1775,(R Z2432 u112 112)⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,(R u57 (R u26 Z1226 26) 57),(R u6 Z1921 6),Z2653⟩,⟨⟨(R u70 Z677 70),Z3934,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2081 57),Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3092 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4029,Z929,Z929⟩,(R u96 Z1639 96),Z2333⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,(R u57 Z2502 57)⟩,⟨⟨Z558,Z3754,Z558,Z558⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1962 7),Z2676⟩,⟨⟨(R u71 Z720 71),Z3952,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2192 u171 171),Z2813⟩⟩,⟨⟨⟨Z190,Z3198,Z190,Z190⟩,⟨(R Z974 u148 148),Z4063,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u42 Z1695 42),(R (R Z2376 u106 106) u112 112)⟩,⟨⟨(R u42 Z425 42),Z3469,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R u122 Z2581 122)⟩,⟨⟨(R Z601 u5 5),Z3895,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u71 Z2000 71),Z2692⟩,⟨⟨(R u96 Z771 96),Z3972,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1547,(R u42 Z2226 42),Z2843⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3259 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4083,Z1000,Z1000⟩,(R Z1744 u106 106),Z2395⟩,⟨⟨Z486,Z3550,Z486,Z486⟩,(R Z1184 u32 32),Z1883,Z2626⟩,⟨⟨(R u6 Z641 6),Z3916,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1400 u32 32),Z2035,Z2753⟩,⟨⟨Z846,Z3992,Z846,Z846⟩,(R u96 Z1569 96),Z2242,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2884 u64 64) u184 184),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z856 26),(R Z3999 u112 112),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1575,Z2269⟩,⟨⟨(R u7 Z286 7),Z3291,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,Z4088,Z1009,Z1009⟩,Z1751,Z2408⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,(R u96 Z1194 96),Z1892,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z650 6),(R Z3923 u112 112),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1410,(R Z2059 u112 112),Z2768⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2927 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z4015,Z903,Z903⟩,(R u96 Z1627 96),Z2317⟩,⟨⟨(R u71 Z312 71),Z3325,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),(R Z4127 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,Z2440⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,(R u57 Z1235 57),(R u70 Z1938 70),Z2658⟩,⟨⟨(R u7 Z691 7),Z3939,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R u42 Z2135 42),Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4036,Z939,Z939⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),(R Z4143 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1825 u164 164),Z2547⟩,⟨⟨Z574,Z3773,Z574,Z574⟩,Z1333,(R u7 Z1973 7),Z2681⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1509 96),Z2201,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3211,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z4070,Z979,Z979⟩,(R u42 Z1704 42),Z2383⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3488,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u71 Z1146 71),(R Z4159 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,(R u122 Z2587 122)⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,(R (R Z1374 u89 89) u123 123),Z2011,Z2697⟩,⟨⟨(R u1 Z798 1),Z3977,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1555 u32 32),Z2231,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z4003,Z868,Z868⟩,Z1586,(R (R Z2275 u106 106) u112 112)⟩,⟨⟨(R u7 Z294 7),(R u96 Z3297 96),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1034,(R Z4105 u112 112),Z1034,Z1034⟩,Z1760,Z2422⟩,⟨⟨Z504,Z3609,Z504,Z504⟩,Z1202,(R Z1902 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3927,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1420 96),(R u57 (R u42 Z2067 42) 57),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2974 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4022,Z913,Z913⟩,(R u96 Z1632 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1071 6),Z4131,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z538,Z3670,Z538,Z538⟩,(R u26 Z1275 26),(R u70 Z1946 70),Z2662⟩,⟨⟨(R u7 Z700 7),Z3943,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2800⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z948,Z4041,Z948,Z948⟩,(R u1 Z1659 1),Z2343⟩,⟨⟨(R Z391 u137 137),Z3425,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1829,Z2560⟩,⟨⟨Z578,Z3818,Z578,Z578⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),Z2685⟩,⟨⟨Z739,Z3965,Z739,Z739⟩,Z1517,(R (R Z2219 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z986,Z4074,Z986,Z986⟩,Z1720,Z2387⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3501,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,Z2607⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,(R u26 Z1379 26),Z2019,Z2736⟩,⟨⟨(R u1 Z811 1),Z3981,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1561 96),(R u42 Z2235 42),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z4007,Z884,Z884⟩,(R u96 Z1617 96),(R Z2298 u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z3308 96),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4109,Z1041,Z1041⟩,Z1772,(R Z2429 u112 112)⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1915 6),Z2650⟩,⟨⟨(R u70 Z673 70),Z3931,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,(R u57 Z2076 57),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3089 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4026,Z925,Z925⟩,(R u96 Z1636 96),(R u42 Z2330 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4135 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,(R u57 Z2490 57)⟩,⟨⟨(R Z553 u140 140),Z3696,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u26 Z1286 26),(R u70 Z1951 70),Z2667⟩,⟨⟨(R u7 Z706 7),Z3949,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1486 26),Z2183,Z2806⟩⟩,⟨⟨⟨Z187,(R u122 Z3195 122),Z187,Z187⟩,⟨Z957,Z4045,Z957,Z957⟩,(R u65 Z1679 65),Z2353⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1834,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),Z2689⟩,⟨⟨(R Z760 u32 32),(R Z3969 u53 53),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1534,Z2223,Z2839⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3247,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z4080,Z995,Z995⟩,(R Z1741 u106 106),Z2392⟩,⟨⟨Z480,Z3524,Z480,Z480⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,Z1879,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z633,Z3911,Z633,Z633⟩,(R u26 Z1390 26),Z2028,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1565 96),(R u42 Z2239 42),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2909,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u90 90),Z4011,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1622 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4123,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1777,(R Z2433 u112 112)⟩,⟨⟨Z521,Z3642,Z521,Z521⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2654⟩,⟨⟨(R u70 Z679 70),Z3935,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2083 57),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3093 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4030,Z931,Z931⟩,Z1640,(R u42 Z2334 42)⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4139,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1812,(R u57 Z2503 57)⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1965 7),Z2677⟩,⟨⟨(R u71 Z721 71),Z3955,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R (R Z2193 u59 59) u171 171),Z2814⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3200,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u148 148),Z4065,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1696,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u42 Z428 42),Z3470,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R Z1132 u151 151),Z4155,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1841,(R u122 Z2582 122)⟩,⟨⟨(R Z602 u5 5),Z3896,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2693⟩,⟨⟨(R u96 Z777 96),Z3973,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1549,(R u42 Z2227 42),Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3260 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4084,Z1001,Z1001⟩,(R Z1745 u106 106),Z2396⟩,⟨⟨Z487,Z3551,Z487,Z487⟩,(R Z1187 u32 32),Z1884,Z2627⟩,⟨⟨(R u6 Z642 6),Z3919,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1406 96),Z2038,Z2764⟩,⟨⟨(R u26 Z847 26),Z3995,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u96 Z1570 96),Z2243,(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2885 u64 64) u184 184),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,(R Z4000 u112 112),Z858,Z858⟩,Z1576,(R (R Z2270 u106 106) u112 112)⟩,⟨⟨(R u7 Z287 7),Z3292,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4089,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1752,Z2419⟩,⟨⟨Z500,Z3603,Z500,Z500⟩,Z1196,Z1895,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z651 6),(R Z3924 u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1411,(R Z2061 u112 112),Z2770⟩⟩,⟨⟨⟨Z35,(R u57 Z2928 57),Z35,Z35⟩,⟨Z905,Z4017,Z905,Z905⟩,(R u96 Z1628 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4128,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1786,Z2444⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,(R u26 Z1271 26),(R u70 Z1940 70),Z2659⟩,⟨⟨(R u7 Z694 7),Z3940,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4038,Z942,Z942⟩,(R u1 Z1655 1),(R u42 Z2340 42)⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),(R Z4144 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,Z2548⟩,⟨⟨Z575,Z3810,Z575,Z575⟩,Z1334,(R u7 Z1974 7),Z2682⟩,⟨⟨(R u71 Z730 71),Z3962,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1510 96),Z2203,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3231,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z4071,Z981,Z981⟩,(R u42 Z1707 42),Z2384⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3489,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u71 Z1148 71),(R Z4160 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,(R Z2590 u113 113)⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1375,Z2013,Z2698⟩,⟨⟨(R u1 Z802 1),Z3978,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1557 u32 32),Z2232,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z4004,Z872,Z872⟩,(R u96 Z1614 96),Z2276⟩,⟨⟨(R u7 Z295 7),(R u96 Z3299 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4106,Z1035,Z1035⟩,Z1763,Z2424⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,(R u96 Z1204 96),Z1905,Z2647⟩,⟨⟨(R u70 Z667 70),Z3928,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R u57 (R u42 Z2070 42) 57),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R u121 Z2977 121) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4023,Z916,Z916⟩,(R u96 Z1633 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4132 u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1797,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z3689,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1277 26),(R u70 Z1947 70),Z2663⟩,⟨⟨(R u7 Z701 7),Z3944,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2801⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z162,Z162⟩,⟨Z949,Z4042,Z949,Z949⟩,(R Z1661 u161 161),Z2345⟩,⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),(R Z4148 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1830,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),Z2686⟩,⟨⟨Z743,Z3966,Z743,Z743⟩,(R u96 Z1522 96),(R (R Z2220 u105 105) u123 123),Z2836⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z987,Z4075,Z987,Z987⟩,Z1722,Z2388⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2610⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,Z1384,Z2022,Z2742⟩,⟨⟨(R Z814 u145 145),Z3982,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1562 96),(R u42 Z2236 42),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z4008,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1618 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),(R Z3311 u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4110,Z1043,Z1043⟩,Z1773,(R Z2430 u112 112)⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1918 6),Z2651⟩,⟨⟨(R u70 Z674 70),Z3932,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u57 Z2078 57),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3090 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,(R Z4027 u53 53),Z926,Z926⟩,(R u96 Z1637 96),Z2331⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4136,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨Z554,Z3743,Z554,Z554⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1952,Z2674⟩,⟨⟨(R u71 Z714 71),Z3950,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1487 26),Z2188,Z2811⟩⟩,⟨⟨⟨Z188,(R u122 Z3196 122),Z188,Z188⟩,⟨(R Z972 u148 148),Z4046,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1687 u105 105) u113 113),Z2363⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1835,(R u122 Z2578 122)⟩,⟨⟨Z596,Z3866,Z596,Z596⟩,Z1354,(R u71 Z1997 71),Z2690⟩,⟨⟨(R Z763 u32 32),(R Z3970 u53 53),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1545,(R u42 Z2224 42),Z2840⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3257,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4081,Z998,Z998⟩,Z1742,Z2393⟩,⟨⟨Z481,Z3545,Z481,Z481⟩,Z1170,Z1880,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1391 26),Z2033,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3988,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1566 96),Z2240,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z4012,Z898,Z898⟩,(R u96 Z1623 96),Z2304⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),(R Z4124 u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1778,Z2436⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2655⟩,⟨⟨Z682,Z3936,Z682,Z682⟩,(R (R Z1453 u61 61) u157 157),(R u42 Z2122 42),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 Z3094 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4031,Z933,Z933⟩,(R u1 Z1644 1),(R u42 Z2335 42)⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),(R Z4140 u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1820 u164 164),(R Z2511 u53 53)⟩,⟨⟨Z560,Z3757,Z560,Z560⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1967 7),Z2678⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1499 26),(R (R Z2194 u59 59) u171 171),Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3201 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u148 148),Z4067,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u42 Z1698 42),(R (R Z2378 u106 106) u112 112)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3471,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1842,Z2583⟩,⟨⟨Z609,Z3897,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z2694⟩,⟨⟨(R Z787 u112 112),Z3974,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1550,Z2228,Z2845⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3261 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4085 u53 53),Z1002,Z1002⟩,Z1746,Z2399⟩,⟨⟨Z490,Z3583,Z490,Z490⟩,(R Z1189 u32 32),Z1886,Z2630⟩,⟨⟨(R u6 Z644 6),Z3920,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1407 96),Z2040,Z2765⟩,⟨⟨Z849,Z3996,Z849,Z849⟩,Z1571,Z2257,(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z860 26),Z4001,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1578,(R (R Z2271 u106 106) u112 112)⟩,⟨⟨(R u7 Z292 7),(R u96 Z3294 96),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4103,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1754,Z2420⟩,⟨⟨Z501,Z3606,Z501,Z501⟩,(R u96 Z1198 96),(R Z1900 u69 69),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3925,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1418 96),(R Z2062 u112 112),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z907,Z4018,Z907,Z907⟩,(R u96 Z1629 96),(R Z2324 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4129,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1789,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z532,Z3665,Z532,Z532⟩,(R u26 Z1272 26),(R u70 Z1941 70),Z2660⟩,⟨⟨(R u7 Z695 7),Z3941,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4039,Z945,Z945⟩,(R u1 Z1656 1),(R u42 Z2341 42)⟩,⟨⟨(R u1 Z383 1),Z3422,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,(R Z4145 u112 112),Z1105,Z1105⟩,Z1827,Z2551⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,Z1336,(R u7 Z1976 7),Z2683⟩,⟨⟨(R u71 Z732 71),(R Z3963 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1511 96),Z2214,Z2833⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z983,(R Z4072 u53 53),Z983,Z983⟩,(R u42 Z1710 42),Z2385⟩,⟨⟨Z448,Z3491,Z448,Z448⟩,⟨(R u71 Z1150 71),(R Z4161 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,Z2594⟩,⟨⟨Z618,Z3903,Z618,Z618⟩,(R u26 Z1377 26),Z2016,Z2699⟩,⟨⟨(R u1 Z804 1),Z3979,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1558 u32 32),Z2233,Z2853⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,(R Z4005 u53 53),Z875,Z875⟩,(R u96 Z1615 96),Z2283⟩,⟨⟨(R u7 Z296 7),(R u96 Z3303 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z4107,Z1037,Z1037⟩,Z1768,Z2425⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,(R u96 Z1207 96),(R u6 Z1909 6),Z2648⟩,⟨⟨(R u70 Z668 70),(R Z3929 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1425 u90 90),(R u57 (R u42 Z2072 42) 57),Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,(R Z4024 u112 112),Z919,Z919⟩,(R u96 Z1634 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z551 u140 140),Z3690,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u26 Z1281 26),(R u70 Z1949 70),Z2664⟩,⟨⟨(R u7 Z703 7),Z3945,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z2804⟩⟩,⟨⟨⟨Z163,(R (R (R Z3183 u58 58) u61 61) u190 190),Z163,Z163⟩,⟨Z950,(R Z4043 u53 53),Z950,Z950⟩,(R u65 Z1670 65),(R u42 Z2346 42)⟩,⟨⟨(R u65 Z399 65),Z3430,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),Z2687⟩,⟨⟨Z746,Z3967,Z746,Z746⟩,(R u96 Z1523 96),(R Z2221 u123 123),Z2837⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3245,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4076,Z990,Z990⟩,Z1725,Z2389⟩,⟨⟨Z477,Z3517,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1875 u5 5) u53 53),Z2613⟩,⟨⟨(R Z627 u69 69),Z3909,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,Z2023,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3985,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1563 96),(R u42 Z2237 42),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u90 90),Z4009,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1620 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4111,Z1045,Z1045⟩,Z1774,(R Z2431 u112 112)⟩,⟨⟨Z516,Z3635,Z516,Z516⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1920 6),Z2652⟩,⟨⟨(R u70 Z676 70),Z3933,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R u57 Z2080 57),Z2784⟩⟩,⟨⟨⟨Z88,(R u122 Z3091 122),Z88,Z88⟩,⟨Z928,Z4028,Z928,Z928⟩,(R u96 Z1638 96),Z2332⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1804,(R u57 Z2497 57)⟩,⟨⟨Z557,Z3750,Z557,Z557⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1958,Z2675⟩,⟨⟨(R u71 Z717 71),Z3951,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1488 26),(R (R Z2191 u59 59) u171 171),Z2812⟩⟩,⟨⟨⟨Z189,(R u122 Z3197 122),Z189,Z189⟩,⟨(R Z973 u148 148),Z4047,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1693,Z2365⟩,⟨⟨(R u26 Z424 26),Z3446,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1129 7),(R Z4153 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,Z2579⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,Z1356,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u96 Z768 96),Z3971,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1546,(R u42 Z2225 42),Z2841⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3258 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,(R Z4082 u112 112),Z999,Z999⟩,(R Z1743 u106 106),Z2394⟩,⟨⟨Z484,Z3546,Z484,Z484⟩,Z1176,Z1881,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3915,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2034,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,(R u96 Z1567 96),Z2241,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z4013,Z900,Z900⟩,(R u96 Z1624 96),Z2306⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4125,Z1057,Z1057⟩,Z1780,Z2437⟩,⟨⟨Z525,Z3645,Z525,Z525⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2656⟩,⟨⟨Z686,Z3937,Z686,Z686⟩,(R (R Z1454 u61 61) u157 157),(R u42 Z2124 42),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3095,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4033,Z935,Z935⟩,(R u1 Z1647 1),(R u42 Z2336 42)⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),(R Z4141 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1823 u164 164),Z2541⟩,⟨⟨Z562,Z3767,Z562,Z562⟩,Z1322,(R u7 Z1968 7),Z2679⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u26 Z1500 26),(R (R Z2195 u59 59) u171 171),Z2823⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3203 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u148 148),Z4068,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1699,(R (R Z2381 u106 106) u112 112)⟩,⟨⟨(R u26 Z433 26),Z3472,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1845,(R u122 Z2584 122)⟩,⟨⟨Z610,Z3898,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),Z2695⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,Z1552,Z2229,Z2846⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3262 u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4086,Z1003,Z1003⟩,Z1748,Z2401⟩,⟨⟨Z493,Z3585,Z493,Z493⟩,Z1190,Z1889,Z2639⟩,⟨⟨(R u6 Z647 6),Z3921,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1408 96),Z2043,Z2766⟩,⟨⟨Z852,Z3997,Z852,Z852⟩,Z1572,Z2258,(R Z2882 u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2298954 ok2298954)
