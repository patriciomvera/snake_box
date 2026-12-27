import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119858981978166) (lf 286725) (lf 286725)) (lf 95669055742114) (lf 14564253847) (lf 3195139)) (node (lf 927837191354318982) (lf 12148170899) (lf 6778806307) (lf 3260721)) (node (lf 7969822190145161576596) (lf 1024061) (lf 132507057873101) (lf 3506545)) (node (lf 12013854883) (lf 58829979639883) (lf 2048178) (lf 589831))) (node (node (node (lf 303109) (lf 138553095848026) (lf 303109) (lf 303109)) (lf 11879686309) (lf 51133398278171) (lf 3227913)) (node (lf 10134659219) (lf 103915996881045) (lf 129757741613220) (lf 3440961)) (node (lf 6241361941) (lf 1564735) (lf 1957999) (lf 3391869)) (node (lf 125906229436579) (lf 7315628109) (lf 8389615723) (lf 11274616849))) (node (node (lf 40134926082057) (lf 7449600047) (lf 6241869853) (lf 3162391)) (node (lf 99516339626131) (lf 105015642841239) (lf 136905372803241) (lf 3391821)) (node (lf 4228128799) (lf 1597507) (lf 16040943791) (lf 11274616837)) (node (lf 12282306727) (lf 14027448519) (lf 14020088513050138345532) (lf 16643981329))) (node (node (lf 1679533) (lf 7583703085) (lf 14967070927) (lf 3211559)) (node (lf 12282175639) (lf 136901614280857) (lf 68727060930667) (lf 3391845)) (node (lf 2214830105) (lf 13758931139) (lf 9445818464107210014896) (lf 16643981317)) (node (lf 128104447402149) (lf 7583965261) (lf 17248805055) (lf 11274879016)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (lf 7315234859) (lf 14497136790) (lf 3260675)) (node (lf 401425) (lf 1482805) (lf 59930162520101) (lf 3424565)) (node (lf 1269787) (lf 8389107741) (lf 139104127639725) (lf 3424627)) (node (lf 29139809902627) (lf 120410416439491) (lf 25233924214) (lf 15301640199))) (node (node (node (lf 1351813) (lf 138553766936676) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 104576584825608357357895706) (lf 3260685)) (node (lf 12013723795) (lf 846776247694688404) (lf 15973810374) (lf 3547567)) (node (lf 12684861595) (lf 4228309023) (lf 1648378493627121710) (lf 3506557)) (node (lf 125906229502117) (lf 15906480331) (lf 1007723) (lf 12214255633))) (node (node (lf 237585) (lf 11745452199) (lf 14832853197) (lf 3408153)) (node (lf 12147957909) (lf 855785096552530070) (lf 61030076604459) (lf 3342675)) (node (lf 6375858207) (lf 97322144410151951708749891) (lf 62129856946225) (lf 12214255621)) (node (lf 6715398561535624495238) (lf 16040714443) (lf 141304224653501) (lf 92369177608216))) (node (node (lf 647185) (lf 797232803100295312) (lf 1827023) (lf 3424553)) (node (lf 12282224791) (lf 1116994424628740248) (lf 59930565189709) (lf 3391851)) (node (lf 88521290514576) (lf 1630279) (lf 1007735) (lf 139271)) (node (lf 8560118005452542083208) (lf 6107586579) (lf 16040845503) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 15704342600) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 1777817) (lf 3416479)) (node (lf 1450129) (lf 1387141674136010772) (lf 1603340847750594596) (lf 3408183)) (node (lf 10404368998033204142098) (lf 8389107757) (lf 139104396091597) (lf 3424633)) (node (lf 55528357437477) (lf 1053955576194228418) (lf 141303956185305) (lf 16107044871))) (node (node (node (lf 188423) (lf 136355548954736) (lf 188423) (lf 188423)) (lf 3288719403) (lf 1126021967399051466) (lf 3211535)) (node (lf 29138736029715) (lf 11437260579116744491030) (lf 16175145189) (lf 3342661)) (node (lf 14832378013) (lf 12819292319) (lf 1974511) (lf 1089543)) (node (lf 1368103) (lf 15906480325) (lf 16980599003) (lf 14630469649))) (node (node (lf 9887797121271134814212) (lf 16040452263) (lf 139103053766813) (lf 3522841)) (node (lf 30238247673875) (lf 101717107974313) (lf 131407411765419) (lf 3318163)) (node (lf 10671579287) (lf 111063963566275) (lf 13577312605488510795824) (lf 14630469637)) (node (lf 26940786647049) (lf 1712209) (lf 1153060609606910140) (lf 119856968712216))) (node (node (lf 1433745) (lf 434227) (lf 193520355475536) (lf 3162411)) (node (lf 1261025489527685140) (lf 11585104751533025017898) (lf 62129722662989) (lf 3244399)) (node (lf 3422855203) (lf 1695943) (lf 1007715) (lf 10200743943)) (node (lf 7181017131) (lf 14564237461) (lf 140753462083774) (lf 12080185396)))) (node (node (node (node (lf 873787397950718084) (lf 125358956118106) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686315) (lf 52233044189267) (lf 3547567)) (node (lf 1812111379) (lf 103915996995749) (lf 130307497435301) (lf 3391803)) (node (lf 6241361947) (lf 139100905971885) (lf 8855504637150434525356) (lf 3539321)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 140754200363192) (lf 16912449543))) (node (node (lf 1237127) (lf 3154468903) (lf 1126021967331803290) (lf 3326223)) (node (lf 10182836931262867980292) (lf 11437512784544503480342) (lf 16175145129) (lf 3424585)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 16175194287) (lf 1089553)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 2072701) (lf 15704342545))) (node (node (lf 1286277) (lf 3288719401) (lf 1826911) (lf 3178789)) (node (lf 100615582834835) (lf 136901614297257) (lf 1126029664986939562) (lf 3473761)) (node (lf 14966579351) (lf 55530505150531) (lf 141303419363561) (lf 15704342533)) (node (lf 1333091880732508168) (lf 62127843434569) (lf 17249034463) (lf 136349643374616))) (node (node (lf 1695879) (lf 3691405347) (lf 193520355377184) (lf 3457325)) (node (lf 101715094462613) (lf 1548349) (lf 68726792429613) (lf 3408241)) (node (lf 11208532131) (lf 1477224663142154248) (lf 811059) (lf 12080021511)) (node (lf 96218878664867) (lf 14497120404) (lf 17249018097) (lf 131953475846196))))) (node (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (lf 1417261) (lf 14966907031) (lf 3219847)) (node (lf 1187857) (lf 12282388643) (lf 7181459523) (lf 3309873)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 132507057873069) (lf 3539313)) (node (lf 12013887651) (lf 58829979607107) (lf 8121147447) (lf 1105992))) (node (node (node (lf 565253) (lf 128658162139236) (lf 565253) (lf 565253)) (lf 12685025453) (lf 52232909905947) (lf 3178765)) (node (lf 10403094675) (lf 846777897163571364) (lf 16040927431) (lf 3473729)) (node (lf 6241624093) (lf 516151) (lf 62129856929871) (lf 3416479)) (node (lf 99517413531813) (lf 100344827939109294114947140) (lf 8389615707) (lf 11275477032))) (node (node (lf 79790579942186610048679940) (lf 11879702695) (lf 8389369933) (lf 3211543)) (node (lf 10537312403) (lf 100617327796375) (lf 1117024664621449384) (lf 3457357)) (node (lf 4228112411) (lf 4765294659) (lf 1958095) (lf 11275378728)) (node (lf 11745419427) (lf 14966989007) (lf 1711436585126035516) (lf 16644186232))) (node (node (lf 918828892453732484) (lf 7583703081) (lf 1827035) (lf 3227943)) (node (lf 100615985488019) (lf 136901614182553) (lf 62129722712141) (lf 3424613)) (node (lf 2214830105) (lf 15369543875) (lf 8892402629997261095088) (lf 16644087928)) (node (lf 128105521160359) (lf 7583965257) (lf 16846282975) (lf 119858042454056)))) (node (node (node (node (lf 1597573) (lf 138550679928886) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 122060287819926) (lf 3293443)) (node (lf 663569) (lf 1387141674136125476) (lf 55531981545509) (lf 3473717)) (node (lf 6107144219) (lf 4094074925) (lf 139104396091621) (lf 3252619)) (node (lf 55528088969251) (lf 129207314800843) (lf 25233924214) (lf 15301927012))) (node (node (node (lf 1613957) (lf 131957099724906) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 104576584825607806998102042) (lf 3293453)) (node (lf 12013756563) (lf 846777897163456660) (lf 15973810342) (lf 3490115)) (node (lf 14832345243) (lf 4228309039) (lf 16175194347) (lf 3539325)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 1007707) (lf 12215001142))) (node (node (lf 368657) (lf 12819226795) (lf 16980353243) (lf 3424537)) (node (lf 12147990677) (lf 828762948696850582) (lf 109412288176133265261609034) (lf 3359067)) (node (lf 10805829783) (lf 13356277955) (lf 62129722499121) (lf 12214902838)) (node (lf 1384489) (lf 14966972615) (lf 141304224522429) (lf 98966247473176))) (node (node (lf 385055) (lf 1080961229026328720) (lf 1826975) (lf 3457321)) (node (lf 6715326495144419672198) (lf 1116994424628641944) (lf 59930565189677) (lf 3457387)) (node (lf 1335331) (lf 1468216364241534982) (lf 974947) (lf 1187847)) (node (lf 8560118009301034123400) (lf 1522266157645053970) (lf 140754267521246) (lf 136350717116456)))) (node (node (node (node (lf 1335443) (lf 16107044936) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 16711884953) (lf 3449251)) (node (lf 1712273) (lf 103916265447603) (lf 1603336999258325028) (lf 3424567)) (node (lf 87421711769747) (lf 8389107741) (lf 139104396091565) (lf 3449251)) (node (lf 55528894308389) (lf 1053962173398221003) (lf 141303956185273) (lf 16107233392))) (node (node (node (lf 319495) (lf 138554572243056) (lf 319495) (lf 319495)) (lf 3288719399) (lf 999920078253801626) (lf 3244303)) (node (lf 29139004465171) (lf 11437512784544503578662) (lf 16712016101) (lf 3211591)) (node (lf 12684861589) (lf 105015575691422) (lf 16175194319) (lf 1106053)) (node (lf 30239321546787) (lf 15906611405) (lf 2056427) (lf 14630920282))) (node (node (lf 1286289) (lf 16040583343) (lf 16980353229) (lf 3162395)) (node (lf 30238650343447) (lf 101717107974297) (lf 1126030764565946570) (lf 3342687)) (node (lf 12819095707) (lf 1613893) (lf 1657386792661942320) (lf 14630821978)) (node (lf 10920688686960707141640) (lf 5436465229) (lf 1153060609606779068) (lf 125354526933016))) (node (node (lf 1695889) (lf 3557187619) (lf 1585318752055590944) (lf 3244331)) (node (lf 1261021641035644936) (lf 11585104751533025017882) (lf 62129722662957) (lf 3285391)) (node (lf 6644080675) (lf 44535120437257) (lf 1007699) (lf 10201653272)) (node (lf 7181033515) (lf 14832672917) (lf 137454927200446) (lf 119858847760436)))) (node (node (node (node (lf 1089541) (lf 128657491050586) (lf 1089541) (lf 1089541)) (lf 11611234469) (lf 52233044189259) (lf 3383707)) (node (lf 5570207763) (lf 103915996995733) (lf 129757943210180) (lf 3522875)) (node (lf 2214830101) (lf 139100905971869) (lf 9298240007368015970476) (lf 3187075)) (node (lf 125905424130211) (lf 7315529805) (lf 140754200232120) (lf 16912539772))) (node (node (lf 1368199) (lf 4228243499) (lf 1810525) (lf 3178773)) (node (lf 86321931657363) (lf 105015777091763) (lf 16712016041) (lf 3457353)) (node (lf 1302559) (lf 175926021685280) (lf 1958123) (lf 1187973)) (node (lf 10846928735012546469894) (lf 7449731147) (lf 1711436586065690716) (lf 15704662122))) (node (node (lf 1417349) (lf 62125695688745) (lf 6376087631) (lf 3195173)) (node (lf 10268893331) (lf 136901614297241) (lf 1126030764498567338) (lf 3490145)) (node (lf 14966841503) (lf 55530505183301) (lf 141303419347177) (lf 15704563818)) (node (lf 1333091880732491784) (lf 7583965263) (lf 17249034431) (lf 138548666662936))) (node (node (lf 1433759) (lf 3691405331) (lf 193520221159456) (lf 3178801)) (node (lf 119309428007063) (lf 499765) (lf 110016382146554406048989228) (lf 3441009)) (node (lf 11476967587) (lf 1477224663142137864) (lf 679987) (lf 12080701492)) (node (lf 129204361732267) (lf 14765555860) (lf 141304157634800) (lf 136351522422836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 128655075131446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703019) (lf 14899937478) (lf 3227907)) (node (lf 139273) (lf 12282388627) (lf 7181459491) (lf 3375413)) (node (lf 7969822190145161576584) (lf 8389107765) (lf 139104127639781) (lf 3359091)) (node (lf 801734203301724323) (lf 129206375243971) (lf 2039929) (lf 14630469639))) (node (node (node (lf 1122437) (lf 131956697071716) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 104576584825608357357961290) (lf 3195149)) (node (lf 12013707411) (lf 846777897163571348) (lf 15637995687) (lf 3506497)) (node (lf 10805813403) (lf 516143) (lf 62129856929839) (lf 3441021)) (node (lf 125905692598437) (lf 13758980293) (lf 1024123) (lf 12080021521))) (node (node (lf 684626317392527492) (lf 12819243183) (lf 8389369885) (lf 3227927)) (node (lf 12147925139) (lf 105015642742935) (lf 1925227) (lf 3490125)) (node (lf 4228112407) (lf 5570601027) (lf 1958063) (lf 12080021509)) (node (lf 12282290339) (lf 13893198023) (lf 141304224768221) (lf 16912449553))) (node (node (lf 253969) (lf 91882494582086001678942224) (lf 14967070879) (lf 3309863)) (node (lf 10671546515) (lf 833265998702641304) (lf 62129722712109) (lf 3457381)) (node (lf 270365) (lf 15369609413) (lf 9445818464107209818288) (lf 16912449541)) (node (lf 6789194545579406164104) (lf 114912791199888) (lf 16846282943) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 14630469704) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14899789974) (lf 3326211)) (node (lf 1187977) (lf 1387141674136125460) (lf 59930162274341) (lf 3506485)) (node (lf 6107160603) (lf 4094074909) (lf 132507057823949) (lf 3375481)) (node (lf 55528894275619) (lf 129207314768067) (lf 25233924214) (lf 15704342535))) (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 122610379350219) (lf 3326221)) (node (lf 801725406134829203) (lf 1499191) (lf 15570878630) (lf 3178821)) (node (lf 10805813397) (lf 4228309023) (lf 16175194347) (lf 3383707)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 2072827) (lf 589841))) (node (node (lf 630801) (lf 16040452267) (lf 14832853149) (lf 3473689)) (node (lf 6641530511650192507012) (lf 855785096552431766) (lf 109412288176133265261609002) (lf 3391835)) (node (lf 12819112095) (lf 13624713411) (lf 1657386792662171728) (lf 589829)) (node (lf 26940786663461) (lf 16040714439) (lf 139104127525053) (lf 100065759117336))) (node (node (lf 9961593105864873607174) (lf 1466419) (lf 6376103969) (lf 3506473)) (node (lf 1253401) (lf 1116994424494424216) (lf 68726792478765) (lf 3342701)) (node (lf 2617548835) (lf 13893165251) (lf 974931) (lf 1105937)) (node (lf 8560118009301034107016) (lf 14832836805) (lf 140754267521214) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 16643981384) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 16711884953) (lf 3482023)) (node (lf 1204243) (lf 101716973740197) (lf 1603340847750348836) (lf 3473719)) (node (lf 120407194820755) (lf 68723570810925) (lf 139104127590605) (lf 3473785)) (node (lf 55528894341157) (lf 1679437) (lf 136904835801273) (lf 16643981319))) (node (node (node (lf 581639) (lf 138555109113976) (lf 581639) (lf 581639)) (lf 4228259887) (lf 1126021967399051418) (lf 3260687)) (node (lf 29139004497941) (lf 11437512784544503578646) (lf 15638241449) (lf 3227975)) (node (lf 14832345237) (lf 4228259873) (lf 16175194287) (lf 139269)) (node (lf 30239724216359) (lf 1695823) (lf 2056411) (lf 15301640209))) (node (node (lf 1417361) (lf 8781505959783715651750) (lf 16980353181) (lf 3244315)) (node (lf 10256524826167014998022) (lf 136901614297269) (lf 1126030764565946538) (lf 3408225)) (node (lf 14966579355) (lf 42336097181763) (lf 1657386792527724592) (lf 15301640197)) (node (lf 1333091880732508196) (lf 62127843434573) (lf 1139548160517701820) (lf 128653061865496))) (node (node (lf 1302663) (lf 3557187603) (lf 193520355475488) (lf 3260715)) (node (lf 1261025489527685128) (lf 11585104750432842235930) (lf 68727060930605) (lf 3342703)) (node (lf 2886000675) (lf 1477224663142154308) (lf 1007667) (lf 11274616839)) (node (lf 7181000739) (lf 14765719748) (lf 17249050873) (lf 125356405981236)))) (node (node (node (node (lf 73733) (lf 131956025983066) (lf 73733) (lf 73733)) (lf 12684992683) (lf 52233044189211) (lf 3178761)) (node (lf 1812127763) (lf 99517816152213) (lf 129757943210148) (lf 3350935)) (node (lf 4093911069) (lf 103915929829532) (lf 9298226494919463764140) (lf 3219847)) (node (lf 99517413499043) (lf 6241755205) (lf 136904768684216) (lf 10200743953))) (node (node (lf 1630343) (lf 4228243495) (lf 6241869901) (lf 3227925)) (node (lf 99516071190675) (lf 105015777091751) (lf 136905372803301) (lf 3490121)) (node (lf 2214846491) (lf 175926021586976) (lf 16040943823) (lf 10200743941)) (node (lf 11342766243) (lf 6375989319) (lf 1711436586065690684) (lf 16107044881))) (node (node (lf 1417373) (lf 7583703087) (lf 6376087583) (lf 3227941)) (node (lf 100615985504407) (lf 101716973658265) (lf 1941613) (lf 3514795)) (node (lf 1318945) (lf 11953832472922519257092) (lf 141303419314353) (lf 16107044869)) (node (lf 97318121824421) (lf 5436448841) (lf 17248936159) (lf 98967321215016))) (node (node (lf 1695903) (lf 12282405043) (lf 7181475939) (lf 3211569)) (node (lf 6789122479188201341064) (lf 499757) (lf 132507057873125) (lf 3457393)) (node (lf 12013838499) (lf 1663051) (lf 13651140118577370775602) (lf 12214255623)) (node (lf 129204227498147) (lf 14967054535) (lf 3162371) (lf 138550545711156))))) (node (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (lf 3020251173) (lf 14899937430) (lf 3252619)) (node (lf 270353) (lf 819754100241744018) (lf 1876069) (lf 3391797)) (node (lf 7969822190145161560200) (lf 8389107757) (lf 139104127639757) (lf 3391859)) (node (lf 1351717) (lf 129207314784459) (lf 25233924214) (lf 14630838362))) (node (node (node (lf 1220741) (lf 136354743648356) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 104576584825608357357961242) (lf 3244301)) (node (lf 10403111059) (lf 828761849185206420) (lf 16040648871) (lf 3522881)) (node (lf 10537361557) (lf 516127) (lf 1648379043718479918) (lf 3473789)) (node (lf 125906229469349) (lf 14832738507) (lf 8255266907) (lf 12080783412))) (node (node (lf 756683911430455428) (lf 16040468655) (lf 12839492372788972978204) (lf 3277079)) (node (lf 10537345173) (lf 855785096552530086) (lf 61030211084331) (lf 3162451)) (node (lf 6375596055) (lf 6644342851) (lf 1974385) (lf 12080685108)) (node (lf 12282355879) (lf 14966972619) (lf 141304224653533) (lf 16912621692))) (node (node (lf 385041) (lf 132503030849705) (lf 14967070927) (lf 3408169)) (node (lf 12282159251) (lf 1116994424628740264) (lf 68726792478821) (lf 3359083)) (node (lf 270361) (lf 1026932878448541828) (lf 9445818464106941382832) (lf 16912523388)) (node (lf 8560081976655523119240) (lf 6107586627) (lf 16846151871) (lf 128654135607336)))) (node (node (node (node (lf 1335431) (lf 15301640264) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 2040025) (lf 3350935)) (node (lf 1319057) (lf 1387137825643986964) (lf 1603340847750594628) (lf 3359031)) (node (lf 6107127827) (lf 8389107765) (lf 132507057823917) (lf 3408249)) (node (lf 29140078370853) (lf 981897982156300482) (lf 3080313) (lf 15704580202))) (node (node (node (lf 73735) (lf 138554169589866) (lf 73735) (lf 73735)) (lf 1433647) (lf 121510733373595) (lf 3162383)) (node (lf 1220629) (lf 34638307581975) (lf 15973531814) (lf 3227973)) (node (lf 12684894365) (lf 12819292335) (lf 132507192090831) (lf 1105925)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 16980599019) (lf 1187912))) (node (node (lf 368669) (lf 12819226791) (lf 139103053766861) (lf 3490073)) (node (lf 1237015) (lf 855784546461073558) (lf 131407546245323) (lf 3277149)) (node (lf 14966595743) (lf 13624729795) (lf 1657386792662171696) (lf 1089608)) (node (lf 26940786663433) (lf 16040845519) (lf 1153060609606910172) (lf 10201137176))) (node (node (lf 1302673) (lf 3691421747) (lf 6376005665) (lf 3522857)) (node (lf 18143619768329) (lf 11584834534455200006170) (lf 68727060930661) (lf 3211631)) (node (lf 2885984291) (lf 1630403) (lf 974899) (lf 1187975)) (node (lf 1400875) (lf 14832836757) (lf 140754267390142) (lf 100067638165556)))) (node (node (node (node (lf 1597603) (lf 16912449608) (lf 1597603) (lf 1597603)) (lf 90673421238059478307651620) (lf 1794139) (lf 3514795)) (node (lf 1543675923) (lf 101716973740181) (lf 130307766132933) (lf 3359035)) (node (lf 86871888846994) (lf 68723570810909) (lf 139104127590573) (lf 3506553)) (node (lf 88253503491431971867082756) (lf 5436448837) (lf 140754200363224) (lf 16644104312))) (node (node (lf 1122439) (lf 7449485359) (lf 1126020867820175514) (lf 3293455)) (node (lf 10182728842672787832836) (lf 11437512780695877238806) (lf 16712081641) (lf 3408201)) (node (lf 14832607389) (lf 1441185969645944864) (lf 16175194319) (lf 1187845)) (node (lf 88858040197222780681601030) (lf 5436465227) (lf 16846250203) (lf 15302008932))) (node (node (lf 1679505) (lf 1450033) (lf 1135028616763637916) (lf 3277083)) (node (lf 10256632915856606773254) (lf 101717107875993) (lf 9224444023324234301610) (lf 3440993)) (node (lf 12819095703) (lf 55530236715075) (lf 141303419363565) (lf 15301910628)) (node (lf 1333088032240467976) (lf 5436465225) (lf 17249034479) (lf 131951596797976))) (node (node (lf 1433735) (lf 450611) (lf 1585318752055590944) (lf 3309867)) (node (lf 1261025489527668744) (lf 11585104751532353863706) (lf 68726792429645) (lf 3375473)) (node (lf 3422871587) (lf 1477220814650114056) (lf 811091) (lf 11275395112)) (node (lf 10994736874783114616866) (lf 14765719700) (lf 17249050865) (lf 128654940913716)))) (node (node (node (node (lf 172037) (lf 136354072559706) (lf 172037) (lf 172037)) (lf 15906218155) (lf 51133398278219) (lf 3211529)) (node (lf 5570224147) (lf 101716973625493) (lf 127558718357668) (lf 3408193)) (node (lf 4093878293) (lf 138551150084252) (lf 9298240007367613317292) (lf 3375485)) (node (lf 125905692565667) (lf 7315497029) (lf 2056315) (lf 10201735192))) (node (node (lf 1122313) (lf 7449468967) (lf 8389369947) (lf 3277077)) (node (lf 10268876947) (lf 101717107859607) (lf 136904835899561) (lf 3539273)) (node (lf 2214846487) (lf 175925887369248) (lf 16040943791) (lf 10201636888)) (node (lf 11745435815) (lf 7449862223) (lf 1711436586065559612) (lf 16107315312))) (node (node (lf 1679517) (lf 3288703017) (lf 1576312102422429726) (lf 3162407)) (node (lf 10671562903) (lf 136901614280873) (lf 62129722712165) (lf 3539297)) (node (lf 270367) (lf 11953940561512599404548) (lf 9445818464107210014928) (lf 16107217008)) (node (lf 101716168335525) (lf 62127843418185) (lf 17248936127) (lf 100066832859176))) (node (node (lf 1695919) (lf 12148170915) (lf 6778806339) (lf 3244337)) (node (lf 7969714099905612644488) (lf 499741) (lf 139104396091627) (lf 3482023)) (node (lf 11476983971) (lf 58829979623499) (lf 2056371) (lf 12214919222)) (node (lf 129204361715875) (lf 14967054487) (lf 3187075) (lf 12214403126))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe42ea496785be16624b2c1c5095d258e0b388fe92c3162c38786110dc212424afc47d092125762d685f70ba1254e3dd80930122254c26e84e709be1f1c3df85f712b714c42b2495982ce0cea4abc5ad0bee173a4aac5ad0b9d254e20787c311eb05c43dd847d09221a9e47a86e08c331864353495187c61eba4a7c4bb03d9253616a827d0545252e3d78943129312ec3d1494787c615324a1c2630c9f0f8c2aa4171926623d40b845ff86b6123a2fec323056905c620885fd081e05c43d18193030e1e7c3d187c30f5e163c38887170c26185c35086d70c9e17fc1754941891e188e21d835307f5181e2d084e70b7917fe02087a70ed61cdc04182ad04fa059c07b80f5015e025c15482f906760cfc0a2825901ae190432285ff0c0e18ec31980b900da04841eb847a8bfb05c43d1840f0f86064c3d3818b03221c8437081870f7611f43b587370106250c3e385a109ce123c1a984110f3e1ebc020835b06ae25042c785bb0b7a014438b843b05f2188c30b83fb054617fc32780af04fa17f407987ab01a200124a1c94308221e7a4a1c1710f46103c3e181930f4e061c243894705f2250c0578167054e163c13e87110f56184c19186a10675251e038876f00ae015415182ab0afe09fc13e83ef0ba607242ea85190aae156c255494385f2250a4a2c27f050200624a1c1670b1e1c4438b86130c2e1a84327833f03a203da4a0c4450b7524fe17c82a2927b17d42e748919122192a0b8c1711267103c3e1417182e21eec24386e1126624e449787be927311f426f848e926711f425c848f09be1efa0b8c1870f7602440468353091a24cc3df81710f5607040f282d105ae1ebc2c787a706ae1c4438b818d0c26185c36b86fb0c9e1e7c3b587370106014c39d83e302ce15542a6847b08f20974291843b07f602bc06680f1012a051c4224171891a072c3b587370b06161c38886130df624e43d7835707c6153420881710a4a1e7c0b681b901a224ee00286610c031c7430041718b06161c38886130df61c3430d868f091a0d5c1f1854d0822148c292879f064605c249cc5830b0e1c5c30b864f0e22184c37d870d0c361a3c49c8277056d24e624681cb0ed61cdc041816d0f5e0d6c1f185550a9a104410582370f3e06e432f85ff0c4619640288197126f02d40b180f0926b0594312c62500d924ce25c8487125d24c61368580925f024c048805700aa14c443a851d0ac524b6108820b067d24ae13782b49253057c194833c857302d4146427b85f60cea0b8c76b0e6e020c15982b902e209ec0698844924f09c417d828a90eb024c04885f710e9249619182b29247188c02848538bfe214a490c30f0b7d210624788410dc5247e44c8490923b174c2e884550a25246e05480ea923307040f543ab875a0eac24d49178a6a070c255491186e2244248ac36f08a212a420685350a6603a40404451802e0dbc25484ad0a6a0722227c451089d244e208840891cf033c47346bb8dfe1aea488c5330951243e26e849a921b0da4257490b844e018a484c2e10b35241e209859c920b126c2e383f492070a3c480c68711eb1844472c70f0b1d18e647a88e50ec1183e036860f0c7123fe1f1847891fb09fc2c048f5881e23d247dc26303b523e61f1845908f123de16a859c91eb033c00f801d08120da43a688f502ce03da47ac023003a193430a86bb06ed23ce286806291e31c640eb866f8c3219ba334c7130cd123be41f85be8a271444289483f907e1a22476c1c1095523ae467866691d311a42a185ea91cb059c47248e783822272472c01f003a03dc471c64f0c2e238638b858e91bf093c04048dd88f6236e30986d691b3184434f833a91af12dc2cb48d585aa166a469c69f11a31c8c34348cf8e461b82289c51300c5233638b88cb8dba193a464c6130e21194e38d8652918f1c4438986a0918b184c38885889187160c2c548c186460cea45fc36500c522f613e82d5059122ee18085be8cd7185433548b98a2e018a45bc5310bd922d62df88b38e1e22c63918720915f12cc25448ad881e1672455c40f0b3522a6259859c914f16c421a48a584ee0aca444c8890cd5228e232840c91431a3c30d870d0b1d227e29084aa913b09f416882ca91370b7c2ce48998c621a2a44bc5ad0ba12256249885b0b19224e38888918e261bea447c4630819223621f85be91171aec444c6ff0e29221e14282830031198e38586628d2f186c34b488584e2220e010801f051d220635e866c90ff103c43ec4b30b2d1af630b86bc90f71aec30a88798e2a163a43bc6330d6b1c2c35a48758a62159a439c58d10b32164343487184fa0b5416546758cae1bcc33a486f84e20c14145486d826e115c1d383b309b121ae06283f690bf0e9c42f4869881e101a433c49f093a0ec4287806290c30f3443048658a8a0f3404048638a56136a373c72d0dcd2186129808090bf0ea42e7485d8a6e17dc2f5485b8dc22166391870e908b21140024857851621560c384a08dcb1c5424786318c2a1b92227c44f00c51896318860380a2180c31248538bfa0012428c00500a217f438d8622909f1cb4347484d8a12141c031484b8716119c218484989de211e18785bc908b01b4300871d0c61210e318806c908316ec41fc6130e4920f61a684d2907703842044839838212b241bc1a105020a7400c836307f1) (ReplayFast.packedGroup 6 0x35e01880d6837300cc0dc41b7806606da0ddc03303750dae01a836a86bb008c1ae485d8b5a2172425c5b71095010e00e8042945b16cc2c043ad81260eb24b6c5f712d9246625d8918923700e448d4047806e011a1f2c09307c9033601380cc84d302441344045806e0112430c03d10c103ae01c80ea839300ec0e4426b812209aa0b4c08f02d10d9e0158366835f00a40d741ad805206b20d5c029035527661d289d8945712fc2ce4a298af209e40cb8490944f0e2c2184a2587161362511c371095d1bae37f86ea944306c41b484ac943f0a2c344c7130d111ba639186e88a0314042818062943b04842df462f8c5e01b21afc37906f60d0c1af4a1b888a0c5c2df4a19848208fc159462b80a21b443154a1789c216f237ec6fd0dfe1b624e5c9cb056d18063008004942b10fc4c946af8e161aba509c23504660aca508c0af0519283e1b484a8941b168c21f85ba941714842f94a0988c617ca503c8b10df128162d984d4940713742aa48f38a1e23ca500c5b709a927fe0e082c693fb071416749fb80be017428c49f98896174c21a8431045604a442f806293ef055c0ad886893eb059c07849f38ad215d44f8c58b10b20a2a4f7c45508a6018a4f6c05f00c20c724f5c5f90b2d0eb61d683e493d309dc49247078e0e15f24f3c19b0939237e01d88de93cb009c01583f893c7103c1fb49e182ae10324efc015136b005c4da49dd825210da4edc49111d6075a317c71b0c5d27661a6839093af009c099851293ab009c01583fa93a709c414549d18bea26b22d0c5a109ce16ea4a2c4dd1267098c2aa46e38e761dbc4a2464b8e261b8a30ac7130c9517162e289c71265171630a85c50c2201c4037805300e6015c20389d50b6a274c0548117050e10e400b83910a7627424e9c9d30b8927562e289c70f861844203861500de1dbc4c3891b13a716d42c049d1866617ca4e7c16704c60cf246cc271051918564e387c30b8a1844029873b081e21a4202861501ce16d446c80cd07f20d2c4e6c8870b0123662e285b513651c8646c87208d731c4c35c49c989721e8a4e3c9c70f7e18444dd89c89397033c20649c98f8e163c38787230e4210ec4c649c78b8a10ec22587c7138e1eec41b8992938f17142db844b0a8e161430885fb0e2127160378053138702ac08b49c191160dd2443c73b0ede221a4dfc06f00a60a1408b49bd802a0dbc075840c936709f42c049af8a4215324c8c73b0ede25142c045fd84ee17f2388c53b0bd51a1e190833c8b8b26bc30887110b8a1edc4d987c30b5a0244046873b0ede015c202840706de0d9c1fc858f015e028438780190e461604343826d03020a0c13f817d01f21e9c0f28991051d26ee2fb8531135926d61438580936726bc2e287110c2226cc4d68531135a166c2d685ef0f7e148419085ad0f6e015402b853b0f5e1eec28c83e309be174417c89b50a9a26e64d586a2936f033c43449b586760ce40b382630f3e0b8c3d149b38bea26ba4d8c0930122137427385630a561eea4d7c05300ae115a4d1c1bd095523764c688379166163a2e2c05300ae171422b461b896612aa2e2c7af106e1f0c4d785c513461c44308843b0be6101c46e879f01c2186a4d7c9a30c2226b241bc4b3106d26b62d685ea93571bfc37e483793461c4402a873b0ede16742cb85c50b8e12ac24e858103be060441b81aa93471c444d187c30bea21f24d1c5310f7e14844d184dd0f5e26a61f189a78a9a269630986fa93471c4430889a30936128c20249a38e2216b4308873b0ede0d8c2c08405080e128c054849d02fa00624d0c1a7133f12d424f499d89be257a319c63300d9266e258849a932b02bc06780fc8e23014c02b845708221c44499495d8a162572388c79f087626543df858f0e221c4c36b87af13330f8c4cbc16708f526562d686110bee24c629885ea91bb17dc2c787bf0e220f8c0b388dc8db7059c4c084748d1f1b7436d461b8f56160c19086110b121c3430d868f080e033c49882b49327168427085ba9323064c3d14987811e02341708415130d263e2d28920931b169445d498b8f7614b42b240f980de1dbc07c80a101d5262620889878192041a4adc4750b7e236e45886d48c2b023c04680e105b60412308c43b00ae014c23184570c22236c4ad87ab0f7e116430a87c30f5e26164bb89818dae184e30987110b1d18562fa840f0b360b6430a87a292b7160c4ad87c291b718443df805300ae118c22b84590876256c3e188db0f5d256e2fa840f0b2e18544a448f584de0a2a30ac5f5081e165c3df845909661ebc1f187b704c623d437e86150db211c247ac5550aa6137426f852111e9185e30b86da91eb25c43dd48758cd21b5a308c05300ae118c22b8093012217dc308895a8dc30384489461180a6015c23184570bee25b43dd84590876137428587b708fa26043e188f510ea12e43d1858f0e1e1c4430886130dc21b5c248848f08ea064c1a981670f4e0fe4064879e93070b9c06482ea9303014c02b846308ae25fe2fb840f11ad25f61a983f892f7104c4844979896e159a43bc87700d9236e4bb88db0b0d25de1f184708d271c4c34946178c9e185c380497582ce162c23a88db91b61c424b9c26303b125c62d9807100aa25be26a8201030616024b6c093012214b427f856492d7098c2a749198122023416c891892d3)) (q (ReplayFast.packedGroup 6 0x109234dc69b0e552c7e087810b016d2c7612e8338963708ac18e4b1986960d9a4cec19313392c5e4d5854c962b00bc01987890326075a573c08b15cd22e628a88b891832a740c987b489eb16bc4604309888a0c242df4307860e13d42de4b13842616f2588c43b12d12c3e0b3833c961b0d34585c3a506cd2b2e56583fa9613236c23d4b07955a263a582c4b30939188631086269607059c05b4b018c321b7a57fc3db07c2057c192862495fb0f841cf854c95f70dac1bc4af9815e0fea57bc09701a92bd620883f695e7112c1fb4ac78b5e2b1a578c83f131d2bbe4c78aed907e0a32575c4b70b392ba625b88ac95cf02242a94ae5887e263a571c08b14712ade0578ab695c3104c0824adf87c6154a56ec2fb14b12b6e31e80b695b319c40fb4ad78962142c24e4ad5905a11f44134ad385f625621efc3df09c61532568c15501592b3e23c839908e92b361be84d29597049c05180cc95931a6434f4a7d80820de453e837a949300d40178a490f012b1e28285d4958b0da41bc87ac95870bec17942b984e20c0c15c4ac183de2802104c3070b7a08241784abf819e101a55ec30112b12aee3d3800d0022003c3684ab9931e2ade21d89e2956b00440068ab3801e1b22558c00f0dfd2abe52580b6955b1ca4347847494cf110c5334639803e007431c80f295570dec3d64aa986c60fd2553c47d0fed2a962d885d30ba2145c2274aa3890211fc3004aa182fe080254fc1c506e22a3a54ec0850112076a1a3c3470d812a6e17c810905e52a6602980550b8a0c742e94675822219d40fb4a97928e1b7212dc54f0a9a096c51c4a9591a60a32549c1fd14012a4617d815f06752a3e008800d00752a3627e8a88951701041bd4a89896212724fcc36f095d21ce0c9887313a527760c98494918321342e8485f8b62112c2e985cf045627544fc885f0a0a14540318129026610dc1fd83c713b1217e2d8844b0ba6173c11589d513f22774099806310be10dc05188c093bb08ac22589d50b620fec1d8836700c60d344ee4a878a5612a2542c6890e592a0e259849e936f11644db4a8187d2181253fc6330c8a035a53ec34306d529ee207859694f3098c2a94a7782ce03d253ac70f14e723443964a71882229be07084068907120c1f386c094db0bec1464a6b88220fd2534c43d14cf0f742384a6593a6061c24e4a63893e126c11481aa87570eac1f24a6181c20b2252fc2630e25297641583e31021296e1a98187093d2966131833894af042c5284a5586c60d42529c3c107c9294605b86098c1218fa10bc19105fa097c0f88216949f105416d859a949b043c4284a4b8c7a189a524c3e306f11ece3d98011001a003c3634a4788fa14ec40d421789d6085a522c85f06a20ec41d785ce948713742e7472d85f61cb226bc1fb09ad29061fc834b081128fe21f881e947b11a4235801094770c8c180833894730f841ed8624946f20142738802830b09341288184946b070c2574a3389b6087c1004a31807a00e42044a29887e206a460c155022d1e6e37986cb0f2f11f424747878f0e20ac27388248f270f8c02083788f1f00a401382a68f1715642ad84d2835b0a94155827f0359011e04680468f0f138427788228f07001c00482868eff10fc40c477b802e060c1c784da8eef0fe409a83f48ee70a042c0476f81ce0b223a9c43f0d8d0d861a683610ea51db6014802705551d9e01e803b095d1d4e269821f0a3d1c2e0bd870a8e77059c4604733832621ba397c2a7054a089c0d6472d84e21c8e0c9828a8e3b0c8c19c471b871a0d4210fc4d3043e136a389c167067d1c2e10d81aa8dfb11dc37e85548e1309bc51440198ebe0062383c74b0e0d1c163b387048dff1d8c37f46f38eb61bca36ec74f0db91b463a386d08d9b1cfc36646cb8eae1b2a364c7430d911b1e3a986c681031cec04046c58e761b12361c7390d8500de0128036805b1cc4016469d80361a72023c025008d0116012804480870214017804281031ccc040401180220202007c00f01010036006808080331e4c00c47078efe0062382c79b00311bfe3cb80188de71e3c00c46dd8f060062368c77b00311b363b980188d971e2c00c46c98eee0062363c78700311b163b780188d871db400c407780ee006203ac075003100f601e8018807700ec00c4037806e0062016c02d00311a76397801880f301e400c403980720062028c69d00a1001634e800480db1b44036460b8da2182a314c6f30c511836379860c8c131bcc30446818de61a02302c70b0c091976385865c8c8b1c2c322463d8e1618f2310c70b0c41196e38e865a87d71c6c1f546718e3619c232fc71b0cbd190638d86408afb1c4c2be46c18e461c1a31ac7230c691aae39186cc8d331c8c34c46798e5a19e2354c72d0d951a6e354869a8ca31aa4328462d8dba18b21a4c6dd06910e8e37f83a2842f1bfc10b457d8e1215f233cc7050af90fae36383ea8c6f1b241f543a38d860e8a31ac6c1074518b636283a286931aac1a442178cf2085a036c63700d918a631a806c80a318b402846278c4e0142306c62900a1001630680048c17182c00246098c120012302c60500092456008891488a3004422849bd802226f24fec28313f928be2d9871090cb00f443240d580620352132c08904c902de00f80b68173007c05c41978042065a0ccc0210331) (q (ReplayFast.packedGroup 6 0x16438289e513aa0ffc21d874f08f60f8c3af8b8d8b5a17dc2f740598e1e22c4004800700161b4402c86c70ea62e3202cc30f00561d5c0058009000e1c3c45886070de616dc02c8007131a045c21d846308692d8e2088b628f1f02043c74b2f8036009401484bb165d2e4e0e082ca9507129c20640ef858a1032015c0ef0ec600ac0148a8296eb0ce45b4c5bd133f22c434f474b8b1e1c6430c8a588e8726ac4a340ef805200ac24f84a109ba1d3c0058009000e12c400c80ef0d921cee2c787151356250a39cc009000e002c040802700520be415482fb0da1162e17c832112b103ee11e80fa82ef05dc0b6828a81f708cc19c40ef805600a44cf401b80361d5c5c9875f005600a45b8401b8016002400386dd16d21d2c0058009000e2d5437f85830b161c6430c8b9506721c3c4678b9301de03ec119873900360d6c24a816d039a06e413286630cfd1ce60058009000e2d5437f8b9501f606c45b4874b0b06162c38c86190672095c5c9875f004a00a412f89310e8503be5b4874b001600240038b550dfe160c2c587190c322e5419c820f06761c3442787150d761cec3a38081004e00a407d801b06b60e6c1bd81cf0e860a9c16e82770d9a03bc15a401b801600240038b550dfe2e5407d8b690e96160c2c587190c320cec00d833881f71d2c0058009000e2d5437f85830b161c344278b691149006e39c801b02ca180c33e8081004e00a439d8747054e2e4c5aa89e5046609940e582eb01f6020401380290e761d1c1538b9316aa1ce400d86030cfa09940e58b7505d52e5639d87470102009c01482f90551016e040805b00b2009c014831f05512e4e0058009000e2d5437f8b690e761d1c040802700520a9c154858f05f21c6430c83390676098c0b3874305ba1cfa5c8c5ad0b012b7e1318ade86170c2c1458b7984160ce2027c04f061a0a3419f812116f209925bac059004e0094208814f81fe053c203473b8e762dd25c7c4b909552e362d189208c4318840214b8b8d3e22c44904b738c3209ea4bac5af0b0109ee191827a8e77002c004800716aa1bfc3a58583051203b4174826f004a00a40b3858d0e1a1c6442786190e761c145b482b3067a06c412b81e50d92098c3af89d5087625d422c89ba8e77002c004800716aa1bfc3a585830b1a1c6430c830f0e752da6191874a96a72bb42de4aff839212ba54bc0d305690e661ad839906e924c625c81e68e6312ec2ce454b8b1219e43864081801600240038081003200ac01489310e2a26ac5a9854b0eae128426e89470e9d152e0058009000e24c45a987151356020400c8a970012001c0058b690e0e09f436889310e1e234449381950e62020400c87170d1e152c5b947318012001c0058b690e0e09f436882fb16a624c438c86190e2a26ac04080190e721cc400d833f0aa60ce40b28afe96a714844ea843b12621c6430c8007001600245b4870704fa1b445aa86ff0afe0bec5a986cd12b21b6c5c4c321170d2d4e003800b00122da438389d5087624c438b868f010200642bf80e116a61d3c15d8977170f11642f94a91864e2a425a9c57f00b2009c0128b5301fa053c2f94b53800e002c0048b690e0e0164013802506620b045a94b85867a047419c4b6980160024003808100322da41f186dc9707059417f833a96d3002c004800716aa1bfc2c18b690e2e1a3c5b94b8185fa0ce25b9c02b004e27941fd843b08f6059c5b94b7f8e2e1a3c38a89ab0aa60cd423d4b7d906e16ea5bdc0e101f92de61f1847a96ef16942dd478392ee1b72149c19506160a2a040c9310e1e22c404080070012002c2fb8705118a2632040c00b0012001c5aa86ff0afe020429882930b061c1c15d85ec85272da40058009000e1c3c45882930e0a14c42bf85eb0016002400384630ea62632149c0810a6215fc2f682bb0bd611640058009000e2d5437f87830526174c21d897516eb27945b9c4110e7d2dc6258849e96db058c23d493180160024003876d96aa163c37f40818eda2db449880810afe2dbe29b84690bd52db62bf88b696d71c542c64b69801600240038b550b121bfa5b3c19312c10206040832f0f0524c619887829203240414648c5887627523b6cb67001600240038b550dfe09f43a585830eda0be402c8027004a24c40a788c50e7e03f41ff8b62918b002c004800716aa1bfc0b3833b118a1a82498c57f12612d9e2bf83210bda17bc29c853708d602025b2c6bd0d492d8e02c8027004a040a5b0c47f0902214a5afc1e903da090c1354b5d88262d6e171859a96b32d1c364414b84c61c72081c1070206052c0b44b57878e10da5aac40f13c92c06580833a829f053c0b44b5382d203f25a8c19512bd2d3e06482a4969b0c6418d8062921717442e7849d026e242a5a5c54d112616225a4c1a709392d1e187819316812d164b58b43919e1be20b0c31302c20cfa5a0c64b0d12124459fc57905152cf618a84f90b792cee24082730d812ce616a82c6966b00d43018b34966f11a42a185f2966b0ef4599c14910852cc615a823d056d2cbe0e082d903d12cb60588275051922fe1fb83f9026e22fa519c57f14652cae007801100712c9e593886e965314ac255499b86ca266a555c08b010a2aaa593c18715112c9605080cc90b3163442c828c964705bc10381f682e705cc0cc4b2189de1552354c71f0d52) (ReplayFast.packedGroup 6 0x1b63d7806d008206c42e281670b1e1c3c38b871911a2232c30c80f5019e0524167832106760cf417c830104c61f1c3df85ad0bee174a0a4c07100de01cc13e872d157501b6156876b00e201bc39b807300da09f44438abb06820bec2c7870f0e32234430c8b2d02ee03ec49d81b680db01cc038806f0f462ef455d87af055a06c43b580830e6e059c2c7870f0e2a1c5c38c88cf11a226ac35d88cb0d1e18645df82cf019e03c407a893701622b4c11e81bb0cc2199432f8663154619ec1b9814900da0bec49383bf077a0ee419f892d06ea099457e860286e7020c39b8479159e0dcc313819509252efe1908ad2977b06c444e82d1019e0b1c190858f02ce1c5c38c88cb0c3203c419d80af05f20a924b0c47d09be25825ddc04102ce098c1f184790dae1b6433486b91356076c545848d0c9d083e1078215067d0e6e1d0839b08f5048e0918602967309f459c4bb989e6248a5d6c06f00a62eb4038805504012ede27f85ce9137103c44d4bb58822101a07cc5c500ae2a3c20789e306ce0d2c20480f90e612ece057828d176303243d34baf861e09bc146436186c60d825d6c013022d2eae25a87a2918b0974462497981260244298897891f7010447d490f86a6243a4c8c38d13212ea641b85bc974f16945d2c3010b792e8e1dc83bf0a992e861c68430907312d441c4b9f895e12a40f184c2973b083c19c4b9b89ba15242ea82f906712876273849093e713bc3df431791a222c418b829113e62872420c4ef10812e5606283fa9317024c04884dd09ce262a485c90b0ba52d5e27087ba96ab0c3c5a94851831a21425a6c0c907ed2cce0de81e6965f124c2bc828e9657064c48f872c804f16cc0134b1789be132a585c83d16152bc619182770e3a2b241784a9f854e0a8c0998a9e954b09fc15382a3093a127c09983b1153f08ac03146f58c1e1bd2232c465022b045421a4a8f881e0fd21d9c3b3026e018a540c3e715010c6e2d786110636174a533c4b9146706fc2554a3189ee17fa4f8ca6708e211d41eb811d0c4927be3d5800f001a00443834925924a202a28fc28104fe162c13e8a3307520d341a784a9095e07244d084b90a3d26be140827f0b5e134c26a858b070a1d1c03880068ddb008c010849489f7014437684fa92d3122459f485b8b12216c49c496396ae10d2366c79f001e004400686cc923b09bc159490b80aa014c18e48f38b8a059c2c787190c3225a419d48c584c218923a7c1950e9d001e0038b4c917f001c59548b9800e22e227ac00709e9219e003890a909b001c45f478f800e2a923c1c007153d1d9e0038a8e80ef001c03b4075800e01d201cc007007101e600380788077001c01d403d800e00f23afc00713dd1d5e00388f28a03001c28046ff800e2472289c0070a25113e003844e8da3001c4334063800e018a308c007109917362bf84370c2210e22e1c007007600f4256873f0b861734368857f0dfe10542c8876d0eae174a37fc57f0b9a1d7c2e985c30da2137436287670dfd1d5e1fd81330ead1db61d883668ecf14444eb836707f51bfe00386dd0dfe00ec01e801907c612bc2c78521162e1c523afc0070dfe1b4426e803b007a156c2c780190e2a26ac36e83e3135e12ba2e1c5c30e721bfa2e1c6d10a16170c00c4757853603322e6c6dd000e1b4436285c70afe173448e80190876001c01c803d081a1ce422c89850dfd1b460038039007a1b4400c875708761ce437f858f0e2e1a3c20684590f051ce600387388eaf15fc2e785f50da2006437f85c38b1e1c5c34785c2874b0e941c74747843a080239fc00714611ce62078a308da3255c003843b007200f44bf840d12261bfc22c86db0d99170e0038039007a103448984590d9a258c36e458b800e1d9a10dc21b040102062c1826f13e1016e1dc8b3280b3001c01d803d005714ec25740298a4212ba012c30f0b85006e0c8818b10a1002e0c68273051d0026578886e800f001c005800900561d5c00d8059004a1cfc16986d105ae1b240c982db0dfe163c38788d1124d00960b38024804f14ec2f6402580b2006c01287470e72002c004800705aa1bfc16886c90b1e1c6430c833f04c61d7c02d85ad004a1d1c040802700520aa40058009000e016400d82d50dfe163c38c86190a62162c3b1c5f70bd9016e012805b0e8d1d6e2de857109211d3e59e831513e50096003800b00120094464876c804b0094003800b001203b43b18705010225d2012c2fb00561d5c3ad86a1000e002c00480ed0512016401280190f1e1bfc176858f0e1e1c5c46788cb1272006c0e086d70d4202040b3895906420b3c06780f50e9e0dcc462847a8f1f002c0048007165e297c364402596aa1a84076828900360164012802905da070425c81e704ae1c4a3b1c28900b22e543b1872517311d8e02c8289172a2324015875700160024003858f0f1e1d8a5ccc5a5108d2e5601587570036002c004800709de139c3af86f30a562e545cbc4b911d92e565aa82ec84bf097c0c881d496c703a41674b5986ae11fc249478f965e2d621ffc15f0c4901665aa800b000e002437f8b630d9a0164004800700161e3c368801b01020ffc16440598016001c0048b630d9a1e3c36883ff00b127964ac89d58c261a821ffc3210b1e1c6430c8ad280b3006c003800b00121e3c5b180e90d9a059c2c787170d1e)))) (q (q (ReplayFast.packedGroup 6 0x1bc03980ed05a60b5c2c78abb14ea1e8a076c04f0f3e1f0c06985830f560384047808d020a28b44a940d381a61eac07c804f0f3e023c0468b7b01da1f0c039807100de06b455d85890e1e23442d680af0b0209b453641ad81a61eac07681718b5a26ca069c32302e21e8c3e180f90b121c34427870f11a2013c3cf808f011a01c4037807301a62aec1378193056a265414740d381a603b43e185890e3218642fb87bf02e21e8c131833905f203e4243804f0f3e015406481ac82e31f0c07c85890e1a213c38788d1009e1e7c048808f011a0c8c13b82b3056a06c406781e501fa061c4938bb081f31f0c06980ed0b121c6430c870d109e1c3c46885f70f7e16b42e2804f0f3e01c4037807301f21eac13b832305660ad40b887a305ba2aec49382fb04f6063414680fb02ca025c02780b70c76197c0dc41718f561c6430c871513561dac04187370296098c0da82f905fa0bfc49485d51472251207cc04f0f3e01c4037807305a60b5c55d872d0f4503b606980ed0a8e17ea076c0f90f7e1f1c069804f0f3e03b427387bb0b6605c43c585590ab6121c1058b0b0375082e46e87c2837710ec0b1c0c907f503e63df87c702e203b4038806f00e62aec18780f90326272207cc7c30b1e1c3c46884f709f2013c0418737062e0a2c148860d04ea18fc05b40ed8f86058c0b887c3009e1e7c2b485830f5612e43d180ed0b1e1e9c387827d05a622c407c41718f86121c0b885830f5624bc54385b306de27320b8c9b10f86058e091858881a71f0c06987c70b1e0344091c70f11622e9a07cc04f0f3e16f417c8b4e81db0c3c0c98b470e4a1d6c42386310ad22daa069c7af0f86034c3df85ad0b8a0f8c2e784dd01da1e8c4d2893281db03b42d68a9881db013c3cf808f011a0b744c440d38122024c298856509ba25b43dd847d0b8a163c38788cf091e12441a9817107e90346277898b0f7d01b619d833f046a0992027c7af009e121c03687bf01a21f0c06987a3123203e2069c16707c6020c39b804104c62eec0ec866d0cd619a446586bd0d461bec07b8a8b06f21c4c58785550aa6047c1ad821504822cd2068c0d10b5a01b43df83e302ce163c38b868f08f2116406984dd09be1eec29d85f3064223ca069c06d0f7e0f8c0b3858f0e2e1a3c23c84590e1a213c38a89ab01a216b4027854d0a4217cc19080d30f56160c45240d380da1efc1f181670b1e1c5c347847908b203442d687151356153429085f30642155412e89330f4611ec38c86190d76121c02a8057038212bc1b488f30732048c28c40d180da1efc2c283e300e201bc03987c709de17ec0b3858f0e2a1c5c4d5868f0a9a11ec23c8521087e11643d985b50bd501b602780ed090e024c048808d00e20154298806d0f86034c2fb87c702ce163c387870d0e32233c458884f0c32058c3d184b90ac624bc47689b10f56160c0bb80d1030e07b4174851f145903463b580830e6e12542488b590eb60d6c2bc848106260adc49180d110a505de188892d0eb5058e069806d0f86163c38b88cb0e2a19ac38788b102ce17dc3e3804f0082097c07a80f703ae025c0c9898d01061cdc22184450c1a18fc05c40d380da1f0c298804f090e024c048807100ae159c2b284b90f4601040b184af0d4e05dc3d581c90b06005c0c0858d06ce1c5433580d303ad05de04880930a62159c25c87a30aca13740bb8491091e064c1a987a704fa034a0bbc091012614c42b284dd00da1f0c2b8856b08fa16343dd870f12da22c45d287c682c7010426e804f06d2058c3d5817706ee1adc35d88cf0e2a123c2b5858c82ef13741a981770ad60dbc44389db01a7171406983f482ef121c02a80570b1a1c5433581d703261e9c13e8581145a16b428e416386d2010402785c50b06163438a866b0d76075c1bb819306a61e9c1b783f50dc6034e516817080db17e44bc404f80da1eac3d781b102ee12bc2558369009e12e425b87a30f8606cc0da80410b06163438a87170d76232c1bc837707ae0d5c53b876b01061cdc06980d11089013e0d88177095e0da4255806d0f561ebc24380830e6e1efc1f181bb0d421b5c37d83730f86130c2c1858f03961c3c38a88cf11a21aec1ba835b077a1eec26f896116961554294820b047e06e4330865f0cb6180c33d8709032e058c02743bd8f7e06c40bb84af0b8a01cc02b85b3077a137427784d309aa1f1c1a7838f08c62eb44534529890205b424843bd8f5e01b43d587bf07c606ec36b86fb06e61f0c0d88177095e0da42c787150d76160c5a5823f0d420dd41ad812287731bd429441238aaa16cc26280830e6e059c130847908f611645d185f30a520c84377812306750dce3df81bb0df61ebc0d88177095e0da425584bb0f460dcc1dc84dd12e10ee60d8894b09550dce3df83e300820de435b88cf0f7611f426f8555039a12420ddc7af07c606c40bb84af06d212ac35c88c906f2163c02089490f8505de03687af090e171429085310a761efc3dd83e309be153437d88c902ee163c3d180f90f8506de4aa87c682ef0f8c35c88c91516163c1a98a8f0f8501b63d785c500da1f0c48c87a302ce01040bb85210a6214ec3df83e304c6154c37d86150cd203dc0ed80af02e20fda0bbc7af00da1f0c48c87a3008206c425784ab06d212dc3df83e317760de422c86b913a21bec3e384ef1265) (q (ReplayFast.packedGroup 6 0x80626c84d3049a08022bac5ab10390c6e027831b0b9d15661e2834f071d147e25d84aa8a3b039c167418583360612286c5450be5029e0a880a689ef13843fb44bd896212aa080c0bf01b6040224ac65f0cb1120e198832f157506b618882610671046638c86190e1a213c3878699116216941808277131a2e9c0d688a505e60bc41d0811909c2248c07d817515b10ef60f7822c873311f42a5437381ca01d218bc09310c50c4e0e384aa861309dc3f74307874e0e42161c15706650ade21c84310256045a053c0a7022d0a7602785ef047e17aa148c7ef0f96097e1918abc84b7013c00688be8483013c0078011001a1c1211fc15710c108f61288057809e015a10dc57f0ef508362758b5084170a143b7401b8042006a104c5a50411076e23e8b16839f169418441b78a1a266a0d6c5a5060d05262d3848281a714d4533405b8116016a049c249154102460c18746810705ec10d4071809e0034008800f0b1501be02788de80af003c3b3404f809e1eba029c1ab0941013e02981b7009e1edc049809100ae12c42b140578a62014a02ac43f1319014e02b80530f7616cc03880550a7625ba029c0570f7e01bc3e385ad00a617142ea40538f7e015c03787c702921f0c06984e309ca16b41f182f90ed6020c39b858f0e2a1c644d5861900a61e8c1318a79067e1494291815f1269014e02787b7096a014c24e41498b5a171449e40d38f7e01bc3e385ad00ae17142ea83e3009e1edc2c7871500a626ac24e89331755015e3df83e301a60d4c02787b7092e015c3e1858f0e2a052435d8521039d015e02a8057035a146c2fa804f0f6e034c24b8a7a80df138403741cf941e0dd20a4c4dd036e26a43df40d3809e1edc0a4849b036e1efc06987c307c6015402b81ad0a36137424f85c50b1e1c544d5854d0a4212a4255836f02f216b43628581014a0fea0d6c04f0f6e137428281ac8293013c3db814909621efa0ddc27d01c20b4c16541b7809e1edc26e850b0359052602787b7029212cc3e141498c2605220d6c06f0f8d05260a481ad09ba171402787b7036e1754250805380aa014c2c08299063906de1f181490dae16142a385c50f8e17ec27087bb036e11e40b38a6b0f3d06de22c8a2e835b16b42d98b570f8d052637d83e30aaa013c3db82631755051641b8846820b16945aa40f98602052a066c2e1120d023606482dd054d01be037804f0f6e023400a83631342034c3e18053138e0fd41fd84110199034e2e28a8e811b01bc04686c5009e1edc25a85c501a603e43e140d381a629ec4f185d9014a160207cc06f01f207043d58123118503e604686c50f5e013c3db84b50b72015402b84ab095a14ec29883690f7e146c1f1849b0b8a0d4c07c87c31382163a07cc0d30bba29ea046c04f0f6e12d4048808d03362cca069c9e3014221a2047c41505c61672039c211041a0752037c08f0f86013c3db85b900aa015c06985a500de01cc4438283137e09f41b185cd0356298c1c684a10962146a039c7c30b0216d4037c07100de01cc3d9843f16f9034e04787c30f56160c2c4870f11622ddc04787c30f56160c07c85a501a503e629085310f7e25445a540d380e2013c3db806f00e610fc3d985b50b0203b4136808f0f861e8c3d585830b121c3442787150d7626ac25584af09620da43df87af01a60f8c3278379039e0adc0a282b281db06040e440d3811e1f0c3d187ab0b06162438788b10b7a01bc0388073087e1ecc2da858104da1114386884f0e2a26ac3b580830e6e0c1c12d8a190f46023c3e187ab0b06162438a89ab010611143b5873704b6110c301806f00e201cc21f87b30b6a160421d88430a461eec4e28305086e26443d3408f881e023a068c1b1113d023e02787b709661ebc3d1808f0f3e0104041873713d61efc1f1816704c624cc37d87010e0619a435c868f0c3207640ed8a8b06f211ec23c833f067a058411e8211073a2cd2047c04f0f6e105404787bf097a27aa047c07300e201bc4c38abb082a1ebc2e283e3061e24cc37d86f90d1222c4423857517660fda027c07100de01cc027879f01a6034404785f50f8e261c55d80f90e4a03b406981ad009e1e7c171873081f301cc038806f009e1e7c0698987157603e404740ed968e1e8a047c07300e201bc0768abb011e1f1c06880d30b8a013c3cf81ad149e166c3d583f705c609bc057830f0f462d4c5d981930ae2247a076c0d3009e25ec3cf408f811e2e42068c5c509ba03b406881b681db034c2fa85f913e61f1a047c0d30b8a15fc0a4808f053603b426e85d50f8e13bc06885f90f7d03b60768149011e0a7408287a30f56034c027879f035a24242fa85f90f8e1efc1808ba7133e052a0d6c04f0f3e104c069408f809e1e7c069814905c2023c0468413020d05262bf814901a617142fa890a8293034c3e381ad0bf21efc2778148835b1f1c068814980e601c4037814915750416069804f0f3e0244046810482930c3c13680d3009e1e7c048808d174e1c94344872d05161e8c0c3810585c6253a076c0d3009e1e7c2438091011a01c4037805500e60b6c13e8283157606bc07682c303ca1e8c0a486890e4a293c06980f98bea17e43e387bf0b4a2122076c0d3009e1e7c047808d15c1034e027879f0f86034c2c187ab01c203b4443836f122503b6027879f0f86034c2c187ab00e2) (ReplayFast.packedGroup 6 0xa3421d8af880e72304039881915ca20a2039c56f110615ac0c9828b03ae124c2488073073e0a3c35786ef0e661f6a377c04106b9120e241846b08d21bbc2f085dd12df01c445cc46b08d222e40e3896f0506252c257496f838e0b3c4a28403146922e6142800d038e1472377c48308d211ac45c80e7050a003419786ee9173120c234846b117217b419780709173120c231846908d6116429085450a621e9c11c80190b1e1c5438b89ab0d1e1b744bb83e308761d4c2a68a430481120e4b788b90bd614c4241496f8026247c4b7832f0662198a4b7c91f050a17cc253851c917322e42f988bf13fa252c20648b9865e0cc42ef82390cc601c403c88b90d930b14257448391d217bc4b78321065e0cc42418239001a1b2400c89d515b925c61828b990d360bca428c28300e91d8e2d685390ec51d3e0b3830f109201b215cc3050ad6163c38788cf11622344518874f057221bc596885092df0cbc198801092ab10ec1fa495185ae2542363c1c10b0a1b1c49e89550472253c197854513fa12bc201850d0be225b62d685fa92ab0704363893d128a0cbc33184af065e198c45f88cd8bd21032363c1c1050a0a0c4a584af0a8a0a0c14281c1095e150c45f888f092a103420486c700ea116420886cd0b86233412041238246163a4a9c93d128a0cbc2f28663095d22e645c801092a30cc406e82cc929f14c45c7494b86de00f245fc0e9117d252648f84690019251649e82cf0a3a22fc4fc8038927b0cc45b1493b94ea163a49bc4b5095924d63478478848b09142b2491f81ce103229ec53f0a7a096a48cc58f0e2e232c53b417b8ace157c112826881b309f40bd833101d20b3c06c8919123d24be32e8626923f0cc42358585118617ec2f8491984fa0cc407482cf08d616b42f988c388d603a454140d982f60cc42358b8d04fa03a416482d101b21fb4298831f11661f8a200c7570ac503660bd833108d62e3406c891f08021f6c45987d0880305ec198846b171a247c0b388c3080200c4017879901ea0c0448c83b2923f14c418f48c3866211ac5c6827d01d20b3c0d8882113fa14c418085f30b66103440d880d06de12942c788f300ea1c3c0c380c5116202b4154860702521b4440c440182ce05ec198846b171a09f407482cf036204ec2c1840108b622cc3e289fd0b1e1c5438b866b1196103440b836f008201d40ec80f5012a096453f48b3860222ca200c16702f61004198846b171a03a44fe86db0b1e10ec38a86bb081a205c1b4836f00820ddc03a8353172922ce2c788b30765227613e82d113fd198e1b78371001a00f211cc1c5001e150c511417b91860cbc0bd82390bbe178448a423982f6230c197832101b208e444e8663122a1dec2a18531092a003432d800f0d9a07e400c466382f6230c11c889d065e0c8406c85e90bce11a423187a70cc6003400786cd0f6607e40f5801910be1c1248ac40d06e201c2461c27d02f60b3c46181c7121711a402b48cd887e1b6a461c27d02f60b3c3dfc1c70f06103206bc09701ad157617f8ae288030c041d9843f15590c7e2da8a0883f327544e741eb86022af434f88b1076507a60f581e9044209aa0bdc0e7019e036413e8585117e1efc25584af08020dbc1b884030072096c430832f0a1a0b442f885ad121616cc2da85ad0b0a130c2ae825503f205ec46180af05520c7c09b83f68f7f22fc07380cf01b209f415f82c5038e07040e287bf0f062cdc23485ad0b6a16cc2f889150e5e02bc461c91f119a03cc2c7880f102e2034408870f09ce230a466c7d30fb61f443ea84e711a503ce020858f119a03ca48fc7c90fca1f9c3f687e309ce28344fa89198ca21caa48ac4a90b0a242e25885fa91e70104478c8f10b1d23b640b880d1022204c46fc4e111a7163c38788c39162283206cc0e101b122fe2a1854504b5036606c82d304fa0b2c16481c7038a0cc401d806f11730db424a489f8bf617aa24ac7a708190366169827d01b20b2c1648331047301bc197878308d21032103c16d0472081c24a488d830205f40f3488793c62a3c09983b100c512560dc84950331219e19c88d305152196207840490bf1bfc42f88638ba2173c229800690c30cbc0e3850d0afe0b1a42fc511000d0466191811883ff07fc007484d8a8a17b241bc37f0c491f1e10a8b9c842308445bc43b38b4a2232027c04f07651f0e0278aa4800f013c00347bf809e22fa3ddc04f117113d602784f48f6f013c43347af809e21323c7c04f0f1d1eae027885e8f07013c3c1400f809e003a006c04f0019004602780108f4f013c51e475f809e1d7a3abc04f0ead140602785008f47013c4eb479f809e245237fc04f0dfd144e0278512889f013c227478b809e2192368c04f0da1011602780448ef7013c4304063809e018a308c04f0c210a3e145828f0926047c1cf86268edf013c226844900c51dae20883f88ecf03243adc13107ed1d1e23e8a1c8e6f089c0d747238ade1c8a384c04f00222ac237ac5b709a51bbe2f6823d059d162602781a71692127c1d88a9e8233160c08c85888dc708ac11482aa8d8b267c5d346b7822602b2331c04f0bda17ac474815b065e2ad232fc04f0c22135232dc04f00222aca11fc04f059612b411f84aa8c7f281c2a646138872223c21885cd8256029a2e2c0a101d5163612881c880b3013c006801100b1))) (q (ReplayFast.packedGroup 6 0x161421389ef027611ac20680cf01be05440ab87cd073e059c2c785210a761c5438b88051356232c34783df0aa61534078847b08f2098412e84e1024210ec301880b114e210c22d8800884f150c234839f058610321dac1a30555051e2c18073017a201c1f181150b1e1c5438b89ab11961a3c1da835306b6051c4bb847b08b2059c3e6841107ff1014203837101be096a0a3c3e308760ffc327826104ba10ec3be87a90e920fd41fd8411015e1f340b380f108f2051c5d1862f0c1e248c369844108bd0ffe26e84ef09be202c40285ad0a7613542ea809114590ed62c18073017a201c2c787190c321c5c34787150d761c3c467848707c604543d487490b0a15ac247893906ea0dec26e84ef09e213cc4028369101616cc29d802b09520ed426185f303960c84091833b162211ea091c16502ce188208ac58300e602f440385850a8a045409181bf0ffe0f8c1cf84590b1e1c5438b86bb0d1e11c423c843b02ce1f3420883f506a624341ba43bf88222d321cfc5f112da17ca091c58300e602f440387df022a1514131839f0bda009c2d6880510161384091439f8b0601cc05e88070fbe098c2a28115063e16142fd839f100a0efc26e8122877f16b42a284d509a6092425584af0ab2130c1d38ac7145a26bc4f6439f8b0601cc2a281150b5a17cc22c80bd100e1f7c131831f100208bc3be87a90e921ffc1f180d30b1e138c27287150e2e26ac3478a7912ee11e4291844107fd0ae62d985f2822b160c0398545045e02f4403877d0f521d24190824f049604542ed82b90fbe098c3ff84af06d2109c40583e30b1e1c5438b871913561aec3478619126629e41ba833d170a1f1c1cf8b9b02be248c21d862f077e25da213c58300e602f440385690602296434f88b1174e285c2f142b98b0601cc3ff80730b06151408a8321049e176c1fe8803084e02f4403824b045e1df43d4874907c617941ad85a10b1e0bfc17d82fd0e2e248c30687ef0d1e1b3c15c87cd02ce11ec23c844708ba116c31745e58d4e160c03980bd100e15ac24789390bc7137426a88048b43160c039856f06a6163c387871911a2186419d81670f9a0ae43b58a110fdd109e05e85850b7217ea1fec4b509550d260858a4c822b092c12783210a8a12ac08a84ae85730d4c10ac0c90ed504562c180730ffe02f440383e306d2163c38787150e2e1c6445889ab0d761a3c30c837506a6045440184b50fbe098c499833909ba0be41808897101504562c18073017a201c3ff8487042a202c08a8ba6842b26b422c83fd12aa25da091c7ff01a7269432740bd8b0601cc29880d3042a02f4235846908c60ed4037880104921d8c405811511a502f605e858300e626ec405821501a614c415c81c90492048a15cc58300e614c44dd880b042a034c0bf81238246045626e8a05146d02f62c180731376202c10a80d3100614c43be87a90e9215b42b58569097206f421383010b4203942068369017a1ffc3f7858f022a1c3c38b87cd11620ae42de835709ba28dc1a485b3159916864a584a8884f08540df84b91222015a1dac46b121508562c18073042a1fbc0698803129e24ec3ef4215842a14c406980730b0612bc1da880100e6160c4a5827f0b1e1c3c4588b91145a202c51b8a0c876b16d425788fd129505162d68144842b14c405e84ae828b17dc42f40bd850201cc2c1856d0ad2051422c846308060ff4400858f0e1e1aac10a86db084e1f3408480bd0159085621d886a828b01cc2c180d31376202c2c7870f119e22c414080730b06200c2b580c5145a201451b89410b41045606d8bb481a701cc25889110b0614c425587ff0efa1ea43a4856901a61164235846300e201bc400822f0ec6163c405870f0e2e10fc458868f08ea16ec2df815f042a27c2069c073096224442c18531095626ec40580d300de0c7c459880081a701cc2c18531096212a41b784ab0b0a034c38381bd030205e408a87ef0f86127417589830a1e10443d782a8822b01cc2c18531096212ac254836f01a61c1c0bc89bb101615a424e84dd0289034e2c180730a6201ec25884ab002603940e48407022a034c3f74115896226840d382810da20fc435b40d38b0601cc29884b11222034c4f7846b1376202c18084a906de12ac0de87070ad20ed434487250b7e2b9421d88010b6a04521dac58300e614c4258891101a627bc23589bb10160c04254836f095606f438380e5080e15bc2b4828b051a061c05785e30be60ed434f88b1093a137442345e38afe1adc36843b58642256420887cc85db031c09cc5c902710b1614282830b8503664ce84df168902c64cf8adc80e71b1c06c84830afe01cc058828f065e0cc42f2891504720b144a9428f8be222fc16788c30f7d02c623584690bce178c4b7407381b21b1c241857f0b0a176c2ec80b100e6071c43082cf01c20bb20c4c7ed01e71f6c3c988328163036436384830bb61764074857f0592161453882ec80e7036436384830bae17642ed85b50b5a15fc11c80710cc625141da8949081a12a40d8803b019e038403987f311661ff2039c0d90d8e120c2da85ad0b1e1c3c45880730fc62b943f6407381b21b1c241856f0b1e1c3c46888830e2a1aec33588b1119e0d042d985b50b5a01cc25888ed06c60a3c3cc88330fb60f8c53e88f301e61acc0c480b10c010a3e2b78305131e) (q (ReplayFast.packedGroup 6 0x10ca00ec01d024522562a288b888cf01cc44a438b88ce0e2a0aac3f302a9016600780588c27118c309410584e204124b0c07312c1216e039885a90e701cc43949b180e62d9a196c0731255045e08b832c89af16cc26b48878456221a3c1c5af176d197e2d7865e8203104408043a5838e1e0a1a6c34d0749013e115804e935f021c044833e934b141424e499b813207da100c5b10a0a080424e45b78ca60442205c4070b6e13f42c0849d015205f4205466f8cde1c0a126c24d010613624cac7930be5264619187cc930f10d421c83a70722261c4da459985aa16624c5c72b0c32097a4c4c7f509be1fda4c3c01512f210e24c1c83304c61f6c0798b650e2518fe31f85ba8d97003436546f7802a03aa2e6c4310b9a10e2373c6e70ded25e61e4839092e3059c3ea496f8896225a3c9c07d0f2519d619c833b046204f433a444f873a113a4b6c32313dd0ef6138892705f6243c0c382f104ae0ef24b2c2fb0ff1049e09388968d6f169435b452f8a5a13f4297488f8b4a223a051c43507f6054c0514897886a028c1fd452f8c1e135404184a0871716d41c5852f112e212a4b1c5f70a5a26b2297c5010a5d255618085a511621a645d382f109ba2b024a4c5a90cf11b2e00780110d95251619785ec842f085c31349418b6a118c2f5493b81b600e2097c12d025e0a9249cc98d0fb52456249889911e919e61388678921f0bec19c490d8116021c23d490b80f20e42476c0070ba5234e04380890679196e006865a914f001c2ea444f8742123a1c3c1930e8d080610081a9089e2b1a100c2270a0a068400383870401225e095843890ab23444588b9910de137442a47098e121dbc565488f860a09c417847098ede10d237ac00d0e1114be1c5852f0de90e261c4801091170c3c3fd4861808e2182205c03d0815220e5a387248acb15943cb87f68acb1e5c4ee87e687870f0c1e785648e0f0594036445f8386003a216c42d0fd905560aa845f13b201f4051438d83260022009c70707da004c1c684a3063d0b16162858090f3222c54544f789ee1fe2435c15108190bd606383f6847709f416882a282870bd417881430221079602282e903c907de17a82f3047607da383c7070026118c15c4707802616d4383486185ce03f20cbc92f032d2166191880690a3098c3f2472f84ee20222c5c071146a162a050c0a100711506175872e849b134c12684d889af150426b47c7850a2142383c4630e0d1e3e2a281bf095d1c1e2f9869b08611b4e4e185808d370f244ec443783fe28020aac43102aa10da2f4c32310150c26138830882ab05540514461961a0d9c1d78430885b064c3fe438d88c61012092c80509c2201a009c125002610b41c644338b4a0c0434d898e885b10b42f486f4871b04942db860f0026160408b83ed0ede101c0ab80a90da600e208bc5b7002a0e3408b412588c60492129c27f05021cfa092c46106c6049209ac135026e0aa2092c01308661c1c2da81250026112c23084b30bf60ccc12985ea8e0f12c423044338b6a0cbc219463985a61c1a219c4330c721602369c5b703fa2894007469b8d360bc2230c6d302b6004c1f683af16321184037840904b6094c382cb19095d091612982448da7004c1f683af16321012359c3af06cd18e6141828500f110ce09289d9001a045e08b8438824b01f40a989d90871045e0958153022d004e21981250c72004c1b184630b6e183c35980390da5102e01c840a8d6716dc513800c8c7318e409284330b6e049c382800d079e1aca382c013024a10cc2db8b0d086e045c02e82008da700f444746b39616134a31cc6b30249179e26382f085771fec13882f28183030405641898c721cf2094c189102d04962f386d300260c842da836308be0424051878f0bc2119c09485810d8e09b4055811700ee1c1401b8039024a0ccc18082bb05e603f434c86cd0d3e25623c7c5b50f1d179e03e89d90bcd1f0e1388ac28f2701fc199478f8b0210d421880ab13b20d3403c476392961022383c27d054d1bbe08287f8886701f421946d388c616d4093cb0d0861028e05181268d8f16942d4882e8d6f09c44b8458780e6161a353c7fd0e5a1fb2009c01308661a9c007443382b6054c21a84330b6e2762359c5b70c1d1abe2708b988c431e1c31088288d4f16d430780130b6a276423184308c4320bc26f88328c1f094c12584d48bcf056c0a984328bcb0cc4197800e824f049c08b4583878a0f244b2401380fa004c2da84670862258c1e28117024e160a2f1c829106624e441745838b060fda0c0c4af030216022c1c5b5111e1604208828312350cb62db8ba086570cac196884288bf258c4ec8436884f01cc1fd80af10b104a6225878f0b9e14143dd81290266258c21b89d907f50ae629d82b8828f160413f8281007904560de8936817b12a425784b5039101ce2c18073017a1ffa078c0e5081902f60398583028e200c05e880707c604542c2856901e20da41b889ef08d6109c40585fb145e2014270873b0fbe163c387871511621aec42383750fde0d4c4d0442786e227bc2358369100e16142d68581084e0e7c190858f0e1e1c5438c88d10d7618641ba835308be12d43ef8add0fde1686140827f1295117e255849f01da061c0d389270fdd109e1b48521094621e44d586bb0a9a243c1ba40f1900e0f8c3be87a90e92) (ReplayFast.packedGroup 6 0xec25584ad0a6a198c07280c10eae094a060c28102260302129c4b7081e094c57540f181ca129c0e4829f01e11b1e25b849b0a6a14cc5a4834b002212b40e4879f01d20a7e0ad88bc84a7094c544891103420a7c01d86c7001a14d408bc247022d1b1e0728ad1080d16d613782fb0b691a6e0ac84048b9b17d40754015881210140ac80148b6b2a5413d40eb897629ea00ac5c501d60fdc00a85b188a60d9a2c1c415146d14e62788bb88a5f064c2778b40890b1214360451d809e218a12cc259064a2c3a083c0cb05c210543b381068a1f060c2bf821b09aa0ea426d42b5861e098c5c5833882ab2e643f74105820a1fea0a0c5b102a904fe0a0813f056910be15c832f085d140625a8b4889470044006800f0de5125e0fa82f088cb14e44a2446386460ac2230c8c3127911362878562889312c42544439837a253a1cbc397108510d60068a16886305fc0e4442f857214ec1988070873301cc1cc42a3834e0b741514397970a0e5a06ec27d01b90ff641c81c1020225443c5410183820ff206ec0dd0201102e10382f087bf0c8c40243cf8646200a1cec3df13690e5e46988c51702180a1c6c5e1059d0e2e25d89fe863f2d0c327430790061fbc05487de8147174c05185ce859304b407f42b78f4a23043d0421980de1c120cfc0a50b85054e1ce839708e1050e417847d1051049e0f78142822f0eac2b1410185a60b22053c19f0939028e4fd8b1a802716d423181270572045c0a980a3002612c429783ed0815028e09381530716118c4b182b9022e0c8429d80a70b6a1184051843b089a1dbc224850107ca2804549860f043227cc03885630ee60cc40a684b905ce040415b8827106a1fac1c687fa856f161c38787191162186449c898d15a61ff2051c2b90b6a028a0a9c12708c60adc4ec8013857216d442584350146054c0098a18856f049c23182b9022e16d42308a08824f118c09382b70a6212c418f89110eb6286215bc12708c616d415b83070ede112c1e789550f7217341f68406879f049c15b85430b6a118c183844b0d8e029c3b7843b0a42004c251851d081a10bc45f89870352128426e83ce860f160421884350d36125c0558897129621aa15bc12708c60adc2258a26856f0c7c2da8463086210d44ca80a302a601c400983cc824f118c0938531063e0adc03d875b097210e215bc1270a621194224830708c616d403f83710b06247c15b4307863e01bc22684630b6a12bc1b786d3060d11960938531063e118c2da8431161a028a0a8c8290ffa26c43f6412782a2112c36380a70c42049c21d894082a3049c23185b5086210d4586889708ca0544451840706de00f4208897900c2160413f8708824f049c23185b50eb61bbc511846112de289a377c4630eb6029c2da807110ce112c4ca4127814e049c21d844b0c421b1c37789418a420f3a377c44b014e17ec4a0412788c616d42188435161a1bbc251886b024d1bbe23186ee94130ae42da80a313b316d429d85eb014e112c2fd4955879a276424d851b14111d6e03e875a879f25542c3881510620f3c41a49558e1e1c5445889ab12a9289e2da80a7113d125e00b817d12f20ea42504013892e004a4cac43100fe01ec4ec8896887316d403e815306620c1c21c8017069e2bfa4aac5bb1066251c40b4899906620bc4b0882890cf151444f46ef8b6a028c2f946a78d4e20a228fc9b9029510de3ff814b0fc10e4626f89a68713193c3f842c1905a209c2738834853b06fc1fe40a98e5a22644ce40a78b6a118c207886910ca0dc41b7829d0bea17e4053853b145a0ae4136825301521ce419089f7058201bc50c8437025a03ac28f84b30b26049c26e8047020e10ec057838910ce20ca1c4c6ef14720e244ca87dd07c6255451340a78b9a0e44183805f014d290e0b2833a932b1ffc1c487f09217059c3e9475b8b6a17cc0a9830708720d3c25445838a8626521c4c26f061e1d6a15bc2b70712160c48548678fda20a43fe826303260bec1388866947b0c3c3c6475b95da0092096c169025a1d6a505c321141528e63ff87ef10061f7c1f184ef168e1bec4994a37817e0fe2519cb0d09b527fe29f8a32847f070416c823f13fd28d63f6881717761f6a513c6f9126504be0978168944b281c49949838fda260c40b4a238a860db42544a1d922e003a1e7c3e30c7d0f2e1e583cf0951091e123824309552866507806f0ef612aa01dc03b007a12b250bc011001e27ca507c4ad047a12a21e6c3c9078a12a2114c4ab079a12b20d7c229035d28263dc849b0752018a3dcc49f0452126a3c6c26f13891d661718a2a8c4b1d643c687b90c4928163aa87890f6a18924f9c03d007210324e3c0e105b6271c53049f181d2096a183c439060e10d24edc97114ba11e24ebc9890ff12736401880509be201a4e4c1a50939271e03782ca938b2bb42df49c3933e1c4a28dc05f00ba146a4e0c05d03521b422c4c4bf05be16224dfc30f14bd26d61f188c50aa522e658480248acf09742a743ad8ace0eb42b046dd801a004400786dc912b23d4146818d14a1221e27e860e850f005400b8286803b021c00e4613865e22522a5c545062514762da861289f3013c443431b8b5e0c6a125c2850a39009e29d89410b66009c47485eb08d601bc25780710496136c30783a90ab105de27c8176886701cc2a5412384e2))))) (q (q (q (ReplayFast.packedGroup 6 0x201c3de87910eba17d42d68909004e160421a85750ff220ac143832112ca064c23e872d122a2cac342835306b60d5c27586970b061ce43e1816b069104c62098131043717d42cb4131811e03343fc820b100e09bc4198013103a168c21f830f047e061c3c680af08261fa40238193104a08a424e849f07620f2c4f184510262146c07f8a2d0a76086c49d42db808e041a11fc8ef051508a600b836f0451082e16d841314de20ec11f820b0db908fe209883b06e229bc0ad89c70ef60a0c142823e894b129459c46dd9296100c4fe4569887e15a41878921107e1c8a140c16508f109fe13f82808da7059c3eb46cd93722b7a365c2d90e610a8602f89fb114d089e1b784a8826704cc11382a10639050622586cb0282278a365c44b151d1576009855c863f098c26f831f133914be424830f0a5e1c92361c8db12411aa65698add0f910a5641987db1332205a01bc5a3006d067e28285af0b9a2694354840f0b3a25d414a817d033e2bcc29a46a98a0a0d8c24d428184fa0a044a5818487030e0441b469d881e005234ac3490f8500562028409002a05642e283f8815b02b403a465b954e1fd2071c5ed02b626b201cc0e3007115762d485ab1035094612882430ac10e26131838885fb0c9419382fd0ab9185e2d786ee830b061425445ef9356280a2e1c617133114fe0b3853e879b06c44fc439786461a5434989ab0d42193c49484e3072d0d362fa802683db0b7c0d3850103da08940d38b5e828f0dbc0a3424d849a0f341a6426984d2158a2c6c27f050201d220dc99902ce106c23c458b85be28aa29fcb01133114d624d849d049a1c2c299c34d0792135228cc0f501ee025c05c44ad8c020d6430144a3878a136a1e5c3710796219221ac8e90bde21341ecc46b00190ef63fc87cb13321fc2061c0c300e9095621f86a9141907fe00681c303fe14fc12a438d881216342024331893a126c0d4836500c507962c08773095a0792038c53b00e200aa0d7c3a90ab206ba135c3e31019096e25d808e84831bb43aa423f929612bc03c806e83cb09fc3b1407982b6278203bc8191036258440e407580ea01e403b800c835f133c25441978a6a14cc006416985a62982097c2770a9a153c1ec8a1306562a5c42140fd82f20722005c18d0006002c145811f155d01c604984da8077040401d81c110721dec0ab82cb06de1f1a02cc4bf107208fc01ec2850506252a01bc3e3087e18fa016c66b0d7625cc51083768033173c24d83af0f6d0046198800c801f13bc506400d801a003c008803d005a196c01b80190b16148436e86f30e2a015e4d58ade806f14c4038402d801e0044006803d00ae00b449b86ca805b004c3d9802d04821b4c37a85870e1e22c4506802d048200340078011007a015c273802b094500b6243800f002200342d685c30e0a00b402c8289006e174c2ea81af011a003c008800d0da600f412d805713e6244c1c681e4811b0894135403780b209c436986f50b0e1c6430c870f11a210d417c828d067602bc01b89590d9900de0ae8011001e003401b825b0e11016636986f5001e003400885870e3218642e1803704b62aec02c82f9011a1b3416e80c9025e03f2046c43512b101663828abb02d200b436986f5001e003400880190b0e1c6430c870d109e1c3c46785c30b5a121c21a81cb00e61b0c34e85d509ba0164251851912c20e540c3808d04761b344f781670422229419d852905fe065a0b4c6d30dea003c00680110e0a00642c387170d1e170c0d1808d0d9a059c4f988f90db900b6007800d0022170c3af802d1576068c18c82a907de1cfa016c75f0da61bd42c387190c321c3c34c88d1086a004c3d98169005a171c2d583bc805b05a4008800f001a09c43af820308aa1b4c37a87050032161c38b868f0e1e1a6446785ad090e10d400987b300e61b0c34e802d0ba213d426e84a30f36169c0a489610732063417d82f30692108c0a941698022003c00682710da61bd422a81690b0e1c6430c870f11a210d401b825b05f20a344ac80af0d9a1c2620880fe8e0b003c008800d0b5a121c01b80570bee217c37f87370e0a1d7c11189308e0b0044007800d0b5a17dc42f8abb04e21b4c37a86ff05f210d400987b300e61a740168783094616ac23e85870e1e1c6446886990d82052430c828d05160bcc1f48959031a295a21ac6d30dea1c141208013001e0044006803d04b6244c3a984350d9a116436d47058642096c008800f00ae00344b685c3059d1bce369858f0de91bbe30885d48da70044007800d0e711b1e28589568d8b0fe41d789e28d37249413b880a81b7037c06d8a1d007116362018159141d12b613e827f1236252c34d4107881e0b8408380c90205092e3628a3a845322bc0c2c58d095900ee41c836f038212d41148101049600ec14189fd030a27c22ccc2d91455162645a8586809f0d8c1fd804f0941155e00987b0894f168c009880088a3278c1fc836508ad05ee0bd83ad07ca018413444018b66134a14fc1f305e1094e20788f6847b12dc078c5f914f5039640c882109ce206a060c0c1034212dc368827f026a032c4f140c1818203941b788ae81cb039406085570d8d039606084b70b32259c22840c1896e00ec48882530182003411e82470bf20eb2060c4b712220a042c489c100f6039413480f101820eac2004253896e) (q (ReplayFast.packedGroup 6 0xc7c41488af09560dc412880df08be24ea058c1290012138400982e105c6082c291855d0602050405887410f421dd43f187e10fbe1f7421f83e30d5e048c35b824304961c9c38f84c903ea04f4087810b118a1a5c14f8355074502c6270826301620ce44dc838882830c8c3ef815503d61ffa094c00901461574009812904160b8c17084130fce1fdc10d882f14520f7c15a4129801214842ae87d502821fdc0a3882f0dea04a45df4147802628a436141418faa002416a82df0fce098c09483df161d04a63ea801300121a943478129105e28a44cc8810825314844e8845913b503e607c899f16ed03fe49086af145100260518013015220cc07f8009115903fe051855d105602a44198013103a10fc377880704ee2164180825f0d3e22c434c85e70b8102a62fa8a7a814705dc09485f50b5a12ec25980a3102620443f0880f015203fc3f840a3825217d42d684b302ee028c07fc97b028e1a72051c1290a421bd44e8817b049e08bc2fa85ad08d212ec02384b302ee116407181410aba0c24051843b0686103c3af84530b36080c17284af04320dbc20183f901fe02bc0b5830704821d143fb87dd0fe626243d287790a46098c1f189330dfa1be40b2815f0d560e043198a810849090609485ad0bea028c3af82030a421bd419081410aba0bec54a8add06721f8c2a48240860f0c1c4024241876629b434586850c6226ac33586970482159415b835706b6250c3ba86948767214417d864f13721c721a1c13105ca22aa07fc415025a02fc07f41778a4204a42fa85ad13a225140bd4129802604a20b0c04107c610fc4c987250e521ae43478379151629244bb890d0686134c1b541298966188425d8129105620bc41188110fce0ecc40d41298966188425d855d02c204a40bb87ed0fc61f843f287dd087e283423e88410e4e1ca41a989ab0d1e26643e4820b0ed61b740578a3c82ef05dc2c184c1087e206418f87f282ef098c0bb85839052205c18f87fc82ef13042c1899282c31bbc41988130fd220740b38041141a10fc39287290c2a1a3c07a89b708e904a625984bb0a4a011c09487ed0fc61f843f2843f001e1ca4083868f13321f22094c621008e05843b287c5104220a440b83e312661bec3808703020e19a435c868f0c3228d43ed88fb052a273c0c88441087a2cd409441618512011c0b0843f088a110c08387b10ea2203440c87d107c624cc0b380410df61be4381864b0c2a22c430c817714961462269c45d10ed058613182db09a6170c3c0880d0e9a203c00787250e4e1cac32589ab0c321d1c49989cf0e2605840c3819105f22b8c4a683290db9134e3e987d10f9e0ece00781eb87c62892004c00905aa1fe20e8c45d08ed063e18a8b13167d0026377827102ce0c3c2dc84d30f7a1d74098881d043e0ecc21f81eb05b21c94394872b0012271419287e9081e1ae43478619031e02bc05a871307f207444098353132e0ddc58383dd16691b0e3ea88110fee1b0c4cc40b7809e06a43d783f9054a0d8c2c6404f854e013c1554003816e000c4cd404f809e1632390c75f063211543af87bb03521c84154858d0e730d8c25047218ebe06a422a87bb07e612821e9c45b087a0f4c23842c98fbe2b7c3ff405380c214540294291819e17f2128c41310fa101c235817b0bba176430d85810386029416442178e421fec10b87fd0b0e1c6430c8290842f1c843fd87cb0fde1f7410b87f9064607e210bc7530e721c843fd87ef0fba01cc3e587a50e8a1de42d689bb0a6217dc47488b708b211ac013806f0fee157425e89e90fea06cc2c386db04a21c5421e84411502085a3a9c72111421fea39cc0130fe51c8617287dd0f961fc457487f904c6103c57487f900261fcc454859b0fea17d43fe84ef0def10fc2e141a5834a079a2e2c5c50dee0d9c1fc4561933e03e2058c0b10d5d157e2778ba68983203c3f087390fe1053e49d814e87b30b4c5a742438e4216fa0bdc46907b103c62dc817b01e20b020bdc5b90b0e1c3c00988b100aa0392078c17b0f0e1304078417b8f0e17e426e84b70a62157c2b084a90956090c1e0853102f5121613c848481b70dbc1b880da89db00f45c944e789da139c502425184ee0e6207ec4bd04a203f239fc09b160506ae4cc802d0db105e60bc81aa8a3b16342c0402d808219ac0168a5b11f50c6e21a851d06351ce64418846846f0f8c4a38555174608dc31747378b1a0aa2332c66503711c8e5518491091e06342564709818e1eec24d836506c61c24031429f84ee1814300863306560a7a384c0a7017d1c160ac853c822700e408980ac8deb17d42d685ec88c70f8c41940718a7601c2200c27108c505a613e8168850b14ec20042838026291a062c283050901d606280748227044c03a40e781ce01d205dc0bb00e902fe05f8074815702ac03a40a5814a01d2142c28500e9025604a80748de71fb447988168ddf04c43eb46dd8fbe250c3ff46398f4e10122c1ca070c9d15d60b387da89eb0c8c0f5421f90661f5c42c81eb103901c610f8070822b045405e44d39066168c009881c88a3032431c4361961a0d843b684d2886b174c22a84f4845310540a0844b15e6031c30b41318026207409884b3097620943f48047045220cc2d1843f11761c94344872d020e1fe2114c13109761fa425988250826004c40e88130416) (ReplayFast.packedGroup 6 0x55c3e0804b00d20134033804900ca03443128089010a022c19b87bd06361eb42c38715135619ac35d81d903620de4555836906a6128426e80290aa10cde0258069009a019c024806515ae28140c98200863701a40338065009a01240258a05118223ac4ce415786361f144bf87bd01a206ac3d2804b00d20134033804900ca189415b86fb0c961ae44ce87b50966055c24f431b81a215740d587a5009601a402680670092019431282af05970c3c5b489ae855f01a40338065009a012426e8b0509cd06ae06881ab0f820abc15482f9135e1a8c4d582ca855f06ac3e080d1055e0b2e15b82bf847a1ef215bc54700122b9a157c0c90f3a02bc0428087072109364718085010e03da10cc4e1043106ae0d580af010a021c2c3871711960b2a0d5c2a905f20d120abc353155503460ab80d10f8206ac3da824d0f7a13f454482a7830e0802126c089011608042c381870e2a17bc24e41ab81a21f040d587c50112022c2c387151356093459087bc849b022406887c1010a055c15b40d183561f1411e87bd01a20c044d742018b0e222454e41ab854e1ed40ab82010396055c15387b50b5e06ac20b85568403141424d89a50b5e080412642a786361f0415f87bd0b5e0a9c06889af05f20aba068c1570112021435086a30cd226ac06842af8112021c045833709ba155437d87030cd2186454e833d030e0c8c15743378bea1742153c48703960a9a18dc2bf0f7a055c04480850b0e1c544d5866b01a32b9c06881d8857f25fc3e081570112021415bc5870e2a19ac0ec81b116510abe4a687a882af012c026806500ce01a402482bf140a072c0ab82a78f4a05dc15b4157868e1f0425b87bd00960134032806700d2012415f8a050112021404581570362076433486fb054e2c843e242a78bea080a0abc3470f821eb425b87bd010a022c0ab866d0cd21af437d837906d20c6a0abc3470f8212dc3de804b009a0194033806900920afc50281cb011202140ec8a9d02ae0a9c0c3838905510a9e25b87bd0b1a0a9c35c86fb055e1f14101859106850abe044808b16410a9e3d6808501160de41b4802a82af1eb40c381570f52021404582f9054e15fc2c6829b055e2aac1bc835306d21c6c257835107f60fe426784d10b22218c43642af85f21afc30c8089010e0c8c19b42a78f5a061c0ab87a9096e1ef40448085010e0e2415382e10b2a1e741cb86bf0ca2186407a82af066d0e5e4be8aaa87131eb40448085010e022c057838915560de42468369095e0b6c290879d0aa20e4644880f6871302bc04280870d7e1944165c0f701921e720abc089010a021c045827d129a2ce416a887105f20c840ab82cb06d20de435f8619066d0d1e15f81cb011202142c285870e2a19ac35d81d90362130c042808b0a562b1425743458b0e231c4d7434386de12bc202870508110afe15f84b10f7a12cc3e08089010a161c38a89ab0cd607640d8831b80522b9a165c4af0a7a0b2a15fc7ad09660da43e08085011621ec1bc42b580062392125c47f0d8105ce010860d0c4e05cc32b86050d820f9c088418f8f2a1d8442241278b6614b426a4003857e004c46888b10b4a0c145cc85bf09ba1dfc15a800309c22c9c40e40039162169400982b514360c142df82bf0efe206c2d980030ea222c42d283050b7e2e641d084dd04961a64468827110de0a3442a821301360d941b189230252194c0934003857e004c45885a5060a16fc3bf82b514361d441588a3f00e62e641d0824b0d32234413886c110de0a3442a818f02e60d4c315862709f6203433b863d0b0e0f8c43c8002860f0ff43e842bf80260ac4125869911a222c42d2830504e20ad440f87510e66286c5cc85bf167a181c1d086030c56189c33e86770c7a0a340018587118e1d3a15ac8b115c90ac615888b1173203c400986990b4a0c142df843b057e0ad42778ae5103105ce109892f02e50afe2d985f90a5a17b4190888f03de28cc54742b595ca2072158c30511622e6426e88d109662992125c24b015e0ac43e088b11571092e468824a856323441828271142222c42d283050b7e10ec1fd824f86a6161c38a86bb1555092e18288d882e712240b94241868a0d1a117c3010b1108662c388930aa9058e3908162840716bc18d41f587b607ae2918390823f09b442b411d823a047c07b41bf802e04a20d5c9a50a0a1c2c24d853309b105de539866682ab02c43364147819202da0a0c40f10ca10240ac85c48253135426c83c9071d037e38080b18082059c1f188cb0d7a1a3c07b8a8b133202bc31140a3895212ac1b481b101bd002605180091159028635983f88013028c53d80b10a42089c25484ab001221a42ec846b02f616041d281bf0b1a0b92004c0a30a42089c25581b10282004c05880090252148c29280cf057e051c05081bd02aa05dc3f687e30fc21f7c180843f064614fa0bbc26302d6202c40081250dee1ffa0b5c32304ee0ac434986a1139d05563ce873d0ee21f3c3e687c9132209dc13183970561051e20780a30a42089c2558141002602c4094800913c60fe421d83af08ae0d9c28d849d03be051c3ed87cd0f92138407c4147828e205c0d587ec828f13841808b770e521cac3478619133210da0a0c0a30151037e1bc888112e502c6051841304361484171804705c204a40518227001202c440b87fd0fda))) (q (ReplayFast.packedGroup 6 0x2074207821d0d1e04a43928689175e02bc1fb838988760c764cc880c8253103c18785bf01fe211c21d85b309ba0fd44f18aa90b020d9409481830149087618787290d1a16fc55b8bae8417082c3e8887f0bf220742fa8821081e16643f189bf0d4a02c4406405b80b2016a09bc5cf0ba204dc4f6831d043a277c09440d782ce29dc06b80f6856307cc0f882b0870f0dcc4344147882a0b840a3438182ca057c10c434987c6106a1a3c07f0a6e09a21a2c80f0d9a052a1a1c27d07b10b7616e83b4862701d41fb41e5820e103c0f242e58b9a0b9217ac5c705ea1842116c5d5045a1d7a172c2e511590896208802884430dbc52a404f81920b740d3804e834b08940d2405d80ba113411086d085a714c425e40b781920b4c20880b680230cbc00841e7896a079a099c1330941065e48881970626003219bc6fb0dae23fc18d864e82b3056448d432b8c2605ea18dc15f03c50c363a587e485fb032c02442d18afe044c1d242cb885610a40e9844101090b1e49d8406857f05940af85b700690ade1868a4282e7055c01a402d81a200d200cc02d003205ca0c7c019031d08de0168019046d0a7e0168019053d0ac600c802d07010abe00c802d0e450aae01682fc854f006429c424f803200b4256400b8032002a097c019005a04ba126c019005a0ee210cc02d00320e72100c02d1129078e01680191189078600c802d0655076601680190691075e0168b608233006408c41d3805a2a0200dc02d0032006a02dc02d00b506ae0168ae282ef00b43054005805a00120b5c02d0c01058e016860482af00b44294155805a006442140ed805a006431940d1803200b431740a9805a0064314408b80321832044c0190c55014600c8050810b006431340598032180a01ac019124500ce07885ba80631794163402f8b1a09f4257822701da078c0f082aa805b01640168795005e1df403980310bf900be0168795005e00c401989190ee100ce0168795010a1dd4019802f006a02243c0858f01161c540c3866b0d7625cc1bb879106a62dc2045c02d0f2a00cc01788f0811300b43ca8033005e161c38a866b162a075c3bc818708a102160168795010a1b840444085811602143b882d709d9021601680850f29022e016879501c20226042877080b300b44508794805b00b43b880890eea01643c08033005e103c46b879102aa25ca044c05901d500b602c841316b601644bd8779005a1e243ba8177162901662fa80590bf21e4202cc0590eea004c3c287810f3200b43c484ef0a8e00dc026800880d30d845474059805a1e243cc84ef006600bc0098785141a1c943348972805b022403482d50ef2082c3b880590eea12cc3c0802f006229dc324864d005a1e444bf82b10f3101a62598a7b00d217d43cc406980d21df400987850b46022c3bc80330062248439286930801022e04480330062030417082df0f221dc40b58774811302245248ae90f21022625989070ee200bc01886bf0ca229da043c5b30bda17ac307817a810b00bc018891880d3004c21f878480cf16942d58820809b0e2c25d853b095606f4026406586420ae2026c53b095205ec33189f7057100a60bd83fe803300643d080290f8212ec02680a90f8901362ab843f0b46021c045847b0daa22c445d404b897622b2014c02902ad012639083fb06ca0d8c0038736805306ac024858f0112021c38c861900520cf2024c79d00321e8404280870b1e1c5c46588e701e900ee168803a80530c840b4401980d2019c032804d0092012c0688625005209b400c87a503a61f042ae816312fe1f1418782cb135e0abc3508187143d058e0e987c101a21ef400c87a5056e058c38141d3803206ae3d285870e32058e30c82fb135d006601480d104fa1ea400c81630f820b8457487bd00120224043832315ce26e419e4163805209f40abc1570f5102e61b18162803300a413e87a9003202e43e285f50f82055e04480870646275419e40b9809601a402680670092019406886250112022c05c823d0f7a0024270815681731e740258069009a019c024806501a218943e080b904321ef200cc04b00d20134033804900ca034431280190f8206ac3de81d304321f120e9c0190f821e74014858d0afe238434788cb010a021c04580f5019e0dbc522840d11da116421d8472835700643ce80b98f8200a42c6834101a21574144826d009601a402680670092019431281cb0ed2022404287350402161c38a866b03b205b413f84b1140a11f4219824d0136182405c4019857e00a42bf804b00d20134033804900ca034431280890116151c004801902af1544014827d0f520c8c3ce87030c32273a00cc4dd09be13843da87c509660062014c02903a61f02014c0d100960134032806700d201240ab8a050052061c0258069009a019c02480650c4a02240458a9d0cce19a446786fb0e8e1f144bf87bd0012137c2a841578052061c06881d30f8206ac3de800902ae2a720d5c1d30f8200a40c3897f0f8a02240428087011614c42ab861b087e06c40d5847a83a70a9c01441ab90ea074a0abc66f15cd00a60258069009a019c024806501a218940d587a500521f1412781570f69093e0c9838711d62a720abc04b00d20134033804900ca034431281570f8200a43e282190f7a12c424f8157049e1f0210cc08901160862014c1ab0f4a) (q (ReplayFast.packedGroup 6 0x157404c82b908b202a647f880c8133022419a827105f604dc38788d1051a046c00188210b5a0c8449387170d1e1c544d580fb101a1d4432783e30426154c29085f308b225dc1d0808b81161b3c2234089826e1c3c4688927030e000c410827105f60a3438c86190d32233c07d830b06760ce456e87e3015209742b885a90aba022440c84b51349022608d82fb04e21d440c6808916460bbc09e80990222195432b865302c6022c1538359091d02263a886770ce20224153848f06b62032054c2fb004a207c09b87190c320cec138870f11a20a3408d80fb15ba0ce418589270d321d4417887c302de04f404c82310cea044432a86570cba022c054819907aa07aa07dc81d004a207c2c38025103e0bec138854700e61c3c386871911a2000c4278619124e0a344108a91033e200419189e90bfa0c2c19c8ad3039a03ec04b80d504ca1a04323419f8bee16b4232817b171a21740084137804a161c40f40df8a4a0552051c7ff014620140098801009a20243a484110f9a04dc40383e311be202c2d681670b1e1c5438b871913561a3c30c899711fe110421e845908b6117410c81e301bd04de20887cd026e202c0098801087e013446e8808826f013440485ad0bee05143f7858f0e3218645698321116d04960a283088147104405140df94160cf2058c43f1309028e3e680131002013440487490ffe009c051880707c6163c38b87190d1e18640f88167132e11e4220845908b6117415c81e30d0d028e0098801009a20242fb88b31015021e2fb8086809b028c25988030ffe01343ef823d100e037c09b87cd13ee02c45dd89cd08b20ae2051c40f047a028c10d880a81bf08f4403804d0fbe037c40180a3101604dc3e687ff1776103c22c80b1080e273448d897481bf08f425980a31016067c0048807026e1f3402687df01be1ffa051c04d026e201c3ef87cd024a12cc3ff804107c6028c29080df81be0b22092c8070446200a026c1370f9a004c02688010ffe08f4403816707c617344058125087e088c45c8803081e162c3f74137826e0b1c3f7413785b604dc12c8593082a1cc2163c13704b2164c20a8731026e09642c9841511521f7c12c880305b2202c16384b7100d096620a82590b390b662fa8136858f129c29741378ffe105448487ef16ba1f7c2cb82c7101625fc3d588070966200c18f88050b5e10d427c8136858f129c20a89090fde2d743ef8597096e04c4259852f1005096600982e30fbe0b843f782c71016129c12c88070a5e200c400830f087e16fc39389ab0fbe201c13187ff0592193c00484dd0b6614d2163c41504350a5638483f684b310544f542238ffe088c009802481630f8c05887011265088e1f184ef0a8e003c01b8727001226ac499804d0fbd08765b783fb0022277c1b3415b916e1d7c11181bf10be27b40ad8011078621720adc1bf0f260874006815b137508761f28244810f13fc296808681fb12c4544853101f9083e38c86190e1a213c194813f0675082e137870f11a20a3438c86190e1a213c185832d12b2021404b8ada83fb09bc59841f187c210f44cb41e5876e0eec31f41df89ea1f220e1c5b30a8e004c01285a3082600a40ef85450b2e12ac11385d903860b1a0efc4bb096600240198a07096603c40f6403d8a86151445f800d118624f401e840c83b700440cdc3710d921032060c38306fe07c40b9408f849210c2034c23d0026019c41988170182023c41487db08c6004c0128069105e0024310854d028f1be438086e90d1e0d240ed4069828e10ec047853b0b6601a20a3c833102e023c0a380090c421d0c060819a828f03043ed8817028e066e36c8294828f01343f680411066118c33586bb06f20da401581b112e50306419881708c6096c04784150fda011c41481070ffa0c7c417853b0b660d84060893309ba0a145478013074e1ddc22b40c1950a1bea047c0c10ffa12cc0478047081e0f2c1c6836906de0bec4c18251005224ec0e185450c350306259808f008e1fb440b80c11066118c0a387db0082028c0f28a7a811f205c25f808f0aea22b453d840f05be17e423181df08f20a5422c843b10d22a3c1fb8b25009a146c0cd41df897e22b416f87fd05b2202c047857516e61b7a0cdc4bf06c61274207819b097e16742cb81df0c3624dc2ee83870f1502f600b836d017903ae0bb866481af010412c80eb01ad07b64b589470fc106fe22a85128327114c3af844b0b5e07f40df41298326240a07fc0890d0503ae32280ec81b30c441078ba8804b03ac41080ff103608f440e8129103200943f1800901b21fcc26f82630a9e1c0c30c85f503da200419189cf05b61f420f6c40f11a903fe075834d104103ae2dc8067004a1f8c0948819047a207429787f305b600943f18129103208f440e826309de1f4418089c30b79012e277826316e90096075802500961fca012c0250876173420789e3104202bc3658801175e1a242fc804d0e4a20742ae80fe804b12ec53d85f9004a1734410402580961fcc01287290d1e096c3e8831d1039012e16f804a804b04a440c881d09de0092094c80d02521fcc0a387d1008a21fc2fc881d07c612cc0f687e30082028c0f2c5d703c904a643f85f500ce21fc2fa88210bf220741058801043a1f4420987590fc61584094438b8a422e1a10ec87f0bea208410588010bf2) (ReplayFast.packedGroup 6 0x2606687f50fe208f43fc8031009a0c8c10b87dd04c6012c034803d029624a45c282f90452001400485af0b02277c04c80c70c22185c0c980a4801316ac066823d0ff21d1400487f713ae196c08c8ade807b08f435189ab007a2b7a025c031009a0c8c2d283010095026e066803106120bec07380e902421f94098828d015e026404d4131847a1a2c34489ab0e4a157c03485f5004e00243f384df03d902662078031019a0fdc04c83f908760d9c14385810b5a070c0344121806201342e680690b4a004c002843f147a02bc12d809a81d300c4026823d01d1039e018804d047a039c074c1310dde026c0b380af0b69039e018804d05f60c8c11e8add0d421a7c34480030e5a01a41a2803d869a0022018c32b007a219443481db0be617c41b8836f01d2039c2bf8239074a00c42c9854a82331b9c07b41078026001206cc16506350336066810701b10446165843d0851041e2e684b304fe2e4207dc40502b2102206cc0cd0bea033406c840f1156235404d8297172103de26682b10995033606680f705aa0cac20788ab136610142ed84a481ef033425d8047020e004c06684bb000a08f407b40cd84a6226c066823d0026001407bc069087e013410f81df0ac22632072c01309ea001206cc25b05b502e61e589f71431027e13782008137103c04c83f906ce0d2c0a04099881e1b12045c32304f62b243e1407787060dfc0b9406b88fa1c5c347870f0dd21bc404283d309d20dfc29384ca803309dc387870d0e320524360884f0c320fa415985fd02d6190c33081b900d6284c58780d4800b001400c87f2804b14942b34005804a207c045843b000a03241f787d10db6161c22c871711962afc04d4005804a207c03b882101161c842298007103200142b88073026e1c3438b884f0d1e02643e88411042a0d4c233818708a20aa4400858d0522290204cc0771042051440e8389011701dc41080050b3e02641fd804906a6022c58682850ab902660658077104200142cf80990c2e027614d858081331574002408b903200142b884dd0dca04da024c3fb00920d9424c88a680ef1694002c077100200144108025103e01cc3a883010b0e2ea404c83a1045d001600c87f3000a20640458007072a0be4012881f00e61d4403b88010b1e026613b83230e1e1c3438c8699109e18642fe82f105e60cec19c8205013a0afa045c5ad12ba207404c858d01721f4404587e3034e0bf43dd8738813316b404c87d105461f8c4068025103e257440e85ad0e76137439085d48133257440e8025103e01cc0b3808b0fc6069c154823b015e200419181370e1a1c5c38c884f119618644f480f7067a06c401f825703cd022e012881f0b1e1c6430c87170d1e1c544d58167004a207c3a881f914be0c841558479071629e2002c00510420c0400c87f30116009440f8005104202642c4408b804a207c002882101161f8c2c387190c321c5c46580190ea21f440b380d9013e16242228443010a18f428c80411019027e00283011041022e0e580051042009440f80730ea201dc400808b0b1e1c3c386871911621a644278619064609dc0e78a3b041226345098265088603fa002c025103e00643f985ad00e6001414189b310022e442c3858d0e1a0c8c42783cd1149001600c87f30b5a00144d98800800b09dc002409b815e03244fa87d0800b009440f80190fe6051440e875101ca137c40d809b00e6161c38786c10e321864386884f0d32233c19189e90bfa027c0028493048203ec19d82ff07d60a9a07dc4f109e6059415f82a705ee05d40ab40058b0e1c3442780730bfa027c06789e906461c3c34c818702da03ec1a0800481f7163403a82a9153602b2072c025103e01cc2c3870f0d821c3442788cf0ea2123c12083230bfa022404f8005800a18da06ec15306b902a613a8162813714ec2d98a2d0302060c251850e80ef0cac03b81c10fc606c401280a91376207400c82630fe609f409b87150e32026c3358619073e075419082bd030e24fc52c40a9804a207c472882100ee071c0e088b100061fcc13e8821174e1374516881b01ca138440e8531036e2a2425884490352294c134407780ee207429889bb097a208440c8301026e1c3c4588607174e206c26e842f00560f141424077804a00643f98547026e026c1cf832f002201dc2d987110056227c25583c5050a136c28285c9010608ec2614077804a00643f985470e32186404d839f064201dc0dd87d080ef009440f80190fe6151c0b389cf06761f8c17c81010476061c03b409b8e32186438a89ab004a207c00c87f30ea214842a185450022003444e80dd0fc61f4453c81f90556297a04cc43b077d022e012881f0ea20462044c52904f20aca00cc27105f603ec0448321004a04dc38788d1051a1c5c34780030a8e006419a8261013211641cf852104d6009440f89a70ea211ec1cd81210115006617d80fb01120c8409b87190c32151c012833f00321164236846f073e14845bf4099866a02a200cc1370e1e000c410801901120c8c40085ad004a207c17d87190c320a24241833f02ce0c1a00cc09901120c941938025103e09c417d81370e1e234414689270e2e1a3c38a89ab0d3203ec0398751103221cc0c681950152046c19a81ab0aaa0a9c27884890ce21b0426f81f70136006204cc089026e0c8438b868f01f6)))) (q (q (ReplayFast.packedGroup 6 0x112400e83c10755007602e856303ba05e2008c07f01e2020408384dd016202842d6801d002200e425080df018a05f4029822103362cdc0bf40df8b5a015e0cd80de80732e441b180c4802312d44f38101038220e424d854306961e2c00880c500720b3a00ec0a700fe03c404080c7015a015c26e84b50126126c1918353093a061c0e584e309ca007404c408b82ce2b4c29f808b0d4a107449a401d87c60bec4e9868b11a21aec34f837b003a0cea02bc07f015a031c04c80e7014e024c08385a704c60c8c17d8add15e21a8c263805680ff03c4040810709ba0a24048811701620464050857f0b1a01fc1b184a1053217541b78351074e05fa08bc50109622a241698531034207240cf8116823302c45c880a081eb12d44e4402d82ca057c01640f1890e063c09884dd0b5a17dc37f815b12ad0246021827d0122058c2d6832b0336227405e81690bae046409880f11052161c3f688170fb615d438a871700821aec46580f5019e0b3c20681b106d2034c24683768233066c44e84dd02320b4c258819f038e27041d582688233066c1958118833f150c22483c1033d066e00885430656066a0c7c0c7014e137c0404163808609f40b180df11d200420b1c18f02c5067e28084b113820d1a0c7c5df0bc2076a0b1c04304fa037e1958b370be61434230800c81a7058c3ed40b1818e13840534091808601a613e8a2c80a3169c1cc40438fe2014426e810701221fdc04987450b0e1c3c38a8717119222c44d5868f141a1ff42d6804314d201a43fc850b0bee144445b86ff037e1e8c10e406987c60a040c740438126041c02884dd0b0e1c3c4588a0d0ffa1c5c34787150d7626ac04887f700e602c40a4874508b2117422d89bb0ff20f8c069873b004a08dc0cf80ed0c3a266435a804315f5014604980510ff201a422c89bb035101a6049898100a21fe4034809308e20f4406f81a98ffa04962c380550e1d037e02887f90b5a26ec2fb88b7048a05ea034c1070876255c034405181221fdc0498745020e0f8c46f858f0ffa1c5438b88c90b5a26ac35d868f024a29a447f828102be059c0c784df09ca037c02c80510a46187c3588adf00860d7a0c7c3370a46251a092c0930b1e1c5c34787150d7626ac1f1874508ba116c09280d30e7608dc012861d01da1ad40cf8999031e010c1bf862d06f20d541b5419f887a06b2092c45b08ba024c2c787190c321c5c34787151356237c3fe83e30e8a037c23d81af16220cfa06fc4e509c605941c0805901bd02460498107098a004c3fc858f0e2e1a3c013809b024a116422e845b0572067c26e85b30c1e14ec0098581012210ec11283bc833f163c38a89ab01a6251c12e824c812313542ea860f0121049600980270136024c3fc858f0e2e1a3c29d85b3130a23fc21d81670f962bd42c0841105ea0fd426a883d030602fa058c093020e04943fc81b90ffa026c3f880b111be116451787f6831f0f8c0d480d2824b063c387812500aa1ff2092c19f024906e61368b9083330f8c47f81990502057c06882a70c9d06be23d839b035b11040f141a981b211ea0ccc3e308f229a406c418f8b0e024a000c273000105ce0e2817280ff150c03f4115853a04520c2c41708ad05fe20b839282eb105c1c740058896001200bc01706de061207bc5a9053d002e2d380f680030004005417386de0b420b7c6ed055d05b62d1825482c71bcc0504159913202820a8c151014102f6195828e80931c84024407f80fe02f2089c0c502250456080811482a7008c127414f8afe254a038c5b300e1038e2d680e281c30b5c07081c117260b34062836f119a27e201ec93b00790026004854082830024397413d8012063a09bc00915a90416004810482630024160412780122182091c0091115048600482ba823300241cf40ef80122e7a074c00905d5039e00487ea819b00243b040c7801220b205dc00905d102e600482e6815b002440440a7801220c2050c0091069026e00485fa8133002440a409380121fea043c0090fb10206004882680ef00242614069887e1ff2030c07501420c4a025c3e904de02040c681d30cfe01b40b281670401004e03482850a5a16cc26a80130096024c124817f00c2156454384b900ee0722041c8d10d4e0156458801300aa001203bc17b01de17ca025c00900d20a14043804b0b66004c015894f069e01dc41a8827147e1fac4c687250d121cb428e87fa80ef004c00288b310521fb42c7870f11a21cb428e87fc80d316cc0098503004e156c0d78317165101363b683fa809716cc296804d0be6221c025808315190136296804d0095019e18782431712256a026c17b049212f2025c4fd024d011e0098066807b02ec056403180121d84416810f021601da004c03d0012121c2078031019a21f425983cb071a0dbc0098005009601a42e682e5120a0a5402383f30ebe11542e380a7029d012e2d58031009a0bec19180cd061208f4001843f09ea090c348869f147a08fc09186ef02be052c0d6816f040e066420086590c822bda01ec009081e21f42fa8107019a12cc01e87dd0062085c023840f07960e341b780b9047a1fe40268069087e00a412880f900f6091c49d81ff09ed00f606687f1047a1fe4018804d0646173412d80690f96004c0028301087e14fa004c031009a033404d80090b9a096c03480e50f95) (q (ReplayFast.packedGroup 6 0x3d41bf843d07c20e8a02cc26d09ba01cc243858f13521cec387870d0a42234434c884f00a61f7c17d89270646102c45240538a2e1d7c3dd85ad01d212d408a817b1346198c4d685f3018602ac0a681388063002c5c8826d0a2e1d7c2858005008616b4039848712ca109c1b18587058a1c3c386871910b2201c4688699109e186448782f1123a23d40e68206805b09cc054400b805a020400285ad00621a4434f800b0ad604dc240847f005e010c17d8013014e014c06685ad015a277c0a589e901d6017c04a400b80621a7c0028043005a0bec2d6800b0bee22dc37f832102b625644ab80870f462bd2005c02d0b5a029c017800a80a70c9458e400b805a001402180310d3e2a4417d8271020e16ac2d680ad064609ec4ac8339056e0574043800b004e14ec4ef80530d0a1a5c09082f1021207bc26a865f0b8e0bb2029c08704e20a3405780688017097413080ad06460bec2d58081019a004406380530d161a1431886eb0d2e002c0908523021e05bc0aa405385f609c414680af13be01a2018c5ad005e0014021802d010209c417d88d1051606340ca828d015e1cb40738699020e16ac06685ad015a0c8c09082f103de01340538031026e11fc4b4848b0a76076426d843d07c20df431a404d8b5a17dc4dd8531097223a40bd8267075900c634c8005008600b417d81070b5609c4056832305e207bc09080810b5a00c4013853b13be13542e3804c8063042c087810d0dd2033400880c7006207cc06081ab0a4605540a98059087a18d2024c1650e7d00b62d6802f000a010c02482fb005a16b44ef83cf0b02017c052806913ca1f4a024c5ad005e00b40028049020e0f9c1f485730612131402185870e1e234434c888505260bec4938901031a074c0ab86730c7607dc21184210db62c7a024c02d000a16b44ef8013098a010c083805f012a161c1848073009216ac02940698ed616c457a40538b0e1c3c4688293110a1c5c347869900e62cec360847f03ae05dc31d867705f6014a024c70f061201242d5824a80bf28b429d85ad020e060c0c0865f09b6017c1e2817480a707dc14681d903e22c7a016c00500e6010c2d681070aba00bc1848053005a1d541e788231006209417d8587061a015c38781cb0aee1a6424b801880af0bec03985870e1e1c3438b820f01ea234434c84850292213c34783d3051a24ac04b80f680a700142d6802f0612010c2fb88b70a621bfc47480e306660be44f6806f13f20d9c1f28427037e0912016c043005a041a017c0570656066c06285f306de22fc206402d8b0e0c2401683e707d21c3c46888850e32186438b868f0e2a26ac0248053100a0f7c17d802e80a70f9c1f4896103ea216c26f818d004a074c0ab80ed0d5a11740cc80dc80931c3c46888850e321864403885912ca00be15b8959013d00b62c3870f11a2221438c86190d32157403986c100a211fc40283df05f60adc4ac87c3021e027a00bc44116d9002627885fe800f108c3e14005800a001c22983bf02e2002200ac3d708b611e2004c005000e002428385ad050a0e1428e4009828a16b4002800708a604c4029839505f200241e7885907be216c1a9809d07f500262c787171196062438c861906761b4c19c833b04c209744b8890b03ea00b2002c0490ebe114c39080050a1201e40028069002a01243908455000a1d7c004858d0a760dbc32f81fb005d00560248721000a1d7c28481930b5e0fbc03a89b306de0052002c0490e42114c3af8145000a03241a1811900ee085400b8366800b16b44d980df00921c843af80090b1a114c002807106de0fb400a40df8b5a26cc02483f30b5a114c00280710a3901f622e845b01ad0026154819d001101c606f817f00fa0f1c4de40098552068c0044049809216bc5638070809316b44d985ad0baa051402482a10ba6014c03983bf0b1e1c3442780ff0eda0d2c00a80a307e203bc2ee8291081903fe1fd810711fa01d406f83a902fe1e4c59b408984661c34427870f119e01ac0e98089036613a407f826480a705c40294131800e14541b2813307f5014e09882030092014c1df875f08a6171c03cc21508222c341b3834b09ae18e2029c1450262080c029843b0ebe172c2e380ad010e029c19181670b5e02644cc86df0c32273c19e80e704ae068c11681fb02f616042c682b9137a0dbc03c4053828a04c402481070b5602b41918141010e059c053809907c604d417c833b0a7e1a7c35286990d1e014a09ac5af00e3185c2ea80cb07f61db4586834b00e104c60a285ad009204d43af81310192046403b88fd0822005c0304135877e04c2077c3fb07621db41a5806301de1b8a098c087028a029c06381070b5a00440248081013204c429085810b1a089c1b781350f1e01da09ac17b092a0b0c2f941318b4e051c4a3412b86a61e5a024c7210b5a012406587bb114e17541b2813282330c6416e410188ba055207ac7190c320adc10540c18b4e131400880cd0996030426640f18196140425a89a106ca0d8c0318075037a0692068c41101ea12d43af829481670334068813d016600d2074c5450539037e1b7835080ff12c40cb405388f21074179403d842a0d8c2c68411042a2d341d78185026a04ac0d0803c80730a9415481a701d100762d685f70d8e056c4ae401181e2020426e807f002212c454482d30a62) (ReplayFast.packedGroup 6 0x408380130136017c13b870f00de1c6430c870d109e233c03285310a8e008c03684b90872089c03c8061015200342088b830042027419e40158b0e1c5c38c88cb0d1e186401881070656066c000889d001605a4025804104fa0ab404e8a77002a033c06b82cf02761efa001c003000213740488116804b000401d85011342013c04783b106c60114031858d01e208ac01c400793820002001c2890003001c000809300b2000c34f8025014e00a4056832315ba039c0748107044a00f2000c043056a00a402f826f004a011c00085870e321864386884f0e1e1a64468848700e602a403c82fb0296249c103802a80530094017819b0afe015c05e4025804a01cc0148087000e14c422482d30962004c00880590ade010c083843f0246059c4c78075013e019c39580af030e1864368825f02e602b2012c013004a00440218271020e00a40438059024603345068075087e059c394872b016a027c050868f0c320cfc4968099046a265c23a83dd00b5009600382d3036212c42988911044e161c387870d109e01540db83ab00ba01e4031807f038a0092014c029065629c2014c0070a62112425880db044e1044014807b01d2245c09680bf024d00960618112801f14c45cb4007800e000402c80930102048c00f856b00b2041c21f898f0e4a192c008848f018e1cac30c87290d1e1c9c4d5856f013e06340ca856901ce2bbc2b680cd013228c41ab802d014e003c01283e30c9e03640e880b2805b151c29884390972089c04a81570cf61c1c01a401f8026009a007c43f174602940b64007800202040838059000e029c00787290d1e1c9c4d587250c961c7c277843f012603340918b41031a009c063827100a61e5c012807507d20f9c0ab816b0c761ab400f804908ee0f8401f402780ae009a003c00100b2041c21f8081002604dc01987250c96004c008848f06a601640498051020e033408280af0ed6021c04c80070c9628c4248848f010a06341ab81d3005a01c2010c021011100f6010804c800b001401e40a9800a17a2033c02100cd01ae010806a8033008400c40a580420792051c02112b500ce010803281430084121409f804208fa04ec0050ae9026e0028142812f00140ac408f800a146a046c0050bc5022e0028620810700844204079800a1a6a03ac02116a501c6010857c80df0084360406d800a1d92034c02105e50196002882e80bf00144054059800a028202bc0050135012e00287da808f00144194031800a205a015c02105e1008e0028828801700143f6400780420c141388445016a2712000c0050002011c02140018086161c3878003000a00c42c3870f119e234400585470086001c000809b004d005e015878f036205ec4e54001800a161c38b868f0e1a213c38788cf0a8e041c0398621028620bc2f18491004608340c6857b002e1f6c07080011015001e00280310b0e1c3c46787150d76151c02187ed085a001c0a889dd0af20d4c09480af00ee1dac02b4007800a233c02187ed133a20bc2d9853b0a8e137426a8483011e001a011c005004620ba018c031056a010a018c005008620cc009814300b200140258833002620bc03985870e1e1c3438c88cf11a218642478491041a063400281cb1066004c4178765020e25240e9867f102e0d6c17d8085006201b2025c0050b0e1c6430c870f11a21c344198013105e13ac21c81cb0eca041c039827112920bec0a4804b101600bc0e0814e80b300142c380830e1d015e00288170fda034c51080f280a7008409b867880a30c540ca8b40808f0ad44144021800a011a000c1f5119e137c4af818d041a11f435588d104de01cc0a4805107d20004010401780e605240f8805107d2074c0ab80850d5a005c01fc3e306b9008e4a4870c804305ac010845d027e11d2010c64302aa03540fe40018ae61064210841f089e0004088401f88b6040200ec47d09d60644248400d89d60844248400b8046007c0108b2f0e89001e03b84aa800b001c005801d014e001400681070b5614142d680930a7613540178581030602b44ef804d014a104457a802903f61d7a006c005000e024c17d8107018e169c008800b003a029c04c83e30b5a003401780ad009a034401f404d86460bec04c83e30116021a006c005000e024c17d801100160074053809907c616b40178581015a0a1c006803f81ce147c499400d8b5a002c2c0802f003a001407484b500a605ec04682250a86011405d800d111a07a41b98a82806309c4181811b0519001e00580070a0a001402185ad007e0bec017858113be239446886990062047a01fc271008500c61b281070b5614ec14284d502ea07bc1e3806505e1001e018855d000a010c2d68107172209b4003802f007e1d3440887ff06460bec039858700ae1c3c38b820f01ea0fa41f386990d1e0f4c24b80f6807f16b4017800b172209b400280430b1e0f8c38787150e32234435d861905f6249c146811f030e02bc1a9849d06ea0dec25a8369007e02e4026845507da040c07d404d87ee2bd405183230d51001e0058b9104da00c400280430b5a041c01780070bee013407e40078aba1d74415881310b2201c17d80570b0e1c3c38b80f50d321a3c0038a688063002c28b875f09ba157400280430b5a041c5c8826d006200bc14380590e9a20443ff82fb0646109c1a985870e2a))) (q (ReplayFast.packedGroup 4 0x12c40038063000a041c298800305a610fc2248011015a000400a8086802305cc017400f80120064043800f015a0394005400f8012002c009801906020ab40088107010e003c50680e7013210fc0b387250e56028c30a861900f90066005800900260044063810701022834392864b0256003200ac00b13162dda005c00900b100160058757002900060028000802f02dc000401586620002006c2150001002e06580008013000409280170016003402380090b1e1c6430c8015020e02a4131833d000a027200bc125001a00242c7870d109e005402f827700e6005c012400d824a002400a807305a606c42c7870d109e01e2004c001024a00c4011800d008e161c38b88cb0e1a213c38a89ab0e1e1a64467801500be09dc083806d00e60064005807704fe00842bb83e907ce002451680650116025c046801d0316006c1a9816b03b208540258041025e047429181e100d100860378a2d01350066092800d0046161c38788cf0e1a213c00a805f04ee041c0368073039601e405480210aee005c032808b0a520062010c01500be161c039870f04ee01bc013809a802f000400b85a114590036092801500be09dc011810700da01cc2a3801300ca026c2c3870f0e1a1c64467806f109e1864006800b003a01e405481b50366074c5c1806a801b) (q (ReplayFast.packedGroup 2 0x39c00380f90159001e000801f000e041c001800b0012003401280e70a4a148c04c801702c2021a007c00b087e041a006c0090132007c00381070016000c00481370102285421f872901061a3c1a98999001a021a003c01f0012031a002c01f0016000400480b08007000400480a68003002c004800f036e) (ReplayFast.packedGroup 0 0x14001800b020e002404c8037003e001400080090006002c007800d004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h29 h32 h44 h48 h52 h58 h64 h100 h106 h107 h112 h113 h115 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u115 Z3036 115) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1051 u69 69) u93 93),(R u107 Z2205 107),Z3319⟩,⟨(R u71 (R Z314 u69 69) 71),(R u121 Z1252 121),(R u57 Z2497 57),Z3548⟩,⟨Z576,(R u32 (R u29 Z1485 29) 32),Z2782,Z3831⟩,⟨(R u65 Z832 65),Z1866,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123),(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4138,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),Z2283,Z3353⟩,⟨(R u65 Z396 65),Z1312,(R (R Z2592 u113 113) u122 122),Z3616⟩,⟨(R u6 Z651 6),Z1534,Z2806,Z3874⟩,⟨Z880,(R u6 Z1925 6),(R u57 Z3110 57),Z3981⟩⟩,⟨⟨Z161,(R u7 Z1130 7),(R u48 Z2333 48),Z3422⟩,⟨Z453,Z1360,Z2691,Z3672⟩,⟨(R u7 Z694 7),Z1640,(R u127 Z2847 127),Z3905⟩,⟨(R u115 Z933 115),(R u71 Z1991 71),(R Z3182 u64 64),Z4009⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1178 32),(R u107 Z2419 107),Z3500⟩,⟨(R u107 Z510 107),Z1417,Z2755,Z3776⟩,⟨(R u32 Z751 32),(R u106 Z1724 106),Z2907,Z3933⟩,⟨Z981,(R u48 Z2025 48),(R u127 Z3247 127),(R Z4036 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1067 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3323⟩,⟨(R u7 (R u6 Z318 6) 7),Z1269,Z2548,Z3566⟩,⟨Z580,(R u29 Z1491 29),Z2788,Z3837⟩,⟨Z847,Z1889,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3965⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4151,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),Z2300,Z3376⟩,⟨(R u65 Z408 65),(R Z1320 u122 122),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3620⟩,⟨(R u70 Z667 70),(R u32 Z1540 32),(R (R Z2832 u51 51) u63 63),Z3878⟩,⟨Z889,(R u70 Z1941 70),(R u57 (R u29 Z3123 29) 57),Z3985⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1148 71),(R u106 Z2360 106),Z3433⟩,⟨(R u106 Z463 106),(R Z1371 u123 123),Z2716,Z3706⟩,⟨(R u7 Z706 7),Z1661,Z2863,Z3909⟩,⟨Z945,(R u71 Z2000 71),Z3199,Z4015⟩⟩,⟨⟨(R u7 Z287 7),(R Z1210 u96 96),(R u127 (R u107 Z2425 107) 127),Z3510⟩,⟨(R u107 Z519 107),(R Z1424 u96 96),Z2759,Z3803⟩,⟨(R (R Z789 u96 96) u112 112),Z1746,(R u57 Z2919 57),Z3939⟩,⟨Z1001,(R u57 Z2083 57),(R u127 Z3257 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1074 6),(R u107 (R u106 Z2253 106) 107),Z3331⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1295 u28 28) u58 58),(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨(R Z602 u5 5),(R u32 Z1496 32),Z2793,Z3860⟩,⟨Z858,(R Z1901 u69 69),Z3095,Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4162,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),(R Z2323 u105 105),Z3384⟩,⟨Z424,(R Z1343 u28 28),(R u115 Z2674 115),Z3641⟩,⟨(R u70 Z674 70),(R u127 Z1579 127),(R u127 (R u115 Z2837 115) 127),Z3897⟩,⟨Z898,(R u70 Z1950 70),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1155 71),Z2365,Z3439⟩,⟨Z477,Z1403,Z2742,Z3756⟩,⟨(R u71 Z723 71),(R (R Z1687 u105 105) u113 113),(R Z2882 u52 52),Z3921⟩,⟨Z963,Z2011,(R Z3206 u122 122),Z4023⟩⟩,⟨⟨(R u71 Z302 71),(R u57 (R u29 Z1223 29) 57),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3517⟩,⟨(R (R Z550 u28 28) u44 44),(R u29 Z1450 29),Z2765,Z3821⟩,⟨(R u1 Z800 1),(R u115 (R u107 Z1789 107) 115),(R u57 Z2923 57),Z3943⟩,⟨(R u29 Z1013 29),(R u106 Z2158 106),(R u127 (R Z3262 u123 123) 127),(R Z4051 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1086 70),Z2277,Z3339⟩,⟨(R u1 Z373 1),Z1300,Z2586,Z3591⟩,⟨(R u6 Z642 6),Z1525,Z2802,Z3864⟩,⟨Z868,(R u6 Z1920 6),(R (R Z3100 u122 122) u123 123),Z3975⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1122 7),(R Z2328 u105 105),Z3390⟩,⟨(R Z446 u42 42),(R Z1347 u28 28),(R u115 Z2680 115),Z3654⟩,⟨Z682,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u127 Z2841 127),Z3901⟩,⟨(R Z921 u51 51),(R u7 Z1967 7),Z3158,Z4005⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1168 32),Z2382,Z3488⟩,⟨Z503,Z1410,(R Z2751 u113 113),Z3761⟩,⟨(R u71 Z730 71),Z1699,Z2890,Z3929⟩,⟨(R (R Z976 u28 28) u52 52),Z2017,(R u127 Z3240 127),Z4029⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z1231 57),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3531⟩,⟨Z556,Z1481,Z2771,Z3827⟩,⟨(R u65 Z821 65),(R (R Z1824 u44 44) u52 52),(R u57 Z2927 57),Z3947⟩,⟨Z1031,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u127 Z3295 127),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4070,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,(R u107 Z2214 107),Z3320⟩,⟨Z315,(R u121 Z1257 121),(R u57 Z2505 57),Z3550⟩,⟨Z577,(R u29 Z1487 29),Z2783,Z3832⟩,⟨(R u65 Z835 65),Z1869,(R u57 Z3003 57),(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4148,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),Z2289,Z3372⟩,⟨(R u65 Z399 65),(R Z1317 u122 122),(R u115 Z2626 115),Z3617⟩,⟨(R u6 Z653 6),(R u32 (R u29 Z1535 29) 32),Z2809,Z3875⟩,⟨Z882,Z1926,(R u57 Z3111 57),Z3982⟩⟩,⟨⟨Z162,(R u71 Z1142 71),(R u48 Z2343 48),Z3424⟩,⟨(R u106 Z454 106),Z1362,(R Z2699 u100 100),Z3675⟩,⟨(R u7 Z700 7),(R u1 Z1644 1),(R u127 (R u115 Z2849 115) 127),Z3906⟩,⟨(R u115 Z937 115),(R u71 Z1993 71),(R (R Z3184 u58 58) u64 64),Z4010⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1181 32),(R u127 (R u107 Z2420 107) 127),Z3501⟩,⟨Z512,Z1421,Z2756,Z3778⟩,⟨(R u48 Z752 48),(R u106 Z1727 106),Z2908,Z3934⟩,⟨Z986,(R u48 Z2028 48),(R u127 Z3251 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4075,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R (R u107 Z2221 107) u123 123),Z3325⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R Z1291 u28 28) u58 58),Z2551,Z3568⟩,⟨(R u29 Z590 29),(R u32 Z1492 32),Z2790,Z3854⟩,⟨Z849,Z1892,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3966⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4158,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),Z2302,Z3378⟩,⟨(R u65 Z411 65),(R Z1321 u122 122),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3629⟩,⟨(R u70 Z668 70),(R u29 Z1545 29),(R u115 Z2833 115),Z3879⟩,⟨Z892,(R u70 Z1944 70),(R u57 (R u29 Z3124 29) 57),Z3986⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1150 71),(R u106 Z2361 106),Z3434⟩,⟨(R u106 Z466 106),(R Z1372 u123 123),Z2721,Z3733⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),Z2875,Z3910⟩,⟨Z951,(R u71 Z2002 71),Z3200,Z4016⟩⟩,⟨⟨(R u7 Z295 7),(R Z1213 u96 96),(R u127 (R u107 Z2427 107) 127),Z3512⟩,⟨Z521,(R Z1426 u96 96),Z2760,Z3806⟩,⟨Z792,(R (R Z1772 u43 43) u51 51),(R u57 Z2920 57),Z3940⟩,⟨Z1002,(R (R Z2086 u42 42) u43 43),(R u127 (R Z3258 u123 123) 127),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4109 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R u107 Z2259 107),Z3333⟩,⟨(R u71 (R u70 Z345 70) 71),Z1296,(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨Z607,(R u32 Z1497 32),Z2794,Z3861⟩,⟨Z860,(R Z1902 u69 69),Z3096,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4163,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),(R Z2324 u105 105),Z3385⟩,⟨Z427,(R Z1344 u28 28),(R u115 Z2675 115),Z3644⟩,⟨(R u70 Z676 70),(R (R Z1581 u93 93) u96 96),(R u115 Z2838 115),Z3898⟩,⟨Z900,(R u70 Z1951 70),(R u127 (R u121 Z3142 121) 127),Z3998⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1156 71),(R u106 Z2372 106),Z3441⟩,⟨Z480,Z1404,(R Z2747 u113 113),Z3757⟩,⟨(R u71 Z726 71),Z1693,(R (R Z2884 u52 52) u64 64),Z3922⟩,⟨(R Z972 u28 28),(R u48 Z2013 48),(R Z3207 u122 122),Z4025⟩⟩,⟨⟨(R u71 Z303 71),(R u57 Z1225 57),(R u48 (R Z2457 u44 44) 48),Z3521⟩,⟨(R (R Z551 u28 28) u44 44),(R u29 Z1451 29),Z2766,Z3823⟩,⟨(R u1 Z802 1),Z1812,(R u57 Z2924 57),Z3944⟩,⟨(R u29 Z1019 29),(R u106 Z2161 106),(R u127 (R Z3263 u123 123) 127),Z4054⟩⟩⟩,⟨⟨⟨⟨Z35,Z4135,Z35,Z35⟩,(R u70 Z1089 70),Z2278,Z3341⟩,⟨(R u1 Z377 1),Z1301,(R (R Z2588 u113 113) u122 122),Z3596⟩,⟨(R u6 Z644 6),Z1526,Z2803,Z3866⟩,⟨Z875,(R u6 Z1921 6),(R (R Z3101 u122 122) u123 123),Z3976⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1124 7),Z2329,Z3412⟩,⟨Z448,Z1349,(R u115 Z2682 115),Z3656⟩,⟨Z686,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u127 (R u115 Z2843 115) 127),Z3902⟩,⟨(R Z923 u51 51),(R u7 Z1974 7),(R (R Z3179 u58 58) u64 64),Z4006⟩⟩,⟨⟨(R u70 Z275 70),Z1170,(R u48 Z2384 48),Z3489⟩,⟨(R u107 Z504 107),Z1411,(R Z2752 u113 113),Z3762⟩,⟨(R u71 Z732 71),Z1705,Z2896,Z3930⟩,⟨(R (R Z977 u28 28) u52 52),(R u48 Z2019 48),(R u127 Z3241 127),Z4030⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1232 57),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3545⟩,⟨Z563,(R u32 (R u29 Z1482 29) 32),Z2776,Z3828⟩,⟨(R u65 Z824 65),(R (R Z1825 u44 44) u52 52),(R u57 Z2928 57),Z3948⟩,⟨Z1034,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3316 u96 96) u112 112),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3321⟩,⟨(R u7 (R u6 Z316 6) 7),(R u121 Z1258 121),(R u57 Z2506 57),Z3563⟩,⟨Z578,(R u29 Z1488 29),Z2784,Z3833⟩,⟨(R Z840 u113 113),Z1884,Z3052,Z3961⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4149,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),Z2297,Z3373⟩,⟨(R u65 Z402 65),(R Z1318 u122 122),(R u115 Z2630 115),Z3618⟩,⟨(R u70 Z661 70),(R u32 (R u29 Z1536 29) 32),Z2810,Z3876⟩,⟨Z884,(R u70 Z1938 70),(R u57 (R u29 Z3112 29) 57),Z3983⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1144 71),(R u48 Z2345 48),Z3425⟩,⟨(R u106 Z457 106),Z1365,Z2700,Z3677⟩,⟨(R u7 Z703 7),(R u1 Z1649 1),(R u127 (R u115 Z2850 115) 127),Z3907⟩,⟨(R u115 Z939 115),(R u71 Z1997 71),Z3187,Z4011⟩⟩,⟨⟨(R u7 Z285 7),Z1186,(R u107 Z2421 107),Z3505⟩,⟨(R u107 Z513 107),(R Z1422 u96 96),Z2757,Z3780⟩,⟨(R u48 (R u32 Z755 32) 48),(R u106 Z1736 106),Z2909,Z3935⟩,⟨Z998,(R (R Z2059 u100 100) u112 112),(R u127 Z3252 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4104 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3327⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1292 u28 28) u58 58),Z2560,Z3569⟩,⟨(R u29 Z596 29),(R u32 Z1493 32),Z2791,Z3858⟩,⟨Z854,Z1895,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3969⟩⟩,⟨⟨⟨Z88,Z4159,Z88,Z88⟩,Z1105,Z2304,Z3380⟩,⟨(R Z417 u105 105),Z1322,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3632⟩,⟨(R u70 Z670 70),(R u29 Z1546 29),(R u127 Z2834 127),Z3881⟩,⟨Z894,(R u70 Z1947 70),(R u127 (R u121 Z3132 121) 127),(R Z3991 u100 100)⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1152 71),(R u106 Z2362 106),Z3436⟩,⟨Z468,(R Z1373 u123 123),Z2722,Z3735⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),(R (R Z2880 u52 52) u64 64),(R Z3915 u100 100)⟩,⟨Z952,(R u71 Z2003 71),Z3204,Z4017⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1216,(R u48 Z2439 48),Z3514⟩,⟨Z527,(R Z1427 u96 96),Z2762,Z3817⟩,⟨(R u1 Z795 1),(R u115 Z1784 115),(R u57 Z2921 57),Z3941⟩,⟨Z1003,(R u106 Z2154 106),(R u127 (R Z3259 u123 123) 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4110 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R u106 Z2265 106),Z3335⟩,⟨Z368,Z1297,(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨Z619,Z1499,Z2796,Z3862⟩,⟨Z863,Z1905,Z3098,Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4165,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1118 7),(R Z2325 u105 105),Z3386⟩,⟨Z433,(R Z1345 u28 28),(R u115 Z2677 115),Z3645⟩,⟨(R u70 Z677 70),(R u32 Z1595 32),(R u115 Z2839 115),Z3899⟩,⟨Z903,Z1958,(R u127 (R u121 Z3143 121) 127),Z4001⟩⟩,⟨⟨(R u70 Z272 70),Z1158,(R u106 Z2374 106),Z3445⟩,⟨(R Z496 u43 43),Z1405,(R Z2748 u113 113),Z3759⟩,⟨(R u71 Z727 71),Z1694,(R (R Z2885 u52 52) u64 64),Z3925⟩,⟨(R (R Z973 u28 28) u52 52),Z2014,(R Z3209 u122 122),Z4027⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z1226 57),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3522⟩,⟨(R (R Z552 u28 28) u44 44),(R u29 Z1453 29),Z2768,Z3825⟩,⟨(R u1 Z804 1),(R (R Z1820 u44 44) u52 52),(R u57 Z2925 57),Z3945⟩,⟨(R u29 Z1022 29),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u127 Z3291 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4136,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),Z2280,Z3351⟩,⟨(R u1 Z379 1),Z1303,(R (R Z2589 u113 113) u122 122),Z3613⟩,⟨(R u6 Z647 6),(R (R Z1528 u93 93) u96 96),Z2804,Z3868⟩,⟨Z876,(R u6 Z1923 6),(R (R Z3102 u122 122) u123 123),Z3979⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1127 7),(R u48 Z2331 48),Z3415⟩,⟨Z450,Z1353,Z2684,Z3658⟩,⟨(R u7 Z688 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u115 Z2844 115),Z3903⟩,⟨(R u115 Z928 115),(R u7 Z1976 7),(R (R Z3180 u58 58) u64 64),Z4007⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1172 32),(R u48 Z2386 48),Z3491⟩,⟨Z506,Z1415,Z2753,Z3763⟩,⟨Z739,(R Z1715 u42 42),Z2903,Z3931⟩,⟨Z978,(R u48 Z2022 48),(R u127 Z3245 127),Z4032⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1246 121),(R u57 Z2493 57),Z3546⟩,⟨Z574,(R u32 (R u29 Z1483 29) 32),Z2780,Z3829⟩,⟨(R u65 Z826 65),Z1852,(R (R u57 Z2929 57) u58 58),Z3949⟩,⟨Z1037,(R u107 Z2201 107),Z3317,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4073,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1063 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3322⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1263 u93 93),Z2541,Z3564⟩,⟨Z579,(R u29 Z1490 29),Z2787,Z3835⟩,⟨Z845,Z1886,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4150,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z2299,Z3375⟩,⟨(R u65 Z405 65),(R Z1319 u122 122),(R u115 Z2639 115),Z3619⟩,⟨(R u70 Z664 70),(R u32 (R u29 Z1537 29) 32),(R (R Z2831 u51 51) u63 63),Z3877⟩,⟨Z886,(R u70 Z1940 70),(R u57 Z3122 57),Z3984⟩⟩,⟨⟨(R Z190 u100 100),(R u71 Z1146 71),(R Z2354 u42 42),Z3427⟩,⟨(R u106 Z460 106),(R Z1370 u123 123),Z2704,Z3697⟩,⟨(R u7 Z704 7),(R u1 Z1650 1),Z2859,Z3908⟩,⟨(R u115 Z942 115),(R u71 Z1999 71),Z3198,Z4012⟩⟩,⟨⟨(R u7 Z286 7),Z1196,(R u127 Z2422 127),Z3509⟩,⟨(R u107 Z516 107),(R Z1423 u96 96),Z2758,Z3801⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1742 u100 100),Z2910,Z3936⟩,⟨Z1000,(R u57 Z2081 57),(R u127 Z3253 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4106 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1073 6),(R u107 (R u106 Z2252 106) 107),Z3328⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1293 u28 28) u58 58),(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨(R u29 Z599 29),(R u32 Z1494 32),Z2792,Z3859⟩,⟨Z856,(R Z1900 u69 69),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4160,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,Z2311,Z3382⟩,⟨Z421,Z1339,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3635⟩,⟨(R u70 Z673 70),(R u127 Z1578 127),Z2835,Z3896⟩,⟨Z896,(R u70 Z1949 70),(R u121 Z3136 121),(R Z3992 u100 100)⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1153 71),Z2363,Z3437⟩,⟨Z474,(R Z1374 u123 123),Z2729,Z3746⟩,⟨(R u71 Z721 71),(R u65 Z1679 65),(R (R Z2881 u52 52) u64 64),(R Z3916 u100 100)⟩,⟨Z957,(R u71 Z2004 71),(R Z3205 u122 122),(R Z4020 u100 100)⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z1220 57),(R u48 Z2444 48),Z3515⟩,⟨Z532,(R u29 Z1449 29),Z2764,Z3820⟩,⟨(R u1 Z798 1),(R u115 (R u107 Z1786 107) 115),(R u57 Z2922 57),Z3942⟩,⟨Z1004,(R u106 Z2156 106),(R u127 (R Z3260 u123 123) 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4111 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1079,Z2276,Z3337⟩,⟨(R u1 Z370 1),Z1298,Z2579,Z3589⟩,⟨(R (R Z627 u69 69) u93 93),Z1500,Z2797,Z3863⟩,⟨Z866,(R u6 Z1918 6),(R (R Z3099 u122 122) u123 123),Z3974⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1120 7),(R Z2327 u105 105),Z3388⟩,⟨(R Z443 u42 42),(R Z1346 u28 28),(R u115 Z2678 115),Z3653⟩,⟨(R u70 Z679 70),(R u32 (R Z1608 u28 28) 32),(R u127 Z2840 127),Z3900⟩,⟨Z919,(R u7 Z1962 7),(R u121 Z3148 121),Z4002⟩⟩,⟨⟨(R u70 Z273 70),Z1163,(R Z2379 u112 112),Z3446⟩,⟨(R Z500 u43 43),Z1409,Z2750,Z3760⟩,⟨(R u71 Z729 71),Z1696,Z2887,Z3926⟩,⟨(R (R Z975 u28 28) u52 52),(R u48 Z2016 48),(R u127 Z3239 127),Z4028⟩⟩,⟨⟨(R u71 Z309 71),(R u57 (R u29 Z1229 29) 57),(R (R u48 Z2459 48) u64 64),Z3524⟩,⟨(R (R Z553 u28 28) u44 44),(R u29 Z1454 29),Z2770,Z3826⟩,⟨(R u1 Z806 1),(R (R Z1823 u44 44) u52 52),(R u57 Z2926 57),Z3946⟩,⟨(R Z1027 u5 5),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u127 Z3292 127),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4137,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),Z2281,Z3352⟩,⟨(R u1 Z383 1),Z1309,(R (R Z2591 u113 113) u122 122),Z3615⟩,⟨(R u6 Z650 6),(R (R Z1531 u93 93) u96 96),Z2805,Z3873⟩,⟨Z878,(R u6 Z1924 6),Z3105,Z3980⟩⟩,⟨⟨Z141,(R u7 Z1129 7),(R u48 Z2332 48),Z3417⟩,⟨(R u106 Z451 106),Z1356,Z2688,Z3660⟩,⟨(R u7 Z691 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u115 Z2845 115),Z3904⟩,⟨(R u115 Z931 115),(R u7 Z1978 7),(R (R Z3181 u58 58) u64 64),Z4008⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1174 32),(R (R Z2408 u43 43) u63 63),Z3498⟩,⟨(R u107 Z507 107),Z1416,Z2754,Z3764⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1718 u42 42),Z2906,Z3932⟩,⟨Z979,Z2023,(R u127 Z3246 127),Z4033⟩⟩,⟨⟨(R u71 Z313 71),(R u121 Z1251 121),(R u57 Z2496 57),Z3547⟩,⟨Z575,(R u32 (R u29 Z1484 29) 32),Z2781,Z3830⟩,⟨(R u65 Z830 65),Z1860,(R u121 Z2941 121),Z3950⟩,⟨Z1043,(R u107 Z2203 107),Z3318,(R Z4065 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
