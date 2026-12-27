import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2438093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930605) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 3244399) (lf 15369281699) (lf 15369281699)) (lf 139101174472861) (lf 14832836757)) (node (node (lf 253969) (lf 9372026984762366017710) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 15704580202) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 139104060407996) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 138550679928886) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 15504007363)) (node (node (lf 12684861589) (lf 3227927) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 14832738507) (lf 62129454243881))) (node (node (node (lf 873787397950718084) (lf 139104396091597) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 10201636888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 51682952658966)) (node (node (lf 1695903) (lf 141303419363565) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 12886089792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 14967070927)) (node (node (lf 119307817394327) (lf 140204310257855) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (lf 119310502125705) (lf 130307497681093)) (node (node (lf 10805829783) (lf 3211559) (lf 10805829783) (lf 10805829783)) (lf 864792845495894168) (lf 7449731147) (lf 132506789404873))) (node (node (node (lf 1237127) (lf 62129856897103) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 15436128358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117023) (lf 423388948615282762)) (node (node (lf 3422740499) (lf 9445818464107210014928) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 14966988961)) (node (node (lf 10404369013426501156891) (lf 17248952513) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12617973924) (lf 126459138850916) (lf 12617973924) (lf 12617973924)) (lf 12175328513094859710530) (lf 495453140528414758)) (node (node (lf 10805829789) (lf 3277107) (lf 10805829789) (lf 10805829789)) (lf 105016045559979) (lf 62127843434569) (lf 59930564976683))) (node (node (node (lf 368645) (lf 140203907735787) (lf 368645) (lf 368645)) (node (lf 101716705222823) (lf 11275395112) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260897) (lf 990912328639266970)) (node (node (lf 10537345173) (lf 16577781943) (lf 10537345173) (lf 10537345173)) (node (lf 4228243495) (lf 109962437656616) (lf 4228243495) (lf 4228243495)) (lf 4899528771) (lf 1153042465383121056)) (node (node (lf 2214830107) (lf 3227913) (lf 2214830107) (lf 2214830107)) (lf 135802505339063) (lf 1053962173263995074) (lf 135805726941351)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 680003) (lf 1062978719843958954)))) (node (node (node (node (lf 548883) (lf 132507057873125) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 3252619) (lf 15369347237) (lf 15369347237)) (lf 1564735) (lf 120960776290452)) (node (node (lf 385031) (lf 9372022478413690945710) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 16912539772) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728417) (lf 16980353229)) (node (node (lf 819742003734659206) (lf 8523726910) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 57729796874249) (lf 8634112179769926238370)) (node (node (lf 1302559) (lf 3244315) (lf 1302559) (lf 1302559)) (lf 4362543129) (lf 15906513101) (lf 7584161893))) (node (node (node (lf 303109) (lf 9298240007368016167116) (lf 303109) (lf 303109)) (node (lf 127004935774371) (lf 12214902838) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 5973286937)) (node (node (lf 139273) (lf 132507192074417) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 5570650179) (lf 17114587295)) (node (node (lf 6789122479188201341064) (lf 1153061708849987774) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 125357748158536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 14027448523) (lf 132506789388457))) (node (node (node (lf 40134926082057) (lf 69826438324327) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 16107217008) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866543) (lf 423388398255423514)) (node (node (lf 10403094675) (lf 9445818464106941382832) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 11953832472922519257092) (lf 17248788689)) (node (node (lf 102814874558611) (lf 3195139) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442385556) (lf 139653278580836) (lf 103366442385556) (lf 103366442385556)) (lf 120410416455883) (lf 495452590436827174)) (node (node (lf 12953329821) (lf 3277117) (lf 12953329821) (lf 12953329821)) (lf 104466222637226) (lf 14027448525) (lf 486447590205374506))) (node (node (node (lf 630829) (lf 132507192058063) (lf 630829) (lf 630829)) (node (lf 128105521160357) (lf 12483354682) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533920) (lf 68725718605853)) (node (node (lf 1237015) (lf 8389492828) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 6912811079) (lf 6778806339)) (node (node (lf 4093911069) (lf 3260685) (lf 4093911069) (lf 4093911069)) (lf 105015642742935) (lf 5167996997) (lf 9076870068535266394278)) (node (node (lf 1017906985415508131) (lf 3342667) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 106115557187757) (lf 1794259) (lf 68727060930667)))) (node (node (node (node (lf 1335429) (lf 139104127639781) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 1105925) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 6376071191)) (node (node (lf 9961593105864873607174) (lf 62129856716849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 48930482233367) (lf 141304358953199) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494649641645491191824) (lf 131953878499386) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 3837319128084159954952) (lf 486445941139456068)) (node (node (lf 6375612447) (lf 3244321) (lf 6375612447) (lf 6375612447)) (lf 12416639129) (lf 8707854109071898132676) (lf 7047258153))) (node (node (node (lf 1351813) (lf 9298226494919463764140) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 12885991488) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405495) (lf 1777817)) (node (node (lf 1187977) (lf 132507057856689) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15436226662) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 14967087321)) (node (node (lf 7969822190145161576584) (lf 17249067261) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 1044961022799544484)) (node (node (lf 14966841503) (lf 3309867) (lf 14966841503) (lf 14966841503)) (lf 34638576115739) (lf 13893198023) (lf 1080992019110461608))) (node (node (node (lf 110512261243017) (lf 69826438324271) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325284) (lf 17046741118) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 945840594210685075) (lf 679987) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1433647) (lf 126454038577176) (lf 1433647) (lf 1433647)) (lf 13758931139) (lf 14564335777)) (node (node (lf 120407194820755) (lf 3260675) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (lf 129207314784459) (lf 131407277777095)) (node (node (lf 2617548835) (lf 3350935) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 16174948559) (lf 130307900137643))) (node (node (node (lf 1679505) (lf 140203773485287) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 13422878792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 1810651)) (node (node (lf 2080579607) (lf 68726725247036) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 6913024035)) (node (node (lf 6241624093) (lf 3211535) (lf 6241624093) (lf 6241624093)) (lf 1107989974287310998) (lf 6241787981) (lf 9076870067985174806694)) (node (node (lf 55528357437477) (lf 3178845) (lf 55528357437477) (lf 55528357437477)) (lf 12685107357) (lf 14698569875) (lf 59930565189709)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 1187845) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956079) (lf 6375923735)) (node (node (lf 1302663) (lf 508967238281003056) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 12215001142) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 69825364451407)) (node (node (lf 3246879172297385738248) (lf 141304358887615) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 132503030849705) (lf 119859653066816) (lf 132503030849705) (lf 132503030849705)) (lf 110514274869385) (lf 486445941139210276)) (node (node (lf 6375596055) (lf 3195173) (lf 6375596055) (lf 6375596055)) (lf 12953526441) (lf 6376005711) (lf 7047028777))) (node (node (node (lf 188423) (lf 69826572574827) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 14630821978) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372719) (lf 52233044189259)) (node (node (lf 1204243) (lf 141303419314385) (lf 1204243) (lf 1204243)) (node (lf 3984766962290204688420) (lf 16107315312) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 15235342531) (lf 14967054545)) (node (node (lf 50031738740763) (lf 17249067201) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685090981) (lf 128657491050586) (lf 12685090981) (lf 12685090981)) (lf 58829979623499) (lf 61029942616103)) (node (node (lf 35736342749209) (lf 3309873) (lf 35736342749209) (lf 35736342749209)) (lf 279256166205636634) (lf 16040714439) (lf 1925227))) (node (node (node (lf 237585) (lf 110621361578709332567638062) (lf 237585) (lf 237585)) (node (lf 3837174995301750308872) (lf 1187975) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9371810785588483047582) (lf 120410684874907)) (node (node (lf 10268876947) (lf 1859795) (lf 10268876947) (lf 10268876947)) (node (lf 7449485359) (lf 139648178307096) (lf 7449485359) (lf 7449485359)) (lf 15369576645) (lf 999920078052524192)) (node (node (lf 981871590655615122) (lf 3326211) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 279253966913847318) (lf 138554572243056) (lf 279253966913847318) (lf 279253966913847318)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 3422871587) (lf 3293509) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 16174948553) (lf 129207851638955))) (node (node (node (lf 1417373) (lf 140203773485231) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15301927012) (lf 1400875) (lf 1400875)) (lf 106115691389089) (lf 14832853197)) (node (node (lf 3691175955) (lf 140754468831452) (lf 3691175955) (lf 3691175955)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (lf 927851487757353094) (lf 15772459235)) (node (node (lf 14832345243) (lf 3326223) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 7315628109) (lf 57731273498697)) (node (node (lf 11342749859) (lf 3318163) (lf 11342749859) (lf 11342749859)) (lf 12953559213) (lf 14832787653) (lf 68727060930661))))) (node (node (node (node (node (lf 286725) (lf 68726792429645) (lf 286725) (lf 286725)) (node (lf 11611218085) (lf 3285391) (lf 11611218085) (lf 11611218085)) (lf 16980091053) (lf 14564237461)) (node (node (lf 385041) (lf 8855513644349823500462) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 16107044871) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 1810637)) (node (node (lf 100615985488019) (lf 2089087) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 139650191573046) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453701) (lf 15504007331)) (node (node (lf 14832345237) (lf 3277079) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 15906480331) (lf 7047274569))) (node (node (node (lf 1089541) (lf 139104396091565) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 11274616837) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 51682550005782)) (node (node (lf 1695919) (lf 132507192107185) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 13422362641) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 17114587355)) (node (node (lf 119309428007063) (lf 140203773386943) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607913) (lf 138551351017536) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035269) (lf 125909316706469)) (node (node (lf 12819112095) (lf 3227943) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 1368199) (lf 62129856897071) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 15704342533) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 423388948615282714)) (node (node (lf 5570224147) (lf 9445818464107210014896) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 17248805025)) (node (node (lf 87421711769747) (lf 1157564759124345024) (lf 87421711769747) (lf 87421711769747)) (node (lf 12617973908) (lf 128658162139236) (lf 12617973908) (lf 12617973908)) (lf 12175328519692063703115) (lf 4058752127208773959718)) (node (node (lf 10805829785) (lf 3309875) (lf 10805829785) (lf 10805829785)) (lf 105016045559963) (lf 62127843418185) (lf 61030076801099))) (node (node (node (lf 630789) (lf 132507192090831) (lf 630789) (lf 630789)) (node (lf 128104984289447) (lf 12214255623) (lf 128104984289447) (lf 128104984289447)) (lf 35738356162593) (lf 999919527894007962)) (node (node (lf 10537345173) (lf 139654554501302) (lf 10537345173) (lf 10537345173)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 1859683)) (node (node (lf 4093878299) (lf 3178765) (lf 4093878299) (lf 4093878299)) (lf 101717107859607) (lf 1053962173398212802) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3342663) (lf 11476983971) (lf 11476983971)) (lf 11658630518499585654812) (lf 679955) (lf 1071985919098699946)))) (node (node (node (node (lf 548899) (lf 139104396091627) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 3187075) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 118761350267028)) (node (node (lf 385055) (lf 1974385) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 17046683655) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 16980353181)) (node (node (lf 1253401) (lf 8523595838) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 3837319128084159971396) (lf 1876069)) (node (node (lf 2214846491) (lf 3277083) (lf 2214846491) (lf 2214846491)) (lf 3825541145) (lf 14832738501) (lf 62129454227529))) (node (node (node (lf 565253) (lf 9298240007368016167084) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 12482723845) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 729113)) (node (node (lf 270353) (lf 132507191877809) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 3615931174303144902723) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 1153061708313116862) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 126457259802696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (lf 33539064487979) (lf 14027448519) (lf 128108474212521))) (node (node (node (lf 79790579942186610048679940) (lf 61030076833871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 16912449541) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866527) (lf 122610379350227)) (node (node (lf 10403111059) (lf 9445818463007429755056) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (lf 11953940561512599404548) (lf 14832771233)) (node (node (lf 120407060603027) (lf 3219847) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 128658296356966) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 131407277777123)) (node (node (lf 12953329817) (lf 3162431) (lf 12953329817) (lf 12953329817)) (lf 104466222637210) (lf 132505178595533) (lf 495454789460115498))) (node (node (node (lf 9887797121271134814212) (lf 132507192058031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 12885426183) (lf 128105521225897) (lf 128105521225897)) (lf 292768064398032928) (lf 1567303803656044572)) (node (node (lf 30238247673875) (lf 8389492796) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 6912794691) (lf 6778806307)) (node (node (lf 6241394717) (lf 3293453) (lf 6241394717) (lf 6241394717)) (lf 135802505322663) (lf 6241755211) (lf 8781695141208057757862)) (node (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 1728707) (lf 62129722712141)))) (node (node (node (node (lf 1597573) (lf 130307900350669) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1089543) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 6376022087)) (node (node (lf 1302673) (lf 62129722695729) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 11274616849) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 6376087631)) (node (node (lf 31337759301641) (lf 141304358953183) (lf 31337759301641) (lf 31337759301641)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614661) (lf 486445941139456036)) (node (node (lf 2080595991) (lf 3277089) (lf 2080595991) (lf 2080595991)) (lf 106115288719529) (lf 1695823) (lf 7584161865))) (node (node (node (lf 1613957) (lf 9298240007367613317292) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 13422362629) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 14564270233)) (node (node (lf 1319057) (lf 141303419347153) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 14967087313)) (node (node (lf 7969822190145161560200) (lf 141304359002305) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 139651399532616) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 1062975421309026468)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576050203) (lf 14966972619) (lf 1049465172316979368))) (node (node (node (lf 6198790635083801870468) (lf 69826438291535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837138962656239321096) (lf 139271) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 9371810785588751548590) (lf 122610245066955)) (node (node (lf 1220629) (lf 6577340466) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 128653061865496) (lf 3288719403) (lf 3288719403)) (lf 15369543875) (lf 17248755873)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (node (lf 279253966913945638) (lf 131957099724906) (lf 279253966913945638) (lf 279253966913945638)) (lf 120410416439491) (lf 131407277777063)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 14027432137) (lf 131407411962059))) (node (node (node (lf 1286277) (lf 131407411994831) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 14630469639) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 14832853197)) (node (node (lf 3691192343) (lf 141304224653533) (lf 3691192343) (lf 3691192343)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 10805813403) (lf 3244303) (lf 10805813403) (lf 10805813403)) (lf 1107986675685179542) (lf 7315529805) (lf 1908841)) (node (node (lf 10773096719422698307588) (lf 3195229) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 16980091067) (lf 14832836819) (lf 59930565189677)))) (node (node (node (node (lf 1335443) (lf 139104396091621) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1089553) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 51682952757318)) (node (node (lf 1433735) (lf 508967238280806448) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 12482723857) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 69825364451359)) (node (node (lf 3246879176145877778440) (lf 141304358756543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035271) (lf 130307766132963)) (node (node (lf 6375858207) (lf 3227941) (lf 6375858207) (lf 6375858207)) (lf 12953526425) (lf 7449747535) (lf 132506789404901))) (node (node (node (lf 319495) (lf 62129856929871) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 15301640197) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372703) (lf 51133398278219)) (node (node (lf 1543675923) (lf 141303419314353) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 14161633475) (lf 17248805081)) (node (node (lf 50031738707987) (lf 17249050865) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090965) (lf 131956025983066) (lf 12685090965) (lf 12685090965)) (lf 58829979639883) (lf 56631493189671)) (node (node (lf 35736342732825) (lf 3162419) (lf 35736342732825) (lf 35736342732825)) (lf 279256166205571098) (lf 16040845519) (lf 61030211084363))) (node (node (node (lf 368657) (lf 110621361578709332299202606) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 10200743943) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 999920078253867210)) (node (node (lf 10537312403) (lf 16510632146) (lf 10537312403) (lf 10537312403)) (node (lf 3154468903) (lf 100066832859176) (lf 3154468903) (lf 3154468903)) (lf 15369609413) (lf 1153043565163249824)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 279253416822489110) (lf 139654083887216) (lf 279253416822489110) (lf 279253416822489110)) (lf 981897982156300482) (lf 131407143526599)) (node (node (lf 3422904355) (lf 3342661) (lf 3422904355) (lf 3422904355)) (lf 68723570860077) (lf 8855378520966094717072) (lf 1071986469458690250))) (node (node (node (lf 1679517) (lf 140203773452495) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 15435874311) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 16980353243)) (node (node (lf 3691241495) (lf 140754468831420) (lf 3691241495) (lf 3691241495)) (node (lf 8781505959783715651750) (lf 126456051843126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1035937878814244998) (lf 15369789635)) (node (node (lf 10805813397) (lf 3178773) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 3984911095072614334532) (lf 57731273498665)) (node (node (lf 125905424130211) (lf 3342701) (lf 125905424130211) (lf 125905424130211)) (lf 12953559197) (lf 14832787605) (lf 62129722662989))))) (node (node (node (node (node (lf 548869) (lf 68726792429613) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 3309935) (lf 125905692598437) (lf 125905692598437)) (lf 16980091037) (lf 14832672917)) (node (node (lf 647185) (lf 9372026984762365821102) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 16107233392) (lf 96218878664867) (lf 96218878664867)) (lf 106115557171361) (lf 2072797)) (node (node (lf 711652314142883974) (lf 69826438225983) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 14832607389) (lf 3162395) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 14027432133) (lf 7047274537))) (node (node (node (lf 73733) (lf 139104127590605) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 11275378728) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 1777753)) (node (node (lf 927837191354318982) (lf 141303419363561) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 13422960712) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 14967070879)) (node (node (lf 119307817394325) (lf 1153061708850118878) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 139650862661696) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455598217) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3309863) (lf 14966595743) (lf 14966595743)) (lf 34638710399027) (lf 7449731143) (lf 128108608430249))) (node (node (node (lf 1630343) (lf 69826572574799) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 15704563818) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309471) (lf 423388948615217178)) (node (node (lf 3025491222364862709779) (lf 8892402629997261095088) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 14832836817)) (node (node (lf 102815008792731) (lf 3162371) (lf 102815008792731) (lf 102815008792731)) (node (lf 12349374612) (lf 131956697071716) (lf 12349374612) (lf 12349374612)) (lf 12175328519692063694914) (lf 468430992672604198)) (node (node (lf 12953329823) (lf 3178813) (lf 12953329823) (lf 12953329823)) (lf 103916399583387) (lf 12396576851988690042896) (lf 495455339820105802))) (node (node (node (lf 368669) (lf 132507192090799) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 12214919222) (lf 128105521160359) (lf 128105521160359)) (lf 35738221944865) (lf 1810525)) (node (node (lf 1253525) (lf 2072701) (lf 1253525) (lf 1253525)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 5302198343) (lf 6913040483)) (node (node (lf 6241361947) (lf 3195149) (lf 6241361947) (lf 6241361947)) (lf 135802102669479) (lf 1679437) (lf 135805189808295)) (node (node (lf 15235080355) (lf 3162443) (lf 15235080355) (lf 15235080355)) (lf 11658900734477227884572) (lf 6107586627) (lf 1941613)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057873101) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 120960373522580)) (node (node (lf 647199) (lf 62129856946257) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 17046757502) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695665) (lf 16980353229)) (node (node (lf 18143619768329) (lf 69826371108926) (lf 18143619768329) (lf 18143619768329)) (node (lf 91880723694654925561987088) (lf 126456320278586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 3837319124235667931144) (lf 57731139018789)) (node (node (lf 2214846487) (lf 3178785) (lf 2214846487) (lf 2214846487)) (lf 12953526455) (lf 15906480325) (lf 62129454227497))) (node (node (node (lf 1122437) (lf 8855504637150434525356) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 5973286937)) (node (node (lf 401425) (lf 141303419347177) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 1148553160883421374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 1062977070778040516)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 14966989007) (lf 132506789159081))) (node (node (node (lf 79791760533807327459983364) (lf 61030076833839) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 16912523388) (lf 26940786647049) (lf 26940786647049)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 14161207443) (lf 811091) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 119856968712216) (lf 15906349229) (lf 15906349229)) (lf 13490495683) (lf 17248788641)) (node (node (lf 120409073885339) (lf 3227907) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680279) (lf 131956831289446) (lf 34638307680279) (lf 34638307680279)) (lf 120410282221763) (lf 128108608643239)) (node (node (lf 7084274890716363292816) (lf 3277119) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 14027448521) (lf 131407546245323))) (node (node (node (lf 1286289) (lf 140203907735759) (lf 1286289) (lf 1286289)) (node (lf 6789194545579406164104) (lf 12886007872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292766964886405152) (lf 1567320846287716380)) (node (node (lf 1677910035) (lf 8389361724) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 138549740404776) (lf 16040468655) (lf 16040468655)) (lf 6912860231) (lf 7181492323)) (node (node (lf 4093878293) (lf 3326221) (lf 4093878293) (lf 4093878293)) (lf 855785096552431766) (lf 7315497035) (lf 9076843046387410583718)) (node (node (lf 55528088969251) (lf 3211601) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 1728659) (lf 62129722712109)))) (node (node (node (node (lf 1204359) (lf 130307900350637) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1106053) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 6376022039)) (node (node (lf 1433745) (lf 62129722499121) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 11275477032) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 8523604059)) (node (node (lf 3246771085906328846344) (lf 141304358953151) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 106114751783085) (lf 139650460008506) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125765) (lf 468429893160960036)) (node (node (lf 4228112411) (lf 3326241) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 5436465227) (lf 7584161833))) (node (node (node (lf 1105927) (lf 1957999) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 13422862408) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 1450129) (lf 141303419347121) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 15704662122) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 17248805085)) (node (node (lf 1269787) (lf 17249067249) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 16040714443) (lf 1080992019110232232))) (node (node (node (lf 7379382255801213173892) (lf 69826438291503) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174991453258285064) (lf 1187847) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9371810785588751548574) (lf 122610245066907)) (node (node (lf 1243008891726479364) (lf 2023651) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 13758963909) (lf 17248690337)) (node (node (lf 120409073868947) (lf 3293443) (lf 120409073868947) (lf 120409073868947)) (node (lf 279253966913945622) (lf 138554169589866) (lf 279253966913945622) (lf 279253966913945622)) (lf 129206509461699) (lf 135805324288199)) (node (node (lf 3422855203) (lf 3195205) (lf 3422855203) (lf 3422855203)) (lf 35738222026797) (lf 132505178579145) (lf 131407411962027))) (node (node (node (lf 1417349) (lf 131407411994799) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 14630838362) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744829) (lf 16980353243)) (node (node (lf 30238650327059) (lf 141304224653501) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 10537361557) (lf 3260687) (lf 10537361557) (lf 10537361557)) (lf 1107989974220062870) (lf 6241755205) (lf 62129454243941)) (node (node (lf 10773348923200854310916) (lf 3277149) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139100906021037) (lf 14564352197) (lf 68726792478797)))) (node (node (node (node (lf 1597587) (lf 132507057823949) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1187973) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 51682952757270)) (node (node (lf 1695879) (lf 508967238012370992) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 12483436602) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 8523604047)) (node (node (lf 3246879176145877762056) (lf 140204310388959) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614601) (lf 128108474425541)) (node (node (lf 3468267126628559306774) (lf 3309861) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12416524441) (lf 5302214727) (lf 128108608659657))) (node (node (node (lf 581639) (lf 62129856929839) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 15301910628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117047) (lf 51133398278171)) (node (node (lf 3422724115) (lf 132506789224625) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 15235375299) (lf 14967054497)) (node (node (lf 10404224882845128286226) (lf 141304224686273) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416491669) (lf 138553095848026) (lf 12416491669) (lf 12416491669)) (lf 58829979607107) (lf 61029808136231)) (node (node (lf 10625473221738958618640) (lf 3195187) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 270248416591036442) (lf 8781650092566125297862) (lf 61030211084331))) (node (node (node (lf 630801) (lf 110621361574202983892762670) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 10201653272) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 999920078253867162)) (node (node (lf 10537312403) (lf 17114783975) (lf 10537312403) (lf 10537312403)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 1153043565163184288)) (node (node (lf 981886983952621714) (lf 3178761) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (lf 1053955576194228418) (lf 131407143526567)) (node (node (lf 6644129827) (lf 3162439) (lf 6644129827) (lf 6644129827)) (lf 68723570860061) (lf 1728595) (lf 1071986469458690218))) (node (node (node (lf 1679533) (lf 140203773452463) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 15436144742) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 14832853149)) (node (node (lf 84022336846697872777953286) (lf 140754468700348) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (lf 1035941177416278150) (lf 15369789603)) (node (node (lf 12684894365) (lf 3227925) (lf 12684894365) (lf 12684894365)) (lf 4362543159) (lf 14027432139) (lf 7584161895)) (node (node (lf 11611185315) (lf 3162479) (lf 11611185315) (lf 11611185315)) (lf 16980123837) (lf 14161584277) (lf 62129722662957))))) (node (node (node (node (node (lf 286727) (lf 110016382146554406048989228) (lf 286727) (lf 286727)) (node (lf 15369314469) (lf 3342703) (lf 15369314469) (lf 15369314469)) (lf 9298023808194401632412) (lf 120960776290500)) (node (node (lf 253959) (lf 9372026984762097385646) (lf 253959) (lf 253959)) (node (lf 102816082665643) (lf 16912449543) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 1810589)) (node (node (lf 819742003801809030) (lf 8523726942) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 8117414157133615939732) (lf 3195163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543145) (lf 14832771277) (lf 57731273269289))) (node (node (node (lf 172037) (lf 139104127590573) (lf 172037) (lf 172037)) (node (lf 100616656707747) (lf 12214255621) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 729161)) (node (node (lf 1187857) (lf 132507192074449) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 17114587343)) (node (node (lf 119309428007061) (lf 1153061708850118846) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855234388183685070992) (lf 119860189937736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3326247) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 7449862223) (lf 132506789388489))) (node (node (node (lf 1122313) (lf 69826572574767) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 16107044869) (lf 22542605918217) (lf 22542605918217)) (lf 140200551866551) (lf 414381199000682522)) (node (node (lf 10134659219) (lf 9445818464107209818288) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 55530505183301) (lf 17248788697)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (node (lf 12617810068) (lf 138553766936676) (lf 12617810068) (lf 12617810068)) (lf 113813212455107) (lf 495453140528185382)) (node (node (lf 10805813401) (lf 3195197) (lf 10805813401) (lf 10805813401)) (lf 105015911211163) (lf 12396716465226540220432) (lf 495455339820105770))) (node (node (node (lf 630813) (lf 140203907735783) (lf 630813) (lf 630813)) (node (lf 128104984289445) (lf 12482723847) (lf 128104984289445) (lf 128104984289445)) (lf 292768064666533936) (lf 68725718605901)) (node (node (lf 1286293) (lf 68726792364093) (lf 1286293) (lf 1286293)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 7181475939)) (node (node (lf 2214830101) (lf 3244301) (lf 2214830101) (lf 2214830101)) (lf 135802102669463) (lf 5436448843) (lf 9076870068535266394310)) (node (node (lf 15235113123) (lf 3195211) (lf 15235113123) (lf 15235113123)) (lf 12953559227) (lf 6107586579) (lf 62129722712165)))) (node (node (node (node (lf 1204357) (lf 132507057873069) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 57349) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 120960776175764)) (node (node (lf 647215) (lf 62129856946225) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 10200743953) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 16980353181)) (node (node (lf 31338296188951) (lf 69826371108926) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494582086001678942224) (lf 128655343566906) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 3837319128084159971336) (lf 59930162274341)) (node (node (lf 4228128799) (lf 3211553) (lf 4228128799) (lf 4228128799)) (lf 12416639145) (lf 15906611405) (lf 7047258185))) (node (node (node (lf 1220741) (lf 9298240007368015970476) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 12885426181) (lf 127005875314855) (lf 127005875314855)) (lf 96114251522628260181950494) (lf 1777865)) (node (node (lf 663569) (lf 132507057856721) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 15435874321) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 1144036915530023070)) (node (node (lf 7969822186296669536392) (lf 141304359002353) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 131954818023496) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 1062977070778040484)) (node (node (lf 14966579351) (lf 3260715) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 16040730831) (lf 1080992019110461640))) (node (node (node (lf 79791760605864921497911300) (lf 69826438324303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2066251531580122365960) (lf 17046683653) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 140200551833759) (lf 121510733439131)) (node (node (lf 14161240211) (lf 811059) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 125354526933016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907571876035) (lf 17248755921)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (node (lf 30239992635415) (lf 138553901154406) (lf 30239992635415) (lf 30239992635415)) (lf 129206375243971) (lf 135805726957799)) (node (node (lf 1335331) (lf 3309887) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 132505178595529) (lf 131407546245291))) (node (node (node (lf 1417361) (lf 140203907735727) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 1567320846287601692)) (node (node (lf 30238650343447) (lf 68726725247036) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 139649252048936) (lf 11745452199) (lf 11745452199)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 6241361941) (lf 3162383) (lf 6241361941) (lf 6241361941)) (lf 1107989974287311014) (lf 5436448837) (lf 9076870068535266164902)) (node (node (lf 55528357404707) (lf 3342673) (lf 55528357404707) (lf 55528357404707)) (lf 12685107373) (lf 14698569923) (lf 68726792478821)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 139269) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 5570617367)) (node (node (lf 1695889) (lf 508967238281003088) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 12214255633) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 3246879176145877778452) (lf 141304358887647) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 106114751783081) (lf 109964048269376) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 486444291670442020)) (node (node (lf 4228112407) (lf 3178789) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 5436465223) (lf 62129453998121))) (node (node (node (lf 73735) (lf 62129856929895) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 14630469637) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117051) (lf 1794139)) (node (node (lf 1712273) (lf 132507057660081) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 14161600707) (lf 14967087265)) (node (node (lf 50031738724379) (lf 141304358904001) (lf 50031738724379) (lf 50031738724379)) (node (lf 11289668611578869858322) (lf 126458467762266) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1663051) (lf 1892455)) (node (node (lf 35736342749213) (lf 3244337) (lf 35736342749213) (lf 35736342749213)) (lf 279256166205636650) (lf 14966972615) (lf 1080992018976014504))) (node (node (node (lf 7379454313395251101828) (lf 110620845065368920025317422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325256) (lf 1105937) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 10268876947) (lf 2023635) (lf 10268876947) (lf 10268876947)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 1153043565163249872)) (node (node (lf 837756402579759250) (lf 3318163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 252231819058266134) (lf 139653681234026) (lf 252231819058266134) (lf 252231819058266134)) (lf 129207314800843) (lf 135805324288167)) (node (node (lf 2886000675) (lf 3227973) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 16174948557) (lf 131407411765419))) (node (node (node (lf 1679493) (lf 140203773485263) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 15301640199) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389105) (lf 14832853149)) (node (node (lf 2080563219) (lf 141304224522429) (lf 2080563219) (lf 2080563219)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 12684861595) (lf 3293455) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 7315497029) (lf 7047274597)) (node (node (lf 95119098552483) (lf 3342685) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 14564352149) (lf 68726792478765)))) (node (node (node (node (lf 1597603) (lf 132507057823917) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 10200743941) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 48384015122454)) (node (node (lf 1433759) (lf 508966138500743216) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 12885426193) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 8523603999)) (node (node (lf 88520954929301) (lf 140204310388927) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 128655746220096) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906183) (lf 128108474425509)) (node (node (lf 10805829787) (lf 3162407) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 6375989323) (lf 128108608659625))) (node (node (node (lf 1122439) (lf 69826572574823) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 15435874309) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 51133398212635)) (node (node (lf 1812127763) (lf 141303419117745) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 8338874188302428700867) (lf 17248805073)) (node (node (lf 10404368998033204142098) (lf 17249050817) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12684927125) (lf 139652607492186) (lf 12684927125) (lf 12684927125)) (lf 12175256455500821782594) (lf 495453140528414790)) (node (node (lf 10625612834976808796176) (lf 3227955) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 279255615845777434) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 237573) (lf 132507192090855) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 11274616839) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260913) (lf 999920078253801626)) (node (node (lf 1220755) (lf 17114783927) (lf 1220755) (lf 1220755)) (node (lf 7449468971) (lf 105564391079976) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 1153043564894748832)) (node (node (lf 1286173) (lf 3211529) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 1053962173398221003) (lf 135805726941383)) (node (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 745555) (lf 1071986469458493610))) (node (node (node (lf 918828892453732484) (lf 9372026984762366017742) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 15704342535) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 139103053766861)) (node (node (lf 100615582834835) (lf 1153060608667254972) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 131953610063926) (lf 35737416622121) (lf 35737416622121)) (lf 1035941177349128326) (lf 15772475619)) (node (node (lf 14832378013) (lf 3277077) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 13758980293) (lf 62129454243913)) (node (node (lf 125905692565667) (lf 3211631) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 14832836805) (lf 68727060930637))))))
set_option maxRecDepth 524288 in
private def p2438093 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31145278c0f1842238451f4c45945e310e46f8c2098271a54485489387fa0e34249424b8646125a087c0f3144e092c088810f032603a4449846308c2304a620c24f144530f61f983ca9827102409a806300be285c01480250002283c1278a23071e0dc447088df147e293c2088419145604f41e58985130e0fcc4a3894b149627c44b888ed01222fdc3354c0d867e1cca449cc0d01e6289c1258111021e28645088c13149e111c46f844d089e28ac0528c3d14960f6447584670fca0bf44498a47126a21b461ac5d1118d224e3f2802b004a1fa461a88950ff2224c5218a230a2228ec37c8a33187f081c3d5872e987b1a9c4988bc5124a291c41a887b10ee28fc5218c3b8efa30e63768740986f136c03f4c3580520094185824e981b03a409a810f049603cc5138c0d149e304e09a890b0d2a28dc2f48c12984b0f64476473991fa23e420184050e71303661288df1432284449489270d4e1aa4052887d05ee21bc51f8a4718521df46068a22984b237c49a8931148e292c6128a2b06e20f2c1e9846706160e3c5114c2587b2119c1858c25144530ce26886069863209c03f4c2f97de28ea616c691120d30ae433892698531e1460e4c278d1a23e2612c38f06e1308e21b8b8098430e341b84c1f947e1e1412a4c1d8052009412a4c0f942e283c48589090b4e303a60cc777135d305619184988e73209403f424b81d2092c0798c190e7130462f48c108e7303a412580f3182a289c60e88e111be28fc5278739121130765138a23041a03a46044c1b8ab2198a60acc151833289c511820d0812305e1c7836c982b289c511820d1819304e48586910d2a28dc608c6710cb9303e42a8090981b303451f88e11811303650c8023180228ec1c78c09040e0d1446a88df0682293c0c08c03148e1ea45ee4c0b87fe01fa604c38f06e5301e2ee88d2980b0e64103826e980720fc4844c018dca26ba5f7c207068127863fc8a3a935f00ac0148714929f139c39f424b8222064c12580f3144e1dcc10687950f0a1e445238a3f1476238437b8769106a219c527894f135e0b8448449af942e000c5078091044625cc4d1ca091345253e3c28a3f0f2a291c51388e10ee608343c88a3b0dee1da44338a4f00be000c0008a0f011e1a7411189a11296261c09f85df13c1092e0878029004a09640798a27022206d40c9813501d22864508805f142e000c0008a0f05aa092c515813d130e252c4b889a10122088c2c98bf717de28dc521894f07a20a5405286a50365253e50c8a11088a110c052424b85aa03cc125810b14222864011824300a604440c98063142e00ac0148025141e26bc048896f128e26344f58c0108c6119418583b7148e171c46785110e2a28cc51d85d90c5e253a4d7c193135e300c2318465076e233c4688bea9807064c02f8a1700022fdc09f8985128e26340df49af85aa289c106805f000600045078a3f044623844cf89a1128e252c4c68987027e177c349861b135e137c2d28a33120e293c600830b148e1e84433876e9803017c50b81be929f1e9c1dac4d90a69092e125894f0f0a043c1da4bf3887a293a5f5c4ed0c36169c39f494f8496064c16d820d0222043c02f8a17000600045078a3f01e6289c11188e11342268c4a5894f130e25cc09f80910d26177c1da89e18ee61e4451d86f70eda137c30d43b58052009412c43b394122782125c19305b62fac1da83b3022203a4030805f142e000c0008a0f049604fc07985df17e62fdc0488971129626ac1418bff8dda234a5fec4e90a192fee424890897f324ec47c4bf78bbe1a4c5fac4ed0c35254e1c6895297e7289c16d820d142e000c5078a3f044623844d1894f12e602442c98693143228441ba890b149e113c22680a497e3219c46449af805600945f8495387fa1262125c24b05b6018450b8003141e261c4c5894b12a625c44d089af01220a0c0798bee97e314342cb851097df000c507822317db13b4376884b0e7d2fae030805f0006000409e82811316280c4d74be98dca1c4a5f3c7ff100201aa5f2c0df0c112f8e26d8603068e0fec5f0c3f900fd2f262c08bc897bf0b4c1404bdd8e621cbc2c6881f00fd2f4e2dc8bd297b70a5c3f14bd98dce1f9c3e34bd783d60d1a5eac6e70fde1f125e9c2f901492f4625e8bcf8e0600825e6c6e70f952f2e2c182c100fd2f262c188f8978f1bf446d4bc590da24bc4924bc38fce1c425e0c0fb01f22de25dfc837112d2ebe5d78662977b05141e54bbb82aa19725dcc0f306a92ede10b8352976b163c3ed4bb391ba2ec637f88da975f17c42f78020975b19fc03f4bab87ee2e125d4c7dd0fc60b342c1807e974f01ac0de8965174b28344c74ba392e22e860358b9f929625925cec8370e812e6e4a2800c97331c143838020972f00345cac06b128a2e4e505896297231e243894b8f812217145c5cb8b12dd2e364d48b8b941627aa5c4c4df0c4a186a5c3c4e90e7d2e1640c881700fd2e0e2ab86ab0cb52e061f383ca96ff10844844b7d89e22dee2a984be96f3086c10e8b77801a02444a48a0d12e12dd64b8809096e70cb44694b71896612bc3ed4b6f845e1db25b6c5eb0bda039401081f906892dae26c8b69840e1cc25b3caf3070e2b6a5b2c62715e92d8e5b18b410efa2d125b1c7770f122d325b0c157001e01fa5afc02f019205d40ab809300fd) (ReplayFast.packedGroup 6 0x1e6c3d08a3b146626bc28686e31937137c3b846118002287c07280e90c4e18445198c9b025e04b42948c9d8d9a183a64dc001143e0e441cd839d144e28bc5118c1f16d6291c49a8a4e98eb31d40008631143d323e52187ef14752ff601580250f062ff263acc750002287c0748c8f144e0dc420480e5025a0d0c0da848107a611a45174c8f98ea000450f80e91432284401180e5025e04b4647805716da182c30486650b1605fc03f820306920f4c20188ed1495323e63a8001143e03a4072812d025e01445118c91147e31dc6478a2f09120d0a647cc1f1906291a643c2c900fd31d60008a1f005600941c8839b073a289c5178a23183e291c63a8625192228fc6418633190d31d60008a1f073628bc1ce8a230722289c60f8a470056009463a8c91147e03946418c77190f28cc3cc850d183a137c106876e990720d44338a4f18ff105c4844c77805600a463b8a3b0f221c5460e86e3041a1da263bca1100461bdc26c87670e62182c27982010bda008263ac001143e0e6c517839d14460e445138c1f148e184449a8b6b149d30be3c88785147628fc37b84d90e62182c10085ed0bd6008260fc029004a1e544bc4c0f841a0dca5f9c7e511352dae20b890a939b00a401282170f0e09524bcc30b04b1256e6478a3e800303a40798a2700020e2c1c48a23145e0ddc4bc8c2112b62fca4bcc37711aa238451f8c8307a630ba4adca1914223024610822b045e102421d80a5147e31d463f410f812210ac02fc97514062732000c62b01e603c4000810f145e289c1c688e1147e237c52788d501d2009c012811d16d6256c5238941036a28bc1c6805f142e06fc4c6894712de303c2048c1f092e0c8c511495b81d220fc6018907081218641b6820d0e8d1ce64048c76821f289c46f8a4f11c228fc46a8a19004e0094011811d16d6300451d810f12b6292c342873892b725e40da88ed11d619944ad8a47107e300c48384630d2222742df86dc821f238451f8c011476009401388df149e04746438a4b1276043c5238a2318060e3c103841106820fcc5154c87949e25e422e88e511d6256c4a149798052009423084651942321a4adc88b180228ec0318061005200943f28c77144609642318909181e21244bc880712b627ea63bc8d51883081c3d4872e800303cc51380f10c5603a40008a2f188231dc52749c7941a271a5d2cba513e531060138025023a28bc02f8a17005200945078c21071a10241b9890b1212083434e81bf131a251c4b78c9b012228fc16c822f1881325634a8bd18822242a087c93b193a1e54523400181e6289c315810f01d200045e88a4e983310142018c9497a3042c0138025023a06d460c8a191422113c223844d145602943538bd1124a16bc36e86650d0a30945254c298dda1df45c34bd1881224c449a89191496291c1ec88eb0ff20eec3f287e9147609e452186f90fb900060798a27021603a45088023000228fc60c840912161a4434a8a370bd219c446d865b0dc61bdc5e88a3b01be26bc3c786090c5e28ca60cca191422008c1b88375071e08345118053183a1e543cc87910ee6291c5198a3b0c5e17641da400181e6289c07880e9193625c44a589bd000230a4204890b0c2a1a544698a370dc6000e2f488da8003000c00088cf066e30642088a3b1216242434a8849146e290c2f48ca38df2236a63fcc7f19432424600883f109228ec5238a43193f081c3d486f910121cba64ec3890052009412c830b1276291a62ec59918b9326e607840918530dd41b8820d071e30a45114c998e6618141a34c978732092a60ac39918293256410807e99270f9c1a04c91842e30a2617c341185e081c647cc01147532361cc8323091d322e048895b12f132260aa8662990f09645114c4f87da23f24c3c81d00fd0ea64298906821f043c0c9813501d203cc513862b130e1024627838b0712288c5178c2111aa23845c08a3f14560ea4641c37716d6320a642c3fd0681320e50c8023180228ec103834107f20fec03f83fd09b6292c640c73318e71f944754c1f805200941c68c2106da23841068c1e975f13643964987826a31cc5178c4f0716288c5d788e111be28fc527805f142e00045078909121621544298695130d2ebe50c8a111842302421c843d0876089c1178a4f014a28fc50880231212242c42486910d2a290c51b8557175d31fe50c80230ee61e0c3be8777185e28cc5238a3b07f20fec23885cf00fe31f640e88ca98f7208462d4c7598ea293c63cc8df18ef10f46104c7598ee238463a4b6b8f062dac5194c77981208bc63aca3f121220fc4a08a4698e7009c0128389023931c641f8c6f8dca1cfa636c4e918d71b943a24c6988620dc2633c22f0ed1319622383ca98c721ec4924c6190aa2422617c777185d317e17a80a498bb166c4834c5b904601fa5b5c7730eee1e1451d8b6b1445316626c87308e9321243a44c578d06315626a860698a70cb41a9498594162612628c6911215313e0138025023931360d884589887242c2d38908930f024409f8971022328344c3410f832603a408880f3021e28bc513805f142e00040df898d128e25bc4c2813d027e310c21e8a4f0d2a10f45278c4b8812242a622c3fd11f9310e2ef8a27142e283c6228c430d2a108c0488c498c3616944834c43945e289c6218a4e988f21144834c45945e)) (q (ReplayFast.packedGroup 6 0x2864053809314b20ff41f98aa1153a2e4c3178aa500920d1406980df023a0464082818d01e62a645ca84e909c21394558800d11c225241b9894b041a25c412b82ff01212e5602487910c4a1434287856f172933c60798cf09a0b0f4c2828a950f222ad437386651a0a0fcc54e8b931a0e2e8c3888ab90fca2fe2684c0e50689341e0f58575068a034c0728b9515212e4e2f18b929a0b340455a4b95871607b40f8862514aa286405383fd154218bc55280490986047400681bb17292e4e19a88d2824f049c1c8834717262a62681c66509821832680cabd19ff1fbc4754cfd842e1d12678c40b06a933965588cf115712e4e1f98b7315391d0e1e983408a0b1d0c55881eb156a02d4058809500de14145c98271041a08a4117829b04ee2ad43858b9317462ae46788ac106ee2a6405b80b5012a024c038806f19ca33f45508459082e0d4c484832d106a2a7446288c9106223d41e44cfd873e33ce0798a9099cb0ddc1ac841719e52e8e37387e70f121c425c9c6e70ee61e8c38887e7157114163a18ab103d62ad405a80b119fa2ae42828a99045e0e3c13649d9941a25224cfcba30121255e4758abc8e1b137c30f45058c4a1c343878ab104861b9c52a8a1913b21e9455284c7098618c4548838301e614141ab88d10c3e339428182ad113d14160798a551432029c0e889570c3e140c282889f112e046408d82ad05b2059c110806b1726267a4abca55143223442f18355001a0b844aa822112ae26924ecc1eb016a02c41388277041a276267ec1eb0e862ac405a80b10f4609c413b820d045e276454c4cf981e6187a678c0b7016a01c4037886717e220c44624ce583aa0cb419881f3132e251c4a289a9001a127c3e28ce50f9127661bb862514aa28643178631154a2a4426180f306ae23440ea83310c3e003428289450732046408d8947154206ec4bd80d48e872ad4373874315721f9c41b87750486286438887410e7e225c44c81d1093a15bc28182ad03e626744ab89d909911d0e0f587770e8633c267ac7cb0f8e15b429f4743956a33d4373870b016e02d4058807100de0e641c78aa1153233ec560892f157a20c43f78cf90e222a9426087ad0a5e09c43a188c499f7212463f4cf98dce2e1c4248935158133d637380b5016209b413b820d0f5a33dc5524cf1956a02dc05a877719e21f9446388cb106a1eb455287770dce2e1a678cab50dce1c4455a86e703d613046788aa5016a02c467a826d041a33da67acab50dce07ac2608cf1154a130c38580b7016a01c40378b87106a231c4188cf519ef13a43a24cf583d618941c78a9919ee0e6467a4cf78e7a2124560884b106a295450c80a712561a445e0862099eb0254049845107e623f4300834699e70e645504cf1816e02d405887ad119209c42978743906a083426f874299df08343a04ced89d22a925f8c0b7016a24bc5f84ceb92c601aa674c3d311d9339e13a822f1531339616f828099c72424670c40907912e6e4a38b9a99bf10241e9849499bb13a430d4cdb8fde23a266cc7891571335e4658cd58fca23a2669c43d092d334641a8b86999f1fa44744ccd8122215c4bb89f91409332e50589e49993077c1b18344998f17a432e4c27927a33146058821184d331647e88fb0d1e31ea63ec5d718f9330e1c98cc1845e09d2605c401181532fe43582330ed132f61c9836e997332e465dc689104a23e265ccc31196f23e447d868b181532d65e4855a9967163c03f868b106132c643588c8995f219c5584cad8dee1cc2655ccab104620845d6807f080223f2655c8f911f60ffc5d64ca7809204725d6c6811759329643685cf1191320e21e892898ef18d436f4c2f87fa0d0a60fc4f50ecd2ff60728631025d14a62948a2f0002287c5b6c39b01d2072c652452996da288c1c38025005230bc519879904aa0834074852917fa0dcc5134bfd8002287c0118a1114322db4617805701d2288c5198799070e03942948129036a00a4012825506a211a4308c3d3068514a62948b6d144630bc519862700520e1c3cc802504b20c2c523802b0a1a137c28885bf17fa28fc17e8255041a000450f8391144e320c3b788c70c22307a617cb6d14460e1c0008a1f01d228645088029004a329c6558a3f0c660394617812d04b20c2c52387a118ee21ac4348c83014a289c0d18370985f000450f863301ca30ba655c001143e28440118785180228ec26c863301ca182c2f685eb068a08040104ca98f421da2653cb6d14460e1c0008a1f005200941c88a270c660394617825504b2085c1858a3f148e1e846418c76985f28440118773185d3296072863102592db60008a1f0c622db2650c20706892db60008a1f073a2db264ec69116d5316e0bf858f18b531d6365860e983f1f9438c8a3a8a5314a41bb8001143e03a460f8001143e18c463a8528992320d44844c7586ee000450f8b6d81d22864508802301ca2db4096860b0c1205fc2c5807f04060d1260fca2307020e1c5138a2f184230760728475068526be072812e8d9b20d448346118ee600a4012839107360e745138a2f1446096412a830b042e291c3cd8a3e8a53000450f863118ea000450f80e91432284401180e50c2226bc097812d193a14a402b8b6d0d9a18224d7c7730002287c015802507220e6c1ce8a27145e288c60f8c91183a291c51f820d114a) (ReplayFast.packedGroup 6 0x1b9c389435186a21d1a363c35517820d4a2f9c97301211676554859d0d2a2b042ef86c70c4a335c33285f30c5e18c43428a9112ca2af24b8c773195d259655280b7016a25c44b28d5c92e32a944b88be7124a237c46e8a99156203cc672c4e90c3d2f9e55c8ccf156a23a43fc8aad13cb1be448f88da92e324ac4b28ab9199e2ad44388ab1125213a446f8ce50c3d259641a88671ab62ac44b1c783170d167655485df0d8e189452a80a7143219942ce8ac10c86241c485861b0c3a0b942d28197012225c450689650d0a2af46ab88e911da2ae40b18be692a71e6c396494587120e0c5508953153116763428aa90bbe189430e861b14aa029c50c8665157a18c447488ed0c82190c548856d07a6058c15b859d094a04d405f8d2500d62a644b18c6514162a744a289e5075a00342a086f58dea234a657c8c90f0632ba697c0b7016a1dcc6974d6f8f522a526b6c5df0c39359e41a88c699cf21244834bf18842242a5ccc38b19ce2a523eac7730f061e4c5588bf11571193e3278919122a199404b8071157a1f5449a8ab91aa62ab466788e9156a1f9437c87db0ab617ac46d47d58c9e24542f488db157a199452c8a1d17322ad447488ed0fde0f4c55687d50dfa1bec1e7815500412e662f48abd19ae199452c8a1d1732055433187d919d20f3a64cc52d1549193e49a864e8fab2ad4332809500de0a6c0f381e111d21f943f78c991559193e6b386651572193c46a891107920f2c3ea8d6d156a333c33d8abc9adb193c6b383cb11aa24441e487d50ca21f6c4798abd0fca35ae33288e8979f0d0c1a3820707411f563328097012a024c038806f00da056400d801d0536156c3ed87e511e623a455e464f9ace335c04a809300de01b449683c90796193c0ac8d2900361f5446d464f8c9e05545e788da9ad31fe43884bcf812e025452c8a1d179e2e644414d6791ee2af46b2c3d31ac7199447647d58faa0a6a6b0c1eb0e25357e2ee88da9ab333cc1aa4cd78d0a2af46ac86651abe2a8466b8d611531335e66b8ab90d0a2af46af8aa11aca359c5488d590d22199405a80b31a4a0e0c07988d10bbe354c47688e906aa2aa455683d30fca1fa4204864d1ac5358605a80b3087a0e346b04d679abe2a8405980b101ca0e6c35881329acb02cc05886250c562a44072839b0265358e55a84950df2245c3ed4d6199d2123a6afc685157a335c55c8d590cca025c049807100da309454e88e911da1f943fc87e907a62ab455a86f91abe35843ed855b003a17ac0ac88db12420f2a6b0c91d1246236c69483ca9abf17a432688db123a1f6a66bc6b50cca35643428abd016e02d466b8d5d99aa231a66bcabd106a219c4308d5b15622ad466b87730e7e23a42748d5c99af335c55e4d5d8fde2a943d38aac9ab7219c4308ab10dda2ad26acc097012619c43574d57816e02d448388e9106a1f944634cd7816e02d466b4d5581ca04ca6a9c7f911d1354641b8d4f8dda1cfa5edc70717b535361e987e511f5352e20489269a2f137c68b4d478812351c44c4d498812351e41a89269a8b037c1a34d4387420d126a0c2070f6934fe07283a09a7b0f2c54e4d3b8fca1c4269cc83f120d34de10b87408f87190446989070a6e1b8c3e188350fb62ad269ac83f10722ac455a8d338dfe1f6a4a9c0b50166254a384c01b003a1c225e7ca59143a1c045e74d318dee236a697c8c91196219c40d8ab10eee2ab2696c2171a570c2c12b4d29812601b406781589a4f024c52c80cd02093496079861c9a470c2c44c4d218cca1b7268fc6a30db9345e41a873e9a2720e44834d0f8dce1f9c3894ce581e62a62300c1271a26180455e807100de1c2c4188ab50dce339456087130dce286405b80b5014e1dcc3c48ab9118a20d45ea87c7120e1c5c67f88e9093e15a415486390b3e05c4035853f1996258a673c0b501620ddc1c18ce699cb2ad4373870b0e261dcc3c4877719c9180668b8d0f0c0223f268ec2350ee1346e11a876c9a3319d447e4d179a1e1c2c038806f0d8e24ec68ac82d1201344e6878ab50fca1fbc55e86011201343e55a8d0f0fca1fbc3f38abd15720fcc1fe8a9d1542344c56086011a21344e05b80b50822242441a893b118d344649788f89a1f049c55a86e7067e0cec38980b501621dcc3c882771529340e38488da9a03212439f4b9581e62e4e1968354929321243a04505871a1262093cab50dce141454a879112922e541e9833b024e2a841c683fd07ce2a6455e8a9d0fde2dcc38888ef0bba340a4a3c6650c19049e55a8505152a25245ca812715220f4c3c8837703da07c4373845d074233fc55e83f3153a2e4c68086e70c4a295450c80a7037618bc5528049128d3406234846d08121044185824515822ae446f892f124e20d443387411561049e1e986e71a020e6c550839115320f4c1bb81eb024e0fcc4688a9d08160d4c1228466972b07ac5ca8a911a0b03941a34b9583d60d1c3128505152a1e444a4837703da07c455a86e714aa286405380d31a0a03cc0768a99071a2a845ca811d037618bc55289479a1200344a2894712c601ac686c7f11a17131c3884d09898613842864b958a0a2e5454a4d078bc22e6a682c3770c4a04645cac049129718bc552494983d60d042828a95156a0f4c6828949157a1fbc47749498c4a1e440f58d0915220e2c0f686e714aa))) (q (q (ReplayFast.packedGroup 6 0x28365388020941729740104a0994fa0082501ca79004127e6530802093e729a401049e794ea00824e8ca590041272e52b80208137026c010409981320082022c0450041010e0218020807f00fc0104035806a00824e1ca110041027604e802080830104010406b93a201aa006c9d1001926564e88994934f27444d3409193f202424aac9f912a925a6501896892b3280c4ac4951940625424baca0912e92536504894c933728244cd4981941226024beca0912f925865048960937728344dd49c1941a27ca4dfca0d13cd26ae50689aa933328344cc4977941625da4deca0b139526a650589a8866f270419b49bb937a0cda4bbc9bb066d25d64df833692db270c19b409192ee02424b4c975012101ae4b6806a92cf259c035495992d201aa006c959001925564aa800c92a32544006494d929a0032731c77d157229243b9878515d6081c3c18b2f09b21cc446c86fb150a1bf401080df0c1a0d1c0c28735059a163c03f4e5d870639725f1c03317c5017e41f805e9bab189c6ea4bc180722f025bcc03b16f1316e0598c5a9b9701146e54cab927a32aa6dfc6e51b7d38ee37c8e3a9833206c60c4c29906e30a23a4c6ed0e9137963ba8de49cc323746154dc9808a37226f1c8e11bc536f61ca8dbc9cbf23846984d2f925e34ba65fc703197d0c460568310861f02b418741bf815606fa0dec0ab0379035601380d4861b02b418641f5805207d20f9c02903e503f601c80fc844300ec110421f8076087a111c03b044513be01e84ee899300ac26444cb8056132a2e2c0af0b890136012804c8097009402545c7815e171a027c025009d13fe02284fe89f3011427c44fb808a13ea27ec04509f9015e01f80568bb702dc2ed4327816a0c9a192c0b506490cae05a832a839b02cc0e64053807e014a02ac03f00a92f7e1528bde97a701145e9410580820412083c041020d08fe021823e8473010c11c410980820422194c0b5065108f6021823c8483010c120423b808608ea26ec03309b9082e018820a9b5b15fc6d64e5d8c5603cc1ac8355041a2344386876e9cb718ac6924e59919e0cbc0f987129caf20e44844e558aae196a729c4e91c41394640588fa9c9f16ec2d688c88b5f230c2d788ca9c9b155c37f88730fb5392e02885329c93054c5c04dfd873237f2723c4271211391634a89069c871f443304e4191ba249a71fc399092138f626b87349c77204c3ed857f0e5938e60d583ca98b723ec62d88fc9c6f2034407807e9c6b1f9444c4e33851e0f224b7c96f012138c62a587da9c5f0b0414d4df189d237c2716c6a71255353e2748d4e9c5737d42484e298a1e144424e84ca9c4f0b9417183529c4b23441ab4e2383c20f224b5c06b13f225aa710c6951c3f177c30d4e1d8fd223aa70dc8c30b12232270cc4c10a1527664ec800c973f0c340358b9f1369275e50489d69c2f0b5c16a83529c2b0a541e449d5941a27526fcc1eb1bf1384e41a89050c42137c3b54e118b36227a707c1e30791383637c86fd1c170a6c1e44e09857a0f22703c8711259381641a892c9c0720d46164e0184361bc43a0442d8ba61b6202fc8411086024402f842c97172e2c0484dff852e0f226fec207192537ee26087149bf308341364df19be21cfa6fbc5bf0a5937d61e988ea9be71fe44754df1919a187a6f7c9410bb223226f6c4d70e5937ae10680e906d937a61e883c902ee2ea24c3c7e5113d20ae40f8986905320a403e882a93bb282c4ee4de78e261c6437484c89bcb1b9441f87409bc708bc1b74de18f1a348a6efc32d08420ee26eecb7f1212376e2088af29bb308d41ba4dd780f601e441644558cb60b340bb8bc900fd114e22a809f08a5319e4708c669bab13a43104dd381e618826e8c4291b9f1a7c4854d1b8e06238468d4dcd81e618a430f4dcb89f216ac2dc88c49b9311145e94dc785e60a6a6e2c6890d1601fa6e1c5970c3511d6243847506dd37060d884569b7f1ddc3a24dbd887604041b84dbb961e0f6458f4d7587fa35d26dcc32d1b6f102c1a94c5f8086317a6dac86f0892249a6d9c31910de23226d8c02f0066182a6d7c6e50dce2d2a4b7ca0b12dd36b6257855c9b5700bc0c08c7a983328f460c4da9805e00cc3064da78ce216724feca0b13f9369626f8d9e9b4719ec2ce4da1812203f44ba8a031305367e074861e9b3b111c1ba4d9b8fca3666185889e993302dc05884df09d232626cbc7750e21365643889249b2718642874d91816e02d43f288c71196217c3cd8ab50fde2ab26c7c6ed109234da6c6c0df0685362e10387329b13337c4844d87840e09b26c2c3930931360e41a87dc9b0320d444b4d7f881224226bec40908d535ee66e8aa49af302dc0588a59012e14cc29a84cd09fd35de072812a9aeb0fcc2284d35906a34d266ac2290ed123de02482548f870124286464f80921304286459d99ae02dc2ce80b311ee1b7c55e86650f862b0449c864f1542309454e47c391ee2af433288ed07a623dc55e8aa90cca33543e14d3d8812104469e4d5d8bbe337247bcd7511e623dc55486651aba2b043e1c6950bbe1f0c321890b026a10241d88d3c9aeb167466b8d73816e02cc36f43b5816e02c41da4d718d2a186a6aec59d016602dc66b8d5b92621b7a6abc6f7040e1e7c3984d4188222422657c40918052f9e6a0873292e72ad43f38965824e) (ReplayFast.packedGroup 6 0x3f960e5839502653f8e3168f069fc30c844634fdf8396124a7eec93b11f93f6e342867116793f663c48ae49faf1fe444f4fd58ff2225a7e9c3b70f7a24227e8c6670cd23b4a7e7c30308cd3f360e586da9f9716a42ed4fc98bd219c43044fc7896a16c427c4fc58d1623f27e1c6db0dc216b42ed4fc193d617127dfc0af015a22727dec4231f77211c4844c31904a30c27dcc6f9102200c401987329ae73cbc4694cd799ae35ca7dbc02f00661a143074cd7816602dc66b86e09f6b1bb46804fb38d0a23f27d8c03d0072187a7d7c95d00993eb62e2806b13dd3eae2df86e09f53071424a40c38c4e030a7d3c993037d3e9662e85a30a1d364e6c9811a9f4718bc7d0c6710bd23cea7cfc73f119a186a7cec3dd11d93e6e1ed8f99900223aa7cbc2d905c6095a7cac3db11d53e4e37882110e813e463038f8f895e3e362bf84dc9f1727545d081f11bcd3c5646a8f149f131e747a44f8789d2142a790c1eb1e413e1637988d29f0713847ba4f8181a618327bfc6f70f693df63728b509ef70b5c12b4f798bbe190a7b2c5e90cf618223dfcf65037907760ee87be861b0c3444f4f7789b2182a7bac5e10c353dce18388011131129e25384ee9ecf3d9c32d4f7189b21e9c7b7c8090e593db64d482829ed71e6c37b881b0e5d3da62e187eb112d326e1068c9a9ecf06ac3304f6592d2264a7a6c79900923d327b1c2370ee13d8629b87da9ebf08c41b74f5d8f26227a7adc21718a53d5e7a78f570ae22e827acc81112013d5e4828f4f112e15e45d04f5589be143a7a9c95d0096143a7a8c3db11d60aac1db4f4f884a108c5ba4f4d98ba16942874f4b900a299276cc32d1db13d2637b8bae827f1364656400d8a8227a40358a53001902fe0c980bf027d3d1e024811a9e8b065c0c7811a9e871b943bd87149e8319ac4ac89f481fb005c4fc40c38c42186c06180fc8f7f1efc1414025804e009400081189e7f136439a4f3d8dfe1da279dc4d90c0d3ce6269860698931a746244f378d3a0ea279ac8fd11f6209c5d64f33937e2dd2798c5a50c353cbe37586e913b13cb637c872e9e57078c14c4f29964a102c5814f27815202b412c4f2585b20b8c1284f238946234a790c4c10e653c7e41f8b1c9e3b2d1441c8b429e372c7c41c8b209e3308344a44f178e0e3c5614687dc9e27069424a4f11803200540214f0f8092095a786c8090f693c2e3e3856d0f953c0e37b88091e053c2637c88150e653c1e02485109e0b1bdc781c79b0e5d115647e88f908aa1972780cb8511f53bfe2d98dac9dfb1bc45bb4efb90a2242277cc85f0ecd3bde41c8b7e9deb20fc5bf4ef383c21cca778c5e712993bbe212890a9ddb20e444b4eeb955e29ec4cf4ee98f322ca2773c6f31dcb17944694ee3842a08445bb4ee18616119a76fc25904ae074411149d393ba274a65ac811196a371447c4cb5904e1be447d82c9057e1ccc3ee87e109a616d465a4edd8bbe2ffa76dc421176d3b6621083549daf16e427c4ed58bd6134c25f4ed3884a108c4cf4ed18bbe234a767c6e711a50ae60f883d5060a09ec15c4ecd82762e5a764c0bf0c9132de764868f0d1a2e1465b4aa99552006400a801713cd3b2e37286e7166e21c459c4ec59d8a04f215cc7f305713b2647c88fd08022e12763c6e511a53b160888b749d870a243ef4ec18b5a16dc2994ebf88160f642334ebd852e37a275dcb0f163e3ae620583b89d6f280c67f8a109d6b039c1fd83429d673acc56d838b15893ace1c1838115853ac657e87ef15f13abe0d581589d5b0e2c02482589d572d243c88aee9d5320ac03f8ea789b61cca752c2f305ee07a2751c2330ee13a8614b8e370fb93a7e71b87da9d3b028c2d987e314e20a6274dc7a10ecd3a662db85b3097d3a5e0d781069d0716dc27f49498dda25226edcddb1d053a56208842115e5376e4858bf11bb53a267448e9396ae1fbc5a44e9197e22bfc6898afc9d1f2d5c5ad8b511d1b20dc3e24e8b8356055a744cb571cfe2d22300c60115593a1e6d78e858fde1c42741cb0516d62bc2740ca11140639fe37387109cdf39bc5a987ef168933f65a48aef16a22c0c3728cfc9cfb00c401783449cf71c1c46d4e798bd61c1446d4e77835e041273ac4d50a5939ce266852c9ce31c043b340578162015a737c7e90ff22d0a736cacd01e62bda735c60b0306181a734c5ed11b5399e15d87dc9ccb03940964dd9895e13445404cb98ed21dc428f87b698e301140218770951b1b9410b8a8991a61d14542c61706ad2a063ed8a71106529f61a283430592082a53cc4dd0c0d29d6205837908cd29c63ed82c10fc529b6196840b06f22eda534cb710df2136c2ad87da94cb07c45f44a61927e32e24b9c78912e529763ba8c70804329240104a599462298252bca2914b929365268a589473294452b4a11948a2842506ca351419282e5108a0a941329045044a03947a280a4fcca2513f127ce51689f293cf28e44f34a1591c23762052ca1d0149274650e89d09397286c4e5403f805a00fa01aca130069270e01189c280af00b402b4053805a014a02ac02d00a90136054804c809702a4025404f8152013a026c0370099012e01b804a809f00dc02740a5942a029200cc0190149005e00b80a4802b00540524021950a0082530ca6d00412976532802094b32a240104a57951a0082508ca810041)) (q (ReplayFast.packedGroup 6 0x439e49a906512553ade0098011001e00cc0188c811d6d42fe8248a4908de28c4514841714a224d485f504980260044007846f146228a420589f321c6293447580130022003c8245071912a11b27f8c02f00620d1c1e98a29001e00440099071065a27cc8718a4d11da19947f850dfa1be2932872c02f00620d1a871c02f006243861f98346a1b7282c0798358a0e311bc5188a2920e2105c528800f0026004486d8931126a293401090df8026004400790df20931fa43fc904914221be451e50df805e00c486ecdf5068d436e8388a2908de28c420b8a51006600bc85f88d70c1541963539064a0e341c486cc46f14620df4514507194520d54074846f146200bc01680130022003c018834707a611a40da9070a1af0ab423350d58f461da2869c29507a1434617787dca19f268c11050cd882e3242865c2f908b142fe2378a31145201cc0098011001e10242058929124e27cc35386a90d4642fa864c29508920f42863c6a31d5d431634e84e50c35430e20b8bb8a183105c60150bf9d5e029485ec2f307a142ee3fc88f088df11bc017803107ce0d1a85cc83917b142de3f78e80a16b18643a350b3909e25ba84cc03300621dcc3c29098a16316c43b850af88520d540cc890aa15b15d447450ab81de0d52854c4c70ae2142a853c03300621ea439a509f806600bc33d90958bd2183282fc959139111be0098011001e11bc84a8a4c890f1084196905e88df28b4514846f14a2424c210832d1436284c4848bf118860d541a98e27033202444d8832d08423d4401780130022003c0188345068e0e641e989f911d60edc1078fd3050511be0178031090e0d1423783468d63127c29f4487890e28a4358909f124d42962ef8e5aa14711e436d50a191ae24925b0c0fb0c391ac651486b116c21104243909f12521a4401780130022003c01883450736396c505509f805e004c008800f006223748498345068e28241cc839b07ce27e45058a2d042e03cc84ec32d06ad426e4ac89c907c5121e0178031068a121c1a35099995a290284bc6ad0cb5423e37188d2a11b1aa44944db199d20d1a5b0ca29106a1ac40c48db116c241de2208939125136c646685dd143600cc01780130022008c007803111aa237450485e30bbe17844f3860d0cf6199452688e90fca1ccc51e87770e7e1d042768b7896c3004c008800f0d5a4232358ca2916c2028c43782f310f221f484b908f002601dc2ae90770bba00cc0178db10d62183284bca2916c221bc43e82ed05ee004c43c8a45001e004450486ed106a004c008800f0042282451e8775005a00c469b8a25073209b25b0ca2900ea0044052886d0b7616d443d887705362d8483b908f802600440078a09148a423c5ff5095805e00c41fe8346a1270ddc73e508f80260044007832d212610dc4f95077927201d4039803300ee003c018908f02ae10dc49483c911aa0fb4417873296c3029443b8a4500260044007886d004228f443d8a0900ea0a6c5b09077212a28a2849c0130022003c8495095802600440078bff21270cb44f9909187ce0f2283bc5dd006600bc0098011001e177c4f3860d0cf6199483b4b61814a21dc03b807510f6004c0088a45001e28242da85bb145228740398437145a2d841968bff211f17740098011001e198c846c5df13cd422e1768326a113211434e890ca10f24fc68c508588d605a4233508392622492840c0f3037941fe1818e27113141f634e8c46a0f703cc08b5079845610e41b650779aa62932824c0330062412283ac4271c4e2422839c2950fb941c6095906f81e6282a836c6911bb541ae20b83529b07360c4844c2b887a30aa834c8eb14992f163538bc4a0cf06b409450658d520292831c32304ed36a647686651b514186437886d0149417e079838306a941762ef8b72a0b71da41748324a0b31d9c3b6886b0471415e37486eb173541561858250a0a7085c1285051907e226253ac30b14e9413e2748d50a09b1d140788ee2a0971fe401050498fca1fe43998a3ca08f16cc3305045839a1af40d18928a08720141ef88f0a0832054409807ea07f085c377835701f2253281ec07b00f220c281dc3d3068d40e627490378f0e1d1281ac4e91b9940ce25b85ab09fd40c627584ed16ed40be201840500fd321e47d88f90e5e0614643502d87ea0fdc6e2807f0b1a23e2815c5d90a6540a625684fea04f03cc56c502582f20f3a811c3cb057e0f42810c19f0db10b6e16d81d70501407e1e583cf05e238ba80ec2070e5d406e185879511393fbe37188d91fde1c427c5c5c51f1627b280cc3e1037611b280bc3551ffa405620a896ea02723ac47483e107be15c47d65011834a0732807c44707914036103881510260d041a2818100fd3be637f8ef8a013201447550058dca1dd441f90050e7d401e01e9008a00b20fc48385a3200e00f4484900503361dd437287f91f7e225c4b789eb0e22168c805c56f0b8940265d09000a00f20fc3ba86e50ff2225c2818710a00b0b846f250038e021c0c50850018b463ffe0cd8b749ffb0d5417083569ff71784270861e986f18243058185186d2f8675a8be0973b1bb45ce4ff98e4e1ca42c84ff7802e00640204ff58d320ea27f9c85f0ed13fc601780330c1d3fbe260860692a7136c4a94fed815e02a42888aa29fd71a644834fe98d2a2cd27f3c5d70dc1) (ReplayFast.packedGroup 6 0xf7c47542b980260044007846f1cfa0e3c4fc838d14620c14849815b147a00b452088e121c628b483782b908ce2844204841114a221c487bc931124d43d634a8d129a871e8c633402d9cfa11bc1c7802c806724c4494402d8026004400790f51416004c008800f1a8628c439b802f00620d1c1e990f7037206ec01680330bba056c51e80130022003c4fc877b0dca2fac46b8d431462424c2378a1b1426008c6df861f041a085407480ed16ea0dd4771840908ce0c141228ba1098a3d0a87bc033005e00c46a1834707a6056c51e88d70bba28c4849846f08d2102487b8dbf0c3e08340748374a1ef004c008800f0e6e00b626f84e9141a18bc0164033802600440078033005e00c41a3860d07a6199434288ed1499067609c840f033943d673e839108dd00b60ad8033005a14b429885d90f6143ce1f090f18cd223b2877c69b121543b60769030a1d7401401050d184760bdc86850bf8bbe42fa873c2fd1189439626186e90e29437e283889ea1b7102449650d985fa119a863c0e9181d42fe34a861ca14f1744460509998ba171a834c95d009541962238926a0c3286c50980230bbe304c33490c50832106c4cf5049925e24a2641c8df19053fc643187da9f7308bc6f18bc504d93ade32d8eaf8b761f6a6d4c18f0322242a5e2c2eb0651291649688a512512896223892c8fd70bd411d415b802600440078bc502b6102483787eb148200c40198cad00260044007879b004228944fc909308de2914528843d1dc228c2522c0130022003c3f58a41006200cc6568fb9148a056c204879b1cae00820adc03300621fac52086f70e661f9465680130022003c3cd8021144a27e484c815b106a004c008800f11320c2c6a18a5882b7004c008800f178a1fac52086f7006200cc656879d1b52056c516879b08de23840178fb9148a3adc75783449d6f41944964eaf80260044007802108de294441c838d1d5d36962ee846f11c21dc46d283749b5311bc4708013014608dc75b415b82b600cc01887eb14821bdc656879d08de238403a801300220f446d4829b01460bbc75bc4f90ee136a60098011001e3ee45e2ca4d20de00cc01887eb14821bdc640415ba0de00cc01887eb14821bdc39987e5195a1e6c23788e1002600440078a2513f2426446d8da921ca24b4528815b178a1f940098011001e008403a8077148a20bc41c83ed11320c2c518415b94a2004c008800f004201d40398077145a056c0ab8659013e0a643f18a45105e20e41fe8eaf9a8228c26d4c073001e19547574b8f834e04124a3c20d06e91fae0098011001e28944fc9093213200cc01780310e6e350c518894700420c2c6d487e50e661cd437186f90f6a291428088370fd6227439f87410b2e085481d8a1b142611b4233818f171d36a60098011001e28944fc90991a8628c44a38021061641bc44c883714222f167dc9068928f004c008800f006600bc01889470e661f9440d90dd1499251e37c8a4511b2350c5188737002600440078a25006600bc018834707a62f1452888491a8227cc8718a4d128e23b25e2c3d311b223540528da91d6d0296237807500e6111c226844f080e2f140524eb791aa11bc00889271252418443781af04760dd26d4c0130022003c4978da9149928a649b8a289a8711bc017803118330e341a24a29887a249a512c46f005e00c450ec38f068926de17082d508cd11be50e802f002600440078031209229244db8a3d068e0f4c2378a25214e1f9460c906888df004c00780111a8628240178031136e28f41a383d31d6e28a486c846f1462286c50980232132119c234830505fe085c1a988cf06b21d143a0818d21be431c2d2816b0af2267a6a1c9b7147a4124524803300621e6c65649b780260044007904914923adc51490d908de28c4016803120de119c17e89b7141a350c3d690bf04ee08341ce90da9a87004c008800f136e28347f8846f005e00c43198d42a17f00b401887ad04e126de86c846f14623adc837846720921e3c87390c705aa43ac85f84c70e321c440e882450dca088418789a3136d43ae83790e7218e08343c790d908de28c475b846705fa4124524802d00620ab41828be9144a29043d18270a17f43642378a311d6e41bc23390e7217e431e51480130022003c86c8eb718a627cc47590c6a1cf1e3c2378a3121b23adc5148ff10c4a41bc23484671436284c01182b121ce05ac2bc896719d6266c875835906a606344678331065e2534261871503e6093417f85110a1a165c4b750eba1ce15e486c846f14623adc8378467056242fe85f8468a1d3165c2e350e7a1b211bc5188eb71452004c008800f1fe21894837846705621e3c234802f0062437c87384c70ae6200c2888a4d0492438c5128345145a0e741968a0b021a0d52873d06f21be11bc51890d91d6e11a485f8466a1bf28a40098011001e436475b8c5313e623b4863d0e3149942fe50d8023217e2e844da802f00620d148248ff108de0b5418782430c620e8285fcff108de28c40dd8631144141be0178031207541260098011001e437c0098011001e11bc5188eb714524364017803121c60d141a38a2d07a60cb41aa8467061628941ce906e9d6f00bc018903b001e00440098a2908de28c420589f321c6293420b8a51081201cc8248a49217e235475b8861126a439c49590c72191)))) (q (q (q (ReplayFast.packedGroup 6 0x27ec403510b81be039c0ac50478bd2411c6634e77819a39da884ca91002e006400a8a0aa06714d48198530a20f0d4c1aa821701e62b42882c5f711b5347e4988d1e99b334bc66c51038612267a880ce7913a13dd624e8f74a05b237c73d400f801e40b25f0c00f17c140be007902e9fef003c7fb4c31801e30c2820c00f20813c060078f00996f003c65b500d801e4032643c00f190d30de0078c3688ab003c22a4f35801e3cd2788c00f1e213aa60078ea8996b003c65a4ea1801e3a8275ec00f1d79026e007809a9d3f003c74f4099801e0262020c00f00810276007809c8087003c0214045801e0112638c00f18e1316e0078c5a9057003c4154dc5801e37126f4c00f1bd138de0078e36998b003c6624cb3801e32ca63dc00f18f5309e0078c2694c3003c5304c0b801e302a655c00f19552eb60078bac9797003c5e54bdd801e2f7203fc00f00fd2ea60078ba8970b003c5c24bab801e2eaa68fc0b70166347a5c4c0970126025455485df0d222e2287fcc29142143f62c684dca1d3137430650e38c6604aa84fc57f0ab5424e1628328a0df05dc0ab506189b6183282dc7f917d13ede49f8fb69fff0af414c4a51801e29427dbc3fd1f6539f60bd84949b0f0e646c34d498b323ffa518c00f13a22e146a4868f1461352600789d1170a1a3c00789d1170a1014520c93111f928c6007880b0042010c0228a391462295c5208835107e2824524c6ff11c21dc2520ca391492290452c4a319472292452c8c7f001e202c0108811140627445c287e51a9228e420b8a309a93003c41a84050f12010c0228a3d14122fa40f58ce381ce0d1a51ec6ff11ba1dc2518c00f1022202c010845d106a0d2c4e88b85080a205c40c8043008a28e441f8a090dfe1dc43b588d7182628f451889e7141a376c3d28691041619745af834694a320d441f8c71141129264e88073801e01ca520c00f13a235044f983f31482204440c8b8514922434609869113ce05341e787d1175a197a524c00f07e6010c0208409082e30f452b817506da0d1c1c7820a9483003c04d8e2f19c528f60078a390042296402180450136027451e8a03102228444428c291072242450484170dee1dc44708a56947b003c01087930a0228e452c8043008a00d44e5870b147a27cc2088d411f7a242c6218c13106a20fc41c86910d3e279c5048a1101221bfc3b8876b134a235c47087b70cba295c1218135065a0df462983bf03ae088251ec00f147229643f289d1006a272c4e183a31462225c44c85c30b820c0c1848a3501222dd44d88ba102be2e1450886e717b21c4c0e98bde946b1a7c20d890c9463003c51c8a590132010c022809b13a220d441f88391412284437f8771170a238452b8459082e30f4609814d13cd28b649888f89443003c02180450ee61ddc5048a1b8dfe217c3b54a138ba616423f8c5d90f4214ba237c61f0b46187215cc2151e4a1d020adc0f10c3a02960c8811680ef091412687450e82047408c82d9031a43b2039c93f196d00be0f881ed172d008e1c984311bc5004e21e801187260db2007c46f0026004400780231cfa0e443158a0a804711bc73e802307222882016c6ff10ea41ca011c46f005a29044708e7d2126056c51e80130022003c1c6838f146227e4039906f00ee008c528802f1262008418587e708ce2844204803190e2249a011c0771cfa11bc1c68a31006206ec0dc807321c628b483782b92126004c008800f02b628f41c789f9005a286c50980230822310c484846705b20c2c5ba8c8b1742281c3f8885680ef39f4237838d146200c40dc807321c628b483790931436284c0528a510822310c484846705b217cc4d18076814b39f4237838d146201cc837909300260044007815b147a0e3c4fc802d14822384017893100420c2c6f08d4908cd01de73e846f071a28c403990e3145a41bc84980130022003c0ad8a3d071e27e43c8802d06963edc84f862f13ce28d40248c9514a200bc010830b1bc2119c1728ede806339f4237838d146201cc8718a2d20de424c0098011001e0e3c4fc846908da10441858a51149200be039802f00620d1c73e846f071a00b452088e110ce029403ac92f124d01ce01780312076003c0088013149a0ae48498e7d08de056c51e838f13f21e441c68a311436008c67f8a1100e601dc80c88eb0ff2200c3878075174228d44f68da580923c1c874850c80eb00b452086ff08de39f41c7838d11c2056c51e80750fca1fe4524885f0f42416c87f4077802600440078a4d1cfa11bc1c68a3102b628f41c789f919fe28440168a4105fa0c2c524885f11d61f9403b90ff141901de0168a41002600440078a4d1cfa11bc1c68a3102b628f41c789f90f2233fc508830b1492217c039824d0dfe23843f288030e1e143426f877106ba1f6c0168a41002600440078e7d08de0e34518815b147a33fc50886ff0572238403b88db0bd2279c2ad85b311da24b48308a5080e700b452080130022003c5268e7d08de0e34849815b147a0e3c4fc879119fe284437f88e100ea01cc017803111d61f943fc8a4910be43f417e90ff146a012412a820d068e101c46d87dd0782369287fc02d14821e842ec88c4a1fb056c51e879108de23840098011001e3ab41288a0d041a32a215cc0130022003c73e846f02b628f41c68a310572293487dc80521f3) (ReplayFast.packedGroup 6 0x458e06f860ca2c31c443f78ab522bf1c1c8aec0df13a1455e3138cdca1db22244624fa182aa19826b9c0d3023933ce25984dc993b12cc87e4c998fd22ad25ccc6f7000501de03b8da719390ed673c8d7880ef2e6407480b30162369c64c807701e62dac5488aa1073604c203bc0771531036607c834d1ae501de03b8ab101b21dcc6d38c99076a2a945cc890b081203a4470837506e23084106822f06ee0e445508a95152243b4024825701a6118c08e4a7992a20cda06cc3b500ee2ac403880d911b21bdc3808da714f103661da807715622e6404b80d91b4e3264483883519e613e42f584ad0c0d33ce64c80e9016602c404a80710ed61d9c46b88e10c0e2a6426e80f316d6007c5488aa104720e7c098459d805e095206cc3b500ee2ac45cc859d157a369c64c890b120e102441a8cf30fca23ac1e980d91e7317ac79c40d99932025c27c876b0ece235c4708609153203cc5f88a91153a036470789d099e7025c396872f09a613e43b5876703be235c47089d10c122a6406c8cf28b3b025404980970b3a204440d8ab51572344c34a8c990cea2aa22cec72f0e5a080426989d10bda037c3048f650b392e666d39157076a2a9403b8ab119323fec30e86210bba233446885e309be241c41a890b05ca45745cc915f041a2a1454c88e1045e1d9c54a86f71f41457e41a8e130edf23543b7515d8f1e1e645568a950dee319c3b58a99041a2e641ab5157a2ae369c64c861ca2af01dc55891570126025404b85df15521e7c1da8aa51f922a5406980e51522456e1c580490231455e3b983b5154a01dc5588071155a369c64c8907106a3fec310861d0bba23342f1890b05ca3e8454a87a3157220e455a86070982137469d8b709f4301dc5588da70c0e2a942728aad14aa029c50c80710982137438a84b303da27645ba8dd11adf2a644efc8e111b50ed603b8ab114aa02dc0588a190a020ed45568da7193235bc3b987a50f422a5455c8fa10c42187448384df119a178c2f088450a5a13bc26089df0e2a07b44ec4fa180ee35bc07480b301623e846bbcd7715213e860748ab11b4e326405b80b101e62a648ab8fa10a59455e470875918960dd27d0c7a11572344c55a84cd0a2e241c47086ff106a1dc411a8d799cd227426b7c077076a369c64c8aad1562295405b80b50162029c50c85330a6a137c260861b0c4223342f185e101d2241c485883508120b940cb8d6f1522374c54c88e106ea08bc54a87910e221c543f281ed118a276455c884516e935be05980b11aed326605b80b30d221b625ccc0b301620ddc5cc8d5515210ed603b8ab10f3a0ed203bd15d22b601dc8ab8d6f19322a926b7ca55016e02d40538a1909d233743108f9f119a178c2f08835107e2124429890b0e8a2ae455a819710123b8c6b788c499331cdc6bc87a709b22ae464c883f1f3d01de48180b70166024c04b8627154a01dc5568fa10d5e167436c515d8e6e02dc05880970ee61e0c8148aa4a2b7024c04a80970d2a2aa40598691016e456633886d8a2af2ab403bc07719ad455603780711202331c1f98b5ea1db455c548915922aa295405380950126286404b85dd0bda17a42f58aa913a21a5460990bf039e186c20d841921d9456604a8093012e2ac46d386090bda17a42f58d271552274434a8c1316d6102450a8a98a2af02cc0588093026604ac1c881090bda45566d38608993b240c04b8093016602dc36c86af0c562a442f4898381ca182203bd157154202dc0598da70db2327454c877722aa2af479b91571206250c55086e514aa02dc05980a70126286404b86d90d221abc48589070812106c20c8835109225a44b78ab5130601dc55284e90c4e37543a280c3209a03a41068c17152901de39b80b70162025c03b90298a6640a429a40778eee1b9439b8a55016e02c40538a19012e1eb44568a95070e3d2c8ac915b0a5a130438a8711100617a43048ceb01a6039454890190c5601da8adc4ff097212d43ed51598eee1b940f682110e2a36fc2608c98a2ab455c55086e5016e02cc0588da312761b6455c8691107e379452e890d09be13a464c8417154a1304299871503a245528abc93f12822af48028ab8a2ab1cdc3858a55016e02cc0538da312761b6455c87b10d2220fc6f28a5d0486243451a84ed0832454e04889a5043d4546218914f02ea2e028a7c38d068545361ec8af0a2970c8c46151158f3e44528a4c4011709451e1f983c88063237401851458fce1f12542c8d115093e365b88f8ca2872bc458a8d8f161d1fae1b987eb06e1450614b87e0a2730d141a08181227144fe1a0913d87de0fc403f513b8dfa0d141a0872f0e6206042c69139859a01fa89bcc8b140d3eee16b8fbaa26b23a447687ff07ba33aa899c3cb07a2061415f807ea09b3e7c30d862110a623342f085e3209944c637e8732a25f17c42f78a569de3163c0c2807e8bcb1794778512d82e60562895c33311a53b16894868b1b8a31ec1fa88fa832b1924320819502ca3b12894c8fd11f20fdc63d5127970a101447e51258c1a1cac1a351238bb218bc36b51218f46447e11687689a17200c685511d926621f421f8926a2372a6400b80150032295a88cc6fb0dfa295a88bc909188636a416c8b749b6f2c8c5898db7160144563d18832a22703941a151118bb22504370510f805600a438c510d80d6)) (q (ReplayFast.packedGroup 6 0x241c5b588351532231c46487e50ee623a447583e107be3d0446d85710aea238428584e9156125c605b80b31b4e1b742ce86a31582335c3188691120e242c689883f08122ad4558897115422dac1da8a9892e3157c55e80b70166369c36e859d0d462b0466b86910c622a44312890b081218dc3178aa5016a029c50c8cdf092e12541bb83d311d61ffc4008f4102de05ac08e8117009203cc54a83931531167666b862f154a18c454880b70166369c36e86910c4a0254049809715521abc2ef859d15721e4c692861d19ba2a640748ab1185608bc54a838b12e231e45504c2b99ae02dc0598da70dba025c04986af0c622a4431280951552177c3488d251532237c30d84df0c5e2a9466e8ab10c3a03a4093877112460dd24b8c20d045e2a540248d2a8b3b335c0498095012e2aa42ef855f157a02dc0598da70dba1abc3178aa50c622a443488625024e295405a80a700de286403889711856349430e8cdd0c363e0c5508a9901da2ac426f838911be219c6c888c711921dc447488eb222a1e6c10681710cce2a5455680490b3930ae6928cdd15322ac446f8c2a92e302dc05a8970a2f3242c8bbc1970c39337e05a80b311da337c485517586fa0d62881c3032205362e3f28d8aa2db1024648515583c60f42882c8471c8d3e661c7844706e13cc61ef8f989b4703c434f861c9af7200447582af113135e61c98de29aeb169c7984bbb8be22eea69eca55014e106420d8b749a5f08041a34d278812111c5dc8a9898c310646304d1f8f2e25e6024838512f133b609389071a2620d455a87dd19b3156467649578fca157c4ab4b8987b223aa5afc3df08cd25962cc85a7112d157e0598da3016e157c498893b1a4e1a4436c8ac1157224fc0938095012601bc04b80710d2a2aa46978aad0f1225cc663862f0bd2196c2ac84dd1a7a18343f288f50fa22d7c8a388db08b20d844708341156225160f58be88fab156432d455f816e02cc6d186dd0abe23f4560869107fa0fcc5508bd11539157e6d188fd0126025404b8da31a3e2aa42ef80b701661b748aa87e519ae35ec2af8aad19b21a44312861b09be1f544b28ab48fab2374093806f006221c451e87d5046a0d74117820b220a0d123eac095012635d22afcd7b11ba45541e98093012a025c6d18d1f1552177c3f280b701661b743488cd70c4a049c038881b10222ae42af86310c5e2a4455289450faa45b45508b891daa349430e8a9901d210f450a8d78a2db23740938d250c36351c54c84df06162a545b7c79f16dd351e6a384669af72ac40498095012e368c68f8aa90bbe02dc05986dd0d22335c312862f1af545566d188f8a1d31bac0f94d3d8166368c05b86d900e218bc2f4915521d134be0598da3016e349c34886d9127e2a845608ab91a5e2ad441c915f153245b43f288f51a6b2ad404a809300de24246a084091a7a2a740aa83c904f20a6c3e38e0f0dda2ac44708d34a2db2ad441c8da3120235041f98a9ca2d7274427c8d1ca2bf20e463f4d2f9b462a84560812710223d641e98d2f15320df420b846706162a5463f883f156243b63cf901c9a5f368c40880b3016e1a4436c8aa1158202540498d2f153a115c2088909024e0254049806f106a20fc3ee8ab105323cac470801b1a6b28541b78123020934be6d183f31eb1349e49f8aa115822ae4093809700e2349c5568d2f082e104454c8a9d1a262ad44088907106a20fc69a87dd15620a5c47088db0976156c2f889d0a09f1e546914d2f92162b02693c93f1542349c5b58a989a4f2ae403b890b0c6210246898ab50c5e2a941da8ab109d229721dac12711c2236c1da8d27142933b614b89d092970e2423444b9897213fa300c2b108cd049e0938abd1b46236430084b3129618248af8cec9a230dd4132837099db2ad44a58601098233b45568127157a368c3718077158233646978d3b1a2134be6768aad17462ae24a5c07119da252c300c127157a33b46d188d90c0134064998c4499db1bdc37d809709fe049c55e86f919da340455c8d2f15622ad405b80b1209e2a9426c852e9a0302dc05a8095012e206c46288cb125e2222676c6f715621be455a8127157a1b8c05b80b50ee61c6c6768ab90f4e2a94274873f1a0220d4560892f118d33b60938abd1b461b8c3b986f715621be455a88370e7e43b454a87ab19d945960dc8468a1db049c55e871b12020f4c47c86e30ee61bdc55886f9156a20dc3a0820d0e7e1bf437d89d10172235452a80a7143234dc7c98215153211d4550830b070e11b4233818f206134be37b8ab10df2049c55e80b7016a025404b877d157234bc40d90ec824f369c093516182aa0f3a093c12711ca2364038860722da2ab467991610eee1e245588ab922ca45aa8b0c8d9024e181c8b68aad096613048ba86e322c145b646c916d0c0d45d6093916391b21822093c8d9024e1bec37e89d122c645b637b8ab10df22ad437184d9154a1e0c2748c290e7e2ae441a916ca2e7199c4744127824e1c1438389d111b201c406f860d129718bc679412792962ab43718ab5024e45c63f7871292972ab43c7894aa2df23541c98370a2db02dc05a807119e61c7439088c4a2d702dc05a80b10ee61ddc46285330eb62ac28b4c6410f76241a8b3c0771581459603780710dfe1bdc418515d8bbe455a300c6070c1a1804383870522b9) (ReplayFast.packedGroup 6 0x13ac39f4da3887a237c1b74d918842314a6bbc5e9176535be024838504b112ee25d855a9ab3237c223836e9a7b00740ab4d3583be1cc2694c0e5073a0d12693c3990681343e46e88da99db0acc157825099bf07841054cd987e624021f2d05f07c9335e14b87dc995303e41ab4c4791d60f4c6824b9387a6444a560c22706dd2af62058b92957311a423682d7061d2ad63f78d6a95631ddc5f44aad887a35e2552c0ef02352a763488924953312d427c406f8dd601ba548d13710b929a63f3889694ab10f450cc38d06dd274621e8cbc92e71e24687497191ba219c654495790aa242417080b4922f0f6c804455f8736444a1dac2b1056e11b2093c2af061d02de20d890a816b1b943a040b38fde1b9c67f80b18e260f4c04bc1eb068102560ef820a81271ff467540778dca1dec69b4071901623e2037c1d10e2501b60368aa50c5e459c0598da7016e01b4552862f0db21a4405880950126025c3518aa90bbe01bc26f861b0c4618ac0748d7680df02d449a8ab90166369c05b806d154a18bc36c86a3122e157c09380b1012e01c42968e73098213642ad8aad15022e8c55a406d8abe2af41da806d153a0f6403b8ac112ae01bc4754077876a29542af8abd00da01dc54e40a782d611a2037c55f157a029c03680b51b4e049c05b80b3126a2ae43f487f9156a2ab403786d912e21ccc7348201220125c609385f511b501be05a8127012a01bc04b89170d461f745348ef30531029e1da8a550abe2af40368a9d12e22b0403bc41107b2029c50c80770c6211a44758a910376309460984670af20ac47a0497180da2a741da80b51b4e02dc05988df12262a6436c8a5508160cb43188d5880db02d44b88973158224d455c86270f2601b43188a9113a2311c46f88dd15322ac40798df093a301b43188a91076a02d44b98ac114aa24d455c86270abe2af44b880950126025c2ee85e91552274448c8d27088e337c4678a99156a349466787e9193318e43e249d18abe2af42f485ed0bd6274469483cb07a20f4c14b8c9911d5311e09388da80db25cc56080b51b4e049c05b80b30db201b448b8913156a337c46d4a55816602c41bb8389152228d63188d5492e702d4481855f076a11744a1888b157a25c46d38a55014e0254049809700ee189c31886bb15220e244838909146a1a7434a8409083234f44b78aa9138226cc2f4865b177625cc62388ed0af219ac032901902de05ac653830e988f029c50c83d307c20f7c1e48ba10fea336455a49739b4e02d435d8bbb0bd2196c2af8abd1212105c54c840911d60f4c69a8cd9079125c66238ab512e201b60598da7016e1b642af8abd016a049c049806d00ee2b0449a891b12261a8c55c87e911d60f4c7348cd692e3157c55e8c47156a02d4093806f00e225c45608935157220bc3f4883712e623ac5588aad07a6237473488db0bd217ac69485f513a23bcc1e74971876a18c45488625188e2ad441a8501024e025c4248851109e2ac44b88a9911c2236c2f685eb22d525c652a80a7082e37444b88b7499af05641e54c47816a311c49a8ac1106a337c1da812714aa029c03b86270c622a441c488db19ae2ac44708a99082e37440798c4312e20d641718b7499af02d43138935158201dc35d8cdf1b4e025404980971ca62aa432d8bbb0ab2274427487830abe2af431383b5024e029c50c809700e20a5c5ed87dd0ab61f944ab88090c6e23a41f083df155a42a47a04c47906a337c1da845d1572311c66b8ac099bf025c03885e90bda17ac2ad8bdb13a1335e05a87930c4e0ed46d3812714aa02dc05980a71432236c5d988df12262ac454c86d9108213a41be8631152203cc6e98dcd1ff6233446885e30e8a1b1c0cd8b78988f02d42af890312850ed631383b4954319a43338ba08857134c6ec43b5816a2a844a08ab912722b040938a55014e0254049809700ee18c4548842b0d3a1a7c34a8aa90bd20ed44848847107e2dd45588d6f12e3295450c80f307063fec1aa832f066227621dac093012a025c05a8aa112722b042158695155217a434f869d00ee18c435d89411572157c55e87931b4e29540538409120a25c454e865b198e05541da910516ea27046238ab5199e1fa47b488eb02e219aa623c1550ab2274414b9090876b2a7420480b5154224e4560855f157a250455c8127012a025c54c8c471f7622643f287e9156a15644e883b5052e1672623ca55014e043a4b8c5e90abe2af45608ab91b4e049c52a80a7012a024c037806d1432025c1d1842108463e6c54c896f226a3d5c0b888eb0fca1fa455a8cc702ae236c00d88e10532167644387dc885702d45508939158201dc3188a910d76250455c855f157a295405380950126286404b89071216311c423859d1552177c6d18d2512de02444e7842b1f363f4489a459d816a24e456089411572157c55e8907107e2ac46898ab51216369c2f4865d0cb625c43f28df50b3925c66898ab5120e20d40938095012601bc03687dd12e20a6454ac01b02ad25c60aa8cec8b3b102405a89391582049c3e883c911b62a744708421153102d66d3855f157a02dc05a80b30dba1a442ce86a3158225c455c8a951542241c48588350812231c24a8c2b8fca37d254ac9711572157c55e80b70166369c36e859d0d462b042f4863719ae18bc55286910c4a049c05a80a71432))) (q (q (ReplayFast.packedGroup 6 0x2b9a938c27504e60b0c194526f871e45ea936c07f09b6181a47bc38b11ed49ae1618326a4d316ac27c52678c62475c304526584020d12931c44d06dd498643d887d1fed470635291c0a1672144859525f81c20d0a92ec22f11c20dca195c0a3014201fc0ac855724b60cac41482cea4b722ec45682cea4b30fec1fc807ea4af17a492accc70cb605342a8807ea4a723643f18a71193949462f785f11411493e1fa8e3294831a14520524d871e44e2925d24915920df4562524987120e0c579524795a60e2458f50118dc2404436b5237998a48dc922c8fb11f21a348175243857e0a72920c795112d48fe1df83bb06660cd41ee83db172d07ee0fd8730a47b1a1c71b523b83f20d0291cc8fd11f248de410902e9daf1da476b876c9fa308043994aa19f7a2a847e89235908a3faa7e8c4251f363f444b7913495433ef47cd890b18861a6c4b78b75154244d2919c669133d489649b88d7244a21bc436801708824232918c733245f17f41a3522d919e0eda7b6c40b1ed948ae1ec8e1ca4530a4c00b52278d0a28b2912c8d72142249c0d886a7087e005a911c1fd08060d1a910c7710ed21e7427c521f90fa249a753c235044e1ed22fdc5fb0806101475345fb868e338c2fd8c31120148761f583e900fd486e480921987ee485e1fa807e98b31eac62c52158a72267a753c8d900fe30c47535129a2523314909c3f51b8944a64979128a4230d0469f8346a41f442c1a34ec592763b128abc69522ad48364848c431999180615b8600a1af0acc86b520b86f20cbc107906aa413218c4328014a40f481c57287851681481e3bb879115cd45265a3879115d901b603691489de301b4778513380da44ca89cc06d227144fe036913ea24f01b48934ec580da3b12894c06d225144ee036913a80e701b4039400f80da003a817c06d205d30c60368c30a08301b48204f0180da3c0265bc06d196d4036036900c990f01b46434c3780da30da22ac06d08a93cd60368f349d5301b47544cb580da32d2750c06d1d413af60368ebc9d3f01b474f401780da005a00ac06d002900660368018905701b44154dc980da37226e2c06d1b8937a60368de89c6f01b471b4dab80da36aa662c06d198932ce0368cb298f701b463d4c2780da309a530c06d14c1302e0368c0a995701b46554bad80da2eb25f1c06d17c52f2e0368bca97bb01b45ee405380da014a02ac06d00a92f4e0368bd280ff01b403f4ba980da2ea25c2c06d17092eae0368baaa40b1e84434920389ea1daa900cb3d18262d728ffc06d1bb2005400c8017008a1daa8fec6e50eee1c428fdc06d0cfa19e403f51f98bd617b41a281f9008133963138ce497c303945f051718dce45c28fbc2cb068d47d649391f3a1860dd28f8c06d1b8a20ba8f7c06d040e4074398858d227147b65ad8417164147ae81b88cf06ad3db61be8f6ca27b01b489e4be180da444c1a28be123d30b248f3c185080d479616682cb0691478e070839b068547862058f6ca3bf01b45c287dca3bb153432d40fd80da006407e511580da23841b9876d222a1da28edc44907920bcc4964e39836238e28ecc6090c1a18bc26e51d780da1a0c343807ea3ab19e433051d380da005400c8a30a3a31f843ed82f30531473e0368017002a00644f951cd8fb647343ef46c788160df436351cd8e0e472e1788298a39301b489388f8a38f01b426c8f3b0e5a1cc4735858f059601fa81bc217206d47162d884b50ab5470e00f855505354706036855100fe19dc0a3865ca37f13e48dec01d020946ee43e892ca2fb069c8be51b982f607328d2c1b1234946de3cd8768a36b102460951b38dce33fc3f78cdb10a21c4c6858171056625645d089f516ea1a6c33551b18f3a1da28d7c40918a146b60b986dca35705341e751a9851e1f72880c7ad2201469e1918deea34b06a432e51a39282452a8d0c217043607ca478c3e1014e23c28cfc5c3098e142a8cecceb12ce25bc4cd8e5920fd466e0e586dea3330b6c4d48cea9edb0f641968c2517123e6c62983b9076e15e40b287e919d626dc0eb8f6ca32f1a9c8cac86d1249464e3d688caa32306c436e435b88420cb41ad518f838a1b6a8c6c2bb0649462e03686c1039238dc4635189845632f28c3c2370ed1076e0ed8282a30b242c483864105ca16846664e858dce3a123bcc4e90ef231ba8c1c5810ab94606331865b02f2055a8bfcb110ff22c2a8bec0cb02ad3fde03680151fed365e3728d96a2f708ac1b7516b889a45128b3c8771249451643c8926a2830be4441513780da005c00c8015149944863f287db1cdd44560d68bd2a203014413a50c385ee37660368dd8951b1dec546505b86f6430a743c7b91d0d22063ba905a8edf01b40ba807e8ed71dbc3b5487f90fe028c4404f8b815e3e2a017c029005d42a63c28d36a06300f48184ee380763b8a215c4b308553bae51f8eeaa0f31b9c8a24953903a254a532c77b14c93a762dd8e9c9d5b1e647564f4b8ef63d2a82fc86b224135260578d48a00300f48004ea38e063a8a804c707228128f64388a3c9e570e4c83c41dd8556077276ac6fb1da932761778f2a8e431c8464e4fff83c23ffa801c6ff20053d5e0368017002a00645044f1180da005c00a801914b1307e60f8ef2971f032c5c74ef380da005400c801718e1317e0368c5e9bb3005c7884da78dde) (ReplayFast.packedGroup 6 0x1fa45ad5339a16e1c742f4933926e3248446d5339a6724dbe46f88daa6db0ee46dd83d9162e2c746148b20a64b02846d69324a673197432d81a91b5a4c8e0518450a16f17a499c829d259205549b5865b078624049a18409098242dc9915039842e40e285bc77308924d3400c90b6a6d736b4257809ca6734d0c2f49339259223e49a48f650a4e3e3c35d865aa6d32d245998b5126cf13a46375357871a29f299cd3570812130499193388a2f145c9ae5365907236ea9b1c6b90d76231a9b0c39906864d7e1e9933ca6bb12b427c535b819604129accb5510922d3a9abc6a326714d565878b0b17462c429a9c39d06854ce696481a9269217a432d857f095e4ce29a8c01500414d3e5088a031746008285bd137142242dc50153238d224c8a9a6c6ab0cb64d2e2f785f101394d2606492f2a68b17bc2f8809a97872d1c5aa8bc316b14cf673788eaa67707ac38a533780f601f4203429d853a4d0c00b933b266e4cf49a253378dfa1ca499b534783fa0b3a9a2d33b25920f0c48085e9053a36b432d86912686005c224840909824c8a99dc29d2686005c99d872918be005c17886fd03d14d0e0d881a9198d4d061858b1aa67f072403f53319cde4cc45a3533ba6764cf6383932aa677027c2f4801f00364b240ab92f300f64ce699084dca66f0bd499ac29103d14cce224844b002d4cc65aa87e716b14cbe5a48b5717462d6a996cbfb16854cae17c82f10fb94ca64a088c6a64f2e245925325836206a432f432b889e113400b429d86560a7429380a10bd2006c82392f30c114c7e98a80e703fa01fa979c17502ad0a76050832b01464c7c22d85e900364c9437e872913be4bcc2d985bb0fb60a72979c5e91caa17a405080a308b61bf44ef801b053b411c0ab8079053a4bca992c0a10656007c00d84dd00f6055c8234cf796a233dc59953238ee60daa98fc5e90656028c050801b0d562e0c32d90470a92055c03c817502ee05cc14e931f2643149c304531f8bd2007c26e86fd0e524c7c68787b511b607a446f891504ca098c24c8450a63f1bf43d4879b263b236c0f488df047d4c6e8178900a63320dc98bc6ed21514c5692c9313871a0d02240c48102ad4c465ae8b5512922d3a240c17502ee0d1a1b5c90b26150cae0518481208e17a41e3832b0dfa1ca43d4879b03d2236c1b5823ea61f2d0c5a08b291a7f13a47da432ba08e0f0c480832b0b6640243b984c1090234fc8d7930aa61b11ec23b88c68657120482383c3120205341e385e9003e006c32d85490b52137403f85270f5a1b5c4a081fd06554c2e7448b5ca6132d0c4248b409a7f411c0a685e9003e4bdc2a484dd0a4e1eb469f5307926a1b5a69fc44700fe10dc3048d3f03fa44fa97bc6ab25f14bce46d81e906d6238a96fc74709d22cb2753cb4d09d22cba6d7cdaf16861bb45a04481a5ee028424086fd0e52411c2f484d909b60f1c1e1814d11b607a403f87571d4e4b7c167831d0f69120697b801f208e4c1c2a486570b52137429386d70db212049795307a08e0f0c48085e925ee1304804865b25ea1a44204877312163a22982cb5916aa25cc5a3530391c6236a980c6e70e294bfe1e18900a5ef4bdc37e8729208e17a426c84db078e0f0c0a68d0f0f6a07a403f8263059d4bf65ac8b31169e30a45aa52fb96422c5c58e8c29163d318e46e8c62a5ef1aac97b92f98bd2196a97bc4370d56028400f85490b5213743178fc90db203948dc52f596b22d545d18b46a5e7152490d8942a5e30fdc03f4a5194a220fc41c900314114b0e04d8099013a2394481888b110a140441a85e90ce2242448384090d22196c3eb85510bb61b5c4a18c110ce217a47e481752586055c24483c8a5df15c47a052ed813a026c14d8a1100fa20e42ae92eb985a196a974c671224618bc2ec89411f9246e436c52e796f20d4a875d0eb14054b9603f85511d3d4b8e3ee880d1c6e46ae89e91aaa5c306b40d383d0a5bf0bd422c52dd834e032c084519b9282466a96dc77701694b663d38bae8fab17bc3ea52d7883a107c5ba4fc5840e0e641a44a61927e3f1453052d5842a4b4e4268740a517005c9454fe792823f9a968c7f90e254b3e18b92cd8872125a965c3230f4609d2964c5e9208e36b433052c78cf617a479a88f9102230c40bb8181208e19846d6860ca58b231c46082e705761ea4192525f80fe496492f52c38db2181c2c285da98ef176463b52c18c562b1295fc7a923dd4af631792aaa5771bdc3b387710f3e08e295cc2030691273e4e7842ea56f1dc43b586f70f6d4ad63fc8b88a5671bdc3cf87689d9b04dc7664ee1870e3b82958c7e50fba3ac2957c92f246d4ab622786a912594aae37b879d238d4aa60d583d11c720afc14d52a7872a0db203ac86f00e94a964dc8ab8a54708ac1ba52a1889a113c00c529f8d761ad4303529d8d4e420a946d2870c19480e43d9202a1ab219c86a5289a5124a3294dd0c30ed92dbe37b8b6ea5330e4c92e529788620f2a94acc0b11fd4a4e88a8d78a5230bac463528f8c5a034c8ad528d836216ec17c928b802a006451c52898b7606c417c8016a50f13045d152858876317c1c684391fee0dca941c87510e63fda940c8c911820b1c192527f9336259a93ec867126e24aa93dc38f1bc549e60be81cca4ef0e3c92e4e2d846e376443d8e2ca4eb1fa444c52738f2a)) (q (ReplayFast.packedGroup 6 0x39c06f925900fe4d1c04c53c1853e4cfc7b38f8f0a4e154430480e701be4f3a99fd3d7053e4cfc9d787ad064601ec2bf93cd0cc24fa4745860924124d8a99fd3c1053e4cfc41a886510c64a2c6169392a67f0a7c9f385230a4e4f5c26a894122223f8499f53f18e0e48a43ee53d78ce24f5a9f7c1af01a14fae383828d0fc14f5e14f93d7275e1eb403d807d0afe4f3433093e91ece3a2c00d92090fbe0a64304831926c54f960a38151279f4f3c03f53d7a7820a7c9f3852709aa18249f793e5114a1a949eb53e5a7ca1a449f553ef853e4f9c29393c10c124fa42ab84d527261a449f588652516473c5e88f10a7db01fc14c80dd01354fae07380df00fe3c5c51c8a5917a227ca9f4c65b0e9a19829f3cf8f0f66217c69953e58cba4e4c3b780c9279f3c5c04c53c1a7824f3a9eed349068d4f3e35193cca78f2d3c66e8b309ecb102c580429f8bd20a7a384c8d706ea4f1c1b7429f853e19ec9df87090a4e19ec75cd2c91eca1d360d593488e130a7c33d93bf0d221c2414e8f8f09ba198403d8901184e04d4745917d07a6032412f8ddb162a2c0c592832d1d71097e36687b3071e287412f836c8d9b238446d874d06e90a7e3848773279e0a7c29385230f421304338930b0d2213549ee89412222072403f86cd1fc14f7626093dba7ba0daa14fc709279e19c414e84c109ba01ec03e829f27b54f863138acaa7b71a443b993daa6d321ac18d9328853f1a846d686a50d221dcc9f087b30cc23a2c9e1801b063208ac14f82fb106a241c9b453e38d9a0bea9f0c8e10cc245f49e193df846e0dd29eec90727924bdc4248e87169d4f6e9858e8586d63a149eccb1308422c02742d3d108423a129ebc5270a461b5a9eac32d17e23b6430a88d2a7a721245bf4e859d0a2c2a9e8d3d115f13a167428b0ea7a32bf47588e7ea79f19c49df52f79616104458d52e99306196c97b92e8a79b3e3c26e858b0cb54f2e589841116454f265878411163d1c262f48708a78f0e4473b47098e124f06293852327814f1618d88c6a78700540ab53c18d4624d433886d6a6e32c4c5768b0116460e042059370a77f196c9c992f7814236b2384c29d277e3e3c26e87b300f616142c591d525ee425c32d8157002a1c244378319118e244c73453bf8f4223744338f8f09ba249c496807b00fa475445d86ad0d56055c00d8015053e0bec3a68e68a77b4c944768cdb1b754eee9dd883f10722d2a9ddcb4d10922d4a9dcc6a10b79246648c85bca76f0bc417582cea76b2c7c3f48b20a767080c16753b196922d6c6b48b5ca75f1ea43d684dca75b236c47087b4a7572fec3fa88511dd50f0e6d783c2a75321843ee53a7a6560a3c3ee87e10aae221a9d2cafd0fd22bfa9d1c8371a454e861c08bb6830b060c0c283469cab028472a539f81e62b1a9ced2591f894e6e1c88344a73300849cbcccf14214e567348e7b01314dc65898b01169e3d6c57653259616309458d5291a4b20d0a92bc2f9252142de16182c5068d3956051845a853b19c414e4cf38dc61dc46d74bc3a66223a21e1d33111d22f0a14ec409053a42dc6798e550e3a1ca499584d3268627941e1938b271d0f0e4f285e926562eec92b8cc7013a0a3c1e187dd059e328c454874f110d27962f493710bd2495c14789e50fb9411e89e83469cab4c949a18cf3208e39549c590b7053a10249ca84cd271d4e569a184091f1e3a742dd801923994c9635190469cab33cc85b829d05f20bc472a8e9d02aa154489e83cea08f4d0c2f48cf3216e0a7426087d51776495c663865b0136280c04e828f07863e3c4808527226e411c51c93950fba1b8c37f8f57200a00849929122a72b45b451c5047853a42dc6798bbb0faa026c04e9343198e0f0c4809137008a149c92b828f008617a432d84c10ee628f47ab86e5208e23543e98925264b1dcc7f787150ff207ac92d8020a08f1f5404d9343013a010c0228a3d1eae1b9426087dd10c235a40104e9d8fb61f7c46c83c70cc1395617c8b71013533ce67984d3053a13649a190b70e3a4cac39484db1caa3a742049047239b00549c75047a68642dc679871d053a1ca426c84db0d4639520c9c193133d39562f4932b198e39540ab807902e6472c3ee904708ae4c5422d50478cb6155c48c88611f1b176c36e4e558be2395400a4cf3a64a42dc9a185e9272633cc00e8015208e16ec9a493211f1933ce348829d216e4d0c8e685e9081233cc266938c99e73e3c330815700f601e467991d0a39b4d0c35193929f1b3e348e684dca72717a432d865d1f1e4d249905325853a42dc17c932516e23e3404d85270bd22f929c8caf907062b3a8e6c07d23994c9617c8ec3239942de14e90b7264a1c7420484d30bd24b249b5815511b624849c7cc5114714e364858a38a6d72eec9b5865aa71700542d98fa18be23e829c4c0d3068d4e1e5ab8b3316b630a45a84d45a4b235129c2cb55169e34fc5985377965a2ba45a5937715a54e0e5aa8b01169e363c57653818dda40e28a1cb0d22862b72851c47b21454dfe586883f16214ce65ce8b58a64b4ce499290b726fb1ca426d92c926924de29bdc71d11b54de692c8346a6734c9499c8457014636b414e934508a642dc394937906c219849a48344a6f34ce414e90b70e3a4c9422b934511b54dde27487c2804b009450f5375961e1fa4588537396ae) (q (ReplayFast.packedGroup 6 0x241c485906d27914be66ec8ff706d941b6424943a997b50d42ce8ebb053e32f48364483868a120c1a34d27a4b2349a836d37d20d947362b88f069d233a448e68b0ea0db136426d943320da50042ed85a925f150ce55f8a4f162a2d6ca198b5ca75b2d6c5ab8b5115de4c645814fcba3721b6a65ec29f0e523aec2ce8cbd275a1e7c26d93151f95513e56a87e915a53f2e9c393bb0bd2241c34894011f96196aa26c0cb0081512e2f489dea75b0a7c38e8cbd0bd24eb29efc8e127bd3ca67948b14a8932c3c4a48b0ca88f3c1c568544596ae2d443768cf6a887235c7b3543b961a104458e54358b3a02846d685e91ecd50be9dd942b16fe5086a178b0ea41306bc90453ed962a2d745929373171148260d3865ea39b344c588459d9d760a7c394871d053a16743cd87a90bd2136c75b9421286a473490487dd27e25114663894127d94826432920922363d5c8e7928b1db603f28e6d435053e1c7475d859d0e524732a10c29f0e3a136c75d859d0e5250d498a91cca7db4fb47f082bf064250363608494a7db0a649f6831b26c618228e6c5e91d6e50ec3ee93f128865114663940d0c12508478891cf08224732a06c6bb0d725032a22d3b11d520a249e154438bd23adc9f887dd251628e4a1082e7051218249b18ea90296331aa1dc83510ca3c448e78d41251550d614f84db272a1672a06d2c50fb94e563528cc727ca067c4528d45914e1b722cecebb053e1ca438e859d281a50d43cf84db272a393490885e911b61d3c9f88d4526f2039c0ab89f31472295ca1d8cc6a72b0a7c38e943509b617a43528cc727ca1d3c9ca533fa67e2422a1acebb281a50d2a20c0e30c1150fe0719266a803250ca0086310dad3ade2ab8eb6862b0c541674edb865a0e0476d543b88424e3aa06d40d287550f6020804300215036a06829e9d5f155c7574f1f9e3e2c82a1dccbd0b3a0a7c39494370f6950064a18cc70dba05cca005437871e0d022cec59d053e136c92c459d8b3a0a7c394871d266e50dc3cf85e911b61d3c3ee82bf00fe039c1a29439a4ce0e82a1bc59d1d7650d614f871d260550ce5928f6d16054c0e2f49302997b136414f459d853e1c7414e859d197a238492c838d0afe0dbc3a987da997b167414f87290e3a0a74a1987b524b20fe450e857f27d21f848e888d703c632f2a19c59d053e50c626b9258a823155c350865a8b3b0a7c2ce940d8bd2397a2cecebb053e1ca438e84d90f6a17a450e93e90302037c2ab8407057e50442ce4ebb853e1c7475d88f9120217a446d8913281950be5838b0d18522c42a16cb4d17fe2d4aa06c65b0afe40ba9fac9a91f194db66928ad0a35b235c1ba8dd92826010a84bcb2f15aa2bfc7538dcc9d7717a475d4f8d877a0ee416e82829d770a7475d86ad053e46b49b68e07013e0284394871d212e19742bf819f02a24f9404c87d727ea244498e87ab1f194fd675d829f26da1c749ca536d8d5a02846d692f8a35b1ab4050829d148a235c84b865d0afe36b443093e49d770a7c394871d053a17a426d84d90d46331c32d94291d762e0c2ed800311be4d84a068157127246b29b0c01502964fd403f4ebb8d46196ca149349026a4d849a088dd11be24e41a383d325fa50ac475936d0fd22c3c1968ebaa6db2c4419691d526d950ae57a8aff15f630a457e54298d4624d49a0942790c224aaa06d40d284b005c8e791371e22446c01089c313963db2a11ca0d27022842a0ecaf519ba2beaa0ccebf1535504e46b823184620dd29dfcea5268939f60c08e7ca76301e40a5809b05314d066d693d70d5624aa14fc5e9053d49fe93f81f2a3ab2c842058afea0434d0457243c39de63a8c638429f853e19ec1e18f67014236b42a8931a87870a7c33d83c3120223e49c986bb1f924fa475cc551205d1f66063804087870a7c33d93bf1d721aec47c4313874229f214fc5e90ce20a7c35293cd0cba149c2919020853f0a7c1e194190ce20a742608773283a1a4435091d50f5e1ec4875852728261c1c04d84d50c124fa406e87d30fb201fc18982fb04564ec2a09c671098243ac30494132843507c2a893f10fba0a249f6541f8fb60bcc3f051d587865064a0e86a1053e19c414e91d50f6e149c26a941f002a3fdc00b91cf25164e3c21086cd14ad507e37f887527e21f7414493ed0c1150763389392a8372c2c5bf8af8a83319c435193cd0cba149c29186d9033e4e4a9d8d3b11efa505ea0a883f15fe2fc45885415961a2fc457d50eb802a43aaa09c8352763241c7becb491efa4ec2875d1371eae005c875928aa8230a2404d940f844a07a2a04c0152811503643c940ba7e2026aa04d1371eae005c50180210ff247f2a03c1f703d150169ec8c02a7ef027c44353f590f20a243ee51d58f4a393437f8f8f09ba4f343ed91d500f621d40d593c29c0f237470343c38bd20f0a9adc22b06de0dd41cb935aa6c324b49eb865a87870a7c260877327ee0f0c26093f50a4e180c9b084dca807080c1a0540192861b740cf81cca7ff2be48028afea7fb40145905361a5ea4d8499b93fb868609a41a353f9a776241a1e1c6650b1613743d283c2a7ef0a7c3db85270ce24fd69df92c90e9a18229ebc5b51b594f3e9858e9126a94f06582933f882e2bc214fc5e90ce24f5c14f933f1ece15447c78527278222a43eb93cf0c114fce0e29110a79f) (ReplayFast.packedGroup 6 0x25bc25188550e7d5326376884912922fec3e5820d081209e41b6833b0791531647188db0df61bf488c94c51411531e177836ca98b27e46c78a10a987154c04e54c18aa60062a5fcdc7258952f63318581227a52ee1e583cf05e20a6aa5ccfe100fd52de30088eaa96b36a49d554b38df61bf402054b184121ccaa57c5ef0032054c33154ad90de24aa74ace951e5152ae5878b15161a2c1467d8af0a5bf30e496f4f659eca2c4aa54c6ed0e89529e3f78b1aa947528ca4a549d87b22c52a45cb0715c22cac57a8a6d162d4f6e92c849484bf19c412f53cfa04647ea985c28b07a10a7618d849484bf097c25785ef053a196a92dcae516523c1c5674e8b859e496c745521f92821254745c8bd0db90a7612f84af0bde0074a4e829d0cc23d9c83789009d0b15e4475429d8d460a72259c8dd243d0a7612f84af0bde1984a4e84b31d6e4fa47b38691053a13043b984d31d0a3a2c97a9331261623ac4858dbb1cfe4bda745c01d1d1605cc03c906f0d22007c26093cf04164cbc748838d06914f3e3b986910d42006418b848f07264f3a742c4c1053a097ca4e85ef095e3d9c2598eb70cc200748378e8b02e6134ca5384ad0ee64f6c98586910d4200644358e851ec723847b153db8d2213043b993db2915529e4a086a1092a0c6c00c54a59606349456c52179202134490b54a3920e242c42488ba862b0fa418a54a1921652546898a0a862b0a1c18a549d84be12bc2f78f67293a1982a4fcb1b16d62be2a4ec14d293a134489e549d853a0f24268807f050e1a8400c4b6796ce0df41c08adea93716b42dd88c6a92b2c7c5b58afc9d6f17bc7b38eb7283e0062a40d47b29024b929f7d4950cae0a7c34883d1051e0a5403f818129364fbc9c5549b9412008469c8a38a92f51dc32b83caa92b19841e287e0a92322a4167548b96922d5c7438b5ca78b21bc49b93c4a7cf196c32e857f029a01fa9f1cafd082e2c7a980c15307a14bb6945911b16d63c42904ca51120d47b62db85bb0ee143fe38193350466005a752c28b03d138265ac883916b9282e8f68afe91772c7420b8afa8cab195450690ff24a1195646c948a853f0a5c1e8425f853e0a7412f858b0c0a47ec293d13d1c12411a1b5c3e70abd097e2f486550a4e0a7c30188bb279a1a4426e858500fa3e3c7b38fa119b20a742608773286a4824350825f14161a8c97687a327ce4c2c1b5820b14fa0d1c1f383a086d71a8c35086910e06005c7529369052207ac1e483d306d64f8c5a3930116a94f8e9e888eb082e4d3e58d87ef163d4bb63db94951406008451c8ba3120e284480188350fb5282e14e85e9053e19542938603117650d47c78fa12412097c9e686a10d223d9c66c84c10ee61ebc3d9949111c6236c5059009002e07940f3930b06324f8a505c691141a282c5048a57258703cc6ea48bb8e521b3626d90468cab17a430480df01ce034c4c1829f19b20a74976936b25861e843d18f8f09ba4f347b3858524121b3432a8a0d141627e452b93e101e6456a32ac6a10caa005c45d831b20214b0e14e829f19b24dac2f4860925da037c260934f1f1e1edc9e68f670d461a84a4a8a0d140629340108a3925862e8c50890030fb5525638181f904524cd29a7c5e90c124bb406f80e70982135489e807f07920a3c145934ea6d717a430492ed01be260ca4a936b1f1e1ecc02a93cd1ece1a443509497141a026c5058a091baa03cc52b9499871e4be2a4bc1f9002e0a44112831907920cec136536b8bd21824a4a80df01ce148c26a9307227a01fc1e4828f051628449b58a0914721a446735495a5da037c07385e90f5e135489e807f07920a3c14590eb0d464daa976c0df01ce17a426d913d00fe0f24147828b14224dac34886a314724bb4483802110921e6c5045493a70a2d72752c6a10d763a92a48c6a3148a523e46b865aa91b283450490ffa1fe0082a45c0172913089499a548783d61c6232ac703002e08cc14882fb07a21d3c32a88da9d4b005c99a8ea505d2231aa42c09b013a0264a04548382a61a9432f5335a66a005aa40c83528ff241c945547d8c4e2caa983c6a3260d51ee43092e4a8f3402404e94778fb6507c4435209a4120412875c09b013a02648755475846e0dbaa39c7d90fd551c60509348a8df2c7c57e8b4b14da2ba2a36cb1516a22bbc5928a6d160551ae58e840b15f551a646e8002853f19c414f5467907e3502a32d45f25f9518e1968cf0a8c304047fb545f91da23a46dd87e928bb2c446128b20a84b0264a12545b9dbe01240de5455961e2c1c69f8b0c8b3b377456e8b11160a2bc420b8ee0853f0a7c2ce940189b64c6a6c1c2791b053aee5e88f1f120d32f677187448b3b3aec14f87730b3a32f43d3879b0f52500426085e9286a4e049f08eb326ee450ca2a945995f62b44a2bc0f31db151567da8bfb084213a457a538196ae2d445778b3327022c0a76dcb0f15d23b6c57e545196460e1c57654019d760a7c65e859d0ee613043d3879b0f5217a431b872909b64c54a00943528a24f8631593e0a8a33fb49bb94511f6a2fec2749453960e104458b5451947e2c345738b1d28762b441c38b4f07b22e2461284690c021fd40dd8f40a86b18c44c15401957e293c58a8b5716ba2d445778b33164a189c27483d9070e511447587f50fee23b42868f4104924df60b5846ca0db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe341c88b1d28762b446a083d9171211a40dd8601188652d26f5d4550e1618dc88c8ab314fe2cb479b862727561a7c8a188ed11d615e46f58855191627dc4fd880700ca19aa6f5cb2d1a8237ac1c68b1ea2872cb45218a7f15660f4c1ed83d907ba36ec1c6834103d608246f5885501222dd44dc8ba106221594756925f15a537ae313890925be37c42048deaa23321247da894917f6241c2d184251a9e184c2758a3315462ffc19a8ee29db72b741c08af09417450c88c8edb155e29ec5958b4b15f60cb41c08421215e2dfc1a98f512166083c4cb81f514163f4c4754a0b96962bec5bf8a7b155e0cb488c8381215e42cc4d9885108423d441ec83dd0622282c75694c315a219942f494349db73b6c6c788491a9e2bd2981c72504bd44665738ae927a62b6a505caaf14f628fc5a58afb0fea0cb48578b7f216633aa001c4610e4e000c4098a0b20813e86185905090ff0f3c3e8887e9417053489e8185079e1c6c3e8869110ff3e8433085ef079e0f2c14b938c8e37197c3e883ce8cab242c4838a0b107e22ea001d4dd08c21c9c38d8773260619543d580030b06163c1d185e90cb61a449fc9118800720bc89e913f05820f241b080028cab21fc3da9387249a160c2c7858929aa1952981c4610e364c0aa70c3e905820f2232acfa10cbe196c0a985ef09f616f432a54dfa776242288cd11916b953762308727103a5346a5f882aa98723a49c154bf81ce411aa4bc14d271747ec663491391aa1a8c5224653a92e1e9c3d4846104be1ccc10086530892111c225891327162eea489d34d2845194e12f873304020824a4b87a708c2194c89e83e7067252fc45c859129860f4414d934511b6244c32e54c3a27a1524100815502a60f1432c936f298552fe23094d107a20a6ca5f93450afa1982a68c15502a60f149a694c311be36d497c54c38f4e1ea411e942310de026c17d854d117a3fe2a11c01922363d5ca1180fc8ca752ec1e48155029a0a6c9a6807f268a026c2a68652a69b530c9a651958d564652a4bc25f0e6608248fd548d89d22cc2a3cc86d118d4e9e2e588c6a3331eac9c34e8f888a110c00b446188c227e633d8cd88ca713f425f446184be11844fc86f91d1e4e9c8978a390be246647578653265606c4945512f8bde44ba9f7d13d07953a3e37c9009052e3a3c2a885570fba07fc03f8887029a4cac14f53a793f21be4230825f0e66082410093a7225e4a9c3488eaf28ee15443268657227a3fc471c83cb27164e36204938ca74f17bc2f8925128f200842a88659107e44f46bf83ca8ca73abca3b85590ca619342a893ef292d46660aa93cf1776198c9d3932b0aa2155c03f94d1002944be2ac84bf0fb616e4a3b4e8fa0120a5c0f485570fba0bdc44349f988c227e45ae912f0df61bf451c8b5116ae1bb49b98b5b199e3a3c33285371f4144be1d1825f0ee61ccc103911995de2d5c5a88b5b106e1bb49b98a4f157e333c70e8e8f0f8e3dcc3a081710ad646624fcc46113f253549dd91190f56523288cc90908124f3c88c49f988c2535412f873308c24eec6bf89f896fb47ec30649f98402081c9dd8b7d11ae17bc2f8925113f2284402080430dda0dd4854912e96fb081c3da8201279e2df410493bb23f6197432d814d02a601fc2a689f91412284404d86ed053642a41e48a5706724be2a46d48d1afe4f3aa46c6fd0df65232a6dc5ef29b3197432d814d0a9a01faa59c6650a6e196a9e7c155279e2eea88cc6fd0df6235437194b31412010c4fc837521524462a6ac69127f152069dd8d7ea71f26ac8004b7d96fa0272325c3e91c1e3a92244c6d709121b62230d4d508c21be483987a904be1ccc104820104764e3c0d881af1c720fc489e833925ca15441b688a70b22238c32588daa71f1a4437c90730946006400a938f081252040a683f10795535e1cd925ea9a306b4a6854d588c21be412f87330412534e2f492a6a9a3060c06854cf802e006400a86271419533614792a7a3f64952839c86520e53fc69958e148947155c7f8446188c21e9c59987a915de2d5c5a88a4f157e128c348825f0ee64e04a2294c909d2375410680e91f3e3e0c66e884b0bc63b8c0c680f1032e2b649538b25070e11a45c9c39117254a9e21892a688c3128c3d387a904be1dcc23054cb88660a72230c69129924eac5a78ae716561a444838835121617a431b86710d421a94a1a86070c1a3d5c568936301a60e2c024831b22b63d1408e80f308c153262f48625298b19c430353ab920e242c1d488491566290c5968ae91f0613a46ea93ab19b952f6576838b15ad4eae0cb88cd0bc632f29bbc5e9003605545dd80df297a19e490fc209208d47364b789b30621128e2f487a70f52222c12f87730c6e19c46088bbb0cb6181c30681530a6e189431880d3020a128c55f8a8b16a22d5c5778b3315b21bb4274838b0092143c286873f25aa04642cd856f01e22e2c2e344a38f4e1ea43858773298a0d2c069888b0ee6524c2518ae716562b441c580490232047407881b508c20f9c218921e88c301241c58b4b14f62abc58e81bb08c24ddc85989f10cd615d48e653779212241c20c84630d3a17cc826c9a31dbd118647688e9056e11844848c432755128e06994c9156629fc5218b2d15d24ddc5698f3709d20124826850f0ade42644f589ed13aa132c1c581190332) (ReplayFast.packedGroup 6 0x181a928c941249b072c63b51a5927623fa8ccc19f02e607323e5c2db0f9542d63389122a0db2b9469b8af89e6b336ca598bd49d7303a46104e3581d2046a642c941071a175c45e85d124b24a142484bada50a0dc22ced24d266e50da230c38707122b0a06dcb0d10922c3a001c00326061184001859d07fa036c1cc8bee81b7036c001859d175a32ac9d6459d80064c0c2ce84618df220442308eb88cff037c84a459d81b619fc3d5859d270d19fe06d859d16b62d445ab8837164a1dcc577830b1c6a036c2ce8b5b16a220dc5928aef061619fc58a87b50a021bb45458abf00061dcc79a83d3205e159480d92d51aa23b842cb85c5081e2e2a33fc0db0b3a2d6c3b98e3508c1167606d8003103611845a887a915de2c9458a8a6d1606206c981867b1202167485a833f2129167619d909481b74c0c00180db10221be4399919910223cd416488110df20804817855123a1036e2ce919900064c0c5d680db071e081c1a29437080a40bc618867f0e66235446c86fb0dfa4fa43ec85491a2230248d28c5e975b0e341fe83410e4e08245d6890081b7036c9dd9199000641b4a6f869128764f243768c850fca30c43938681080a0d1c0ba92510cbd32168cc80db29be4f2483687b52776000c9818f35205e19fc2e985910a6e50ec3b986ed0f8a1f2c7da894905560b740eb861311a60ebc54d938f0501167606d91990006167410393170732321279ac6751201167606d91990006167461884051e6a24fc98bd3bb262d16769dd867512020f4c1fe859ca7032bfc56d8ee115e54d165888b7f15fd4c5e6ee94aaa4a314dc3e251998006118461883f7029a036c40894df22df10241e54eb98e6608241008bad23a23ae47ac500d870e2c7a06dc003018f206c33a8bf880074c0c06380db16ba2d6c0019251040e0e3ca1b900d07a638745ab4003818e036c0019303286649448cc8edb8732403206dcedb01b6031c9819251071e45bc806c2070df24034399516f840e50dc1e98a1d0f564c0c9dd94df1a82102497e92fb11d61f9439986fb0dfa1f648b75251818e454e7d187b4a25f03fc02050b58e660d1446a86fb0dfa51ca76dc0db0006031c76d87ab22a53b6e0018b1301b6031c3da8add0a022c34588883f153628ac98187730c6e242448386911db63cdc85a87e50e4e204c44b931520262c1285ac6f9225e1ccc104820123a247ec4f985510be2494403f4edb961a20fc54d9449161e085437687e91f6a333c3e2900112ca12942b589bf0a7d036e00180c726061dcc9c087ab01b63b6a785c727102644e26c1c0e10691036e78580db169e2d6477a8b0081b742d4a0b890501b62bfc41f8afa81b720d406d9041102a2df206dc32d0df244bc39987dd0fb6360c104820104f23ffc2a883d3077e4d1404d807f026a036c068834301d20ddc76c50b596fe24244838adb14c6289c54b8aff15f6108c7b98f93216a23ac474889712ca0f742b88ed2a16b2bec57f8a97144e298c37c87e50ffe44bc39982090402474452b8551017201fc0af8967200e2534377873e9db72c345888add15e23b6c41f90a9119e42d2785d3bb27064c5c9dd93f929be2dfc57e8a63144e2a5c57f8afb274a1bb470e89651e154c5e5868add161e4c5c57853818006031c98187730f6a50bc9c09385169e50145ac5385840e1be439987e5171240341cc8f1f1bb942d65868add15e220fc10b8907216a0d5a8a9c2430ee62c1c5888b0d107e2a6c533834b1212241c0cd84e9170e1a743a386f105c2454a9c0cb07161a2c44578883f12120d4631384e906a237c2063d303018e202437c87330412000c10091d10aa22df403f525f8132497a97cc6911ba9497e52c809b071a4be25bec5e901ce2df2928c14b0cb9064e64589ef0325360e6c183b693d706644f551438be640fe378903e9ef708547bd51198c4e0e2c02480f10c4227ae0c8811a83271434287856f0b8d031e00187a70f52222c3b989eb157e293c5458b51162a2d745ab8aef16664e04a2282151a9e212c063911911da23ac2bc87f70f7a0edc1dd88d102ca064c672511987a60f6c1ec83dd164a0e341a0834303d6082406991192286444c56c51438c4e03c48ad5119964a2a2c5278abf16ea02445d089b90aca0c4492f8ead15b1031e3138215041a2c545458a4f157e102406388ed11d615e43fb911901d2065c1b68b7506ee0e445d08ad902de05ac65351198c4e13a430f8ffb1baa178c0cd8ee2818f10241068a4f157e0f4c1ec83a5164a2ffc1c685e10bc60db41a191131dc6031c0c481049e9f06ec4cf49eb8f4e1dcc4f59384941717a4338943493d7000c3d387a911161c2c3b989eb14153c2e1ed83dd074e3c2c76949eb8f4e1ea43b989eb15ce37ae5748d3f15c127ae3b987a728aa1ea4445870b1bd62cac5a5911928fa4e344278851228623b447585790fee1ef44f5890b07761a7c0b28eea93d719944278a7b155e10944828f4f21663e0c4ea89eb099642642f49435288d450e1e983db07ba0d041a18209040249448a1890b0d221a7c77591fb0aca1dbc32e514387b22c7420484251282450a9c6ca3f14f62abc445870b1a8224244838b1d0812108c212869d1282322c4ed89ef228623b447586650af2426471480490bd24b7ea1a8ad0a2870f4c1ed83dd0682124c77582090392159403f511986ee)) (q (ReplayFast.packedGroup 6 0x2d245a886e50ee61ecc1cc8d61068132265a886e50ee6199433e91fb1a76336c5ab8d171c6e0a3c9a383ce8fa74e3c3e947d791fa22b448047d3814a000c5a48b5116ba32241e98cff16ae358c99b88ed11d617a433287e50faa196c12f92f3212a19fc41a87d70fa60cfc51c94dd03d1358e5ae83d319fe2d5ca69880f20e6358c5dd8cc727a628e26b1cd6316b94d1e328815527d628e2644c0a516ba2c940018b4916a21b94644938b162a2e243f28e930bd2196c2a88cc70faa097c97988a90fae425433f876f268e28e29c5c003014a2d245a886e51912128c00180a522c22d7474988eb02e22c941ef8003014a2d245a886e5149e2afc3b986371d0e3d046858b3289472eec3ea8a39052e37fc1e781a9029a38dc2514c8996ba2c945a487730cca45846128c8916294586a7c8b5c991332243f28e3703062f5c3894c89a0e64e2c25191611472155c9a58c88a717054c9c594fb851e0f3a8b0c4a3251628e414a9160a9f33a4c4744f1383623c4aa6cc2f1079552ce12f8590a3170c6c432918aa5930a1c1e44cc58cf633146d5c07111f231ec6d5817725924252a49cd2724b13b0e71b88651d85505690e8433092930061cc820304d927e66738b429393175c46340a5a71e029243fc9ab137e0b6c67a40a58ee6000c4fc87ad014a21fca49930f1b5e30045578a7b147e2cac5a58d0b254a336c4e48cfe980350541d4862709d237540748c01272a3ed4635890b1f062f041068409182e2bf2a55c16b157150566738b2ca54b201438982b311d521fe001887f014a1dcc4fc87ad16522d045558a3b0c4e13a46ea80e912160ea466e8f83081223343a2820d1782305c57c487f90fe02944858907106a27e4a558409282a4a94a1d54ab9a4e241c41a86e51a76511e33885e90c0e42540738e3700fe4bcc18f9362a7a7054c2514d178bd2156468b814d0cfa19829d9c1971ba94e5605780a909d2143a43fc9f9014a0a9c69391fb28e646ac03f83c716fa21fc12f52a587260c8c3d68d271282125c24881c9038a072c03f94ab00aa0b242e8826d045637628eec09102d64a928d9c3230732250492c84909a4f175c9e942a7901e4eca052c00313f21eb412187730c6e4e546d780a5155629dc5a0930916522d0c5a389491f6a2fec17085a32002138c0cd85f3135626fc4d18cf503ae087c21082db0fee0aa447540a5a72a000c6d789f90f5a090c3b98637014a2a1c55d8b4f16aa2cc49ac89491f6a2fec17085a32002138c0cd85f3135626fc4d18cf503ae087c21082db0fe60a9c38940a5a72a000c05289f891630fbca0140a58bd236bc34887ad0ee634ec05287e5116223a43328d271062160c32d4d279116511a052cd3b0f5a1dcc69394b323f61eb43b98b7d00fe46cc84a80e5161e245c05282fd06462c7c9e492471b76119a052c67f0bd21a443d6888b0ee602940fc91dd142152ce3b987ad1a76222c18f94478546080c8d980a5965a2d2c1218a0b0ce2015484a80d309d231ac106826d06ee0e641c780a49a4f17a4348888b2366349c8fd938b1776196ca6c814d02a6284403f8549002e0c64112824303f2425406980e500aa09b41bb8399071e2c7c87d80a49a4f222c18f8d26a36717a434887ef1e6a443c424884f155e29ec8d98b2a9a4f01f415185e90d22090c1f78203286e411c89f82cf1a4e034c072837704f202943f78cdb29661f22052cab314fe290c5a58b2d27c62c7c56990ad1886511c3168199014953de19983b6a9eb02742ae5395a72a38dc4078691000627e43d685e923f64e2c32d81751f1e42529cad39504be1a442f494f3a3f64e2c32d85510ede4252251c7070946005c43293f0a9d3250460a5395a9d21a4400193949a2f1c142ac84bf1a2e3a7a9cac5e900fa19c460887d5272a4d248ec54f1873e072c24c54ef961a309458e54ed9282071460a54e98d2253a440794d2a9d7154480454e98d2227e49d994d2a9cf46ac2a887e0a0e71c142ac84a320e652baa72c07f227a060c1a451aba35601faa71c83529bb083496d53b387de0c7c14793b290ff44f443f4ebd8e0e3af2a6ac85309da1cfaa62c28d268d27e600187b313f253144078e37264347ec2f48b7d01ce4c82a62c25f0006530e98b87b2a96b02ac056846aa5e7331c3ea867f212a4f9497940fd802a03f2a2ac5970e7d4bc6a2a924f25e152ae71b94b8a8934964a248b80a8e744f4a2ac3cb28930f240a69404a88f242442a8b7512de2e844d9830f21095116792890905ae0b841284d659aca1b729e9c80d04be4f4aa19c3e111d950be2bc8710a82f4964218915107925016147807ea7a720342a893ad8ce61642053c3e1014e23b2856c803215a47f29d5c03d00761d129c6c5510b212d7e1828b5e93f3000c3d98daf13f22d0c9b5cd3b262f17a431794c49a771dcc2608d3b04bd4ba62f4862f0ce2181c266936a99bf0af466f4e878bd24ba24fcc0030ee64c5c5738b41271a3a1c5a789f912153a1e51f8a7b155e45c47438cdb19fe07c42ba89c982e225644e48ceb120e242c42790b31da6106c1f1538d96821dcc31b938d169e4e3e33a893b247127e66558409287630f40a68c7b13f14e3651f8a7b155e45c47438cdb19fe0acc2ba817100d633ac4f4938517aa1a7c85953858b3e1ac298bc00310921ecc2f489070d224ba6317867125d2) (ReplayFast.packedGroup 6 0x19946c555038ce23512a80c98f037953ce8fd91c10cb536c629180a526063e8ca79471f91b21c7c331865b269219946d84f0984123c22a79c7b50bd253cc1028f089b17362c4745361a7e24d8404d4e8d8dda3a32a7fca9b213533168208cc4a52b237c49482f92529525e16683468d8f0cb43635491a55a113489b542396160f6458d53dd97520afc20353cf94762aac5a28b0b16363db457c53c397122bca992d32511d223b48bf87f907b22c82825c015002e412c50153b7873207e41a4529187324a425dac55117694e4e13383408a4702943d7862f182219c49c9819f0db2148c98b53938ce24dde9c98eb6a2c323ac58e83d9161929164758dbb0f8a20dc329cb1117122c82063c86f087e24aa052c0a50d46000a052c0a50ca6031a489c44b279e0262329c003276e291490d87a70f52194c37e891322c24ddc224844b28454ede40f9497105545860018a450df61bf49bb809c948b1be443088090fba0a3ca6940c780061a8c06342a187a64842063c0a5018e029498180030542458449588a714894d9e32e86dd1d17067c0b993c2948b19c460890950dba067c9a4467d90c2202466242a18006458405287a70f524c0c6a2867d23f620ac74582a1169e2d545768b3109d21bb4522903716010a8600180a5260620ac745866511da0f4c1048733276e235437e892505425242745c86119893a1e46c871f27ba19726a2ccc7212a06a49a44cc58df24cac3ee8fff0e650f1e2ab8e86814b000c1e38937014a36bc3b985e91a8a33145a086a30ce242d432d8b291f1e189c745843708823ada745caab147624dc6a784e9106a212c3a2892b14521a44a7f8af895130e0410b832d151128a646f8a28998b351400183c7126e17a43b986a30ce2304485a865b1f1e331421b8153125621b49e94cc5800624dc662877326ce2d3c5988e8b1a9d53fe6ea8f8317814d9e66d86650bd23cd4745c83519563ada6a2c003078e24dc2f480a50ee62d0c5a586a30ce242d432d8b2d1f1e4d9c41a8cab125610dc75b48af955e4e5455143c7a2c2351400185e90d4619c460890b5286a196c0a9814d0f66073436e88af114e15f4495913d00fe0f1c1018e8aa9fb237c60454f981f640c2a75c6190e89537600b80191405486e223921aa9871fcc5325493803a1572a47d4b5153d51ee84a8a7d068a07f48fd54478e8a0d3c4694a2591be28929f5c21b06a54f4e41a886f1eae005c00a8019141a4d9c501538d970e2ca28cac0a1014621b4228892a948b237c8ca8a449a8b000c35191610bd219c460890b50cb63e3c30693490352067c6a2892aa64311344934a4591be2494522886f252b113c89b528796362e24585521b91be29128b5cae5163629b457c5161926a000a843c1c90db941ce2248ebd01353df646f916a9d6f17a432e93490c193a7638285591d6d029600185e9014a38dc407867d16fa4c847c786a30cb5029612f8e9d014a2df603c8b7c814b097c2f480031efa01f42a88679014a1a027bec86100fe0a9ca234e9d84be530a6c2c0e126a532ae22086ad125529664688a8c917327cc6128a58814b097c430947b00fe23542a8938d1d3a22e4493406d908602d416a88988007000c03680a50f5e32ac5ab8b5b16924a1c98b4d3b83d625ca655ccab000602943d791610cea41ca38dc18d03791a069f4909480db000c05287b10f5e32ac69d8b41168a1dcc0368b430cea1a041fe90868d032c6c5ce8bfb19f6083420492f715f230f466c838f029a2c6c6738bfb19f61a4420492f715f2451c1b78bcb291d01b65a08b45107e1dcc38d8b1b127e3df43f28b850d0201b444c81c928360bf46c24f7d927e19d412f8f7d25291c6e33a8b41168a20fc6a08b0b24362e145d5814d185a1c6a90dc67504be3df490d4681970a1a049c5cbab11f94dae3098906a68f0bbc0f18240a67f0b24162826ca5e7038c7e44ddd9bba4cfc5824d619ac20d028b0cb8510324c826b0c7e51ac1390e0a68e43235534ee6558003014a1ebc3178fc9262e039c8b08daf1a754ba63e881e8a2c319d45c2907384be240433a91c9205e23d47bec5d327193a1e53894d28e871d0c4754cab99562d740018b4916a202945ad88810ee63df43fc8a4f157e18dc47588e91bf30acc0b885751e8133de4cd81f2995732ac00180a50f5e33dc5a08b45107e2424204862f25d237e498b8fc928364c7c26680df140532ae00180a50f6233dc1cc8cab0f5e2d3c5a687f911d60f4c98b825f09aa500c4194cab814a000c65587ae9bf3135498b4dab852e07a26b1c70703d133de052894300061ebc31786710bd2282c7e4860701ce148c80847d796b22c8ca338b128fa705ec0be834289472b1c5648c2515ad0296052867b0fae24ec33d8daa814b358c05284a30d421a9494583190f5a2ccc5a884e90c4e1a440018b490dca1dcc3e98dd51f3e34ec66e88350bba50d43038ad900aa4d8c07987e516060e3c67b4d6380061ecc0528b4916a232ae372936a8fa71a84352928b0cca193433b91fb1d864582251c4a319561f4a68bc6331305128e05284a30fa6000c4a090b50f660c8c4a090b516ba2d243b98a0b0732015468b94931d2633de5a886e50e2637e467b4d17a9da53a40e4867116922d443728d3b0cfe055c6084c89901a53aa251c0a516ba1f4c0018b4907ce32242518e931d0e))) (q (q (ReplayFast.packedGroup 6 0x56ee43d84f70ecd56e611b876aab6f027c81155b5997e005aad9cb23082e2c02ad8c5b70b761d9a811d02307a156be17682e90ed156b60fe876eab570a3c40787dc9e3b3c745a455a98b6a16c468e55a785160f3aad2c5ef0be25672ad1d59b18be2f4c3b455a185f22212acfc83920f1567602180450ed92dee27b8b7aa5374a6c1e153018ed208cc0f1930123fd566e3b690c30ecd56662da85b10ecd565e3b485b90ed95656a24925580fa19cc92a5593aafa2b5aac8c6ed0f8d563e3c08d22ab1b173436c558b8ba21a84464832108fa47ec36e558984f20beaa53c8d5052a37a29f1ceb127c6105ca535587864a0aec16283c8a9b747eca6d513391ae44cc32e558597760a4414394db0135560e5858b0d162a2c448028b12ab031be414790410fc155feabd872d0b0601faabecad115aa401456753fda7fa2c72abdc73105961cb29ffcb0327fe2beaabcc209068d5596ab28b58aac7558c5a25577886e24a2abacb5b0ff22d22ab9c07b00f220caab8ca4314fe2acc4cf556f947629dc555899eaadb163c417556b863208ac13a54d9a9b20f3aa98c8cb11820bb41925183aa622d345738797165545ee33191830cb92436221917a9177243445d890d19ce4f8aab4c04100860dcaab3c55726961982ab2cb2316aa2bb441b8de0aac72d0458d8ae516864e8e3c093a2aac32eeca6d8a10a5c70cc44a6490da7762432644c707052e55849718863002e054c1e78c8922795586432829525c50a7e489801726660a7a2eac5d5119537b640e8decaabf01ec03c882eaabb1be41008daaaab701e41048bdc8a5f17542975559a6322b0aaabd13d227e0d0c10480e100fd46ae40991aaaaab1ccc12f872e9b3b37647fb8d9d2235408e811829aaaa7112c494554f86062262839c44b053d244e839815521910a7e0a9829f013e1ab4aa78912aaa311242258f10aa9f1564a57507390f20a5483987050ab21f8aaa6c4eb0991552e4858907081220d475e53ffa7fe2c02aa4ce3726514ff69fe8b1a9edf1be47b749898dd6415c4a68ceb13120f54aa3c0bf1bbd55165678d2515f1550e7ff87dca28b10fc8a2554189d2283600a8019002e2832a90c6f910124caaa09c0170656504c46d4e4b8c6a176472551359f3644d21a8c78306a1456e316915aa9ff1e6447b52a983624aa28f1c3fb23c54b1e44595209a3b238468e515187e2454265ad2c7196932ee49d923694c324fc5308cbb18154b9e1aa80fb01f24b9a8ced10f23393e2e8878f8aa02702bc8094f4d8c5a3d32a04c01928112a263c28a889c87390c03f54a1920652824f2c6f913c9445e05691169bcf443c6f3549191be52428fac8df23e939668878e5880db1dd4036535b945653fa8e6c0ad23994b5604f935aa553027c95451eb842e47aa8c5c77712ad08663788218a097006482546c38d86462a92fc09d24bd149e03e8526a5a31bb496a519f8f124b423c5c78b233d474e00b91d2a5e718c49794ec380f23b0a839c87920e541de354907698030c7460055218e6e5482a3ac8e128e94ec60a693b0a55b237c95650d591ba435268ec7031a3946c637b91b0a59f0e4c96749d191be27428f8c58f23e146ee46e91ba9d431c1c7504e9587463a52063c937018d148e37e8522a70b15a49c2553f871a30ba944c5b709f12dbe4708b6ea387028c8e146b18ad21ac288ec8dd2239254e37b8952a25b248c944509f833e44b2257c4af213d3bc61668ef0aa7b2e846758b7504322e6aa9dc0ab015a11b2796c8111e5949c646f8ac1044e11349384219908608643a0553990822dd2a9bc84d043a30e2a9ac44f239d436e46f90daaa6736bc469536da6da2beaa98d5310f0e1dfc5755531965e1e04570552f840e50da683c5e31a0d44ee100913aaa5b507c7ff87e099e30cb41bd8cf0aa571dec8b845878b1e161c465552987f6060c1a15141a2822c42a93c2f5048154965ac883f16b9548e5a2883f16914fde05093f6a837506c5a45521a77620dc5ab5351802e4d42a8fc5a90afa176aa8ec7d914f9546e0d6932b08ad537600a94dcaa3307ac8b84f5b86fe3d6aa8bd309169154565898aed164629b45805513865a3b1aa87c5e92a1d540ea81892a99573a1c655551181e636c61bf83568a47209c0ff873288ab148c00180a51b621152a49cc0d120145065a68b2115fe29b4575506f97722b4a68cc20714391156498867529263a1c22a88d70be23464494906f2a22450222ac67512621152a88c5b50cbd543e33d8454aa1b100c6c5550b964225cc58d532381424c8aa4bc4ed1aa1524e33a893121421152a17c5510fb54efe2ba942ea2a73c44205911a9b17080ca1b471f87220412291c523014a454c29187ab1b624c0c05294971d0e1c7c46a88d729264bf238fc523014a36c43d592fd014a36c4a4b8e870a464c0c38f88d90be2081c6c58481277e197ca84c5b511051c7e0528db1292e3a1c38f88daaa0f1fa47464e878142027c441471f814a36c42918003292e1bec38f85b522821574494807b00fa19cc49c84071d0d541649c8c82a92f148c3d58db1014a4bf429187ab1b624c0c052950511aa235ca1082071b161ccc32d87e50b0644e41cc88eb07b24beaa49c2070e66362c32d85830cba525ca498480a92f081c3998d8b0cb619742a49349292e20baa82c5232606000ca81892c9b17) (ReplayFast.packedGroup 6 0x5460f58243242102963518479078e17a43388c1117061f5432d855102a2218449a80a5233e249446a829f21b620249b08fee853f56aca69415188f21a8c33887d518220f1c2f4829f13ca11540a8867113ca17a423c86f926de1a8c32d85510faa2e0c6088eb723b621e424051db8bd211e43388b830d46196c2a885db0faa1aac00a801726ce24e4a1244818df24d84820872b029612024f2c4790bd21a8c32d855129a651cc40a89e482a353cc0a8881503fe026214fc5e908f219c45c186a30cb615442ed87d50d5630441e38b63053e027c0c4907329e605440cf93670546026436c8939039e0a3438386250c6222bc73d81fd11be24440f4931d1a62492c3ee820d04861f9463693cf0dca1c4c05a8c6b275607cc2d2899712de210c17295c098db2cc46368b468cff2c1c3bc8b0a853f17a435184790ce21f549e683c716c6196c2a88b831416532433f90db12260a7ca398d9d1eae283488480211396270c21b955106fa42c28cfc7d50cb619742a881471c6e4f9286dc5e90faa4f3475b4fefaa861cba7e6c6f92af534c65a68b0d1a622bea65bc933196d3d7e07393789d172c745a78b89161936766ce88df223528261c8837092c7080c138447992c624e42f486a30ce2196c60883c708f202940638a091ebe21b49eb8e8b26ce3adc2eb88ab028e110403f83f909293d7e49c85e90ce2196ca81892b2b1636b2655c6311f99282649c843702a60534a14919e88f31a8c4b189390bd219c432d8c11078e32ac50493491d6e15fc9a08dad24b216a41a184790db929163be8783165d282649c85e90ce2196c21b892b0b6a220cac2909092c717a435186710cb614dc35583c70c6e282422a8a0b148a24d498385d70ba236b42ae8b7d2a0612f403f88352ab636bca34896317aa53d45a549639682258c5944a45a5fa50845228b4b14862acc5968b53163e36ec9238ad30f063db44758f3128ca50ac3ff936f1e821b8c80c888f170d291697e9421148a2cbc9158b16948b4f8497e94211ebe1bb43c19465148a1fa43fa87f7115e4bec5238ad51e82353c1c48cf1014e20d486d942a9ebf2c749158b4c941317a435186710cb614dc35583c7295a4bf45048b2b165e541c5964a09878e1a8c35594ad14164bf49f085e90ce2196c5048b4b14862acc5a98b1f248e2b4c3c18f5f07de42c47f7942aa16313a40798dcd1ff637c446688d10bc621043a28bb91f0f10545bc4f5f878e2d2c50593e116a62b4c5598a7f14861a8c608814d02a617a4338865b27ce01fcab090950aca1524999801701a642c419d8f872856237c7af4f8789d21e0c0798dcd1ba641ec7fd8df1119a178c0c881bb10823cc4a9e4a09878e1a8c35594ad14164bf42f486710cb618dc50483ef1f0e3fbe46f8a2523b654227c3c2a327c250ac92592fb004a3fbc3c188af1f0e387447588ed15aa1fd47a0816f29813e1e1f091f31e8215d42b88f86a3e71bb49d588e9199e1fd456a8ceb09d237343a2821b1a0d3fbe9f0802505462abc5a68ad10f261fa46678e1d01e605c47a085c3113e3fbc23282032712045a504c3c70d461aaca568a0b25fa30445c7814d02a605542f486710cb618dca6d93e700fe42542b2854901a6282446f8a25088e47ca504d3e12856492c97d802514121e0c45793991c3a23ac4768ad50fee3d04a60c16b20f54e661e983df07c242c47a0939894132d345048e1d07a642c2a56cc1102a617a4338865b126a4c1c2eb85d10aba530422494aca60f24d46088671260e1b743189198aa1f0c7c1018276a9eb2cb43bc8b42a8d32d3c5988b5527a6353a8cfc92b1252467c46a957e83ff1bf40ff872ea7a71ddc3c18b28a33f21b48cf534da4b2157a97fc3c5179624028cfc86f27a653743bb8f56a163005c1489333079135de92c95789a8b0e748f74d31947e2abc58e8f6d169d003e00788fc8e97317c51e43c79aee23742f48d310d460f1c46e85e90ce21aac32d85371f1e3514494892d126a24e43a550798f262ca26fccb590f122d1a638cb5915da348c5914bbb99fe2c3a3a5c8350d5b4cc4356933d1b762f5494346ad96b22d5483c8b468d5724c4a8743c791ba1d2c37f887112261aac1e38e0708963bca355c8dd0d561ab4779474b91ba1d2c43386a3173324d44924b7b8e022dec00c474b8e961bdca34474b97321edc35195bd0bd218dc3388c110cb62eec0a994c10e964cc463886e30e06400c50180211396270c5268ccf233e23ac6fc8ba298e3530429b88dd18e256fc114887b216131c646e934d142231c441a95e28e97237468787030e9653d4496858325fd4c0638188daa3ff237438095ba97331a8c46e8b992b7a23742f486711822196c5dd81530a6e5304af0930123fe157450888352bc624c45e455e3a9ba2f5489b55e191ba5664381934cabbf1e3c3c88ae0abbb08b495955db845a1daaaecd04707de0af41e755d7889a12caaeacb8f06e93fbe5a691831b322b9a55acab51fdd454e8a991ceaba70cb46d8c0f3042e36c2ae8cf8f0fbe573e7c787210fc557365688b0d19e22beaae5c7e524ad572621f84b2a07340e427488cd1b99447e43a911eab8f13e4acd55c58fca1cb499855c390ea1f8aacec0450086026cace876b0dfe2212ae0cb1118a62bfaadfc01f002e13e443e8ea2a6031c0c00b933310fa4c02adec4492375)) (q (ReplayFast.packedGroup 6 0x50245c28a2cac97174c73a5649802e005400c8bd700421894a67862b2212006400b80151a2e039433286850c1644dc26c8d531405591e342860897af1894b2396492c16189400b8019002a011401f8bd7299e4ebe2ec852c97af2f5c315910897af3d5c3128019002e005401f8ff717ae592c2fe94cf025604bc3d684d50396071c84f80fd1e2201fc00c8017002a0e44aec911b14da27ca5ebc4c1002e006400a86650d061a1430293af226e03f4a6787a7140623b41e98bd71e85592e3128982ac93533c312801700320054022803f2055591e00b8019002a011401f94cf0bb21e8429956459bb2339c4838f57106a1daab21c79d0ed5590631786851e7558fe00c8015002e295c37c8aa9008a3fdc6ec8c13120e102441a836d14923d5c41f8c0910121f6c257855b0e6601ec0ac83390795288600c8017002a1e245108c089ca324f4728563d91aa46a640a91a8a5d71a744834f858bc23e1243fc015002e00644e58035082e106c20c8a5711c23d5c3be86ed120e1a743f687411b4e21fc5ba4bb5814a4a2c46b88d5081237a4147963d00fe15445da92eaac7b0294945840900f605346169132991b2e041f38159213e01ec0ba8c8d0ab6411c66f88090fb558ee52b963991c20dd25f2c1af020a39dc5f2549191be249449386a729213bf607c8bc10e8e1d144218efc8b0b16142c586dc885b1a0c2164db79b6e2c4c1968b00ac6f014c29a563591aa58ce1cc91eeac63235c073912482ff1b5c36f817f0399405e675901708260cbc1ac821324fd58be29d884b0f8958b63c89170ac570e644585629954e029455f56278d2a34e2b12cef910be47143ed561da40a3fdaa4ed49d16494536579914d1601432e1e783c90352432a9e0c40907923a52794c4f924d2028cb0e4e959e523a549e04bbb96162eec5894eb19d622c02b11cc53273e0d62749ce9316b9588659a8b3d0fde2ce2b0fcaf7082e2c62b0ec8692501586e2ef8e6cac333a5462955afab5e32c2aa8caf32aa22c024e8c22b13a1500ea01807e81271fec04946298c521dfab0bc20900fd139e0ef8ed689c7138c2738b76ac2b259c93f89d700161322b09c8fb242623e2b08cef12489145628a84f89e9f119c23482ff1e9d583637b8c6716de2f4e21d8bd2935f18ccb06839f00a226bab07c4f10a595836319839f01ca47e43058d170b164a42b05c0a500050c5e116831704e94e769ce84d71aad582649b8c14a573496495c807eac0f07e41138272ac0b007408456038dee1e74396560183d654b43718714a16323e42c486e0972f02f40b68b96947317ac2f68a388eff1dfc85855ff868644fc07382cb00fd57f65208a2d030230c2afdc93b224557e6106876aabef063c0c68354917722ec99755f59e3a506aaf9c6f92039399e4078e6711854d46104872e9b2b23746ca4c0980324d423dfcff71bb230220c5c18b02c21efaaf8c5bf1b3157be3fa87f712cd57b646f84471251284600c8015002e2842af5cadf07162b22af4c30112dd370e4b28dc3112d579e3f4910312de20f493a889b0f26404a5e1c8e5178557968098d98abc7080439755e18616084c3df846aabb7237443e8924aaab2354aaa5497912e525c809518190de4c8275bc01522f6460400a8eb70ab9573640f88c4ab831bdc3cd8766ab7f08a486a55bb873a09baa84c8432a11562649b9426ab0b078c11c5569881652d261dcb5518762d629cbc019272d53ce4b38ceb129a53cc07c8ffca543237c22792a1002a55a2abcc785187155863818a7caaa330945785543857a0a6a3f6c3090fda2262a84c21d0169541e3f3883d1a45540e11792b29413040450454f58fda0c1c44c54f392de2e6c07c846ea9b726640fa54c1865a3b3aa56c7930f2a2b82a42c2810f914d0638182292b2d3f667ec934116893f663ca8fd8a0f341e45a2878f165d46de37b91b6a0f31e2483c54698c3e0d3c3a2471f86de1c7c1ba54659b4e1b1aa14c4eb09da3e1c5e0861ca4431bdc9104c09981203f2a05c84301694e5e00a8017272d4f9e1e98ee0a7cb3edc7884da180723682500c94d14014f364088f2d26061cca990c8df26414e669e98b2b26871e3c5a04f878bc623441be8f8725cd4a8e17e9588948b1e94aed46ab89be1daa351ca4516561e4c5a640a5814a1aac3518935216947ce19088c2a26322d417387dc99ef33dc4d65073845e480a816d1310cc53a2e14d900e97070144138491390ce1e843b5423191be113411846ab8d460294608862f0d5603247e446aba3e617a435186710cb615440528fa30d5630443ea8b830c5e4c5c260891320e602649a1819f1cf640b470386db122224e49f287e51d1647f49cc49139226376400b8045147a5212489c09f10f2244c04d870725454e669e78b46a6cf0d1c9b0c34303f20e829a0c79115d54cce57687f915d54c765a38f4315d94c1eae68b1ca3ef3bc48fb52c9968e31bc5a74913813e244c0ab52a380f601e454088330ab2502a0fdc7ab03f548ae22692a2a3e702942f486710d4618bc608865b23e636b405085cd0dae1b6449c8173141607328f9d3170149476e3ce86f72af544c62d884b522f5436e5aa83c70f8d3fbe74381a912593ade03d854d0132055a677c2012261279622492c88903235449444798dee343a22ac8370dda33ba1e3cb550dce2d1a14fc4f3097d) (ReplayFast.packedGroup 6 0x2ff2337c0131e22239400b8019002a28c40c5928b014a2aa44e589c3006a0e242338469061206ec0dc8959220624c44fa91c90cde28442ef86930a76190286cc18b14824a2a860c18b255e4a2a528c7bf14ad28c6204818b2516029400982430032005c00a8a51149a28c48a987bf91be1efa518c019002e00547058c3d146205640bc8cd894a3062c94580131fee376452894fd22a529460098f1103164a2c05284091b3a104c20a8a511c17005c00a902302b201e41f88e0a94a3004c788818b25162f5c0528aa90bbe005c00c8015008a272c4e180351bb228f47ab8bf712de29441e983df07c20f2c67581350adb199c323856d11d1294600a80170032004c788818b2516029455489cb138623b447586690cce1f946758f31100a3024a6e87a92be5062e0098f110032005c00a8ff71bb243040c5487f8bbe1a540ca861b094a15020c5d0d9142221fc0098903002e006400a890912161a440c5802114a220fc46b8f5711c21164609942513ce4dde92a94728317004c48586911206062c22b845926ee436450882430f7e0a9c46b92a68317004c788887f226e2424a248f5710aa310c5eb8019002e00544e589c3006a526488d837d2b3a27cc19683d9215e11a41dc95950315567600c8017002a24244858691106a436450882a71826279c953947311b201ec9725595977203cc4688331065e40c430f54cf9206238a86cd0d91cae2fec60494491ead43660098f110032005c00a8ff71bb243062048417182e295a43fc90300263c447fb8019002e376400a90c114ae32ec01090d9081210444f9837511c23d5c443883f120e1a544f3887f176a284286cc017002a006465d80212182295c0228dd91922395c5088a4918063d5a866c4111d8a27ca860c0131e22240c1be8417219a3d5c5fd8a11218230244058909106a43649bbcc131551436649d8675000623fc46183d321b143068608f10a19b004c481834b08b23c4420b8019002e0054a248021299e1e7c86693771cae28429bbc019002e0054481834b08b23c4420b86ff18264bb64f38675285e4bb4978869126ed50be40b942ea19b433478854cf9e22240c00b8019002a01146ec876b2b3a20d444288d71a82241c4f986910d2a493c95389e6a893005c00c8015008a37643d1943d99221daaa04c2bb04e142d65c28900861b006400b8015065a308c4f94013861a4a2c85a8012a34f23743718017003200540228dd9147a1db4508879f0dce280a875c017003200540228dd90ee61e243be94dd1eae1bdc46e876c9b0f2fdc3be85df19ba13a467286971df9004e00b8015003200840528aa90bbe3fdc6ec80132236090c5eb89cb007e270c01a8fb7073244dc6c382fd21d609cc3b991a71eae2fdca0487ab141a33742748ce50d2e3bf43779446a8133d5c3b99137002e005400c80211396270c501904b0f5e50246a9888111d6227c280856f02e20accb0a51a7802e005400c8021014a2aa412180451396270c6ec8a3d0f3e28449cb933d14063b3c0b8866712e60cbc159927ea1d7005c00c8015008a37640f5820721d6280a6c3c0150032005c7db91370732011401f8dd91b0e09b450181eb21d722044b98f57147a284285ac30d2516029455485df1fee3764009911b1272006400b8015007e0c8c85a87ad0f4628347ab84e9073209b48758dcd221143ae1cc81cb29e20cfc09450b586465922186c019002e00541868b8b9f6e29325b7c3230f5a37ba186c30d0a02240c00b8019002a01146ec88e516de43acb2887a50ed6279c41a89070d221a7c34e8b8b110a250485a4b8b8032005c00a8a03008a272c01a8dd91442286c010904b1aa6225c44c85710b8a3eec5c550eb807e43ac19187ad299d2dbe1868b6f0f56240c00b8019002a01146ec8a112c920bf41918021110a20e43b592750efa3d5a5b7c30d0f562dbc7ab8fa315521a544838d39106a469c6044b6f8df20c343d58017003200540228dd92ca22dbcb21876d13ce446c41a88d71212241c5bf84090d2256544f9430d802e006400a80451bb22834b2696511f6e44dca1e869f0d3a0c343cf86f72c6a1db2186c0170032005401f8dd9061a0e64965430d88ba090c7fb8019002e0054186927714ad0c3682588eb0032005c00a8a030042354c0b8878f139600d48828b7512de27044d9866b00d2170c1864a1b8f46286aa1ec015002e00644f38045139600d46ec89071216591441a82e5081228443b5943d0f461e7c88d80211406412c5f88dd120fa354c47589f316ea05c4a2489c10aca19aab22c017003200540228d132c8a1e8c60456518d2a177c5eb80170032005402289cb138600d46ec8c491826241c85f8409032e20d4172943d0ed62dd488d879f01b2280ab26ca0d17ae3d5cb268e53155159365068f5712062f5c00c8017002a00fc6ec80032c9a302419194ceac9b3cdc27487831396270c01a883f1a7237c46d389090d3e3bf4204943d14ad592600c8017002a00fc6ec94cf873209d2904c43d06d931d6342807097af592446b8017002a00645eb80210c4a00fc7fb862b221217a4554812b18ea4a2c34a92088257038c0e3812a98eb189400b801500322f5cb24862b221200fc02294cf1fee593429680e518ea04aab27ca410d0a0b34516564d802e005400c8021008a376426084d90bf2280c5d18a11147a)))) (q (q (q (ReplayFast.packedGroup 6 0x62c07e8785007e39146d38f93140228443768cf505020aac87c4a018032005400b871f14ae000c2048ff702ae3c4438b928b082227cc01f87bf0d2239144f391ad26ed1efe01f871728fd00fe00c8015002e1c7c00181571e221c5c945841113e6106420d8bd7139600d44298849107e24145ba8a11181226fc01f8aa92c7e42fc2ef8a030dca234c06090cd10fe42b489b403f9bb2006400a80170e3e295c00184091fee055c7888717251610444f9837511aa21245088835107e3024ad592e500f651ca001c019002a005c38b928b0e6e011401f8c031812304c4f38003140213a43df4a018e6e1c5c00a801700324a2c6018c1313ce000c6048045007e1efc38b928b031603f43c28bd7121221546218019002e005401a89cb1216300c34f8c1313ce22e44e4ca0b221122e602481928e3f062c07e81571e220e1c3c287172516085c20b835920d6233ca758b6a8b47497c52b4157831603f43c287172516006400b80151396270c01a81570702085c2d1871f119e0cb4198832f1a6e27cc42a836b221222e44a685f3085203bc1ac48b982ae1c7c0c580fd042e1e1446784eb0e891c7e0c580fd0e2e4a2c0ab83810e3e006400b80151396270c01a88d32742109c45c45a38752214c2d18746917342bc81f8f370be5055e22e8019002e005452b81570862497a0abc019002a005c52b87172516117400c8017002a0e3492f8eb50812055c4858c130d2230444f3471f919a062c07e87850e2e4a2c00c8017002a272c4e18f370bc6178438f869f0c2632f238fc7370e2e005400b80190bbe279c00185e10bc64a2c0c580fd1e6e233402289cb007e270c69c890b18121c7c3dfca0d0eff18bc815471f8f0a13a46ea8745032e3b8a38bc0a51552177c38b466f831603f47fb8019002e376400a83870cde3c4238bc019002e005438b8a030dca1dfc89b88d31206062c07e89c3006a1efca958f4311021c7c37287850702085c69b8331065e0ae463585a5093a280442c47bf8032005c00a871714061b943bf913711a6062c07e878503d61c7c1a5832d1a6e27cc41a830d0f7e48441e983ef227a23ac19287e51392412a186c019002a005c19689f3014a0c341f3920e8e3f367438f477f8032005c00a87171406062c07e87851f6e3c4491387e523a62fa450881eb274630244979239030a31ea38bc717226e1c7c3bf89390f7f1c7c6ce834b03163c443df83d3117228860f592109173062c07e821707021e14128830b126a30223dfc18b01fa1c7c6ce8bd7014a2aa400c8017002a272c4e1803511da23ac3338669126a00845fb8a3110023b84421901519d51c7e5eb80a51552062c07e8019002e00544e589c3006a37644f987bf14ae237c5fb88b90cce19a45108f11070e0f6438f84092542119c2348b5f07220bfc6759109037225ba510cff718f122e600c8015002e3fdc63c88b88f7f006400a801713e62f5c0528aa9031603f44e589c3006a0e0410b8c53083a107c1968bf722862a223bfc0a51552062c07e87850032005c00a89cb138600d46ce8381042e1dfc3df80210bbe28c441a8843144210249d08359119e0cbc19894f9288d28c610b83810f0a1d04467835706a6065c37787471f260d4407980f920622e6c7d78f7a94431dfc5eb80a51552249c49588d72c7a1a448eb85df19ba28344fec62f1e751efe37c80a50032005440488610fba1f6c2ad857d258a10dc646477f831603f46ce821706961c5c89b80a50f0a2844376953718721d142d2877f0f7e10dc70547bf87a6062c00c8017002a00fc7fb9211041252ec84f910b06860e8487195408eff2f5c0528aa90032005c00a89cb138600d447688eb0cce19a43fb8ba116ea177c34b8b608e2f062c07e8019002e005438b8f110efe29b44f98931196a284498c912918111dfe38b8019002e00547fb8dd914ae237c1ba84091262062c07e8f11196a28443bf923718111dfe3c28ee1106e353469147178032005400b818b01fa3fdc4998c27196e008450888370dda42a452b843d23e919be1bb83812412295a0c5c66f29ba062c94580a51552081c3df911b0e2e235446e8d291eae44242ef80f319ca316450647179bb2005c00c8015008a19bca6e89f51eae1efc88d82070e2e004c7888bd71396270c4fe87a90f5600845068d290efe44224fec7bf223619bca6e82070e2e005c00c80151462004c7888bd7139600fc4e18dd904e609c41ce82fd221211ac0dc80f32b2a08741ac49f58f3e1bdc3b647bf83164a2c12187be8e2f062c94580131e22090c00c8017002a27d2337c18b2516004c78882430032005c00a87170cde27d61be8a508e2f062c94591a70dca3d5a337c18b25160294554801700320054337913700263c444fa85df138623ac1ef8a31014e272c474866712ce266c5c489f31b3a090c022803f11a60cbc72c81f321d61ddc3c7871718123d5c50684c10fe127d60098f11146219bc89b818b2516029455480a7002a005c00c8243008a272c4e180351bb2200c30087ef0ff2259c6758ba1142226d451e8a211eae1b944fa83d911ce27cc6ce89fd065e4faa4fec6e513fa266c0f985e50e2a234c1988b9b093a127c3a2873f0c8208742d3885893eb119c18789b705b21d02194c2c7065119be3428017002a00648608021007e3fdc86c83d3205e15943379109073a) (ReplayFast.packedGroup 6 0x286c46b935d197b23a43328cb781ce183265ac09f190e0a62646c6ff238a569462c4c87a43a10d424a4c59a3824712604c8e1045e1e8c5b04bfd90d621a400140d99ba2177c34a8c13217e1efc06c8b7497af13d474d4bb58f222dd46458ba1140e200c856885711d22e2e2b88d9896c31bfc7f94aa98dfe3a7a538c9392b91295e15d832680ef2d3457f807715d52946073807e949b0cb444b88990b82385c96b90ab16e928467638b1a941b47f458e4a0397e2185476c4a01865e0cc44a6853d032927ce073901093cf077c11c49cb81ca18c4b2349c9a3f6345a4e1cb9d106e075c5ec4913889a113c8398002910f1eac6a24681a3f61a023dfc90705ca242a38fc39b07fa124a125c39f049519be00186a722cd195e7228b028ca3162c64345a3911e11b21e1c44f00050c3647e868b1e010c063ef8ba9118e12f42e8855a857b4c8c49385bb1251062e2c6860682b7028c22c40fd8146156a010c6070c1216343b740199dae12dc3b640159ade3c847834003802a005c00c8045031603f40018f57007e4a2c46e82bd004243ac0ad94dd0dee0f0c41a8035149a0c047888d230fca489a180c017003200545c5803582b653740018f57003200fc94588dd002a005c02286f725361e7450683c3106a0af401090eb014a2aa46ec8a3d1422062c07e8bd71396270c01a8ff70fd24e5c92088eb02e215c42e08f7324ea348c5d083011e222dd42ef86970c3a03ec0788a5722120e54904415b807e4a2c00b801500320af401090eb014a2aa402280031eae376451e8a110cde062c07e8bd71396270c01a8ff70dce1f9c38981eb03e207b42d1913719b633fc0b893bf07a633ac4b385e511a60d1c06980e52212056c3288f1118f20c3488d465199fe336c0b887e71bc220ecaf345a3831603f400b8019002a01140018f571bb200fc9458a3d14220af401087e70dce43ac337871303e22e8c46e89cb13863edc788830b1bc2366441a883b0ade4adc28085a3210a3eb22d1c0170032005402280031eae376401f928b147a23740528ff708120dd47059152857b00fc94580170032005415e92af14990af60c580fd1bb200fc94580170032005402280031eae244c506879911ba219cae08a031de6236451e8cf3014a2aa450889cb138600d466d91710fde342c67f866502e207ac0f881ed1d020f4c675896709860d1c5cd85e5286a034c4699109055703048ad403f9206000c7ab8017003200540228ff71bb20af422e803f0556242c3df88350d221a544f385a31422400c52483c308b2235c9bb45a38e3e44dc00a8dd9002e00647fb80031eae0af401f890b055620d434f80450ed61dcc0c580fd070e029c5af89cb138600d472b90b3181233ac3cd87a1140628343738d0a857b168c78880031eae062c00b8019002a01146ec82bd1212242c41a86910ed6304c4f38657142219448018ef28ca30f9c46a88d7254e4954a6695ab2c7a29c4a3987dd079e1edc32882cb192618bc85146578e3e44dc15e890b00063d5c48488350d3e005c00c8015008a37643b587730b460e8c0c580fd139600d472b90b3181227143cd8a0319fe336c8b8817103e20f8a15ecf110b460f9c00c871f226e240c0018f57002e005420482bd106a241c348888711aa235c3a783c91c8a279ca668a11110a0a6caad8656910f1c7c89b82bd106a241c3488015002e0064204925f223610a42138f110b460f9c1d1890300063d5c0c580fd008a272c4e180351bb2221c37f885f0eda2e041e480210ee60a3c7b9869d16ea271c4e483e317421ffc47549c9802a057ca698158910f20d400a80170032497c1d180031eae062c07e80451396270c5088885110e41643b9879b0f42280c5068cff19b645c43738d0b02e207c484d48879422000c7ab8019002e005446c86f71c16195e79a8a02857b005400b80190812497c78885a307ce0e8c38f913700063d5c02289cb138637643b58773057a3bcc95d86e320061bfc50183c9053633fc66d82a302e24efc84d42bd80063d5c00b8019002a01146ec876b0812497c88d8f110b460f9c0c588d511ae2e041e486571c160a6c717807d05760af412f95550aba4c5c33886070f6e4d8c32d465780063d5c00b8019002a01146ec876b03162f5c14786571552056485f807b01e6535c8844657851e4a9ca39814d0cae349c3ed90410b1a4c5c3db45a38032005c00a89f30f7e102421085a28f7f006400a801713e6000c7ab818b01fa0114484890b106a1a4434a89e70f7e0f0c470911b07020cb45dc89c88f7f000c7ab8019002e236437f8eb68e3f4f9448180031eae005c00c8015008a3fdc6ec845d007e1c7c37f888729ba20443df883514921f7422c8c1313ce4f34a1792f11ffd221e385871f00063d5c37f80151bb2005c00c8ff7007e117448180450f7e20d4524876b1826116497647bf80063d5c7fb8019002e376400a82aa8e3f00546ec801700323fdc0018f57007e284415588391812304c9c789e68557242401fc409082e58ea001c18b01fa006400b8015139600d47fb8dd90e6e1e1438b928b02ae3c4438f8a5700061024208841b083227cc1ba803f1c8a279c3df869d191627bc1558a4d219a0084443901b2b1e2ed42b98a111a9e1712155c7172516055c78880030832106c00c8017002a272c01a84110f7e1a745ba89bf1356)) (q (ReplayFast.packedGroup 6 0x1f9400a5073965e2cc459490051655418e1e783c90352116282fc44b0892000a82cc3cb29c205e403f504b81ba0262815cea718d5405637b8cad0e5e163489c5003a15a23ac476918b100a48ca60dc5ef18353fde14b83ce9fe7215421189089dcb250484346ef8dde3b920abc441087e055a7d7c93511ae465a0fdc5ed0bd6026446c84d903f53eb60fb9409280d3dce27984cd0a553d5e3158ad485f7000c119922910ea0bea09fc13f0f3a4f8279ad1d724d93c860d086d8827f189409f92ab27c13c46397872d0412136c03f4f0181ce1a1c304413f8bda17ac04c93e1040204fa779cad910722b4a75bcdc50dae472447c8e818b1220b2709c2cb041503663cf80d89c174d145ad4317862e2cd26ecd10f1475367611481e89b0b10d41e44d4d90e621d40014d27a3960bc465bc4350005099e13384989803317c6004cb595b20e0c5814a398be217bc04c48b795fe0e0c56a43178f122cea06cc6f723dd026e1cc809d0b1a160c2c4858f147203641fe8341222607e404c87010bd60a7c25f805509ee026c18b8003127e07148c884928eab177ca6045f7966a2ce44b98b3a81b302742c6858f1472355c2c4858307321f943aa83d307ce22dc00f822903f21c0c1a281e9196a20a43e780d911ae17dc3b487710f4a13e48f6848881b3181c3128bb327d2236c47080d88a4314843b54cb58f460c8c1374a3981be17b430648b78eaa0f9c1e9809d0b1a355c2c785830732026438085eb053e12fc45b860709ee039419f862500aa1d9451c87a320c528e63f2882917664fa406c476591c24a1493d40d991d6292c55d8a8716b22d1c5808b3d16ba4f6484480d88eab02742c6858307320d0c1a080df03f2026438085eb097e1d9404dc75511b5026604c809a8ecb17ac04e858d1aae0e6488985830e020a7c2c78607068212fc02a831709ee000ca7688291766189426f81eb0fca236c4708765288609d417e8a3915b22cfc58180f318b3177c30f4a39a0f2316451c4c8d931a06fa62ccc591132391459d4c59920a384cb0d861a947328e46098b3494731c4c4668a1b982639b430f409d87323ad492c94028137027404d8002917f23a490048b787320d0c9488ef10b1a18323eac7d500fd22d66788b148fab01e420283199b8a2402130c85f0dfe203446280458afa1f6a021c7a310be22dc0218045101a175c4624045916e24ec0218b5d0f461bfc18c905f16c208a43ea87e5147235ac6048b0312822c9449d837d0f462d8410680430dfe417c11487d50fca586458a880f1c6e217c3b388bf0006116427b80450292098445a48bf98b2070411486ff0fc60a640a288b49167051c33047d590be1bfc46286c90d7e174400187d52b4a467a3eac6ff2c490c6645b885f0dfe235c18c86c90d7e1b3c45985d10fba1f6c45f919f0faa4fc432e93b100060a2403f48bf895e181a18cc8b71276010c4a08b2516ba1e8c42f88c50fca38dc6b58b89162a0c640a281c1116b2d7447583d301ce061a18cc8b712762d74021885f0f4623143f28941164a235c4078b89162a35ac37f8319000608b450d82952b86390c8e24319964a30243d180a308b20c64313862b16662b6427a8e4a863338dc40487e511ae30245ae885f0dfe35ac5c49411162a2cfc6f485df11d61f441e98d85079652940ba91d90d2213dc2de426196ba05f40b983cb17122c52021c941127622fc45a8319063e217c37f8c8d00fe010c718800280870c7c42f86ff191a4b9459f807f18122c0c3d180a10086286c3b484df11ae1f6c2c0857f0a9e177c27c8261196e187c028902684c318943034043863e217c37f8c8d00fe08a4130825b0fb6153c65a8042996f137c27c85df0a6a18d4813861e996b037c1a24c8d863e30245818b2506fa2d7442f86ff00f6323465a87db1a9a1e8c42f86ff14361da446b8c58996b0bf45928c09196a2c0a646c2fd18122c0c592837d16ba32d418c80031c9a01ec42f86ff0fb647146ce48b798122c0c3d1885f191a0bf4191831f06322c941be8cbd00fe22dc00184590ba223043f2880b16ba3afc58a8cb71a4e1b742db8d9d94363536130825b227d349e0e3927919e746641e54cb79ad62d7245bcc8d063e217c3d18cbd00fe30245818323164a0df417e86ff196e286c3b488d718b207043ed87e5101622dc5ae8ebf162a35ac36e88eb07a638e265ec80d0bae230265bcc09191a0c8c18f87a310be1bfc130825b196e202c6e287dd0fb6230447f8c9d0afa486265bc2fd16062c941be8b5d1d7e2c5465b880d1c6e22dc0e083f129ca38e436e4cb790be1bfc3ed88c10afa44fa65acebf162932363d1885f1186386c46487e5101638dc40785d10bb22d746798003196a32dc114880910162d744078e370fca217c37f95cf0fc6323477c88d7197932363b28c8c996f1e8c42f86ff14361da446b8c590fc532d63d1885f1192174446187e51c6e17644058b5d19e6000c4078cb5196e49a450d4cb783822d741148c9d008605148eb80dd1bea061a65ac85f0f46230c3e88e37119217443f285d910122d244058b5d19e6000c0e08b330f1e203c70d8c0916061bfc00f8cb505322c940a2837d196e083469387110e2613040f591d7147212fca4184df167e177c6e68d2915b1349e46788eb06a60f4c8b74cb7943612dc25691d7196d33ce37f822d20be) (ReplayFast.packedGroup 6 0x7242dd8f13092a0be400952f3939617ee2fd92e98402037a8eed1dd133f42b48c5899e9b9f106c6e75289908e106448452018f1e45c28f5c79f2c1a35e28e0c9310cde3df48d5d1671251460e4d28220a2631c0438187d8a23f410478850eb838a1b7282ac09b203907feb23868501c63ce46188f3503fe035a81fc6311fdf182479c80d69f8b037c46d437986f257824c4c03913113d3e9d5953c9dfb03ec77e4385870a3d3a6c3c6271b0d3e1e2f08f86819702940654655920619527b3c8cf207d25e68c18978972f1b948754027804e2e5a07fca3901fd270e3ba89c29d9706ac7f74ebb8f1a541a534c78914d13abe376962e85db0bb48984e69829e56da554c85f155127262f489c89c871a14afd4d338d0a57f25bdc7752a1117be2f78b7a8bdb21c46994159814a3b2a06fc5eb02b1026606f80988293052404c4143828602620a7c14f0131035e06b809882ab055404c40cf819e02620acc5ed013103260648098819b033404c40b98172026200ec01d02b1057600e815c8037006c0ac410580360412084c01b021125e65738ad116562d344bc8b1c86cf2d641b38aec9bef2bb4a7f8b3096fb0e1482a464196b22bb4591836792f22cc20c1cad715da456c598401790222df456b862b002e2cf42ef880916b22d3c55d8a4b20821f94b138b5d0c822c041c18e5b01e6339434886970c3e2cc41b38b231272060c41a884312561024aca418383921df455d8a8714961f9444b8a310b7e2bb436e8ef103063f121b3c4df06cd1906408880916b22d3c00b8b3d20822df4b138b5d11be2b5c31585df0fca190430e8ce50c3e1a4459884df2a0a2c8c1b3c68713fa13640fd862f15da014c6fb83668c83204400b86410812480421e8b23102220245ac90410df2039c2f88d1904022bb49f383468c8320445be8ad701da03c4074862b002e2cf45a78bf70bbe20245ac877d15762a1c52587e52c4e2d7472188971132369c7348b7513b21bc45c3873f0c321902734c2d10606459ca828b228c83322c4f786409c872d3c5fb85df15762a1c41a88431c0a5244645869122ce24e44f78cdd164619041b3922b15d919062e285670ae219025bec811002e2cf44048b7d208138e649c8f7d1905306e071868709b2183a5bec5df16b22d3c3be80e30d0e18c430784d91662189c2748b7d01d233925bec0e30c621a1c30784c10256011c28648b3920e3aec9bf47d182fa05cc7fb47cdab662d72340d36d283a187466e80f3159519be7be844f0cdd17c67348e7901310d9e3c08d9886cb12648f584928297447c60f40d1a3f63d9a00bc8150be21a042f480172c1647ec052904110261be45be80e70e56034404c913b178e0d1c471817706ca4ba433040d181ce17a4052814b1cd244e4068836711c508ce0a5809881bb08040f4401781ba20548fd90410df217a4a0882331166306c00b4233902a47ec2f49411208203748e087d1002e08cc5be86f90e5607a206ec81523f617c482086f90bd23e8c97994110d0202640a580dd0cc230448e087cd2512000c7b18e9701a11a062f4855909a61a0260dd2292b8517c6820814d102a204c89e8eaf1fee1f4471c8663183617c404c4e39902a3abc3e79041029a204c89e8ff729b2029471c80032696390cab385b7194637f4a0b818513ce1c9c3b588e29d5f1be48d594e69c871be4052934b1d5e328c4099041227a51cc721818306860d840ad53b1839618d436c4c1f800621cc60f42e991be0dbc1748c82a3d70bac9355037870228c48f5903701f62334467903f1aea389c2f940ff820203fc9d8540389be134425f53fd813643b29f5c09b24894fa6072939a88573e3c21590fd0fb54f9607490bea72f06c4ad14d8d9b1a4e5a9e6cbfd0ed54ec65bd8098a72f1c04381809887ef01ec6eb931a8197111caf689270b763a1c44191f505e6403c1e883f7019605629c7c2f5047d4dde9fe8b22a68b564c56c50519002414290ac87710f2000a29dc53b24294bc637f82f11ec62a64ae1506daa2e41b2976c5df15ed0c0615f82c506014b96aa285df16694b3658c841116114126068809880eb01d48b39048a577249c0d889248207110424a404182060102328c65111f14a9e17b82e911854a860e58941093137b63d38deca5374604641528b863610fc24b526d95d21fbc57250598b1e3bc482c520f86364b32641c8df190641dc907525f839624f41cd83fd0932478c1908c7b1b8a23fa92ac1cb0c6a1b82920c6f111a607643a25239965e2cb4a298e56a34b1a148d252378dfe277a6c1c39d1b0523fe1fe893f11fd48ce09b83b8a41f1a9c00151d385860c928cbd1970806101461891d2a32f24c48cb51ad81c246b2904c93b1b8a54c447f85d7205d474e6e28a2ca35b0e441a151a783a207d28cfc4171825465e47d88fd104e37128c8c82726a1459e3539166a2df124c24c82eb064d459e3548002a2a716dc0d780029daf007c3818ed6a28725bc4d98ab8a253046c08e80bb01a9446e45388a50dc2069436b486590c621940014f67a3823d9a884c1a303420dd2875c7751082515444b50e38dca1bac110415b8142056a262c9d9098a2e8286cc8d90fba16d43f050d38fba1f8c2c1855aa19b083469550c1872631a2855c8d9227a0cec304909f8b16182a844c44321a5421e05080a308ad005618587971b32))) (q (q (ReplayFast.packedGroup 6 0x5244a2180e90c56187c31086910341524647081012b6a44ba0d0ce6f0bb21e8447285df2c4218bc33886d9034256d43ec8fc8a9072914a41810100a639bc3d0877ea90739bc3d08a4511c22ff474d876b22620d8cab04a458fca39bc1c7851d845e48143d08de324ba06b40018bfd05d655ac522851d1189331e4708909120e1a447f4869d198e51e60a98c10998f2d0c3fa87f7155628ec53b92f716163b4c1ee88ed0cca0e345d681a7198d4d0e9e99342a8ab24dca3c53e5918616bc44453b996821fbc5a553ada5363ac2942c32123ad419e3f28e6f214e175c4a0914b11860bf4190807f16862aac51d815f2bde266c73785d91e32015c2eb81c512824a14a21839b24b203848338492a50b49b43cc88e501fe2d0c3fb80491d5a469c12b50a792822ff48539284a74f110493e528597fa00d418d88c28deb0cbc37a500d97fa23126fdcda316862014ab84da38fee1fbcab74c1d928217449dc86a11fc2152460e4d7192824eb47f08c1d80fe47ec77240ffa6621f941bb9449201a35c493683811d6237ec4708dbd17fa3074610947506de03a40018235225e1c0427b8e7117ae3c643138da3126e3a4c85f962104be03fa6d1cd7124da0e047589449183a4cc48068dfb11c236f41bb947500062ff4610836f046a44bc3808bd71e3213dc73880e91b460f4c92c85cb0a8e4a147308e92a50b189c3f288ed217e1994a599620983b1f94998900d1bf651246b8926d07023ac44708dbd17fa4a1460e93a706ee444a9d3d25908e24e9a60ed00d28920ddc60e4dfba89235c493683811d6240341bb920728aa4cc46fd8937087a31e41b78da307f202549f44da38926124408f83211b4537ee6b89483240e3a4c1bb9449201a49b41c08eb128aa4fa488981eb07a60fe46fd80950bd20dcc9f29620a9070ddca24900d1ae218943138f1922260394a3fc3f924b21354a3dd1d70c1d515646b88df1d264fa488981eb07a637ee0728daf11da199468b860d1bf64c3aa28c635222145e63f788051566267c5a551378d3e45e278ccb2d0fde2ca26b8caed1ae20e047584d71a01a4cc44a0933106ee51248068b5528a23a4c6b88f19020244dc0e5920e9e33514c8a48bad11c22d3c78c836ca8a710e421d80029ae34cc46b885cf289240343f294531fc2535c3419254a8a716ec9265451a6620ddca24900d0fca237c21e8dbd06de5144051886d28495146861913712564a2c36093c49ae35124806933106ee35c447087e528a20dbc11a80e514f951464708dbd17fa0ddc94285d1265211c48894da3812a0d226b8cb4f06ee51248068b4716622bb431384e927d2444c07281eb07f202547a184c128f658842ef8d711b462d72806d45124da40341c38b1aa01b49b43f7900ca89352f4936838b28872b4c3f78acea85f250492c849309220724190807ea84b459c49554178f42173c4604e41926e219c21b8e40a8232374433879b1e0a24dc8db92a713cd50268a8838d086231a45c09407a80e069c00d5407a89a069c00e53e791aa0dc2669c93919a5477635986070a264d728e7c1c5020547269e29166a23b0c7c8c95003903e4b622c5c58b09b939768c591dc9b033fd48014d5b8cde249a63ac93b18e9320e88a836e97eb36a40df4bdf90a6253a5dbc7a3234502de34d80b6971b072c4a0824a970707ec8e349c3837211aa491c1ad0209224e73d80988f2f1e5c6cc473b976e233c69b471fa3de346489d86b78df60262345c30d2c224722344c8cf0e760d5a242c6890d1624c421f809f0146248c38f8af111be4c8486188930d6e23f4242836e8eeb072c1ca84968e3f248c34886890d16447449880a519762c44530843f0eea1c7c56347759612177c586862b17ea1dd2491c68914c21a2c88e8931014a2c242ef8cbb162210fca828af10e3e2b1c9cf862b08de1dd238fc1cb0e3d1a2e34489311906459c578868b12462c3c5868cbb162220dc2c98a61161602943ba8ac7138618d43bc8b069387072c49886850db51dd658485df16162c343ba8b0f106e28ac54d953306622e746d390a50d2e2de2491c9310d162c348b38157125632ec441468ba2ce23746319077239d1a2634585011976248c34485bf232e459c5888931161e2c2c3c487e7138623746c08924938702945c68b088d13248c3458cbb0a0202945849197171a459c49888dd0d1224a422881a30c5e356a491c68b1976029458485011262248caed8b0d232e270a491c09f01462c3c3458cbb162214040528b0912624f9c56e919716161f9c3738bdf0812248c226892118be0bac5788b91138607ac58687a51cba2e0c5634bdf814a2c242598b8d961a270e5878b11106e2c2c3f3878926aa225c4e1856f1d5e2f6444c85c5171a2f7a9f3c68b197614044989197160a2c4418583870f2a2c3c5158a9b16164d543f386e7172237840f8883710763664586856f0b8a12cc4f68409210a2e828e0c7ad1b651a2e3428a2d0fca29041e98b07014a2c242ef8b0512622c3c5158a671976465c5888b0b20f21b9c4b98ecf2842075446e868915e21c441be83310986351c5cd82ad0616265c72c468991ba575c8b38c632a6a24a2180c8df238101c6052880b10c201c43458dc50d120c04186537f9aea370a9a5c22f2c7132ce21e83930921004e19185d90f5a2dbc465880b1036208c63d8cb31dca) (ReplayFast.packedGroup 6 0x1eec2a08a7f1e651f0609684f7000606244729621001a1dcc73787a324da03fc3d08f19011e3ac4663869124fa3a4c34c8941038a06646fd866911da0f4c0b4816d092a124c45e839b0dbe510c3128ca6833341d4213832d121206640d044f79cde21a42c988e52c420034096808f1d62331c4a094251d2613dc3df890b085237ec33488ed02c63de227bc8e50d2a5882006ce6f11ca10240068e411d26242c27b87ef1fd239bc472812d001a39047498435006a2ff4204890b0d221f945d346c18ba230742d88d7089ef1dcc73787a324da239407f87a1001a3904749840909ee24240478eb10e6e222c5598199032d13de472808f1ba23ac20cccf1904260b6412b804901eb0daca21400d881239bc3d1926d11ca03fc096808f1d621cdc44581a1065a13dc53f8ab3001a314c10980f5241a3a4a07acb43100a102466388e5014a1104b1080350b2655c41ee9232801b2d0c4028a43034210244728eb1198e062422d80a52c4204e4046832d07720efc629835511ce0f740eb80f50332191432184a9001913de4728eb103420cb42048cc709ee3a4c05284412c4200d42c986c102720d541dc83bf0332239c3e086448d831fbc5558a3b14ee1fdc1968ee718a6084c1078da31d9a0f741dc44f7865a1024481845b03123f4c621907507ba368a096c8e51cde1e8c07f808f1d621cdc663888b05a204b42048433087e3a4c62181a1065a42bc6fd805907ba3f4c0cb412d91ca13dc0968e9289ef39bc18d87e5126e49f49e286c10bae4f6a0d0cb0f0fde2c2a0cbca7f241904b64728e6f0f4603fc18d82d10f423c64936808f1d62331c3f28dd126d2175c0968dfb0d3a39bc4a0831b17e2241c7a6884f28862c3c0e59414825b39bc4a0862702be01fc1fc942f092a0e6c0da944301e63d1a047ce6f0fca239409684f7148a3a4c0d08627011e062434f90a7121644dc20481970bbe1884b1084df0ce2097c60e80031ec64f7c8989094811f1f94737812d0a0213dc0d0809724da23945228e9301fe1e64047845d198e222c1c6886b1bf601945dd944300922e640f58ead04aa00ec8e64bbb83420e343f28e6f025a23945228e931282189c4708dbd0396429c9078c8500062eec34886a1121658846c9c4091d7242fa5ddce6f0c62466a047c8e50fca39bc096850109ee068404b80ff24da291474988e105a2023c3cc87bf288a1a4434a81eb2c420e345cc94431b7a000c8538ba7983a17442d8825f1ae12e66313804906820d141e980d311da0bfe0b5811c812f1e8c6a183230fe21c046e5408f871a023c0448083198e1e6417f87f70fde214451d89091da60b5c1708b0b04a20f9c04b42ff8f32239431387bf0d2a5884041845d198e39bc4458a43168620145d0898f13da06fc84c8a0b288601246c941a191ca2914749812d198e4d3c0d0926d01fe1e646e78b9901060bfc20c846b014e24245af82e310a2095c5218049174d2e664358dcf198e2e64a198dfa90d7189c47284e5177621aa663c8030fea2d0a5cccdcf0c4e23942bc8b992c422eec6fd816b02de282c653944297771e6431384e518ba143c0248a0b28852e662bc85df0cd231246fd41a1948a13dc09685011cde1f943d18d430fe21c046e581a109f1291627b812d11c239bc47280a52c422eec204843d089e113422380030b2629143f885b7173129169a786270bbe239493680ff148a4ef434b88e70c3a06342344bbb9cde24d47304a45a69e4ef405388e70af252423f8c7a3045e1daa27bc8e51cde219c7498bfd031221a441a812d11c21cdc66387ef100a1e3c53f8ab31212391448384092c421a4434e9479161e108c2f989a324f6108c20488e503120d2c737888b24da03fc5dd845d239a2824a2182bb80923b7a0d0d34f11ca0aec737886901463a4c4708dcf0fe2350cacb876724da08d427b81a090d73884b1047f1a69e04b447286270576028c38187010fe2068493647f18e021c0c46c8e6f10d22394117876b0b6e49dc074944d217e40b4b1042bb9cde21a447088e501fe0e249a08d4328861c048979276825b238473787e51e321e84522812d0142028c434941709ea173c68e8e71118a429c49a88e51d264d3c07f926d1b9e06865dd8325058a0aecac383cf081205546099620825b3c6409681a1288639bc3d085d90c6a3dca0d0c8e51cde13cc47087a11ce2219c749886b106a1c04acd81a1148a042c72280532c42242448384090d221fc46d694af18425262096ce6f1e321e84096917b17fa56e40015483906a39128bdce6f0f42346c472917b071a520c73494998312239452280ff24da39bc5dd8e9310ce4ab25ddd3bd0af2239c9a788e517762f44208869d014e524623382ff1bf5520e204844f06ba50f4749517b91ca39bc3d08d1b034223841b884090362113c0d48e931826588451c917aa2b32ff462f876a825b3c648ac83910c6a0684470837106e608d462f81c301ae04b28accf19288645643488e6f0bb2137c0d088e50f4223843f2862b2906230449a8e931216186c20485df06ea588411b86a50069456673785d9148a068447280ff0f4223843f29483118223144a0893505fa4d3c749862f22b2102450a8375046e026485b8324a2b3304c2359621036a4562a41c1a111ca2384737883510ce1d8c7498d7f06e9068673787a111c2520c26f84f509e6)) (q (ReplayFast.packedGroup 6 0x4d3c630800d1b5e331c737888b275653540cb841b10d637eca21806500b20f840dd9142832f172c07a934f18c2323c6638e6f111652d40538601174237ec4da8da9032d21ae1ce80f504963c6473785ef27c51f061258f1901ea4d3c73788e506ee0df475885ef80a2581c2ec86351c9614d425680d7225e04ba2a1c24b1e3239bc02880e5073a543c933424b8496239474985ef0a0200349a180f5269e172c6d78c8f198e189c2748fb111a63cdc9ca92410e364c3c7da8dcf19ca38845ba80c1137e27642a184c30955092e2f78501001a23949a180f5269e172c6d78cc71cde0294b1089350c4e13a44699395170e2fac38d8ce519ba092c41a944701821a5c4958dfb1b4210241f081bb12951c6e3a282e30e7d17be280800d11ca4d0c07a934f0b9636bc6478e6f1116189c27485df0bc2178cb1080a5272a4eac5c387451d260b8ca8b8bdf1b9e2014771899f0be6064c1f0896111da012c1c48e5c89530e4488941a1a766242a07ace6f0fca068425485d923921f94737894109521764472869b01ea014c0d086911d26241c41a93291fc20c6c8eb862f0dc24fcc0e4803500fe16dc73a44a9834203d4a218e6f1e3218b412584a9064606843488f1901ea510c31688e504963a4c4858409120e20d42548e6f0fca17bc994424b8d22172c47280a51aba58820d0ce6f1282172c0068daf0fca092c38d8f1927a60684047815719a224aa0d0c5cb0e364f4c47280f528863c64737824b12820bf4191926d01fe01240d082568e37092c73789410fca176438d83210d811c6e0638941011e000c0e28d65239d1a6e4a083230e35092e737894108ba172c0068daf0fca2394749824b24da481c9d594d509523c642ec87c106423f8446588352c16241c48487411a6e588434d82150e1e01643348f9d021d1f06737824b09523c644a086c08d371f940cd869b1212588441a960b11811eee3fb8ce717f6401c7da470f801a36bc2e593ab191e331c6fd917925a22d0a360d1d7224512a6006920711ca03fc6d78e930b96535493680f5288639bc4a08cc70fca140431680490f6612a417e832106363ab412b82150d82334446046c1856a16fc2eb85d11e0e01fc001870f02be0624ab744a9801a36bc47285cb1cde25043f288cb11864f942eb883505f234dc758838d285d092e73789410fca0c8c12581c5039212a438d86c11e311c6e2ec91928d831024737832311ca3a4c07a87e50a02015448488352652175c2e88645980201fa254ce6f095217be2eb91b28b9700349dc44a99cde0c8c4728e93128200343f29329119620d4b058e452c41092e7378941192e102473788e51d2625040068c8f0fca242c48488352612452c3f7960b14fe2acc5a596210d3636041e98c1481eb39bc4a081cb01ea49342548cab0642199412585cb19d253c22e5c00d1cde1f943d988ed11864f941e982f90929092e737894101ea32ac318919b0ba219942548321018e00d467491ce81eb072c7378941001a1f942e59167063610fc12580f48b971f94737800d1282072c348863111ca3a4c2e58907106a17bc3708fe123ad17be31889410bae17642e887b300ae230c190831b00fe00d40d7812a8b9723947498e6f1282072c3488c4b049512a68eb8caa8343085c9d640f5a78a21bc2ec87b31185023e2e89454801b23940478eb11cde00349a780f51d26219c46e85a10342102c0068e6f11ca03d4749886711ba023c7588e6f269e12a42d081a106fa323c66394b50c022e844c793bd11ce2af423480f30e35168649a8db509ef459c49244a986fa029a07ac00d269e23940478eb106fa4f8c05380f4832f0c3c23540f5801a023c9f18cc7188603d404080831bf503d6006808f27c64d3c4728eb106fa1804663800d269e323c5d0898f11ca023c75893e312120df407a808b05c60b648ba908108d503d6047800d269e4f8c6218cc71b9e37ea006c8e51cde065c4338e9301ea00340478eb1038a39bc4a088350fca2dfc48381a10d22066436e825fa50a232a0ccc1c5128222ac2eb8c86832f03d40c4800d11ca023c75887371cde222c3f2894122962304461926d01fe176483385d706423c643f7878f00fe29fc559812d1d26066490684090842068490e8bbc825b1aa49d340f5801a39bc3f290a6801b39bc3f2812d01ea097c254869109ee168455988e5011e3ac43b98e6f0f421e8c93680ff01ea02947498199001a1cdc4458189032e108472481a08b4312a4472808f1d621dcc73787a10f4649b407f80f5014a3a4c0cc800d198e16840c485cb0d3a37ea2e5c8e5014a3a4c72481a108420cb41ee8fd28b4312a43488e6f025a03d43f2825f09ef2ff43608034895323940478eb10ee639bc3d087a324da03fc09680f5014a3a4c0cc87e504be0034663890712162fc421481a109521fdc3f7884f2ade057c1f38b810792054c66f80350bde0554381864b00fe172c2a491fb0b2112a6472808f1d6203d40528e930ee639bc3d1926d01fe1e84096890b0852241c0cc8737111629fc55984a9006a164c66644a981ea23940528e93011e3ac45f881a1001a392207ac00d1cde239409680f51d26219c49b942481eb1f0409684f70006062447296211cde1e8c93687a11e32023c7588cc70f7e241c5f881a1095237ec7a680f48953016433488ed02c6191432184a90b42) (q (ReplayFast.packedGroup 6 0x1e844a08c85241e015c8cd80031fca4ea48f653d7972623aa7aac05b00ba0204041808500b24e9cab781850ee602b405482571e4e08340f593d727c63d5455b834727cb0f4c9f24f558ee61bfc05480af10be1e843b88f5515454f9605680af2a762a7c1fe8fd715754f8e1a3834507a654ec54f839b27bf18ac54753db815202ac9de53d781a602a405593b9277b04749d9418580b601740408083010a01649d3956f0ee61bfc05680af11ae23843a78a970702061455187a1156e3efc44f8f270ff207ac55d93ad068e4eac9dcc62b2767039454753ad81560f4c1fe85a3153d06161c080a9015e189c793851103d613049d583470c1a3bc40c287db0fba160415f807ea75702ac06980e520f62a3a9d3c7730f361e7455193a711c22a5c1c093aaa74f1e74551879b0ee64e9c9d5c62727554e9e1c593a7151d4eae55b86ff015a02a40578f270a2207ac26089870e654e9e9d38377070e0e0454f8a971e1636f49418753046a08dc9d48003068a0d0c10483e724b20a642a587dea5071bfc3b8928306e54ea637f8753046a08dc06b80030aaa1f6a9d3c79d15461dcc26f8627015202bc28753a39c8a29ca9cbcb5d26b24b2278bc60d098258026e1c8991b8657a2068cf1701a248a29a8c6f926a14e360e286cb10ca4ca29c5c39b25414d3e1cc8c92a58f4b1c334866712d54b1e47688e907c2200c4b54c578c5e235c62b4c5580fe475c62a52bb8bd2196c2a8809ca4fb1a246e6526d9056207ca1f52338c5e4442655c671195548963c38d3ea42f037c93351458082000a01ac939228a00d2909c93911ba21c48bc4035927245e483b8877006947ee91280dea3bb1ae48ee45ff926a21bc8b3848110da000c39785ff0e6547263c18d4ea32724d494d517b926a24ac0ab808f0ba20c8423e91d70db945e64938925087e459a4b0c8df12c1450e37c93a8914f12b42de45ff926a071445386dd0bfe1b7a6a5c7df0fb609e446a8d4b076d44aead893968e3b236438e51259fae2ada88ecbff2ae1439e55591eb155d3c8e3cc850c8943128479150c784060d1485cce79013142ae01680029a0718cc681508b8e5a55ec417508181ce30c24e9c4ef13a6132247cc6eb22550c3647c9213061923e69c588f882db2384a3a946106e105a60b4816d0239419e06b860a8f771fd43dd502d8592060403f4feb95aa2c846788afe8bd717ac304860701c62e1490b4cc781ca331a7e9c5d71fa526464c881bc9fd307146434fd38d0640427cec707215602641a34f798be20a5c5d48ff69e8f1f743f085b50ab53d0e1e490cb20c60bd43b44f338792111422180029e33028c04f86ae96ef03c40768b769e0f028c9ae4efb922649ea06ac0d520f53b9e37b901c9d7302641a14e9daa222c0a749c7030e020264ab04e758e021c0c04c4e7198d22e3c94b4e6f967620e459c419d81e20672732d2c716a11c7638e860a9cbb2d3c5ac883716a9392698f80989bf754945a745138a26183a6d1c85f0fb9360605194889ae3304c5ad4cc18f4a33026b2c43d072a072c3ba8493058a0c9c84593209a070e6c7324cd188323bea666c0b712de42cc7f54cc7868a082461b8342991f1a4c34b85f2991307ac7a146798bd251cc6448551101a19e43308e9d02a9307660e85239b8a100c2914c1d8bf6307461880e7080a449260ecc1d28021adca494c4ba2b6431ca7f46b78dfa1ada60ec5fb28021832291cdc50412148c1a34c1189a61cca291cdc504121a3c61886050e66148c35b4c01a2ce554c0014271840a09c25f5cb5921722d525ddcf3907a2006c06480cf0c112e9e3f493a29733210ca9c4b73819e340a522c927124a11248b34961924a4c848b3494ba53a4aec9908002917b071400148ab96e62bd2435c1c50926125c1fc83268f832cb4569903515f91c3e10b8db88b970f4c83145439b5e2d04a8b938c84971f0431587c111ca150c0cb8e93014a58841258f190b96331c73785d9126a18bc38786650dae459c1688bf70f9637ea387c7c111ca065c7498e6f126a003407a870f240e03fc9368543014a58842e58daf198e23b49de83d317ee1f2c6fd82d10572459c0f595ed24211f2e2ef869701e218723e0c24b1e32510c31988e5032e3a4c737893504963c642ec87e50f8219944c186d711ae459c4379257124d1f0607288e5032e3a4c737893504963c642ec800d0e1e481c07f926d0b9636bc3f288ed07a60d1c25481eb1d6234dc10b883504a20bf4463470f9cde092c78c87ad11ca065c74987e50bb224d46d9911d22ce1b022a1c8e5032e3a4c052962101ea43cc9a7419781ea4d3c1258f190b9600346d78e6f11ca065c3b9960b0f5a5354b10926d016e43cc387419784963c6473785d901ea4d3c2e5800d1b5e1f94472819724da03fc903854329aa1c3c20d8da9121211ac41a90e68a8700340cb920711ca03fc1258f191cde176407a934f0b9636bc3f283e111da1994334816b0c5e58842f4846d05fa231441a89070e7e1a4426f865b27ae14aa0cbc0f5269e065c1c487c12885065e2e580f5269e31840068daf191e331c0cb877716862aac98487f717f6339c6a0841b0a8633ac6fd90071352167c3e587488a87092c78c8e6f01ea4d3c2e581970eee2d0c67385d90d2223941f088ed0cca19a431786d92c4217a460885432331065e12185cb01ea) (ReplayFast.packedGroup 6 0x2ec05580ad08d610241ca8a8f10922acc05482570e7a18ac7108679154d120e1ca8a8f0102020c02d808500b201740688eeb015a02a43c28257042e2a5c79381eb0c56120c0698c18872b094c6cd839512161a4405580ad08d62a7c34a8e67154d0e56040808300b6021402c805d01a23bac05680a90f0a094c6cd825701761cf410b8a97041a3c9c0f58409120a37b454f839506da03a43118dd50bbe2a8c55385d90ce2250492a40bb8102020c02d808500b201740688eeb015a02a43c282531b36095c10b8a971e4e07ac48386910d2a2a9c05d8a8f1bda2a7c733c941195537b6a9d83d307220d0205dc0810106016c042805900ba0344775878504a6369c48380ad0152095c1088f2714a602ac50b862b0906046c05d861917361cfc4cb86e503e9366e12980810106016c042805900ba0344775878514ab2adc497c83f1f7d10be1fe931284a72afc2178ab704a64abc55d4253957e0204041805b010a016402e80d11dd61e1405680a9125e0e041c3838b152e2a7c547867b041a094c4dec1eb27d124be55f80810106016c042805900ba03447758785015a02a40558257041a085c54b88df0cf62a7ca9d846b07a60f642048a9b06de0dd46328391171d19ee46f8a54885f366c55d8abf085e2a7c4458243127219ec1c0838b152e3594547467b8102020c02d808500b201740688eeb0f0a02b4054892f156638e433d442f9b362aec040808300b6021402c805d01a23bac3c280ad015202ac05783871e4e366412b953b08d61fe4108821707b207d421789bd132d366e55f80810106016c042805900ba03447758785015e24c46f68a9f070e54ec1e98d9b11f537b655f86851a0119ee12b8217152d093e266860681c302a4055898681a3034455d824f01c207ac02d805d0102020c04280592ade1e447938381070e0e2c54b8a9f0cf62a3a068c05b00ba0204041808500b2093cab7879101c207ac06891712ae1093e1278aa30f32038437b81eb1e4e0e0454b857d840223847e2424f81c21bdc0f580ad0152399c2be8ded1e5a23744708abf152e0e04127820d2c8620d45fe890712122dfc722869108122a6c553815322653cb673380e10afa1bdc3ce876d1d3620d40ef8867157e241c34a8aa71472236a2bec1eb156e1e7437b87951e5a238454b83810af93cb605680a90eda08341294e6781c207ac02d808500ba020c02c808101a255c405680af09ea399c55b8795113a20e455f88dd015a02a4793825306ee0e041c3820d152e2a7ca29836e9ccf399c46b92bc9ccf3e2441586f709b213cc26f80e11cce2afcb1489710bbe077c82580df0c16183431281790c3e03a48244e678c5e4aac2f480df154e077ca4191b6925f02b405787951e59120e05480ab07160472070c05b00ba0204041808500b20384ab780d11cce2aec241892f2ae233fc1e9834101a602a40558377277903867338abb0906034c497805b010a0174041805901020344ab880a901561bdc7aa901506ee15f455b8bdd023a03845474f55815a02bc3b9879b156e3cb63f4889e9ccf399c24180d3125e4f6a733c377070e0d041fe8a9e8907399c547838b0905399e6d18a9f070e40eca9d4da387360d12497c92f06ee4ee41a2492fa772120a3eac62d2765120e068848315760d1c3a8c3d307fa133ea9d8a9e8907016c042805d010601640409571068e0f4c67f88eb1c3a2aac3f28f05156d061612588e881a302b4054818501a22aec49784cf0ea223744708abf152e0e0479381eb1cce095c10684830c4e4ee45518c5726f1120e3b584df1c422a9c9d586ff26f2120c1a38e3b0aa209841e9912111d51d461218185125e133c37f80ad0152484c55f8da30faa137c7108aa711b628e47338769041a08d43a882569ccf02b4057883510be227455b47d58dfe3be43b387d5156d368e3128da31546015c3168a8f1ca30e6c0e58d549b4718949dc862b151e0e6ca3f9112990b02b40578fd6899f24bc0c286ff015202ac3ca87910f322adc5558aa3101237b4b018f0526a2496403f94d7099e08048258a8f027e0d0c1c5838d152e261e079811a925f061437f8a9f070e24bc555857d156e202478281eb1e4e1e6496c8aa28afb02b405787950afa07ac4c3872e925f034455d80ad015e1e4489280ad153e0e1c0548791030a095c1068b61190a237455f47d5906a3efa3c6c6ff1012368a2bec7951e4d03460688aab0dfe0614408857d0a4633622becf2d23222044396952d0afe1f52068c0d1153e15f41c58381151e2a5c33dc0e52a7d15f62be8ab70f1a061437f80ad015202bc44f8fbf04ae1f9441a93ad041a1f6c480876b0b0219ec8e240d18afa2adc3c681850dfe090c05680a9015e11741c3953b07a6227c7df8f2704ae1f9441a81eb041a1f6c3ee89010ed21dac2c088d711c20d0425a91c50b620d1c1d080d101ad15f60c282430f2215f4497893d157e2a7c642c387030a02b405480ab04ae11ac106841716c2238454b457d8dfe217c40587dd0fb6230c4608e6705ce15f41928c0b1ca11d461c08a96830b32147aa8377030a4e9c37f8243070e0e2c1c08a9f151e2a5c1fe953f23c60d045c28dbd19be4ea4941875123bd321655d8f5506ee061402d805d0102020c0428059274e55bc121838707160e0454f8a8f152e18c46de81cb0dfe4f5c3f287f9156e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2afa2eac0bb152602b4057877d0b1f227444f88370fca1fe45598aab0f5657ca200c58f0cf20f4c60584010ba9163e49e8933156e163c55f45d581762a4c5e488fb156e1eb41918c7b0ba923ee2178a97065a02b4057877d113e3efc3f28835107e20dc55f8d4b156519e605d8a93015a02bc33c8abf126623ec3f28ce912661eb41918c5b194a055c24a4679885e2a5c2108c03184e2ada282c0850106020402e805900b619e42828eeb125e2a8c50b962914a72a6c2ef8a53153e10bc54b832d01762a4c46986e515561eacb1a4a53885e2a5c1ca9568942f141421794ce925f0204041805b010a016402e8eeb0c4e133a009c69b0026208460545058cf22a6c2828aa311ba2afc2178a970c4e108405580ad072a11ac54f890b01762a4c05480af1db2186428787730f1e24ba282c42f152e19e454d88dd157e10841ca948f0cf22a6c05d8a930f4a10bc54b88dd157e10845bf883516de2adc72b8ab300e62aec282892fac6a2aaa33cc0bb15260d34204870d153e10cc21a843700062afc4978aa30cf22adc2c78aaf0f4a13d4a1e4679869a24bc55184090e1a2a7c21b8abf086610d400180850106020402e805900b64814775870d0cf22a7a497c4090e1a2a7c21b8abf086610d4001842f01762a4c4718c13154e285c4978ab6942f02b40578793113e395c3f28e4d156524be3d18bfd1282562a1cfc39f2201163e05680af0b1d19e605d8a931212300c41a8b6f156d0d361a6892f01762a4c33c80bb15260e5405680ab01c211ac54789af153d24be55180bb1526189c3868a9f01c22a3c5c6892e8e1b0e54a5a458f907e1df444e434d8b1e0d3233cc62b09062a3a1f6c14900fd0d3604280830102017402c805b07da2afcb1488dd1dd603845478a170e1a2aec1a6867915451c364989612869b177c2178a9701762a4c04280830102017402c805b14a655bc372850511a62adc1a687ad0e1a392a529c8d5017630fc5494a178bbe23542178a9701762a4c52980850106020402e8a1700b2016c3f28c97119e0cbc1a683310c3e33942758aa312aa221c4ce8c672add325e3f280ad015e3b1c5558c9719d32adc3be889e992f0214041808100ba016402d8809223932165c68a9e81c310bc54b839501c1319e2178a970176016c3bb8b939cb2234a1f6c42f152e105c54f83e7085e2a5c20b8a9f1726250455b80bb15260fb455d85051bfa2aaa628c8d70c62499c0718f34972710bc54b8417153e02ec5498987073e3f7a4c3c42f152e0e5405480ab130e2a3a1f6c93f07da584c82c88fc8a231024a5a44cf8f064e52217c0bb152602a4057838f0b1e10bc2678a9f135e2a8c5c9851109821cf488980e50c1a0f4c1fe866511da2aea5c9c0bb152610bc2678a9f135e2a8c3c1878f21cd133e2178395172654ea217ca8f0b1e02ec5498395015202ac2178aab1ae63462217ca8f0b1e0e5405480ab1c6a2a3c2c780bb15260e3c1ca80a9010a020c040805d0156016402d92771dd604740698343072a163c3bb80bb15260e3c1e993e5156e10bc26749d1871e1eac38f46798f0622ba2c7c67927bd120e39e84828a0b1e24642439586ee02ec54983950a0a2a5c1c1837d151e2a7c0e5892f064625045c6938b081249642eb89d1157e163c62886dc8b1f163c6b3890893a3175c4a0928b0882459c00186dd0b1e5152497c0bb152626bc55b892f157e2a8c3c980ad015e27445558a611576227c3f48ab3242622ba4e8c0ad015e321444f8abb0fce01cc559492f81762a4c4d78aa3156e1e4c04280830102017402c805b125e20e441f8ab3155e01cc04d86ff157643b4642956e925f02ec54989af15461e4c7df4505872a0ddc05680af0cf22a3c1c48a9f0a0a10bc55b892f113910be28280bb1526250494d842f157e2aec52a89d0983321a43b24a5592820c8c4848409192e50bc24881c507a6219447580f50f5231f24e8c94101762a4c94d8abf085e2aec191850512121024a1784910bae0f4c63988c68a0b02ec549883513a22adc1918b6f1546015428287730f06330c557450581762a4c4e88ab7106a2dbc55180a9015e143c26f87f1115d10be4a08323085e0ff410185051b8a072463d88fe93a302ec549883513a22afc4978a5493a324e421e89d12849295641a80bb152602a40578839107e2acc557822f11c21bfc3b88c6709be1e942878aa2925f02ec54987890efa439a33cc0bb152619e439ecd2903f2037a33cc0bb1526120e0728d290406499a1cac0bb15260e5454f8389151e4ee469481f90406485a1cac0bb152618ac31380d1951e26bc55140bb81760e041c3838b152e2a7c54780d10c4a189c9dc8aa304a751fc25440d18102020c02d808500b201740688eeb04a60e54ab89225154602ec1c58a8f070e2a7c12980810106016c042805900ba0344775848319ce2adc3489250872b02ec1c58a8f0102020c02d808500b201740688eeb0f0a0e1c54f8073157622bc31a81cb09062adc888866512820ddc1ca840919d2124a241c2530102020c02d808500b201740688eeb0f0a24ba1cac2530102020c02d808500b201740688eeb0f0a295405d838b151e0e1c54f82530102020c02d808500b201740688eeb0f0a2504457890b0d22493205dc483153e366c65d8abb04a60204041805b010a016402e80d11dd61e14a9d83d91536) (ReplayFast.packedGroup 6 0x99646e85a0848301d41ca953b07a60902130cabf00b601740408083010a0164054956f00ea083449b8e41086e3bac96d8835069a249a068c05b00ba0204041808500b202a4ab795710dce01d4106842f152e0e5454d832d1b22234c2ef9628815f02ac55b839500b601740408083010a0164054956f00ea08342178a97015e3bac96d883501a22a7c1308a9b1b22314c55f9629081224dc4938a53125e2a8a130c0d1153e016c02e80810106021402c80a92ade01d410680af1dd64b6c41a842f268e02ac55b80bb15260984a938ea107d60f3c0ba93b684c3034454f83e700ea02bc120c42f268e0f22068c39500ea0834057842f268e2a5c6dc953b0e1a2a6c1e98ce0815f02ac55b839500ea08342178a97015e034454f8db90a222a6c2d08abe81a301d4106842f152e0e540688a9b1b22314c55f8409126e3982068c0bb15261e8c191826110be1bfc03a822d2b5601fc4a081c91192321c26740af90be02ec54987a300ea08342178a97072a237455f85111b222a7c54d832312822dbc65e8aa3243a189ca7889868157016c02e80810106021402c80a92ade02b40578c01113e20d43f287e70ff22acc55d80d1155e02ac55f851100e62a7a055c075041a10bc54b8395015a02ac46e90f7081211ac6298a9f086e2a6a068c05b00ba0204041808500b202a4ab78c01106a222c03a820d085e1cdc6f28abf268e1f7446a87072a4e249c4998318815301d421780850106020402e805900b6090455b80a901a23bac3be826515661be47df8835268e1f72132c241156e0204041805b010a016402e80d11dd61df422a807481a302ec54986f721da02a63f28241156e0e5405d8a93010a020c040805d00b2016c1328a9f073202a40688aa317de26bc3a8813f1576175477540d181762a4c10387d5068902a61208ab701762a4c05680af113e02a43c980d08153090455b839501762a4c05680a9015602bc44f87930efa2a8c557811d01a64e72132c075041a10bc54b839504ca163e6dc8a9a84cb163c559881304c9163e05d8a93040e1f941208ab7072a02a405580af09ee2abc3cf86f71aae35142c68a8f027e35cc82344f78efa2efa132c0bb1526081c3f28241156e01d405680af208e44fc35b82650e6213647ae8aa2848310bc54b839501762a4c05685af153e090440d881d10562aec75f8a9b040e52fa120c5af153e02ec54987a900ea10bc1ca80ad015613dc55f8d7d048113de2d784f6848324d4953942522ce219c240858f048116be05d8a930f5201d42178323128216bc55f8651011e452c95390c310ce110412081df0bfd194605d8a93128216bc55f8401154647ec9368627130d16be05d8a930f5225041918c7d0ca22aec2d787e51056072447583d329d121d66c488ea8b5f250405d8a93064601d42178a97229616bc4658835218606645bf8a9a8ca3206c60591a48b1f077c39745058ba2393c36b44cf8ba2000a070c6831fcd01d603a8aa3010a020c040805d00b2016c31380e1099e3baa070c0e100ea2a8c3138505015202bc2c780190ee6143a00cc8d90031163e07088d900ea2a8c28280bb15260214041808100ba016402d84df0b1e1dc43b6956f106a1e8c6008ab681c301d455186270a0a02ec54980ad01520214041808100ba0164057805b0ca255bc3c78fed115e143c07084c109be2a3c31888750f462adc600889f106a1f9c3b886ff156521d676b876d0e02419a328c0751546189c28280bb152602a405780e1151e163c28787830f262abc55b86f72566435441a8abf121214442048c848b1f02ec54984df09d227d455741ff8c6207fa1cfc5230c1a136c817834680eb02ec5498075155e1e9405680850106020402e8059015e016c1cf8ab70b1e20d443a80a1013e30045558a170dee55c4442889b0fca1fa455d89310ca2580a50bc39f156e163c41a8c01155601d455780ad015e2fcc50b4c018f123efa50bc6ff017643b45494875873e2adc2c780bb152601d455787a50a0a285c55986ff10ea307a50bc39f156e163c50b8a9f106a02b40578a691556226c3f48a611575285e05d8a9300ea2abc3d28c010006480c50b4c0190fa285e2888abe8b1f02ec5498075155e1e9428280ad010a020c040805d00b202bc02d91b10ed255bc37f87892ae21f9c44f44f78a222a7a1cfc0bb152601d4557850509ee2afc288839f153d13de2ec87a5126a219c6d984f688031eb42ec8db322ce2dbc34d832310da000c0e291cf1de21b7203ac4010a0a01d2288c42f152e0e542884075953e10bc54b839500ea2afc288c417296901d654f858f142e2aec1ca851100e9168649a85a11b6a21b46004a17885e2a5c1ca80ad015611ac75f8409082e2a6c55f89351b6a46aa2c7ca9f01762a4c05680af156e1df450b858f1575285e3be842f152e02b4057870d0816105c54d8abf1262227441a8a4491f707ec79d46798d6e183218ccab70efa2a7c2178a97072a02b4057870d0812102c54d889d113e54ec41b87e507a62acc1e4828f0631100628280ad015e100454d8679156e1df444e8835107e2afc21b8939124d19e605d8a93073f0e7c547862b130d0e7e191839e880302ec54984011576175455b87ad128202ec5498323085e2a5c04280830102017402c805b07323014137956f03d61ddc5f487e501ea452c41a886116fe)) (q (ReplayFast.packedGroup 6 0x29bc289894114ee1e3c01b8039007a189c287850d0c3e18842df84c10bbe1a445398671212a32ac36e80d314b606d408a4143a096050c0c34513815a29ec37b879b1e0a07ac4a98a6f063229ac01d955b21da535c52f94ff14b50d6e1ad831914c229aa1adc35b14be1a1418c8a6b015a29ec04d88fe86b70c64535893f0d0a313c5338a77007600dc01c87910a26296c1c583fd1a022a2c12a81eb26260d6c53145138d0a18c418c8a6b127e072c370807311fe039492f839b23ca3a0226bc42118250c6618c8a8309ae298c1be80ad14f600ec01c9175157a105c533826515150c6618c84d714c60df401d80370ba914461f98a408633135c531803b0072144453980a50631144652f848314b6098428884d714c60df40568a7b007600e48ba8abd082e299c5458bb308f2343c1328a7f14ee1c043818a8301324a32288c63709ae298c1be80ad14f600ec01c868323ae080c8ba8abd0812105c5338a8b227a411c68783cb0e021c0c0a7910a89af144426b83870712297c39e8a5a89af02b453d851101be08d446c84d71516117401d80370a26189c3158a6f14b625c454185af14be17563ca8d2a8b5f1e94028839724e1144e28885dd1f6109862ee82608a23144452d8513070e120c52f45138a22296c26b8a8b014a29cc2ef80ad14f6238401c803d0c62187c3138a6f2556144c52f822f072e1e94489836e8a23135c54580a514e6177c13044d789ae297c1c38037007200f428885af0a26296c7d885dd0bbe046453980d30ce23f24306862f09823c8c53745af807216bc52d85d514de3e8c85f8a728bab02b453d86f7070e00ec01b803d0f3253fc0f58d2b1e462a0c260879b0e6116be0568a7b0dee0e1c01d8037007200f431885d514de1e642d781eb1a563c8c30f8a83098217743cd8e6b17b9175631880ad14f600e401e92ab0bba187a2d7c03b006e1e6412a451189ae297c1c380ad14f6238431286270c5629bc52d8511106a144c37b879d255613648d88d3501bd144e01d803714ee1e444de82548a2318ac52d8a0b2745135e26b80ad14f62384a8188350dee512c9d144d794ee135c537878f015a29ec2898a5b072e144492e4513807a29dc26b8a6f0c4e1e3c7108a730ce200e430f85dd006e143426083891f020462288c037007200f4313850d0a1e188471084c10b7e1a4453986310ce21b6408f860e89af02b453d822f0f4a135c27a84f30a22144c52d839702da44bc2c7c7032229144e01b8039007a0e24315862f1c42046453980d31f9114460568a7b006e00e401e934b24ba10241bb839714b618ac6098a730c5e19c4310811902361a4406981b50a261b6226bc0ad14f61e9411788e10eda346c3b586ff0e0220d453f84d71afe4d2a26bc0ad14f600e4020912f17fa296c541862b174642fc260931714e5133e4ac8fa688af24e494d8d6488ab0e645f783990f52081c1918277227649641fd881d17ba1cd437d834509ae035c02a442f903a38f218cca8b082e45d2068c0d314b618b408c40af97520a5c9ee40ad86322a2c05680d114e6177c01c803d0efa1e0c3bb8a8314de29dc49a80af103e188c34886c0815f02b43bb8a770f0a297c3c18a6f01a229cc0578f3f09b207ec10285df1f6218941cace6b1e690d3679f82051b890c660688a730bbe00e401e86950c4509863158fb0815b09843138a6f0c4a02bc01d803d18d61d1453b86e309b202b48e3426184c2034618c80d114dd0c6601d8039007a1e0c3a288cd19c9034601d803d1f4636fc53b40af8ee600ec01e834d063218ac52d862714de18943d384d9015e03421a6cc6b14ed0c6639b960b04c329cc2ef8fb081a31cdcb058a730bbe00e406887ab19ca29ba068ca830e6e582c53985df0ee61ed426c8fb10c4a18ac52d8c1b01a21ccc120c8d90dfa1bec83340d1807a41046a88a7e8177039438e860f0e6647dc8eb40af8402039406f860a815b236453b873101be080453b40ab865e4b8a054c8d70c5e475c62b86090dc201fc07191b8810b1e8465882eb1cc1020e843845705f24bc2040c22f24f60e3c93b911522620d0a03acacf19f22be202ec297051e053c0a2854f00fd016e04f80a11e66418a02cc0f306ae0d64468819b1a49004e02d805d0102020c0428059015255bc0558789156e1ddc557878f154602ec5498013157601d454f8323128210045b7869b157e20d45fe87e5038a21d203ac0131576016c02e80810106021402c80a92ade02ac3c48ab70eee2abc2178a97072a02b42888abf04ca5062009c05b00ba0204041808500b202a4ab780ab0f122adc762805b00ba0204041808500b202a4ab780ab0f122adc49d80bb15261e3c5518013153e01d4106842f152e0e542c740ab80ea02ec549820d072a02bc12080ab156e144454f832301a210bc54b826108120d641f380f327162a3a130c0bb152602ac55b8075041a016c02e80810106021402c80af2ae209044a48aaf0a222a7c1308abb127a4faa130c07501762a4c106805b00ba0204041808500b202a4ab780af2ae209044a48aaf045208b42888a9f01562adc0688cdb04c220d44348bfd120e2f5473486910a6e18e4a578aa684c3016c02e80810106021402c80a92ade33fc1e980bb15261e8c03a822d0646250424a88c9038a133a120c0ab156e02bc0688abf04c22a7c38684090482) (ReplayFast.packedGroup 6 0x32c6113933e9957175c2c84ca58e663dfc39a4c9781ce1adca58807e991f23647e880de9917081c3d58f3e990f1e9c79f4c8597422c0a63ec0e3030d319e13e827f153503de07b88ae98b718cc3074c5987120e1c567873d15c9313e38387e085ab16343959314800b1df4002883f12ca241a002cd130efa0b54601819b10ea27a444d883f1d1a564447588e902e20aa42b586390ca2001429f42d5907e226416a8948985f1bec37e80d6973f2e7c001442f840e0e3c217913e863b207439a41f783ee0c741374c2783f24d3a605c62b15a130163158ace980344f4a6c49638ee6258c1734bf38aea2f525f0c2b317ab05c44994bc1849623aa5dfd06d16812ed65948af9174303cc8ad4b9f888a408a5cdcb4925b62d425ccc8432a9d2de614b8d6281a30b240fe839101a12dde3fb87f50bfd088e11189a30be5259e46783811462259c71385f296eb511c30f4abf851a01fa55dc8d713060dac072909f17c12ade47f85f288532cdc66e8b2686ff085c079837f01560d5c2148427065e0cc44aa861e956722bc2ff4aaf910a17fa555c8d723ae062c03f40ab81e60dfc1ac4007800e02aa009c0070026370a553c013258d2a8e009910c9543001c0098c8e953f004c9774a9b800e004c5bb47bb80261eea54bc00700263332549c00700262e6229dc013000e14ea087c0070026043a4cfc013000e267a548c007002640da500c013000e2802049c0130125131600980070989138e003801309c52a3e0038013176929360098007149928c6003801314612a2e00980071b0d009e0038013004d2a1e0098007152121fe009800710fd2a0e00980071df929fe0038013202d0e160038013070922e60038013117129ee009927e94f3004c7c34a77802650a2539c007002653ca1bcc013000e0de2537c00700265192314c0130c5129ae00992e694cf004c6d04a63800e341a4c4c0131311297e0098f4e94b7004c5cf4a57800e004c8814a538026426a363c013000e1b1a528c0072399064e00980070325285e00980072419283e0098007247d282e009800725ad27d600380131d99276600390569393001c00990b2937b004c7b649b58026001c5504999802647824c3c013000e46724b8c007002646121f2c01307c9065600380130329179600385e492df004c89a496b800e445a017c007002600ba4b4c0071a91259e0038f6692b3004c8004955802640c24a8c013200d25360038f2e927b004c0038ed29267004c7a0492f800e2552491c00712a1244e00389d891ff001c4a648af800e2e6a44dc00700262dd22f9c007002617ca442c013000e25ba43ac0070026322a3eac007002625a2048c007002602423c3c01312b11d46009896a80d7004c035470d8026259a328c013174117fe0098cea8bab004c771405f800e004c02f45af80262f02289c01316f1133e1659138877f2b9c572900515d50d6e26a859086571e1c5c3431987ce3612188c00714f10b9eaef8ee915c9003600688e884c30dcc491836e84ab475c52891d884a7237c4308d5a82c7004c003862709d240da0a5c32b06dd04563d6852a82131e9437f814a80ef01dc5a240f58f0a2d32056c937251500ee056803a81a3035c1a140bf85ce295a056c0e5073618cc617855f24b2135430580df24ca183c77888d9068a0dac2c0952d0cca17741e980bf065a02b205fc8d311da0f1a056c3d307ce23b45894089876e0efc0b180be807b0f9c2198e14807700f458080890c6a072c1cd866501ca00ec6aa860f0a4a4ec2044c8ed07a6157a01ec3fd0abd00ee0e580e50abe340c1fc81af2c0a499c08480cc80731264163916e806f072ca284007863229ac00380370072298c1c0838314be26bc52d4039806e0ddc003835b150e0c6453580ad14f6238401c8a5b0716297c3d291eb0eca08bc0408a77014213d41e9928319fe29fa01cc03b000e00e401e93e909520b244e48c5914e500ee3158a5b0c4a00dc003831914d603944d78a5f0702094c5314037800e02b453d862f006e1bdc26c879d25564ba439840378112297c18c8a6b007600dc53b879104aa095c0f582fd01ea034452d80e51b4503d653b800706b62a1c18c8a6b015a29ec07a87f915061e8442f8dee81a3022452f8a77006e00ec3c8825503e2004c1ad8a87006e00e4507862b1f62046c08c88cd0bbe059c47493bf1e810226003862f063229ac01b8039007a26bc1cc8a5b04c23c0431586210236046434881b501a610b495c40879e261b7a003ca6f015a29ec08a831914d6026c52f8799010e2a0c1ad8a87000e0ddc1c5838114b6298c9f48eb503d620ac71b8a7722e229fa003c01314de02b453d8115063229ac04d8a5f0f32021c3f2835b150e022401d8037000e00e4507825504ae07ac1568311136a26640fa80d114c60d5c4678d0b174223a40b888ea81a329bc18c8a6b006e00e41c693e901a20d12043ca6f022a0c6453580ad14f6026c52f8057010e296c3188e50810f004c3c98319007600dc0438039141e00f4316838b22b653fc12b850f02360ab42e18167099d0456537835b150e0c6453580ad14f600dc01c803d022a1e4c313850d0c3e188426085dd0bbe1a4453986710a2618c452d909501a6456c08c8a5f06ee355c95d8a77016629fa289c6710f2600dc01e8607286a130452d862d0a190456541831914d6))) (q (q (ReplayFast.packedGroup 6 0xa5c5d8c0df17613ec637f887111ba2bcc0528fb104ca291449886bb2ae6381c2258f79003617c27d8c7e515e23a045c48b009d0324c434291268a1b14347d88b008e731b94768450d8c5e2bd42748737158a189400a8cb9014a4bb457b8ce501e249043408bf70d221d2c2868af88beb1be42fa860309b6134c7a3828f052e3a0403f450d95e649243178af5002a2b6c39c8aff040e1be43128fc9203a1ccc26086030a1614349fd810d07a641c44754fc98fca41047dfc8eb01ce40ea39cc861126a1ce44924cb995ea484c57d80a525da2b1457b87cb17ee484c57d84e90f062b6c9208d9b15f21d2e3728c6b0e36368200ac625048632e457c86f9002a218440487dd25b2399c57a87991afe2bec2748631158a012449a850f0e9616fc348917b258935fe46e91b6802b32e457c86f90486029457b8625144e2bfc3ca862f15ea3efc3f2881120822c040af88e90cce18c45628eb325da01243e58d7f24262bcc00a8d231f2e22326bfc7cb15ea01243ca8243144e2bec2748bf719ca1f0c28780ed098235fc0f594ff1d5a17544488da69f7f32e457c8aff0c5e2bd43ca86f9048618943188ac51f7e2bec3da84e90c9e1cb27dfcaf515fe1be412180a511ba484c43885ed15e61f7468f8e6703d64adc65284db238932e665c8fb192621a2a65ccfb115fe1e443858243014a2bdc3128a2716021fe4318862f158a3acc57a92ed009234247df8afb11ba484c43886ff15e6433465c4dc38dfe23746e14fbf89d22fdc672806d24822a6a7d9d179148a45327d8c62f1f6218c45624fb195ea222c3c880a515ee189449a87cb0e961a443498d9515f61b94274871b11711d2e49a80a525da507430d88dd242600c41328d9509be06c415e874a9f4f130c38842418c6609027d1c3c312513dae40d8f6b0f360824904446188c257aa7c4cae3014a2bba7c3c4152bee11a2773c79f1dcd063e4478a9308ce063c2364f81971e0f32322c5d10bae25048d99259182a068c0e486448a3f38dc43288c11fc2147c03f854b0b793dfe10b91749edb0f849be4b8b8ffe2e2a7b3c6512a012236446859b11d622141ef85fe9e1f0e2c7874487959a121c5844c2f985e0d127aec9350636228ca124f55886e10fc220843d1eaa2c340018afb039211f42e8832d28aa20ac71b8daf014a3b4459b4f55886e2c3421e8afb065a10fc22080030ba221b40528b3722ce24d436e91d70d0e3f844158e371b5e3b427a7c5d90c5e4f148b386c10dbe0c840e2808f000508163d384d90c5e17647a08535040a014a7a0c7a709b218bc2ec91d711f658da797c38d0bae1744a29942e9e5b1ddc30090d717d13c9eaa594a29e47081479f4f13816e3fd44424f0d959e515c57c4a99ab322a6206bc7030e02035cab0423f86124142098c7dd231a231a080c1c3020204c209ec69518923b8c3218111027908f611e823f271e0bdc75e4bef97de50c46ab4efd91a61f143e383330a7a14e413d8ab29dd3053c1e54ee3816e1efc44d4edb844e2de2769c1bd0faa264a766c5c500d627ba740c1492091399e17795849ca3077c11d4e4f888e3af2726c09f0896408a699d2751ed2333c70e82af17a934063f48e8d0c7223a263dc177280d30c68de87d8925f24bc8c1493faa6e2552392c6ef14d50ffe1c9822f25250fd647a868503020b3403f90b10b121b5c0d280e51a0249e20ffc1ff0d0a29041ff83f527c2038c85a8c7b0e4a1304a648627164e2cb459990f5165d1c963138b2d16522e8c59743ff8d0a24021faca410d0a18947d9893f12760fd498b860701be0ffc072862b1eae2b3456c8ef31c890ffe3158a41170a038c0ba8ac9159a2b647fb869517a22b1a1fac6250bfa0fd47808b8487eb17f42608fb3127607fc4e58c051eae2e8c3158ad283ff34cc34286250e4a06042fd96410c0e3cd49f083ff07ea07fc9818627164e2c5c5998c95160d1c9634286250e4a24043158c3101c64f8447d8ac28e4b1a143128e4d1c9e590430393e103fe1c944804e4f8d0a3d6469988d90bfa1ccc3988a611fba18ac3f28c310ee6038c5648ad915a63d5c41c8d229c9b17ec34286252c82181c9f0872903fd090626c824125b1392e3a889b8930326042f945cf89ea173c2994e3d8bca234a13ac273058609d22f7c7ad0bdd38d63d08867010a4a0270bd4a7284902be38380ae9c2b4ca42e885d71fd2000a6f6c8451135379653185fe9b8b385c52d4dc39b2a44ac0184db5925a23546f44da3907a14ea6d0c5f31346087a368c8d128d1139e37b84e70e5d1b3e36786d106c9366e76d84db01390bfe0b782fe991b0464411c11b110a059c646468f90464692320c64115ad12e626c85310a6a16ac25c9033238d0d363d5868f18620d326c4c0df0c19361e3e58884942713545094d7f8df21ccc78687309afb1be488f4d7383f228726b3d1d70c19359622395d518c9358e04c86089ab71bfc6a84cc781ca331c93280de9aa321cc3f14d4b8146027cae348f391e651045c24d499e860a5c160882c9a8b00644ef4d3581ca0e7431980511a2e47e40974d258e020a7a683c9bf1135006647080df046a0062650c0e5073a3282681c8d719f2037a18ec4db063909c6163827099f308a476b436386c64122675c0792b9a0b0c5ee4ce991c21da2670c7a90e3f0e3c38f4ccdac2e4c521e1c44d0785) (ReplayFast.packedGroup 6 0x18ac239862f164e012475688eb11da0ac417f893288e70d14619860903be235c130438187f2475c92c81cb01ca18c46aa860f09aa015a011c8e506ee332c58c802315c60e2c1c08acd15ee072c0728631198e2aec9f48d55229e0b2404a805724b2475c23a85d324a9008e4d38ccb16320274011868318660ddc0fc8742804711cc59d8ccb16320ddc51b86310c5e2b3459383830f262bdc04e8565134e23a447583d317aa0acc1a083db040e2c2459a8be900462cda4d3c4731676332c58c87f90fd22cd46cd8b3888e7332c58c83771282269c59f8d29159a0e0c1c58af715c63cbc1918ce1013a2cd40c5862f164e1e3c44680b3118e203459c418b813a1a0c7978d2912823f9c36b81c5031611cc6198227020a0db2619c0df1866273a6f9c1f9067e037c304418b813a0c8c248834128a607e4a4d80df031534a60e5863101c24d32665c3870712243252ac4831599269e49a929b15ee0e0c1c0890d959a120c571488d906a2952443c6e529aa267a358c3232541140e1038c2f110d07be1be8a370f121fe40a886b10dca002c10d832f23fa2fa47008c6b03de0d4c20a8a9313aa243485d93bf111a140c264490d87c2117c328856f113d22363fc8789112e20d46cc8ae317d2075403781eb200a2cfc95a8b09111a2bdc1be83571a5239b2446c8df071e28944869166908b50d456646b182a2401444641518f121fe451b89bd16122cdc3588899108a3f546a9857102a121161be806f065e2e2c835840908be2cfc67f8b390dfe21c44d38e068d632cdc358883b108a2ce459f86ff11ba332c0e785f099971ac4422888c934f37a414a9166911b1e2459f87f911ca1c2c4458d5302a215949df85710dc61b943738159112e2cdc59c86b11a1e2a042c984ba82a328dc3c487f911d60f7c1e9837d1aa605c44d3907f069619444d0815117d2332c110835308be105444c888d113d332e3c487f91bc236642cd86b082a311740a849a78f120d2c22e87f9146e233c6a988eb0e264efc0b883d307be0542358c789146e26f41be834b08ba1fe46f983e107be1ac44d392892c3e2e2c66588cf1fca1c4a665c37d06a642bc54790cf0be52e2e037832f06a51ac63fc8ccf22e239fc373883d0aea17fc4d48ccb0d621f240e98280934f354c3c4837d1be60f7c1f083d3069611743fc89a7119e0cbc38993bf02a3054453d49a78ff241fc42e8a8713fe281c20a8651134e0d4c5c5806f04413fa63c48a37199e1b9c7ef4fe585661e2451b88cf1aa63f7e9df8bd497071eac37c8b829fbb1b8c3728b350f562e0a180cc7b0791032e49888df06022914065892910fa459a491c92313253ac60528a37137a2bdc1ec80a5120638745c492b516721f9475882070df21ccc68c85fd26dd3f5e1ec8a370f2a0c2c1c388ed1f362e2c7e4cf6d12653c860528a371206484c71c8f2115ee0cb46cd8f892742107c5448a311082259a61fc6f9014a222c51b8fd116320df41ca820709062b343148fc9187e2c9a1cac6f906961cdc0528a3712063e240b1823d14622c9caae883509b218bc06f85f12c7a0e527e8c437127237f41f39091052a02fca1291cf10ee000a7d9c9030dda20dc8548dfd1f113ec60528b09086e24e4abb892722ce0bcc8484f2196a2029459b4eb1966a02945a4479d9d624af214fc79d09b232b41008eb123b61bdc5d791f12abe1834abf829f01313ac63ce8eb09dfb037c72f436986d24452758c4d901be08046564dc38fc21f749fb85b52185358e42f88c4982b06bc7904a9d8bb21e8442f86ff0c5e3dccad587dd052e283e06f86070c121354825807e939f037c6b148ef8dee4154650924a8c7f17ec1cf86030d6e1cca228c323092230548a581a317f90b7e31782de875b02444e742df814a2bdc00a8afd120618945138af50c622b149768031111611443e592af16022a744698d47109a0b9416f8dc315f63ac413287c915e214f429c8a0f0c7e0eb44774d479aea0244502885b0f0613a46a387449b8720d449a82d1109a459ca128afb2142237413286f712a61e6cae0955b23ae01fc073860d09a64d749348ee526452a7605292ed106a24d437186e70dda2be457d879b11ba1d9c26f8a9d0c35351e46981d911723682228c031255e00c400a8afd15ea472457d886711ba24d48bc8b01126a23744338e6104ca3ecc49281b108a223ac35c95ca988b234c19a8efc806302943188ac515ea005457e8af70c4a2bfc018942b0f96311265ccd75107a226a622cb010f26387446e80a515ee333c3348667144e31147d989390d762bcc8a6892d1e6256f422586510006164c52b889b107a49d2622c8dd0fd21e4c513883510f621f444b92750006170483b8a5715e500c657a80a525da18c400a8afd244e290434287e507a624c462289310f262b140528af70c4a289c579924918521f2c57d88dd1a8e0c0c01888971ed216fc2e08a5702be06ec82284690dba1024286c4b322cd00c64988a27106a35d44928927148a1a442048af10c3a3e0c63394f715350056318801515b618bc57a80310f261e0c57f8fd715f500c631280150c5e32e456d850d15f6237437f80310f3e340c46d4031806224c4580801515b63f5c57f86ff10e22bcc57c8fb1256a1f747e88af080631bfc00a8adb1b8600c46ca879f22ce3ec49954fd78f4624d46e14fd191ba)) (q (ReplayFast.packedGroup 6 0x109e5668e6d1c4a396a158c92b2b1220d461c8b38825b102421b8c53161100360a083fd167625040708b3f253601cc909886711ba04b406382b10636459ca12847708e211f41a086dd13ce19948db800c85630ff459d80e1167e04b406392131672219c4a08073093e23243d0879b164e2cd437382b0818f25042e885d700064964063843f063650320a0c0e1167e269c1fe8b3b1282038459f8401164e0c8c039878308aa2cd437282b110c2050452c85d102ae2612158cb351a1628dc59c818519fe2f848b8414180e60ff459d894101c22cfc2008b270f06115459a86e507320c8c430932914b23582070c3fd16762504039814115ee3cbc0708323084e4ca44648a590f462614a748b37081207245fd8e3716710386039814101c22bda0ccc04909d222e442a8f7b121105061fe8b3b1282050441a890916fe102458483e7130a2b8c0cc8785111a2cdc4518fa917f906661fe8b3b128201cc0a08835121210245bf8b0907ce261457189070d220ac43a188e9038a06646904985864638fa446c77315c61e643c28791164e2cdc7a48b348563050441a8b7f16120f9c03983fd167624242048941084e2b8c3a182b1038a2b341cd8492884f0e6444642b187fa2cec0a088351212109c48386911ba225041588b270bb21d0c0e2862f0dbd1d0e4328bfd13090dfe6c78b36856318b40248fa508ba27c41588a50828337441a583fd16762504039802308ba28dc3a1837f14b24e2c5668487074605042df85d9164e0154316864515c601247f189c50fca3854a6581b51cda046a4e2c8e911d615d40b88a53056629820a0c0730e860ff459d8a592716121c1d18acd1282117446493290fca23a44758141166a37f43cd880915c6261659b8d8f167105060b88a3714e207ac1598a5307c64efc4e288cd119e1bac3748985115e05040759389018929c60b88a3717d21c6459b85750f421e8c5298b2715c629861578eac94b30f4c92c88eb0bae1f94994437f87fa2cec17e832315c60dfc59389f11a522b324f8c10b1d5a03cc24381eb22b60f9c9c44759900619421bfc07300461d0c1fe8b3b069600ec24383a3159a17641918ae3128228dc315875911821e843d38b37166a29641bf475987fa2cec1918ae3064201cc22e8a370fca23a4475866502e21d6403f8e371056159459c8b3514a607c48b84759839248ca3a1c3fd1676127c1918ae30beb1e643c28791164e2cdc3ce8b34893f1dcc1fe8b3b1282232470d8def24b22c9c9c5879900aa191457143fd87fa2cfc039849f166e1d0c4f885f508122c243ac8af706d62b346e880231886441451b85f3177203cc31588cf11a2001c30f8ffb093a2c9c3ce8d69166927c63ac8af700e60ff459f802307463b645b684868beb0ff459f8073093e2cdc3a1875915ee441422e8b0914c22e04848828f174a235c96e907d1ba222144e289f114e201cc1fe8b3f093e2cdc83e875915ee44146e88885146e1f943fc88010ffe2cd42ff8dfd02be2b8c3ce836b1e6a475c2fa8b27159a39b4947860c974b2c2422e807307fa2cfc24f8b370e86298437f83e7157737fc2f84a7191d223ac0b883e300d219aa530c88b146e2ce473787e91c3a333c93a889702e20abc2b88a528eb3127c59b88e10eb25024584475991160ff459f8073093e2cdc3ac89091cde20d41d180e124f61d9404d9277013a120c21d854b020a01f48e587de8e87222c3a183168eb3102493d80e0893f01cc1fe8b3f146e401441f877d166a127c57b80e113a2366c5938d331671127e1fe8b3f00e620fc8028b35146e3bd45848dfd08e728c457143fd87fa2cd42398b390eb22bdc24f8b091f6223747d98b36893f11cc59c849f0dda269e4728b3691ef57dc0df48e591ba24e4538907711ca45e224fc75915ee0cb4039847316720ff459a845d146e127c59b88dd0dee357c46948e590f6000a3acc07308e62ce43f48939071a10f41748e2a8e871e543c98ae3164e0e645f7449f8fd21df427b883711d242a42b888eb1f362264a9b817114b511ce1fe8b3511163c847e88b0887fb01cc1fe8b3924262cdc44086e50f121fe451b8d53070223aa1fec789146e3874373917119b60e060b882ff85664efc4994073967a0ff40398a41167d01ce59e80731672298459a82ff0fce1b9c41c8a691746567c3e38e571a2631742b7849f0a7e0b744df896885ff2cf465d8b3a831b07e457140e1871a3ad457180e12226453c1a08acd00a6034c0f5818d263e333403f80df0132384c59a8cdf05860e0417f8b27099a181c3328d5316763cbc99493af17a650ba17fc791071a008c316804911ee58b41068b390e0a0bfa1c0c791071a008c312862f2c5a2c9c59c804911ee1c1410682ff823203a41b694530aaa1f820c6c1eb159a11740118a370aca0bfc312862f08e62c9c0248ead023205a408e82af031a06fc3c3899285ff1a0c1c68eb51866077c0f08201166a1e440598b3904c21a0c03e88d71556181c2bf8c4e81c30e34571838100a649641fc91d707a6159456682ff01a611cc619801f07ce2c241c6862b01c22c9c26a85d318ae592c29a848904c21d6474140e18aca11cc0118a37009204740da80e116763e6c476816b126511ce22e80230c4a18bc5938049023a046407888ed02d619ac5d281be85ff2b342b291d7071a008c51b834503d6) (ReplayFast.packedGroup 6 0x1cc2ec8b3b0e6e054459e961f1cae2ce4065830d048d032e0068b1900e6176459d961f0f3a2cd457b837d1cae2ce439b8151167a3f6c18b85d30b9a16fc01f862f0daa032c23382fd02120bec2ca4109836604d46ef8b092432051485a40cb8dfe003458c83d312021f9444f889708ca20d406588d719aa037a065c00d16320df4b2388f301a607fc83d8acc80e7003458c8af706fa18bc01f8073167a3f6c72186d90dae2cec0da8931167e587c72b846916720f4c85a81c102f6042446b964680e72bdc3ce8b35001a2c640f78b3b00962cfc49a88671b665092025c00d16322bdcb0f8909106a120c5668e6d0c56416c8ba88d1041a1aac50d403f801a2c64348803f00e60bac59f84b308520ea459b879d0f42176478c804b16d62bdc470862f1ee6032c2db9153000628541ba83710356026406f83628197238459a87a101963be474d8b39032e2ad21d4c42900e6003458c82eb167e3c64025803f0d2216ec5e88dcf19ce0ea458487bf167210bc12195870b2e2cd43d3880905e9165e34884b3001a2c641758b3f0752373c2dd87bf085e2f44584803f0096339c59c8ebd120e10a451b90fb151e0f8431788ed0cca165606f824f139d10be04889b9085201cc57187ad0966008c0068b1905d62cfc4458691146e0e3c2f78acd17a22c242178b3521f60c3c80c899e896f23b485690fb0cd60c3c7b6442985d62cfc348800d163201cc2598b2716d62bdc48387bf1b9e222c025803f08521cdc93d88e115c61e6425b8acd072205b42c985b710ea57045038b350166215a25bc79905d62cfc348800d163201cc25980230c4e2dac57b88e10e6e241c3df8dcf1216222c01f80491e9a064c2f9887509be268c50395c11dbe215c59a845f19fd10a659386271f0628dc59b84291baa1e0c27483a9119a178c0748745041a17541b6838f15c512ce59e8cbb00e50bae0068b1905d62bdc1be807322ce012c01f8cbb167a083c039800d05d62bdc3549167009600fc3488a37161209942d094a7166e2ce42598b270c4e1e0c6ea84e90dda3e0c6a78745109616ba259c5a1126a176462b80a9227a2792107c40b041d0bae039893505d501ce0398597167e459c59d804b007e12cc59b84b70d761ad44988b3d0f222c2427b8e4f21120a546f488d90e0a032430444f7967a003458c8a3716721fa427b8c291d1a1654809481b852a1be46f44791801a2c647588fd715c512de9908b3e8967165c59f807311be459c353803f046e12cc37b922123623d8c9ae84b7253e4c82259c00d1632012c0398597167e459c11b88df0d4e2cec59a84b312622cf495a8b0906ea050414a8b39267a3cc47f444b380e6165c59f82eba2ce00fc99040738b2e2cfc8b3800d16322cec0258691146e2bdc3c88b270f26189c40d8b3700e62cd40a88b3d126212ca039c597167e28dc3488b3b15ee1e4459387930c4e003458c837d10362cdc46e803f0dee0bac56680731936374a40dcf8309d23e7c310884115050bae0068b190d2200fc59d8597167e2bdc3c88631164e189c51b881b0c3617741758b3d137a2c245228bc70d6a3fba40dd167007e137c2748b371d46037c23c4791801a2c6457b837d0b2e2cfc35491671676012c01f8691146e1e4459e8999161207bc59a881b0bba235c72d8a45159a1aec35a80df18360a445dd481b801a2c6459d8af70f222cf40f78b350b2e28dc1be8b3f007e2664584804b0c5e3cec33286b523ae333c493963d16711e462cb8b3f009600fc498892711ae1d0e52092270c5e0fd4b2346c79d7a493c50746bfa4f62b8a2ddd61f1215165e0068b191676012c01f869117a2344c485890716122ce4b0f883f1d7a2cdc4708bb085eb230c35f88c4841f0cb41ec8db91d7e0edc10692a282833ccc070cc7b07a1012e348840901c2012c0a08409089a112457b8b09041e091c57142eb8bba272a123c00d16322c246788a54841f003458c8b3b1fae2cf4770812d87a62902025c141081204b448d844d08922bdc584832d00962c9c2ec91c1010a2b8c9d08b36809700fc0a0812d12360bd459a84491612113457b832d001a2c641be82eb05a210243488a370a021e3c3138db919e22af47c180fb01f2012c1078ae30f462cdc214877909d229ac10d8a630b363d4a107c00d16320df45848abd01f203ec6788db9146e083c457898d19762cf41ec80a7037a11a2025cf83118623243f285bf171622bc47f895d0be6139430d850f119a012c123871285eb003458c844d15ee112458482f505d635fc59b8a6d15c61ea446187e510362e2459e449f8bb21e9c46440cb8f221ddc57187f1166d00fe2dd80cb05f206c401f912c819720d4348800d163228dc7018b3f22ce2474437887d10f22cec59b8b390efa032c59e87e91852525a065cb3b0efa1bb40068b19146e465c59a849f1612032c57b8ba325b61cfc2608a770c4a2904342922707ea183a24fc7e71bc22b8c3be86ed146e49bc57b873f14d2165c27586c688e350147a344278bb21e9c46043ed8f0a4b4437694d51b1e2fec673819b021d017614a828f00ba000c2a591c307d901162c4804487fb237c4a542b1886632da0a0d167025b46bc59f40e192162cfa039c42715ed00361fe8b3b128201cc01180e1167e4a6c57b814115c6003459b8785042e04b4158869122ce21bc18d8a592716)))) (q (q (q (ReplayFast.packedGroup 6 0x242459c88350152199434191d711da309440783d316120a3cad590630fbe1c1407e40a9801a00fc7218b3d0bb218bc58c85950db206d423483d916121f44750406f807e390c59e85d90c5e24d489186c10dbe1994037886f10da218438b81a30902400c0c2406f807e24d436f800d1256068c0bf80e5216e47dc463404f801a2c6457b806f167e013c0548b0919e229b448640a9801a2c6441a8837167218bc01f80b50896112438b85cd0152420c59e81ef166a2e0c1ca40a9807e02d4225800d1632235c48a874301522cf4b1e81ef166902d63178ebd1b6a0a3c8eb81b2809f18bc51b804f1fba11ca027c77d001a2c641be8e010a0228dc39f8d370e822b8c10e8da709da29e4469833112aa244c241895f159a013c72d862b13d501beb0f8c028067003c59b80b516761df40968b350dca047c03780330d0a065a019c033167901be59a8b3716761df40068b19069600fc0c68b3d0ff240140368b3f172e1e445848a25106a48546f092db031201bc6d0418d966e2cec59a811f031a475c0cbd227167e065c66c8b08832f0034a338b18831b01f40c68b3d1fb64c6a0c6c03f200a2cfc46f879116122894223828f106a21dc0a0894725b5047e59a8b3b023e063440c82cd05822cf48028196831b047c59a8b3b0c5e00fc0c68b3d106640142168b3f0f222c245128447242a1f3c0cf83d0831b475c3f2862f031a2e120d9c0df049e283a0c6c0e70c1e13046cb411f8fca2cd459d862f007e003458c8b391052375c41b8685031a20b4555842d09aa181c3078de101be2b8c1139109039a0e5c08f8372831b003416682c12c9e2cfc0c692cd1805063665783c8825b003c59b80b5167604b43f2818d104e205416682c1167a2ce40028197967e1e448078b08831b003c05a8b3b025a1f9426c800d163218bc51b91d713fa183c2fd80e7167a01fc2b28f3102a323ac5ea88e8825b136409691d7191e27f2096c4d9166e18bc09682090e661bf437d80990e3904b60968ae309b2003458c8baf1f9a236459c9641174e2cf2096c7ab1e4502d60078b370c5e176405a8b350f4e136429a812d0bea2b8c47d805123ae081440f8f3e825b1e9c26c8f6f16721bb42ec862f0a56137c01f873f1f6a20d459f8935093e109c065c2c70d8102d601f8e43167a008c006888b0696003c59b862f0a022c6451b87770dca00cc06588eb11da201440186651266448c053816b1eda24d416b8b3f29aa106c96684110be602444eb89b9157204b412280b50b2a2414aa5412d8e2a1324004800b12da1282065c00d007e390c59e800f166e1ddc37280330696140458c8a3707a60f641f083df16123f7c47487e5100617fc03589db01961c542648009001625dc25040cb89522b343dc803f1c862cf400680230eee1b942ec862f163228dc0f58341286e0d1c571805301ce032c29a93af2436137c59f8c6f0e8a1c6ca6a8245151e106c4e140cb899a13547ce847080671c2c51b8b39030a45c41c08cfe801f00fc3ce8b35001e00cc72187a1167a032c6048b3919fe0f4c040404b966a003458c90fb0095032e019803f1c862cf43d0800d001e23843ce8b3516322b8c08485f5167e43ec02586ff16c201ce11a8fc480972cd451b8b39032e061467f8bf31cfd00ce00788e10f3a2cd4317803f001a2c6459d83170066012c34280cb15c60e1c185812d00e61654381815116124b346a0846b106a06d43b8851b0db105462ca8703003e1e7418b8b3b11c233643f28899106a39bc363877109ea3a3a096c2350b2901ce0068b191676238401f80731a46406c6a087e50fce16fc5848b390db21bfc0169109183d032e31786850f4a08bc2ca927b071e163a039c8351e7a39ba025c903001a2c6459d879d062e238459a803f0c5e140451b8b3d12861fe46a986650b2a1b6c36b92b520fa1c0c11a85cd16125794884818d266900ce0068b19007e2cfc0198b3d0f221fe45848a25088e20d469186be806723844988c631f45003e3ce8b350e6e18bc0068b1915ee003c3d087a516762b8c0a88b3d00661024065400f801a2c6457b879d166a1cdc31780730812012c59d8151167a06cc0078ae30197032c770812d167d06ce0068b190f3a2cd457b873702a22cf47ed84090c5e00fc5168b3f08a6395c59c8901005a486422c81a30859003e0068b190f3a2cd457b8b3b0e6e054459e84090c5e003c4818e5708a62ce437f8bab102e2e1478088d71a92037a007c7370f3a2cd40068b1902a23f6c59e862f167e290449883f5048e003c307404b80e600fc2ec81b300962cfc49a886711821b0416388c88367003401f8e43167a10243ce8b3502122cfc22981b312121f941258835153a1bfc175d5ab23ad01ce0068b1915ee0df43ce8b350e6e28dc0398ae30bea00cc59e81ef167617640848b3f2c3e374448490fb014e310c41a81b30fca200c3f788c50f0e285c17e89931e4a3e5c23581bd021a29fa0d9cae3001a2c6459e8a37167e43ecb0f85f5117e23ac5ea83d30aea521c90841098bb224d471a40338c5e00fc7218b3b01962cfc46e80328197003458c830b0d0a17d457b837d007e587c770846b07a606d448086d90fca57c2039c00d16322bdc1be879d166a1cdc03985d90ba62cec0a88b3d02122cfc06580e925ba2af461e8b08821340bc52040cb801a2c643ce8b3515ee) (ReplayFast.packedGroup 6 0x2c241ec8c25171201bcb108409284d04b6019800f164e1e3c0118b3f126a00fc0068b19146e0994af68b3715ee1b943bc84e90c4e20d46df8b75125629e422584490b261c5a025d13d09b61ccc100833f1b1100ce0068ccb1631008e0198af7031a238439b800d1632012c096830b001e2c9c3c9888b00462cd4944819708124b340b088351cde3af406f8ca282c3003458c800f164e00cc0258793025a0c2c0c687372512065c20d8023166a2bdc80d85c10be6268c76f804902c1065e842890b188611ac0c888850be626344d1945a831b012c59b883f120e24240258b37107e04b40078b270f26003458c841900462cd40198af72036170c4b489d50c4e13a46d384cb0f8605860548acc825b003c593804b0f26008c59a803315ee003458c8ae30e3e1e7c59b8c030832106c07ec83f20fa13a45c387470de23682025cb3b00462cd40198af70096338457140e39e6e13a444290690325012e59d8023166a00cc57b800d1632003c593824301522b340718b3d00960f8405a88ec81c700347628f6b18ea4b3459b8bfb167102d60dd816f009d02a63188391198d013e3168ca68097003c593879900662bdc011800d163228dc02588ed11d20f4c1ef84a9159a18b4024804f0e1a01ac4eb89ef213238a2027c7990ae615dc7f1404b801e2c9c3cc803315ee003458c8a37009623ac1e983df17aa12a454f85751fc62b32025c8e70af201bc499866b08360ed418282b513ee3ab44ca81bc804702d4054800d1632008c0078b270f1e1c2c025804f161228dc59b80e307a623b403783ef01fa552c482877881fb037c0068b1901522cdc8028023001e2c9c3c7918b0dca2f7c51b80e307a623b4037841b110a26cc44d89c1096e43ec856893302be199403f8c33286a18940cc8acc81c702a459b90051676008c0078b270f1e462c3728bdf215a003458c90fb009e2c24385804b00662bdc51b80e311da23ac332806f12661f94204841b02be3db46ff83cb0792226c44282fd051e01744e089b300fe12dc2eb82430b221ecc26888c5029e2192071d00500461e3c8c586e517be42b487d8a3707c2267c3868751083636a44be89b9095211ac566830f0c5a012489440b5809e2c240078b270f1e02a4385804b00662bdc37f88e1246e037c14b8235016a0f4c79995a91aa102d60278b09001e2c9c3c7800d163202a4385804b01be0a5c011803315ee28dc47688eb00de1f9420490d902820dd2054c04f16122cf47628b3b1fb600cc57b800f164e1e3c385800d16320fcc66c84a90fca2b340548ae30616348c7568e6f03d642d440b94be81530fcc1c794372bfe07ac40b85f6809f003c593878f001a2c6451b8ccb009e02a41e983d907aa2cf407180b5132e17fc26380fd1676024c2e187110e321e5c87440fda34a31d43f28e7f1671038e0068dcf163102d60068b190822310c6a0888513923ef459c8c75167502a6208878f18862f446a0846908ce06444b582d9110a26fc4e0898d136606f405480b50bfe435c30082a5245a1c4a05ac62705b201a4263830f17464ad4448888f0f1619b42bd84e10a8902a6313878f18860c2c0cc8305142e19443738d0c809f00cc57b800d1632332c208800f07ae11a40da81bb159a18c41c8848300ae3552019c00d163228dc1be84170066013c59a81ef167a3f6c72b8b3901522e1485a8cd926360f4c584856508d2119c6ef832d188642bc0b08a568153003458c837d0066013c59a834b001e2c9c51b815f0c4e02a45848ddb065a3b64501861901f2234c3c586e9131102a60068b190066013c59a81ef167a039c20b8e5716723f6c03d931b0fca003c05490e1159a07ac82d88cf172102a603d863101c6183c2f584dc809f00cc445800d1632105c1a58a37009e26f45848c0301522cdc1e98909106a39bc05a9041102a039c08f40b58dee003c5938793001a2c6487687dd15c6484414b828f061607ac06f91d71ade2112027c033001a2c6420b8b3d1fb64bcc72b8b39102233642434033967600cc65d8b3c80672cec0068b19082e0df40078b270066029c4848b6b106a02a407e88e90fca013c3c78783016a2cd47828b36809f003458c800f164e0df459d8033009e105c0538b6b146e242441a80a901fa23a43f283df07a6310c0968b350096200c2ff870d031a0d1c0f58dd121ca22140038e26831b475c073807f1d42175c04c854f16e21642096c7e516760d2c0068a370e16047c07386b700fe31042b2895315c60dfc551411f868e0d0c697820701be50e207ec00d16320f7c1e9800f164e28dc4738bd5153e15942ba807f01ce0d1c0f58627016a1c642858b3509be13a430c8b3722ea1e6cafc40b58f1e17d459a820715c502a60068b19082e0df451b88ed00df52dc054404f801a2c6420b837d146e2c24027832d07b23d440544033801a2c6401983d900de2c22019c0330546003458c841706fa28dc054c0a71d0a24ca037c033054600341a58903001e2c9c51b83d317aa01bc59a878f0096203c14790cb0fba1b8c6854033801a0d2c481800f164e013c47683d300de2cd43c7804b00660a3c865406f80f201f441582092422411c35b8c40809f003458c8c25161100ce407807d051e56ac3ef87050ab6028c2e588ec801f00fc0068b19001e2cdc0198af706fa013c59d8e43167a01bc59f961f19f6)) (q (ReplayFast.packedGroup 6 0x112c33e4145926a21844048123258a174437c87db014a175c25d855b1256509435c828908b1050646e95c10f362a62091c8092285038649a8252819f033c22388df014a038404f812306ea08c4177823707920f445b981770039048e07080a50146111c0a082f3144a048c35d86b505de35641c88be48247027c0518447014a16d48fa82f302810386052844701c2048c2148d5902ea0f2c1e988df028a079c46d8279019e0e4473b8a25106a05842d0933082eb029422380e1024605140f0940700f605d4823416191d6436a091d02302f20c02070c12311be111c1ba80e111b6079411d875d0b81038646f844706ea0294070823b03c605841e885a11d9503862238a1501bd033e22388df01c20dd40d38e0f201e31941778e2f090e0a1c11d86f71a1e1ccc25880ce850f038409141a7888e237c0708375034e078c17783c52045069e46f844701c20dc40d38287059a20bc2c68291085e0ce46564291814a111c46f81a707a23b2c0b08177003a03240678287059a20bc2c6956d0c190a1e0708287052210be46f844706ea1d4c11b85c0852303840d3844711be0a1c68883d102ee0dd40528ecb0f6a058400e823b019e028c17b91f5144a1ad44fe4287888e237c0708371071e069c22383d102ee237c070837106ea029414382911d96058400e90c323ea0ce40648a250d6a1aec8b1872e8523111c46f80e106e21bdc19c872e850f111c46f80a50142028c0b0823b10f61bdcad88a24834f237c2d0412391be3e62070c447014a048c07083c882470294223812302f20bcc2da8a250d6a1aec0d38f39225d069e04f91bd139d05e6811829b00f2501a091c447014a048c0a2d2e102c1048e22386fd02460a2c0a281a707960f4c8eb8c73009505160528447085211d46ac4123888e02940a2853d144a048c0b0829122cd048e22388df02460dd41068b5502f248ac11b8aed169e1e142d0933882f314f48b38a248247111c052842f028a111c05280a302820bbc1438d590bd652eca26940702f2048c8de45eb814a111c051814105de3564143853d0b6a28941c8833b0bd5048e0918f388bd739dc35d8c368a7b0514223853d0bd617bc85e90228bdf0294a03807902ee371c80745eb906a111c46f8375041a430c436887b18762d3a29ec145088e237c052816103c614f41ba4161879205841e8453d814a111c2148d59028a11d61c88104828b111c46f80a50142027c0a281af034e05045129295173e4c2c1e5848703ce20d421484750a7a3a1c93d8b5915da1e548eb804b0fca31c229ec8a1114a1cba0a2c44711be0dd40a28a25255206ac8aa414591be111c1ba820d16aa20d40a28e69044e28545769579169d051646f844706ea027c00f86fb1c9a051429e87630ea617ac3968e2f07920b3403f85831da917ae46f86fb0962236a29ec0a1003e237c223837106ea027c441823b072e14f22e5c7dd00ba1f6a2e0d167125916ee8b38e068b6b237c83245af90b2165e43a8a068b1f24d470b85a08af724d436e454587122b6229ec0a5001a240c1a5888b15ae24d42958253169e2d5429e85d90af615148e0886d0e2d15ee49a844f11be42322a2c961160114f62ef862b0dda2cc4a46878323921c6c29cc7cb1a8d14ae43389608a232c9478f89088a1708bc47086f7190513de1e981eb262513b6052800c896f276404944b3a10a11ac62180b71da5128609c83ba893f1be4780911e890f0784aa1426784ce0d92239c49d000d11c63e790ca88b31f6c5b8854f1cd601fa229c57f0c1910be811940700f205dc745442983c6038470743f5a27a57fa1dace3100fd0ea635b8362873f14f429c8ab2872b3fc43f087dd20c616d47994381907a553a1bfcf25150d0d8e306839f09b61cac98d43178e0e335a187c21f03ae002c67a430d8d6e1c8c36642fb91b2148c26d867885af1e5412c424f91be0e4422391ad18ca501c1b8424781ca4d4a10ec7032b7d07be37d8c108367234c344861e83330b84087419787ce0d1c1a18399041506363fb8f9482c305dc00d4159970a23d4671412d849639fa037c1b901de045a01fc5f300670cd447f402384962e22007c8df0cde24a2006c03300462cfc0078b27007e00340378b3b025a05645848791167a3f6c913964f148224c4740882d080a3adc59c85890c621b748228c2911ba2cda0acc12d166a003c019806f16762c9c3c98023167e00fc0068b19146e144459e87f91aa607bc4758af707be28940ac8fde825b00cc0378b3b00462cfc8cb8b3d0f222c240968b3702c22bdc59e8c3f09ed05860968b370066008c59f806f1676003c5938793232e2cf43c88b09007e237c512883509ee13a43a386f90be20834aae412d80de2cec0198023167e465c59e800d16323cc40078791161228dc46e847901be0804096879f15c60c2c0b083472422039411a8d6482c30f4c89e88ed0aca3f22096c0df04021bdc68180190e62484405ac4db227901be0198023167e32ec0968b35126a003c593803f146e01bc58482650b4257b459b88d515ee189c2748a9115c61ea4103831d297e2f72037c03300462cfc65d812d166a2cf449a800f164e00fc0068b19146e0f646128b8900de1f942bc8409081624ac2408af710c231040548b3915c62b343fb80b5126504b659e803300462cfc49a803f001a2c6451b870b025a) (ReplayFast.packedGroup 6 0x1936326800c8aa7154c0064147828e00320a6c14d0019054e0a9800c8cb31964006454d8a9a003230cc6a5001917de350800c8beb19dc00645ef8cea00322f5c673001917a6338800c8aaf155c00645498a9200322acc559001915462a8800c8b9f28e400645b58bd200320d8c8cf036116b64688a0088a30e6422844e7803e139a03acc0500e9163e04f886a8b173014aa245559e5213ea29ec8df2825148e38f88ee83170e640c5451f8002319a0cec6970339145647092828a0716b48ee44f1895a1452262cc0b26d912ee1e191f489733aac67e43638c5e3152127c52306c50296052824e86f71e64787404f8716013a037c37b00dd12d63ce84b88297237c0a544af893a274a23ac7991fc5016e6c2805a88b3000454d402b80561312220c02914f510e603e95d8885f10e48c4442d8f42173a214c6f727f9109e3d28efa87ff1e941ff4401926e10021fec09f1b010f4649c91ce878b0e345d643c18dee3a4a1a7c38f2c0d0d263198c1a860323848c342f190d22f5a177c38f23dd0bae317842c852318bcb25412b8c6204aa144c6ff2b850a1e1ce850280bb0a5c02e427590ce35fa129c81526a108de2809342846324c41fe40dd8dfa0372021c0150085040646f926280a3014431a8101045e01440d3420f8cb600320f3c65f0019069e3d2925d034e55acb0e41e58cc60032061c78309d23e7c061885310aa26020d3c22f198209d45e28de2834b1df43a0418980fe412c9bc9291041505ee5868dbf161505e630384c123f904c60fc940e824713ac090c9550a26104c1ac407189d601c46d3410d81be02644e7858b0c15038654c876681ab3f1c51e408f969e2c04a898b4680e31c6c42c401582462184052800d01c224d4047807101aa163c7308121002a2c1458d814115e50056430812301c224d4047807101aa163c7308121284a00545898b0108160df4086870f0bb24704576401590c2048c0708935011e01c406a858f1cc204843dc813101c2218403880d50b1e2bc40918935124e235c46a9425011e30945c4866525620054a1a8f0105123f4c03f4131926a509416880a5001a240c445837d041e28ac58585df0dca1ddc0d385d923822b7410b8d371e9636fc2d28859154e2812090c935284a2d3c57d8b1d161a0df41074071926a01c206ac1210812023c49a80e1014a00340bc85a104ca417c46b8921147e2d3c57d8b1d0ba20df409888f102f60cc447588e907be199433394350f0e1b745688c0b12fe06d406a417b86fa2d3c4748bb90cca4b7a098c861126a05e42d088d520be174404784490fca1f74463813111820f04135939282f30484047893501c221849918179163a0294006812110c224d404780e1264605e42ef8b0d15f60cb40918b41169e28fc20483d906fa05ec8b380030312068c0d288eb014e201440188d303631ba43758a72834b302c63b947c82f704844308935011e0384991817915f62c345a783d9014a00342ef832d211e04845a78c73265505e605286ff1b2a06c48b38c5f05e228f4ae184b521a50486430812301c224d404784090242417c038810d0bb205e43b9877711922d1c5858af916360bf41be8ebe82f3218409180e1126a023c204812120be01c408685d9014a00340bc8a2b16262bc45828b0b0bbe0df437280a711a60cbc198817b11d2410c3f288030bfe230445787ad09d62b74a238f7e82f71024090905f011e24d4038812301c205ec08641798246038449a808f0812048482f8071021a029400685df02f205ee33281e50c5e02942ec89350dc21b5c80881a524f21a448b3817b2382495c1d087e503ce301497241e7928a0d220f2c5d9126a18d437086d7038e459c71b925682f355441968a11065a30947638b46821b02940068179021a4f4c0f285df034d079646786e514762ca43138bf70e49069e09288ab160d049631384e916e90436086810b15f22bcc8a692ed16ca2bc457a86e508d213a4768812519ca36fc0c883350d2626dc5334179814a0034086817589062d9a0a0c32d0e71043692585df27c2050457c8a2715e645345788ac515ea1b949e9846909d204947688ce5032204346df88f90d260cd43a58d090ba905069f0814114765514585869302c30cb439241418dca234cb11832d069e3394583412599ba22aa090c08f10c224d4070812301421a9c7d785d1232a050436b86dd02c204840e691b900f618348ec8f8f114d048643089350d4e249446a808f01c246547d781c7024204947508e371d3e172c2aa904882c3028431a8107039a46648dc87d12092155427885bc8283218404780e1126a1a9c8ca892511aa0baa047c93510c223948bc81411eaa11044908157011e058491e8f4e82c3174436b8ee50a3d05165858acf15f23d6c572408f811e05044728f5502ae1744430893522f2248409187b31182232471b84772a523b92047c14111ca3d540ab85d110c224d48bc89210646023c71b880f23ae3b920a0c93510c245e446a9589284a1b0c18d849502820fec74f4141926a2184a1295890d860c6c24a86a722f2235c05284af028238dc7788e7d0c19050618d93c526c61acc303412390c2202449a812302825624a1286a9018e4f120a0c861126a048c8bc86f910121f6c21381411eaa24848bd4123926a1be443088090fb6048c05292c50ba212bc0a295210006))) (q (q (ReplayFast.packedGroup 6 0x22d657e800720dd22ae56a8aff000e416a453c6952941228e840824e90db2c0c45a8ad8904b307458d8b25163e23f449d8b212942567c87a86910a6e21b2139c0e504e50bee81785fb104a136c17d8c0d0c1922460fc94368bdf29041c7950d286e07e41a18827297619d400e85ee911b30cc03f4883896243f243ed0b501ce4d9a43dce7911260d1a436c5b5041d18fe5658389162d0d7e6f1925d1cea1e941af457f958e325456c427389aa316a115c87d10da1a1465d888307e608ac9f480e5015218c424189cb03d63f648b1860f098215fc2c684d52a5a1edc00c8daf0e2a316458d422b91060fcc65d868510fa01f403d886d06ee11844378363045607ac19f8207111a183483c8389098215fc2c68b1b2a161c5492386e32a5908ae43e807b00fa0ddc436846110de0d8c02a888319763ee411588250c7e3cd2115c0550f5e21ec139822b2125223665d8ad510fa01ec03e837710da1184437836315961e4c441868503d60cfc103860d159e130438a89730dca491c91b8ad0910732ec342887d00f621b41bb84a9068242d40f5924708c2081ca85838915aa25cc567487d90da0ddc81784a906860d04073807f0406118243dc0550f5e09da437c8d710dd21e646f886f26dd21de47e8bc907e61922437c0df0e7a098611382608d5f153404c45ef81ce16d42f783f311621abc47e882700fe160c268929f041d21b69258b6710d71cf44e546218d3a18823bac037250a1dd2430c19b22ed214e11a8260908b06ec52b46438b6a182430686bb0afe083a1d8c8d10762190a41ec4cd1a4920be2ab820e8b0316042b043eb8ba23a845ed82970fa20fac2d990250db914fe00f8ea117b601ec2ad427181ce3b9c3cf8d5709b6134c03f8099045209c223ec1c908fa552224cc5eb0daa4964190880f271a1262137c7c90f8e213c29f426d84da09bc3d68054904f48ec04c48218e0e1c1475c481fa476037a3f0c5510fc10da61b48b8090330f9c1d4802d0562000c0a983ca902305343e78ea102a91f3e2ac87050fb51f0e3818cd48f7b2e0c0fd47ab8aa251da3c8c70502aa0f3a3c5c3a90aa24744006820f03560a223c0c55705611d36a0f90090006173c30c820e8cbb155c32e90090e991dee4238dec87531bfc43983a88ecf1c4438c86eb05661102310c4e50c410a26001922905111d8e43e95dc8ebb16242ed47538a92083a3a6c6d50b9e1d262ab87438bee083a1d4c5570fb50d362f485b513f907ee3d584d916d21d0c1a681fb07511d0e3d581fb09b2322c5b486b70c1a47dcab647419cca2d6a39cc2b1079515ee49a80a101461744436857b118e23040e687a900f20c92195c6ed06551cd60aa865a8e5f237c494896110da0f0a392c8d7126a3ebc8c083c32355050e35c81428e3b2ff46a18301000617448e988c48e2f0e44aab470f8f7e2a5a36ac5eb0da317d403f45b98a6616e481446c7838a2ff2361c79b214d0bce18d82f3118d1b062e885f70db91afe2fb86d88d5f17bc66c469987720edc09c81370f7a09f42ff890f0d32221233ccc8f0cf116ae3d486ae89cf0b24816947a88ff177c81a41498f3a254c3cd86b909ce48747828149086a10cc5fe89e7279a49a46e5847f118105263cd8f051c461ae437b83cb02923c42273d21d1e0a1e6c37b843111c2352c2738487079a053c0a48bfd2b8e01fcae085ab19d51ae637d84d30e591ace2da89de8d5f081c620830d0e691aae0aa90488d4b055400646a183de026233ec537041d19de1e794d9090d19d604f848700b5002e44d89bf0dce2f3467a800b094a3ed43a4877b1b4119ce4e489088c93083c3a6800c8c3b3bfc6d694710cb512863de84a11391147605493e08a1b24d4a12444da95a2bac3cc8b2e80e7237c039844d078621ec94e444d80e60a7e49882a48527490c0f4407380e60a941e1887b12c101ce14980730a1a1134067829f1cbe1f9428e80df01ba08049219230819b098406683728a3b08d406f40d78e061c041c8912f24ba035a039c29300e6143637b829f926a4cc2039c29311be01cc14f435d9bee2b5a14fd27b019e1f9446f88db0e12037c49691bb10ce4cc414f80dd04023294921922e85271f9446f86ff10e21f741ae82930be10d763f286ff10e21f742f688df255a459c2dd8003144a16c4ad491cb1ffe1dc415f835d06810a9646e850d125103de2ef899713362214550861d1eea03da0dbc8d30bbe13b20c8c40f02720eec1dc846708d20a9413f88d1066a06dc0c8839f0c910d2637689b725a50906376884b129d0816102834910560902102c2051e82207c64341258f060492007c00f1efa459a009ccb90025142e07d896681af1bdc06b44438f4219c4470837306de48141af81ad0dee1c0489880032a3a0d0c221851d0a16208499b467191c21c0c11a8c828cdf22642b9889c8a170e3c604850b0a3a479403f8831080a02020d0c69f034119b62f4820e8cc70a5479941b1919a06c22d6c32d0b5919861c790c685d30e3417444518f46114232fc8cf0da1172e3c08fa0817718c405d45238f3e148a0cec1b903390da618b85ca849f17ec127435f86be0da2002c7e90009197603c95808c6f18dc357401b8c6e006a00ec6370039057631b815c8ac318dc2b0455b8c6e156a2b1c6370ac50036330800c8cb71974006415582aa0032119c2330019) (ReplayFast.packedGroup 6 0x2c5c5928ac916422c1483e8fbd0bbe42fc71088f909c2116209bd3e120f2009413e857f04f60a4c5a48b151666103c20685df110a02442f988f9132e26c414f846d06120c2c52b81f3050604dc872803307790a7e4428463037617fc0498899150e13a4532874a8527106c20c8411113626fc85f80ed10fd09f65ad84111621093e010902f0d1a0fcc2da8159049e19242a6809911564bec9c38411284104e6010902f01ee15941e9822b27c2009409c8d71052609ec13e8c13164909f6233827d08d10a4e6098ad884fb06e4422427ba46a2ccc0f0c4e50d26387a09cd02f0d1a0fcc2da8159049e19242a680991156078207bc0f7255e13b4010902f0d1a0bec2b2840507e60f4c1158931244e1a2c3f28589039a1214808803120f2376445f81390812102c14f92fa82730cb41db83b920de09fc13d827d027204dc4fa853b0bfe1bcc442883b0f8903de01080f7049e0fcc145ce9518260a264368b24849f40bc34683f30b6a15443248158848f2ccc3c78b4881ef00840e68cbb01ed0736817868d080a100c26a862f06c6174c61985b52022007c47a85910ac616cc05081cd05d503de01083f31d2a03dc0f0d4df270d03de010902f0d1a0bec1f98e9507a608ac01f85b502b20a2c3248877067e39d407b86bb0a9a4e0432d80992c464d24106809f052505662da868d0c1a190c2c6924481ef16d4817868d07e60cfc145864910ee1aec2a6865b01324d24238809f248500fe9f09079004a0fdc5998b2515b22c540ce803e80432904342802102b203941a381eb048e03dc12786330952345c48090b50c1e458c2ca88d70fca202c26081df1fb21c640e38b1b16922d1457281870b96348c96e8b41106a04ac28c877082b31a1452080f7216a039c480880b102e1f947ac868b004218bcb23860f0b2a16d40ac82ad098212c46b981e103d63f64144871916362d245a28ae50b962d022b3c7d11e66173476086d8851314dc2ad82890382061c5c781a9142914dead48d5a81ef290407b44ad8e26558a0ffd36701bd03de01080f701ca07fa07bc02101ee07fa156c0df26c2338a134c00d1dfe196a0ffc6850c5e0ab42ca860f2446135465d8d1481ef008428086850c5e1654134828b055a07fc07b8cbb11223f641fb8b2516ae2d249978ad916b62bbc3f387cb0bbe4dfc75d8d99110a15bc7e042ad8bf6590207bc2691d2a1a14010862f051616540e780e70a0208ac0ff84ad00fe0d8c4808cbb0aca17743f282ad0e6e57d4a6f88bf17ee00945588d9700da2c9458187411462435c07b44ad8d1e0084342862f0b2a07f490881ff04d20a2c2568900895f0fdc99744ad83fa3a543f282c108e22d8c6ec94df260e2c945818741162a2fdc53744719cea3672145c5b50c921874303426980421a14317859501ce336476288a303fe09a42f78053051620b41b1858d0b120a442ee853509be1ec430f84f501d23a3c50a428b8516569c02d8f332332006c2e686be84d308ac3428cd9114607fc3f28ec5004218bc2ca81cf01ce1404134882d06c615942ee85b5055a1cdc5fb88a7004a2d8c5928b5716924cbc5ad8b030e8228c41c08ab10fda03de07b81f2855b229c5a4932f15b22d6c58181ff01e61e249bf84af0c3d09a600f807d03fa0a2cad3805b20c6006c05185b50aba43fc303820f09821a4445d425d826a1f7c29b85df0c8d0916225801c80431a14010415d96ae2d2458187551629008652080211eb2240440587e5216a039c03d888302ba0d1c1a181eb071e1edc709801f0e0e47646a285b512f22ac45a49627168905760108f5912021a2c4058883216a039c3f2807902be01ec115887d01be182430691d90da61aec3908f8f095a061c107815d11b60974471415d826a130483c8e95117e057404f82992ba220d4a0d86571132225c38c8b8b2c460ab43888245088223342b385710c8d09761fa90470626097413484710ed50086520802091df18ec62241f183e21c4a412cbd11e36241a01fc5df16b62d5c5a4932f0fce3b3c47c937f09860e0401f47438ee641e438f844c87ef23bc3a14021904a240445187e5197641e40108b5716921b9c9c3871311c207aca1b83470f6e39d400c88da8043209465d802107ee1d0e58f90f516410fde41280211202228c65d83f711de17bc3a187b7003222d2477c69518262f449e490f516211d0e48088a319760fdc3a190fd0c1a026445588b5a7763912455c8e1260115862c185608e87007c80f801d013e38bc02d40219202228c65d83f70fca23f42da80210e8643f4306929f0c92026432d8583152a02842ae47438e86083c00681ab1a791d0e29b84bd11b623846d793bb29be1f149e440218b6a24044518cbb07ee23f42f787b7004243f4306929f0132083c5e58fc7228e346ca4040218b6a24044518cbb07ee23f400f901f0aa63ccc97f82c1041e1aec01045538aa61d0a412c8250456240465d87e511460fdc83c888327c222ac5818b4915b2293c5998b5b265e2d5c07984c712e62af40f58b1521c2034c83d811900de06ec2838897113e20ec52b488381ca18c44e588830c1d22ae83c87e51bb2229c2da94a10d3a1a7c34888a7041e196c7c78bcb0b0618344558e95269202842ae849b117e395c94488b50be522fe7f58b109157528434e869f20c64f0405182d10aba17cc24d88ab1cae)) (q (ReplayFast.packedGroup 6 0x270e01093829383008497e49b980424bd24d9c0212661269e0109370934300849f6499580424f624c8c021279526260109336930300848a44977804236da4b9c021207925c60108a8092db008452549438042250a4b3c02116a925860108b0092bb0084591494f80422b5a4a6c02116b1252e0108b4e928f00845ae494580422cc2203c021080d20c6010883090670084419493b80422d1a414c021105124c60108aec925700845894759900a1d621fec70707f919b62da866c91871a6c91e88c29253241c64c88e8858f0b1c48349278b6a0a7c49387818f020032493c2ad053e48741e542ad8bd620341564923950a36fa20dc44711be4b5486441278eee255c85686e5254a24846d4841b014e392c09349218eee1b94a6a8957110e02441f089b9295623b247ac8f5123b0f7487848f5922e1ddc37294d5215a267c49e90ee918718bc5b793f310c923063158bf6907b250443288c11186174447947759e2643cc2ff46a986620cbc4aa452b907a304a1cfd1f300fd0b1e3489122857b17fc1cf89a92909097e92880370eea475ca29880f0642526a10ec8dd10ce099410e87a30a56037c4728e61124a0af48b386a91b66140c8ac40878c5e1e842ec88f504be475c16682c711922ff40e280868b3f167c6e288988b3f1d445028e2714b6384442e42dd80422d1c4458b5525ea2facacf8d131cae0b742cf93850336341a48dc7ff22e5245657c890f8d2a429247ec3a921551fc63138b168d4b16d42f4868517fa1a92345c5e90b6a1a2c36c46a58f4623846a187f10f861c047e386a485db1bfc42f87dd0f42176445588c505da4632451c5590fc51bae9f085978bbe1a547228c49226e1efc2cb45358f461f94125885f23450f8e2ef869522d225c21a9c6270bbe23f44308c1284bf25043d088f50bb2097a110c7a10bb214d2088cd530ff223ac0b891050f1248d433382210ca2044405b88a28443354c33391050ff21e2415982af22e22e4444c88cd119e1ba485788a30be626fc4a689a30a82438c1a98357120a3b22088c65114a6268419684211b2241d45c5822080d305c43fc82ff119e1b9c37590af114604444d589c7138219ac034828307c610840448ed88d7f108485786be91e318b402488f0921b354c3fc88eb02e248d44da8667121a294c2ff9289016e2212486c78905660c1c38c889f05ae141e2838f8a920318ec3e448fd917623ee4e48e4485ff05c417f871291eb1e84317803727e6014c5fe842d1bde23ce18d800291e31944386898f12fa2fd489448bb8c4e177c6098e45226e43141728596915717643d088c09147226c3bd8c5d1fa90a7e0a68e37053d0e5e474866511210e4e7a2890a82731c548fe82b5027101461cb839300a12246107855909c9220e19187a319850e4e3d08941064608bc1ff839316de21e43ad93cc90fb36bc5df4879838a10ec24b45358c5e14d243bc4d304651a9e9bf86a7113121b6569955915a121ae5958af51dea2c1a0b6d45302d9215e93d9277087630c2422c5b5246d20f63e5810e907715640f2482d905e196c0a98002902f3a5c82443f38b6a0fca30acc2d041d13162ef84c485c30b841bd4589a15e2fc45bf8ed90ef603e430a858890231a54748480b8092013c08c81bf01da248a3f9cfd9168a39fc5a940219f6e00823f3d32f174620e4a0d47358f8e368c3e446a79c4e2a1a2d7c8df0d4e459c1e1926e82770cb42368a75077204ec49745a78b4e16ba066c6e701991c8633885ce861f33ec57c400b92b2024400589ab137e269416d94c3061d0eb60799174861321841d682e506111c3e14783948e1317dc44446f3816e1afe83a8a168d1f1a54a51468d8dba1a2e8cc865a8d0b054c30c865a8cdf2bec26b8b0c8caf2bd43c78af88c8f066c0cc412788d6049c23446438dfe23843d2822f190516ce260933a843f19bc2d941d983b2087a30ed2f71cad17ee34a870e8bdf23fc4c845cd812647f22e5c619000516ce766889c810749ec93b81ad010516c614b8ee88b2f165c42b4589929a234a177c6f70f3e0bba2bfcb2f16a6353c5a64509800e17ca272c5cf0e6912ee58d8b4316922d148af8af8895f2c345878add26322bc2252c9a90bfd12163cf8cf888e33574596446d881a3f3a202c5b10ab5100e7e38bda87e7156441e433b801212940ca430985c22e6a11bc2371f4d0bee28485071cfd0bae382854f0fb50ab62a8800d053f20440a9886485271e8c114876a849f177c8ab42318afe2b22115c649041e1aec30441f38b6a3e4410741819bb60a2209bce95182503de2da818102ee00fe134860c80430084817868d05f600fc139813701ed056619a8912826f220c91340f7804240bc346803f04e6039417d840307e618c44e5886b02b2220c619860f22c6235c5fc84c11f1e03dc9f4952d095d03de3db80f70fb6313c41a8c9d1dae3774a3640f7914e4cba01fc02101ee04dc01f41f19fb2109c5b141e3871e21e20e6c5df11a604e60ea8440826f237c817868d080a24c491382310b1a162480890450dba1a9c35483c30976430c38491bd020a1f6430640cd8fe607c201fc0f7004240bc3468405080600fc26a862f06c6315c0e68c330c1e236473c8cbb102e0cec066823503c6370a01fccbb01ee0d2c010902f0d1a0bec2b283f307a608ac9f08139049e00fc3dc81371636) (q (ReplayFast.packedGroup 6 0x177c2f089230436298c47f8997135a46845f491710fca092c4018b550bfe0f4c47681651f19076612f81d90cde097c0ec877712b623d453c8af11a521a548528ac683b3097c2da85e9286a0764a2c8b0c83b316d42f4943504be238c3728777215a256c952918b29aa13dc0a8824b1cf60c6c584899f0be60f744d188ed02de05940b58ddf158a2bd4274804f0e8a1d2c0ec81d7077913dea1a8a7915e22b1c9cf862b09ee18bc9198609036a034c83d44f7960e19fc96184e91ff6241432f8a6a863718bc2ca425f84be2c2c18d8b491682093c594862f0d2a0e3475a8a3b120e25ac41a93092a4638dc4a08f2f1fc2475c01b431b84be2c2c5a48b410b6a17a47f98f37161221d44fb84f70cd60c6c5a248c78c5e062a335c5e90b6a001469c8b430d2219b42ac85511c92476227bc40917064cb218dc38d063650bc47488eb0aca0f74335425f96e613dc5a8838d1d6a231c12f9207273202744378b5c84bf28fc1c689b5016622ec5a6859716962cac12f8c0a918f0e3475a85b5118e481c9cc809d16bb01f41b148c7947e0e34059891716962e145a68d530ff223ac1e98bd5262615d4a4344f796ea1ddc4ad86e5071a02cc5ab8b5d118e2d6c3fc888109ee23aa463c38d1d6a25047978d291c6e2b6431587cb17ee2e6c43c88c6973734a456c894111160c8c1908aef23ae00dc5808b3296bb0e340598b57254a2e145ad8d530ff24efc5ae4b858b6a17a43a49453071a3ad471b942f0b6a17ac2a886491e2e0d125bacb730eee256c47a90ad0dca4a940a8824b0fca53548c59005071a16d42f494350e922e0c18d8f5714962c244cf83dd11da05bc0b5811701d203b41b693e716ea51dc2a8809c8637092c2da85e90e920e345b6942f0636154400186190cd92e0e204945312161a444174b75841a43446df81cf12a92dce1c68a79161a2c54372877701662c3c8c594d51e5e0e341a5845d1d6a38dc6948ac70c5614ac2da85e90e92514ca1785510b2219242609601068912664a0824b07320c8c322849921d62da25b6cf2f12820e3443c8b698fca092c463c865118d05463bb86e5254a05425aecbd511d5223610181f923ae22325acc8f5163505e66a987f90cca05e24b5c9b516b20f646128b890822119c23486690cce1804328896a96b32d6447a8b1b03162d125accb1d03162d325aac39910420d0404e85512a592d3e53c8b0d14562c54585888b024d2d1e5ad8a4f160626f458a4b3fa5122cc22d1c6670cd217fc4fa93f4831f168c0c7816b0ca12cf6b13834c967705a480c821e87d30fa47194b39931a23da3a6c0df207d19762f586f91026154432e874c8d3f536458c43938d2219f2170c42521dd05a6315830700920b840b488ed02d605bc027410f95aa35c42ef86950f96243c624810e85c341f40248b35072619443bd889b12123eec17043938d3e0e4a087c7bf021d2cde56a890f15fd0c1e400830711d60acc7564aa59b522a9259ac7ff0b8623a42ba84748d671bdc3594b31a46a246c557450b8c56253a1abc2171462234c420850b06ad2c9e3778a8a8c47252c3be936b143503f63be81a11fe603f2253ce39019d02362ef808d0d2e03ec6b686230c4e129a591ca9f112d2c6634287490005206e1d182d11036043c6484b138c5e1ef2584c69f1ddd03be10d8e0106ae03bc549492591be43045c78c64808b17ac26d8551008a1642061c6270185097e4a0825e8187068406142a591ba0a9489589248aab15548ff83c28a73177c29c4b0189d22722521cb4b14862bf4596816315d12ae627685df002a2ae257bc7cd18250e7e415839e95db189c58347c58dda23a43e2863919cd2b8e58e824f162d16de571834b0b6d2b8e58b8adf15e62c7c3c18d8e939322e402482151f2e1d1a238c9c907da1a542384ad7956a251a566cb0d0f062c1a55ccbff12cd2ad64a58ab3849e2512555cb0d049e2c1a3ddc6ed0f7624a254ec99118252a6e2bc89328cfb23a43e286650cf916de58b85b7163d27264e48dea8b6f1e0c37694d50b6d2a66596915b15a52a468cc86d8951f252c4a289c72392259a542c78513931e0c570473992821b04a29849686a70d4c323cb7722e617fa2abc3ed1585079614f81e50aae1ce22dbcbfb19ce191c4a440018002287a1dad5ab076900de31785d924664fcc01b91230392014c31b85b71c6e39cc4e44a838146218c70a4a8188620f2253fc6ff0b6a17a434287491a9a000c15894a711b529ee2f489269393250431791230bb248cc9f980371d0607244328053052252e21aec9c91c8e2212010c02106b929e6010958294ef00847b2408f8042023a067c021019d29d60109572815f0084057464180421902538c021291929be010939694db008484540ff804203fa534c0212891298601091e894b300847044a55804237ea528c0211cb910ae010842a949700849a2436780420d9a0c1c02103051f3601087cc948b00849bb4a41804241ca51cc021229928de0108c3a878f00841e34a2d80424c72512c02118d9286e01092c8942f00849994a11804234c2507c0212621280e01093049403008463849f1804254524f5c0212ac9279e0108df88d5b008435649e580424ffa4edc0212b892756010955e93a700848f344a38042128a3ebc0210fad272e01093dc8b3b00842ce49c780424d624e2c021278d) (ReplayFast.packedGroup 6 0x28ac031807b1d2a0a1401186f91012327c96c8add058e2c1c9d08f7f0e76233c468832f0662511c42a80b709c50186142807b00c22c3464a8b1c80c30184142802319c2018c28881d9882207645c48c251fea2fec1708ff30c0215e4ab84511850a28ac06d8b0f15ba1f143c287f70fea4b443ba40638046081428840618046202437c87b911160a1438592d91fea144405b8c6110ea27ec2cc83bb1712018403188068b33202437c92d915551446142807b15c50a1603d8023050a14445a88a4f162a2c945ad877d184a26f458189a117123e6c37c8b5b0ffe1f945278b51069a02a44998b3327c2057c7b684e9083e225470c4511850a01ec2cc8a11050a01ec2cc8e950a22008c3858c031622291c0b24599804601ec14289430b6a22cc348834d0bd202a4336865b2a3e151e8cc86dc8a1f103c8b24285911601ec01185b5069a17a4a1a93e1050a2d445998ad905121e0c2748ce115de012488c850f1392166c2cc8f9e850b01ec2da85e9286a008c1a6888b050a338464f8e95260e37745fd80db09ef2bf4a2b8ad2850b4f8403d802500461c2c1638285161a2c74a1d8ae729de2e240ec8b5f15350a169f08025050a3fcc1dd8adf15922c5c79b8b0909d222e21ddc41102c90a169f08b0515ba2b1c5838dcf18c20124274817b9e6e064a03dc07b128e05ec142839f9296589c4a6428580f6008c0bd894b040a34a41a88945129e11fc4b0417b80f6252c142894d128e008c1a68c03132a1084547407b804605ec58a807b073e0eec5a88b5b149e366c57784211606124e19685df06ad10861c68eb503b633321ddcb5116b64dcc5ab874111d223acac88e8d0dda0eac31d88d2873f05ec011845515de293c5a8839f160608140b18b32873f0d44011407b82f6008c142807b069a238c1dd938680f70a140bd8023069a061c9c3807b199905ee0bd839f0842124c26bc4d70491124e210839f00460e3475a8ccd116a076e26d807d0df2204c20f8c8f06c501ee2f5807b03b51086011817b073e1084471834d07761a8c9dd857f16fe21ac57d91c915f910861cf817b0842008a0edc6f903b61544249904128ed124e05085f7152a079a210c34d015216d42f481870a3a33342b284db0c1a1adc012841f0fca23a447583db17a9107e5f38f10873f0a14011835111c6391441a839f00f60fec07386871a5e037c30693790e46236a1cfc941083e136c1cf872926f217f49bd441f90562504647841f0d6e183430591d70d8a3f8220fc82b191e236a1a8c941071a3cbc75a882b199a136c3418c8f19de18342c886b70132151c3999453067e124c24881c511e50a16011835111c625042f483bb030e20ac1de8cef04021bf426d8ea917c6496419082cf050a107c2e880030c32463a20fc9411fc21c2436b43bd8b6a17a40c383bd1056054430686b7083d054626d84d30e52054220fc5e90b6a1ccc3068c970132175c2a68ff8830f17a42da81c907f6039c0c3860d1a5e21da1dec82b1e221ae437e86b7139e18343918be287771be41d8c5b511b50d4601182fd9e5e0e342da8eb50bd220ac66684db19de1644357860c81eb03d457542c7950a2cac3cc8ae68493289c4da8afe80f30e3403c83fb0fa654bc8b741db80fa1be4820855123a1066654c8ae882f7008c5868f3702f6589c5558205162105ee0bd8b0d08ba16d41a685e9160e2bb4a1a84e903422b1c0ed8b11107e300c1a881990e8d076e586888b08aa272456e417b961a1e143be8add08aa2c420a8c09926f100ce41f8d7a804700cc011894b1256251c4ae8991180625345e88d41153a1a4441a89c7022f16d42f4866d0ab2154412a91d9101e224c78a8098804705445a4803316a21ddc37292a5162a2c941ec8cff00464ad461293bf0cca293c0bd8117154e177c5fb8669140a234c47c80710bfe05ae19a88ae822f2c545928b890fca4ad45ad8b510dca4a949df8665149e16d449994350e92057c053816f02d63db41448ad90812047408b82fd008e03a40ed8b3309d201246358aef041a305a0edd4350636176431783630e0e53148089029114a272a0bdcb510eee1b94312862b15b2120c072946d0c1e16cc9cd4151806605445a08b1b161628ec97b8165980630940ec8b8917f618042bc8aa282a300cc0a88a3f161a2c74a1d8c2503b2245c5c48c13100624ca0a8c0330eee1b94a6a918b254a256c856817b11ea16d40a887ef1612226c44389ab07ba23b4332816f02ca05aca1a81d9159218ac08b80ed03b6234430b8f8d077a075c63541db8dca234c47c81db12aa0eec39f89050c35076620880a682f700cc3bb86e529aa462c952895b215a2c145a78dcf0eea17cc44385b513ae0f84476866502de3db40b59435158e18ac08e804f049a092438a954d02f500ce0ec894b1256251c49d86e500664f544b0403383b224ec4a586e5128e24ac0198ab50bbe1a546098e450c5e234c4e38a5503160ec44a08665006d00ce0ec893b12961ddc4a386e529aa24ac7f98b090be625b41638a55129a369c31188d311f200ca163c5e912961ddc4a08b85138e0b1c547425f865a18ac07988d30bc617845dc909d1ffa107c10d851312aa1cfc6e9884b0b4d076612f81d916822d245858af90842300c5a294571a522b3a0ecc25f03b22d445278b1516061b943bb832d1512234c57792a50bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3121d2c02300c60cac5b1825f08ba0d247cd84ed123618bc01d895b074a18ac1dd8035136636bc99e818507ba1994386831b039e1794469832d07562bf43e58734877718bc46b8c5702f2027457c849315c90e965678ac50dca05e41968c068693018c5b1802309da246c4ad8b0d161645fc3728d5311d619a403d425f8076018c5b1895b0046240c5a28b4d16222bfc56a86e504bd0cae49c838d087a003c174935f09210a8634185d30c5e0d8c73b86d684ff08345288a3684831be446f952f0be21ed4af141d9865a2c9a0d1d52f2626453c3da82010d7202620c8cc8f1945063626c80e50c663ddc30780df191e3bc469741578cf631e4056c0e519924d5a031c02300c6252c0568157126206340c8820513e225144a5801512ce0cac41a884d109613b42ef894b14e2237c4a789450c5a1e1400a89670dda1d144e28ce5041a084434880e908b20dd424d83c309f617442de85810ac215ea0c8c063031a253c4a5815712621e14056895d004600544b3892b111613b40c889450c5a0904538819d1391064649d894f129624c43c2893512ba00544b386ed12da222c27689030bb2177c315825f2a662584199833511be0674968895518d6187c70f862f041a03a43488375089e05fa0c6c0631296055c056802303b227c20abc0631296008c00a89670dda24ac276827f20ba258206dc8df074902b603180231256252c8c98961065a2ae2031c023015a018c06d82a1159a0b1c13f93070f062b2c58b946315e9036e031877301b60a8416382070801018e0568023002a222c276890307760a849f0802500c609fc9838481092e1bb40ab81a3048230941ec8349031a199c3348191155d125e57e8b1f19e22b4a240cb0f0dda0a12031c3bb05424f840128023002a02b406d870b111613b424b806316962b9c5688b2b29de063402486670cd2194438689ed13ae369471484cb0b8e1a4c7c14063a7c200942718c2507b22e24333866900c60644240406395d22b4c5968aa30092018a271d3e1163e2b7c58b8ac925a213a45fb87cb1171125e9f08b0d158e2c1c56e82df89d22fdc16f448196ee0d24208cbf711090eee05680db0046005408582a107761044521843f004613b451f8b0d163a2beca35818d184a0f6419680a708d2199c7c38f66887f042c01184ed0dda0a1421f948b0bbe13a45fb8cdd1da20494672871b0d2e0cd4533443f96ca1fc41968c250cca301ca1a4411840e1ea4200c39d185e2f7480e8c2b1b050eee05480da874b0e449f484a901ca080453087eb01be0c1630684d3225d02b606d8455015a0ad610282c6815b036c22a845d004613b415a8b0d15ce02b4568919315f60cb41028b2b0c5a012488384c501e61f2c20e8693191902b649b839b03963d540568497285e459c2868f5d0b0a1204454872c856b036c22a8023002a222c27689031a52464c15093e114861bb4142802502ae090415a825f074a2b6a16fc7cb13910ad65618a8915890a8610280da82cb2bf4ae98ae881b7008c00a824b01b60594150877722c10a8600a824b250d059606d8023002a092c8b080db02ca0ad416f83a100460054150946f016645aa16fc2b502ca008c00a80db1b5e092c44584ed06960b7c18293e111d62e246dd8ac915be2c5c75783a58f962c02182d3e1002a222c2768903161e2b74563867f160e4b4429c42df8e4a24d42ec862f1e0235ac80842b58046005406d81d902ca36bc12584ed0bbe234c150832d27850a861258b0b161e2fa467f81eb05410766072872527d212a4164926682cb008c00a824b1b5e036c0b2888b09da240c4ad81d904fe0a145c481a383462bca142caf1160e177c092427f8b5e24d439741d9926a17648e091671ad6448a0d1c25f15910596318873d1ad6260a06dc023002a036c5a58b41161a13b48c9875515f505863158ac682af2bd412f8aca828b09fc3e440db88ba008c00a8daf049613b48c980db240e23a433286670cd2256c475807b07b61c344cd815723f634a40a291fd17d2130430382df2342588a0abc3a5074e234c37785e70c761f245a18ae9005e2fa206dc02301b610049cc40db86460e640119193126e117400a8daf049613b447486650cce19a44ad88eb07a6582424881a3081210fc0ab859300f6031c8b386d702c20b7a03dcb0b00c34a94529402380f601844a589470fae01844a3807b132224ac01180db134e327c4e38ddc81b7222c4a3894b19c224c43c28bfb1fe6310c4b380170df24b644a28a710a3a2c2405488b9129d018603d8023050a018406d8b51149e2c545928b5b07b226f4612891b160619a47cd846d015217fc56c850f1182221206dc061050a036c51f8b0d136a2d3206dc061050a01ec011870b01b605942088c03148e0eea0b2ca2b16221df4601891b047e10643ba40db960a28bc4da8b2080c30a1403d802300c22d4458a80db16063a5419693a115de327c76e8b5681b72c941ec8a4f11161c2c6708aef0f0a30943338669171202a41028ad9166601242878063154619441a482411135018e18282b504b10186142807b00c23a540318b0d163a2bec19683d9147e036c5a588ed11d60634333869881b7222c3dc86f280c701ec0308e95050a008c03180db03b21c2c37c8809193e4b640b28a271466273451140db80c6018457884e301b631fa271c06115e2) (ReplayFast.packedGroup 6 0x24c40c88a5112ce369c51b8bff066a17520c8c8df002e06420c7c62f12c2252c3be896d12761b9447c88d3066a00ac498874b071e21bc4aa8f0106c611b41e98d8a8057252c49d86e50efa25b418580ef0c3e286c635871b01d22a4c106888506ea1024796908500561732077c4eb12aa1754a0540d18c5e0e3c130886f0cc23c041b1408f929e18ac27685df1296023c4b080f301a1023e4a5867b1c7209fa036c063006a25344a5877d1256008c276806d0bbe03bc4a28ce501d2023c65080a913e1023e27685df1296023c51288df0722303a077c63500c6008c01a894b125601b40c6848301de4fa425481eb131228b426084e681df120c4d3406d929a25b4276806d018a25140ec896081a30cb40d940c583960e6c49c843d05d2334a036c03b135e115a01ac063004613b401a80c50d46034403688bf12364f84983802501de3e6c0df8241184a2e241ec8999031e11b45628b871be2369c5fb86f108b109060ec8af2837f2b2c58b8cf115e903be5828ac7160e18a4578406d81a2018c01a80c50d4601b401184ed19421ed402b948b01de177c508843f19ca51bc074812b1af903be01a80c501a2522c5868a2b15e2058c56e40d180c600d406286a300da1c2c01184ed11be02a4068891b27c200940778f9b050a090433481bf0e1a2c745688b2b12f22b9c4cd81f500920744695424180c600d4062806d004623a4476945f0fca0f4c12041bf9f364f8401284ed0cd217fc328870d131e25f40df8b8907b2063c23682a10a1e1042150cacb15863b8480d896922b906fe9f08ac9162e2b7c02487cb037e44a2142c2071a3205942ce86a081df2c1c5638b0d11be508427486f90be208040b287b515ba193c39840d180da02a401188df00c600d406286a309da2d345888b2115aa2cbc1ec8b890c5a143c3f284e917ee272457582071a32059435040c580da018c01a802309da2c4c26c862f018a0a144fe860f191e039c82080ef01a212ba077c4d913fa323c3f28b8901de2c72142c66523ae3c24a2f40ef8c5e13644fe860f0bba323c07387e5208223a45c48b1f0cd228bc41b86ed1889034601188df00c600d40368b13018a13640c6850109da2c345158b0515ba398c5d38b0f1946323c0b087e517ee5792062c06d09b2018c01a8b111642309433289fd17121f94647406d80c600d401184ed16c6256c99286650cce19a4062806d279e034445f87f911d628e41428f9b04be4ad419686510e1a2c7407786e51c790a1601184ed161a1b9414240d18c620394a1a860f0e7a13048a087f923fa2842036c0c5004613b4031803516c64c9433486670cca256c07580d105423e6c2ff832b04be13b49f0806d16360f642878bf708da2212036c7f9172e01b46c342a196c6256c5868b0b160a2b1c583917f0dca2e5c4408b9911d64a940f583d30bfe50dc1a3888515ba034c0dc804e81a3018c01184ed168a2d3458880d10dca0ccc76840eb8c62039425494350c1e262425884dc818b008c2768063006a2d8c99286690cce19944ad85010c5e0c6c0e780c5279e0a8445f80eb1f364ad43868b1d15e61794a8942a1a79e1404992866501ca34d43079141098203ac3fc92b514190316031803516c64c94332831b039e140401184ed0cd2199c4ad88df018a03440758f9b0ca2059412f82a106572d0495a8b1c854327b431587cb17ee2a4c2e2889d1faa408212fcac9256a2b3a0b2c38f04c103ae5b1895b161a2c2c582917f0dca2e5c44092a52bca1102068c4ed264a19a43338b6312b6240c5a28b4d16222c8437292a507b233fc55385ff0e1a28142f28f5711a62fdc19a8071115d031618d801f27d212a4a1a8d3504e603441c88cdf03be0f4c419814b21b24cf203cc18d127231e403c8ccd00fa0a8201ac0c500c6008c27680eb02ca04cc12f891b06563e6c9f08025006a2b4457d84c5065a1f2c07986931ffa3bac442866912dd00d609986a301d64f840128f9b09da246c018832d0dde0d241d580351b361ed46be815f07f61a1c07385ff0ca258c469780ef0d7202e445743ab8bbe2ffc3e04349964e2b2a018c4ed00620eac01a8d9b11ae1ed424f432b804604cc2768b0d15e22b1c5838285273e233493e425f826613b45888aff04be0cb46cd85df2859059601180c50656018c58980eb007613b412f891b095e3e6c1a485df0c561f2c0b2802515f62d2c1968e1d0dea3e141ee8a7282cb0eac0b28d0121490eae5138afd274a20dc70e8ccf0dda3a341ee88ee869321b4562432b89b200d478488d723ae27f212fcb4d16222bfc56a95d315d503ae49c838d087a31e4054807905d23334248807d09b61a0c1e982a111d61f9433c841e818b008c031832b16c61174276895b018a03ac48d83491f3604cc12f8b4115a22bec59587f91aa60cb431688eb0cd21944386898f149a25f447b8e27225201243b38a5b21bd097e01180c50266018c19580eb16c611741a48f9b09da246c4ad825f27c20eac57c847f16510eae3fc8d53172e01b433483a59b0e17fa12fcacf02822b12099c63101ca0e6c0e581330906015a075c4ed168a2d34588814115fd03160318b6312b6008c195845d09da140401d825f12360d247cd83a516822b4457d87f91aa60cb447586650cd20f4c18d85ff0e1a073c4eb85e51bce234c0f586e913b20d1c4fa80eb01a6)) (q (ReplayFast.packedGroup 6 0x214065828b049606fc0f886531bb2008c27684270a022c140b08add2bca177c9bf428b851606fc01188710dfe021406581f7279e4c94332831b06aa23ac1e9921119be07f43ee87e30b0620ca1aac7e522fe239c3fc87dd23aa2bfc13c832d076d0a2e01181bf10e201cc47583d304074ab443886ff11ba17c42548d1d020a13d429e41bf810a032c10181bf0516120c7ec93cf267a0f4c6dd95191a090a2e4d0933d1bba4d9445f41bf8196080c74a8085037e0a2c2418fd9279e35c43fc8dd911d6304c51c8b15137a2c92145c0cb04060a2a0dfc0230406021406585b507e606fc9e793250cca345c1d088bf05121fe46ed88eb0d220f4c107865b24220d0c2a895ad019106fe01183f3040602140658483264a0a243328ddd106a1e940df831a8693184447542f1871e190a101c0850196080c178832b87ee2682178c023010a032c0d38fd9264a1994101831b046a1c0c31789430e6e1ee417888eb07a612a4118862b064a0cac6748a4909ea145c28d89f30c1d0cae47088351a9a225c8848faa85e3008c10187b9010a032c9928665063608d438188e10e6e1f9417882f5004a0644192c59716b50bd67ab87f918090bc61c8836f2a360dca0d3c38f0f4a0d7c6f18a1d24ee08bc3218081210e56840d681a714c214846f94203810a032c01185b504064c94332923704964cf44d08dbb0c5e181c26087f317461872101c38f06be2874321834304062984134c0f7080d099e3ce80228197008c47280ca83ef1e9446e86ff10e21f0c2f840cb80461e74065803b04d207dc3f280850046026c7ec8dd90596095459b40cb804602140fb88290196099a13fc38d0e42397a134c1f70fca021422e80230f3a026c2da8a7510523f6437f83f311d248dc332803b11b6315c6ec88eb0c5e0c6c1b191d902e2181c0e7828d03fa0a8c06984c103d22a7c1068269049a2c545778ad916060cb474e424d9fb223ac6ec88e900d23644161907d158a2b6c57c889f1f7a0bfc38c86e9049a116408c406996222bc4585910500d109a60b092c11b22409c84e4249866a3b3a0fbc24904d20214011879d049607dc13f8811059509fe470838d0542037c46d8df51b1907de12480230f3a092c13480850b6a09fc31785e91e020c6c303836303ee130499793550fe61f9c27b41f787321e9411481f684ff0924011879d049609a41c682a111d2199418d4255936a0b12124c25504fe09a404280230f3a00061658b37058a09244da80011db10b2e5278b1516922d6c56c8b030bbe354c48d862b01e60cb4852861f0cd23ff41aa8f9b12a10b16563890f15e10b0e56a945715fd095601186ff0f3a16d41f988db058218bc12a85e90b2a0a340fe87dd0ec207a2160c5b50dfe01f42f5878a84ff09a413341af871a23841d49453078a2864a3a8b8f046a000c2e78041035e20ea133c0230dfe0ffc029838d010a1e74317827f05420c6c9ab91d70d06026430283f9262a13cc29686c90d96099a150c8e110a509fe317879d071a19c418d935701321814279853084d3021401180cb007506468bf87f9136a2d22065c39b02da13d44708dbd135e1e742af93e907a60fe404a85152679021601187a10bb206444338935010a22ac46491670195070e37b955a8147028c04f8636833b08cc1344191833a023c011879d032209fc0e189730542014c1d0822109aa133c41842a183fe0b2c1668d0483ff475c139807e8387008c047819d032209fc3ce824b0bb21e840d58053074208843bf83c109aa070c462875f11b617f46fa81fe83870a842ec87a10c5e3dcc3ce91d7058209520d5c5d90f420b0c4628bfd035635ac18d81fd188d06ae0e1862f23ae09cc36c807f035637d463e42c381ca1e8485b91d724ce0b06192831b11ae32fa142c5d90f4218bc2da85e91e020c6ca1a860706c607f41d0868b09aa484489c8619058a403213fc27f050a0bb2150c2c505864842142c85f0dfe17643d0862f1ee6203471b8f0111ae2d84178855b24a509fe31785b51e0238dc1764191804617643d0862f1ee61e74047819d0382064441a824123ae080c18f88c5058247dc73a8d9d013109062ec87a10c5e3dcc3ce831b0e0608a414987c311ae315c30382550a323eb20c8c24b1bba06420ecc5d90f4218bc24185b50bd21a2c3048f010636186473a888d06c608a45fe81e9063e0b0417a41c18bb21e843178f7310be06fc18d809923ae42dc8fb8d62837f1bfc3ce82290f8607e446b8c5703d20a3412a419d811e00ac0114191a64e2c52015c05111c217643d0862f0056014c110877f085a063c8eb85f90c0a42dc8fb88db0eb623120c7c62f11c217643d0831b0e0608d4ada9109182a1b648958a1481e318bc2ec912320221b840e0863680a308bc1c7844280571e743d080510055023e01180879282018a036cb6f0d8e53a2031c08701361a6a01ac867145100ae07283910ce229f2011c0351296023c538894500da253c315802309da177c031894d0efa063c4ae8ce501da03c4079896113822fdc46f8191248200aa0c8c8df129e0a140c8864f126100ae4b0894b0efa24ec015874a831f252c53889450c5613b42ef818f1b9a25820c7c4ed0bbe367c63c408f806a01b401180631256253c047895d0c5633c4276819d0c5e258446f84ed129625343be8bf70bbe25b40c787bd09b2) (ReplayFast.packedGroup 6 0x1a412588e90cd2199c6ec88eb1b7602f45c483db162e2c6c56f870d22e239fc0f684c30bca092447f40bd80d204dc125808505ce23ac6dd83d31bb2000427688e90cce19a45828b0716162b7404183df1cfe07ac0f6870d0986179447f8ecf017a0304682915b158d05860118001126a08720a2c38d087a19ec2c78e2c826f0004472802281c318ec0a2407b85ce092c6ec93d115b62b1457a8af9098658b43e581ed10150006034824b010a038483c933d11d205c46ec8001134236ec32988391a261ab46bd88970c722a7a000c08501c201a499e83d3004601ec2af800111c20e340c8826110ae453a000c0e1000101ee0708069010a41e499e845d00f60f6c1258dd907a623a40118bd50aca15d4997809d032206fcafa81e927a103860708069049602140b0813701c2222c034824b010a008c39b88e90cd237644758dbb04ee2e241ed8b1706a62c9213bcb15160a17ec1ef8646826f0384034824b010a23ac6dd8185026e37640c09422826f04dc1ec815c849b16d49f085e92869058609b8b8902bb2c5c3c78b1a81c3021407082e7049a117444580690496008c39b88e90cd2199c6ec807b11d60f4c1ed81910bfe057417088fb02c1093644580e1037f021417380690496376422e802311d623a403d83d302e20f6c0c8855f037e2d245ab8b031f123a248b894c10aea07b46f241bf80d2092c47480230e6e05840c08f0c83232384254816c812f306404b40e180d2092c47583d30abe03820c0c6e705fd05860b08afc82db0b9c1c69313229e07ac069816d22e22ca45728c4b159d05b65968ad318962ba203dc24b1bb206144758171161e2c2c37393bf00f50386042805500d2008c1cc87a30646220c9658277041a07ac0708b49166648045ab40e180d2021407081371b22195a09bcb070f1e2c2a070c0831b222bf48b88af881072c3c8b88b0a80d3020c011887111ba04dc37f808500d21edc3b480e124a62eca034c085026e41e4011816d0106060414c8871120601a499286670cd21bfc3dc87370486078c0c893cf06aa2e247cd8af3065a167a0c8c085026e41e4011816d0106060414c8069264a199c3348737160a45fc5768b0b1e62177c55385ff26fe26744ee8af1130e39640468ed0830321c499286ff168a194c0398354810704dc0b68083049a2c52041c085026e01a401190790f721cdc0b58299136a020c1458adc8107008c09b80850e6e1ee4034816d02d6090c041827882d722ec597413782da005403487b9010a04dc5278b15164a2d245998c2507b22e242ef8627100a23e40b586e9098613847c18639095505ae33486670bfe05ac2d1413782da0054042806911161ee40118737030206fc0c88136837f0b841f188e88323199407586ea830322ec583416d8046484c042816d20f201a43dc8181037e0a640c888eb07a60a742af82ca853b021483c8299032223ac1e9855f04a90a664f08dd8851728ac4868b0a830305b4042828b0f6e008c22e80690f721cdc470838d0ce24d5c06980e527c20094192891b032223a4475866907a60d040f5820b0546294c4da81808517008c909802303e6090c0b680690f7206fc13c8b490596354c39e8665286909e626b80230e6e28ac585811115e107ce04d88e10eca10bc04e887300fa152c3ef8fff05324fa40b241bf80461cdc5ad81bf162105b60f9880d24b238dc073914f02d907ce0f9816d810a008c0b680151116117403487b91a524f8412f8b1516662bbc5818ad90bbe0cb472d80f30f960124349915b1ffa208a12fc0230e6e165a0f9c02302da06be1c68eb510be25046948f2f05424da47f09357053201fc04c854f0fbd06065998aef18962b62034c0850046060403493250cca06bc27689430b6a48dc1198ddb0d2207cc417865b0c621d742a341af8302021403493250cca06bc011424d964a2d6c95a8b48835f16d491b81ae84672d1c59241af875213b44a185b50582176ca1a82891bb61a443464069846613b40c0808520f206bc3f288eb07a623a46ec845d004616d42af923700d20f6c5ea824d16b62ccc5778b3515b109360c0808520f206bc3f288e908ba08cc47583d30abe008c2da92371bb201a41ed8bd50aea15940b88a9f27c21edc33286ff0f721cdc0df8897106a10ac4b8860d0ab23f1c06980990ed6073c106824c80d313b4042907900d22c52119c1af0136008a0f4c32d0b1106fe0b08afe835f008c06584ed0302021483c81bf035e20d4a0d8e0b1aa61fe47ea8d7b1bb223ac2b88bd4837f008c160809c828f1f3c3ed85510fba051c03f89cb051a03241a341478f9e051c9f88232830306fc011885f09da16d491b85e9022e50d43488180837f0214011885f0b6a05b40d7880d1c6e203c92c80e70bea1d24306894123b20724ae8801f0532349c14e41af8dfe0b043ee87cf19be4de40738abf013105b642f809b176d058619686be81970e340d783a902d90216011879d02c20a2c04280cb037e3f649e7933d07a636ec5109170837f0584145824b004606fc46e84ed010a032c3d284830c5e4c9499e86530cca36ec2ca8703045207e43e181e9106a09e43568bd90c7618e42c541618516021499e83d309520214065828b049606fc0f886531bb213b4474866700464cf40b88dbb084e05845c483db04be2b7c32386510c561f2c2ef801282c3))) (q (q (ReplayFast.packedGroup 6 0x2c1c56e939f22b503560ee81c9017a037401180010dee021412a80d520822054073823883bb072447583d3017a13b447486670cd203740a386530002021401182ef0e8602a409f802503ba36ec0098b8907be2b745638651209e1f2c2ef8cb8802723a43338669160a2b7c5648f9b0bbe1f2c32880130bfd077605488dd0dee21c465192ad0be2080411a8d2f020a338c2fe8cc506e907260a38023017a237427680dd00021bdc04287e500e63b9c06a93a503924dd49da840b065a0f6461280a71ea20edc1dc8abd18a618f429489b711a617fc4d481dc828f008c00080bd10ce1e6c37b8935054902f606e8147017a0874195423385de3b9c6ab8ca113aa163402a807f04e20b345e7421d80021ee411988e90cca23ac1e9821d04f30394697874c843b021406e87b9046602f4011800104aa194c0a3825f004a08744da932684bf1fc45c48aec84ab1e7c1038fbf1af908ce05e814701ba08cc12a80bd0002008c3f28ee7028e0374054802504be239c15b945d0946527406e89b5160a2b74944830b203209de05b8b3084bf021405e800100461f94773844d04aa02a4012834b028e037439b88ed0af219a4192821d046220044da870d15de2ccc59289a300920c2c2368ede84ab02f40008023028e0374312813f198e0e44119ce95182608ca05ec0dd0002008c3cd81c312a601fc07380bd047323ac1e98d2f01be397c08f40bd804600044a9879b038601fc073815f028e222c06e87e51e0a080406f8e5f1d2a06fc933811f0512097c01280bd07a639143fb84a10c8d06fe3128f00828f09540a382390b6a037400080850046517c4d0865311d619941e981711b7606fc41c92391bba1e4c25488971af6009454f4255804600042da8239028e037404287e51dce517c33281bf11ce4dd49b98825247250d4a27802516121a7412a87e902d22ba212ac1c916a62c8457587f704fa0e120dfc625130604fa0a3c2390b6a03740008023246e3a5411981470fca410407385f50c1a1cac86e4147804616d4000923701ba1bdc0428ee705820ea40df84d31212376c27c88350d221f74733876b0e5248440a382bf13a6196a11cc5b500460004042879b038601a44a9807f01ce17d430684d3033a08046978c2b1e09037601188e501b9074e5838add060e4d6a046c001004604fc0128737158e2b4c56283db0bbe0cb438686f51da23e141d9808d14e503865978aeb15aa2e8457f40dd83a61f940008151004604fc04280e10852009406e88e911d619a433383d304720874124825504f60f6c13c42398dee15f498941d3804623940e94145927205120e9c08501c20004011842902a204fc11c88eb07a6037447486670cd2074c0128277229e087412483db102209ec13cc65115b22c0c5058b9484ef054421480d301ce09e426d8ccd04ed09e637b8c8f13be09de4088aef1666321456c4249966e2d6a0e9c23900020544011813f010a0384214802501ba117437b87370f72484c0c388e911d61994334866707a6074c8a7821d064a0f6c12a870d0f0e2bbc5998ad9160625f44c98049065a23dc8944239804623940008151004604fc04280e10852009406e845d0dee1cdc11c81c926e64dd44da8b2f16a62bac56a87f7123a23c211cc18709b608e48eb86051aed08e626d925909821ee40a881d3229e4de4192825503d62bbc5998ad908ea225475641d389b6496426980e70c06026403f8201298a0d04246848b1f85061e677872d0e66323c78491d70c1a181c04c8c97067a0cfc2a781d282a30e6c3188cc681bb02140708001004610a422684ed0b6a17a40c39435027e009406e87e5208223a4475817102a20b542c6824882a3038427680850002008c214844d01ba1f9447488eb02e20f4c0c390410b6a17a4a1a813f004a05443939313043a0f6c5ea8a9f04ed08760008023027e02140128b1516222c1c56e8169158d054637b8cad14da07ac2b28bd507b60abc5838add1d5a2b1a06ec5b50bd250d40008023027e02140708429089a13b401281870dee3c4411c80dd02a2087467788e911d6136c0b8931f049301fc1518bd5153e092413bc27704f2225c779945705172bbc59a8b3284f313b41618b5a84ef2b6c5628aff166a2bd2124cb1516223bb458742398c1a18243948be2843b008c00086f7030e3c44070842909da16d42f4943501ba4dcc0a88cef09b64c7c9d2937516fe3b640798ef3058505462f4809902a207bc79c8c97067a0cfc2a681d38d9e3fe206ec6f71e2216d41608649037e01fc2ac8151051a224c3ab80dc83931ffc3fa8b5281ab17b443887dd1cce03520dfc5b51e12325c368860c82c32bbc3cc8b32826f050c3cd86f711ba24dc13a8035026d050e3cd86f72c6504de11c809f018e56ba070c0230002254c92c879b038601fc0738d2f01be1bdc07087e511d21994b1888da81c3254c92c879b038601fc0738d2f0d86475c0e48142817b0b1458a408392a649643cd81c300fe039c69783bc80d31e6c0e1885f0f1a3c0c7b78c9d1ffe3c1c3b5400180d2092c00084ed026e058499e88e902e236ec33380bd0486020c5c483db1636542c373844101c223e2041c069049604dc0b0808520f2194c05e8243000213b44748667267a36ec0b88b051616020c79886e7088207540e9890111a505860b080bd810a0b9c09b800109da) (ReplayFast.packedGroup 6 0x24e568838315f5023e92c91b329d2395417c88bc8117115469480850002004c65a832312820ddc9cc80550c8a23ac1e994e9130a071472a845b18be0be4136847d03d636bc389930e810b0c8c4a087e50d36015432284990c322da2009c455064600045b680131a52021458a8b5108aa2d24797837703163ad43178b330ef22d4456c84551692177c1918835265238dc5ab884b109a13a431586e511a608dc19984590c3d021622a832316da250447583d3236a2612015c8eb07a600aa009c00106ee021422a832316da004c04e93990aca256c47488eb17aa0f6c1598b0d15622c2a042c32303961ac439c85eb24b100d6577838b15b100ae464916d0921008e563838315e1004e04e85eb10de0c8c26a860d00460cfc136822700260262011c86f013a17ac26a860d104e004e2a68648800300044958023002613b40158085128a189c01a894d011625840f0808f12ba25dc53b8cf1157a08344a780fb012624c4185908506f1024e46e879f1dce081c3b183292b75023e22e808b12c20cb44a2862709da177c214893102a2253c5dc80f30f96012420e846f0306046c44281671671022e4a2894d0f2613b439b834b05de01cc0468a010152251431385df1aea24c44a6895d06161e4c4a786410f9601241bd81d11f2e088a01ac001010a004c011802b04ea083401a8977028604dca088201105620747af403591ba219cae0879b0dee0bbc01a8301126a1554286408584ce00aa032cee7013608ca015c01309da0004495896d00461cdc49d802b12c20cb4032894d13ce02144a285df0c4e3b4447c83c70dd2022c4ae897714ee2af4106813b01f228f41eb89d911fe137c049907f1542387a045c4ed1da2484c1e34085800224ec032894d13ce24ac01180130056258419684ed120625b439b85df11a60f1c373808503ee24c4909895d14ee2af4770830b01f603e41eb84b70d4d02160098001127601944a6892b004600ac4b0832d09da177c46983c70dd223e44b6862b11ca07dc4ae893114ee2af4770830b01f603e41eb85ef08d50196000892b0046004c0158961065a00541e381b6805724ec276890312da1cdc1a58073005625143c785df0c4e01944a6937f010a02344ae808f12622804770830b0f2e0f5c1ea846b0b861e1c03587511326281c4d2808b10ba0bec76f408b81160b8c1bd81bc811f13b42ef88dd071e08bc93d9277089e03a4930861f09be1dc45249131140607ac1a2408d955a0512042c93b005625143c780730c4e13b42ef8065129a4dfc1a589030e6e1024430927b126205144ae8a01081a0c2c3cb8a870be60bec8264065927600ac4a2878f09da177c47c862700e6240c4b68737111600544b383c71cfe3b4438984c709860cd40f5891311fe4fa44ff894f00ca00d44ae90d70e1a0f5c0dd846880cb0ebc3e382e51aea216a015c0731276240c39b8501084e24c44c0802b129a05144ae8a010616366441a859b00ca119c84283d31f1615bc10189b880d318ac254894e80cb166c207840d10ea2a1c4f7900b174500ae21380350211004e000892b128e00ac4a68013132a304c4b0894720fa3ef45848e571b223b643ea8091131626c4032401380d20004015894d010a25144a3892b00461cdc1a582ef1262004c044895d13220c2c3c98fbd18860b8404889a5057612ca044c8e1128e147405640138002008c015894d128e004c4c88e57108a259a009c069000200ac4a68085128a1e4c4a38023071a41f400984091cae259c0658f0b04fd004e495894716120e34177893111c225344b68c21143251d411a85cf246e259c52c94f51ed2344c009869102be33348be85eb03ce15342a4914480d30004015894d128e24ac7de806912c226541968ef71b223b648578c430faa02444c589b118260196196808903ae0a0c15480652a8d01a6000894700d22a740008947010a01a401180bd18250216011879d0002251c042808d011d02b66c98c12811b008c4708085000200ac4a6894721ea259c1788a9d182610246108a1901d202b428590be810b0004015894d1276251c495896d00d207a44b04069800200ac4a6894705ba2114011402b8002251c011802b0f360214034808f00461bdc6a240698056021401180690f36070c4a985b500fe039c2fa860d09a6067407b8d2e810b099c015c001010a251c0158a9d000224ac4ae893b128a2f443488d41106a16d408b85e9078e50d44a78055011a00042da85e9286a253c316895d12561e3c6a0896710a226446218bd1111625b40118dcf1136035449880491172342430988f902b2234a06ac7a301020e3ca878268805700ac0008947010a2a72015c085004600ac0ec8284811f26546094085800224ec4a3892b0046023c4a2878f017a242c4848c430d2220d460985b5010a34a42f48117129e01544b383c71cfe214426084c7098618340698b0928ae21d44b089e9110609bc28f8182817b10244ca8d7911c20e3450c8c21046a03a40568a7d01a6060a042c7e50002023c4a3892b004634a44a78085011b515c4b040859a52253c2f48941128a23841c68097054224c453e80d30306013c07481b50d820f12009c5ff127a19ca000c1c9028e02f427680dd00020214011865311d223ac33286690cce0f4c0ee8a3901aa08cc6dd844d04be09e41d0808d004a0d0c00980d31712)) (q (ReplayFast.packedGroup 6 0xee6508031890600040118b6700260ddc07293e9095229f40fe809514c2101c080814b0fa618c407591672b19008e009800106ee008c0188eb30cf600ec49c9193011a01e43da913b04760bdc990403b8026008c00080311d6610f406e8377127238e417480ff1c5500c60a880230026055c01d81328047014400984ed000202c42918ca11b3611540498097004622dc0fd803107060cb450f8acb15a63e1454540b180262394028800101622d8c2418093012e22dc9c886e50ff2000404b8377010902c6028801300020ddc00a8daf0906024c04b93910eee092c042c0b111d50146009805111be00041bb843d158219ec63c80851a321c7c04c8263237a24e443c4085813a01f400083771d6a21bc009805118f203a455684ed010a253c4a5862b0bbe187c1b18a70810b004c8c9843d127238e417489b31bea32ca028c0c500270004028810516ce11841bb80e527d212a41648a61080e05f4009818d24ca015c06f808480270004028810508c22d9c9f484a914c203ac0008051020a2d9c23084a927d20b24203817d14c20394009894306ee18cc6aa860f0a4a1b82082c00100a2120c9258377020a04261038d1913a254bc2ce81ef01ce015404c8cb1080d041600080510906492c1bb886f01f2004c07e822f24f649dc0d38409210e23840d68261237a026427c890b143a0d0c28a8691131229842ae83f7041d03f607c8a450712292a05ec77d24e5028e015865a80a301440008377014600d402980dd1d663ad405e8ccd01ae03f41508efc81fb004c226868309b6159400083770f6a076c89d94212776537c9fc80df0afe1094211860d1f361adc4ed88eb12ca0f741d395712b223baa06bc6830c5e1e742e9829106363ce4741820109124c4a05ec0510002028c75980dd00a600d422e801306ee3f6405680bd0e6e238415093570132035c0598109108a05ac3fc8d53053223ac3348667136a074c56340d781be3ad4317831b06c61a0c1fc931509e639cc36486cb06c902f606e957d07160efa051c05100020ddc0518057039628d2051c55f23c60fe40ff40518146014400980010a46120c65a80972722008c45b87f90f12354c47583dd07b6443c4da89330aca0272051c05124f610ec94c82ef11c2004c0008377090607cc13091bd13661f641a18a1d07a607ac4758a028047008c000406d94822cca028c06d0486004c0008483196a024c0288e631626366c9dd94210afe2dfc07e886a80db01b4a97925907f60f4c68c80131626108435b84db083e1f949c388eb151d01b6000801316c60ddc4378eb5013a01f41b1806d00262d8c04e868300020ddc75a886f00fa0d8c3d78a79090601541a78c330c4a256c2b28a4b017a2d449c38b4916662d6c05187791f36210c420891d074902f60098b63013a1a0c00083771d6a21bc03e83630f5e29e42418055069e30cc4ad8a41017a4eec6d789b3261e2f0c99e8e4505fd02f6312800106ee21bc3dc80a31ca626d42cb40a3813a1a0c2a8866d045600ac35e92ce80db252c52a8a71143501464f283831495004e000801300a20412009c051000202f4028801300021e8c19189411a52025c03680550c8a026c465406d828614d46fa806c812f25841c1894e80a3000404b83770026028c3d18051045e49ec93b9087222a06b48ac80d7237d025e009800106ee025c470808706a234a475a81091c6e06ba084c0dd01fe37d40b64097845e1d94902809681bb24c41c5894e812f026c04b40138002004c06e810582ea492a07dc95d06fa258206ec01300020ddc06e80a388c2039425493e90c6202a453e8989059229840ef926700fe03ac46b85b5038e17641b786d90146370206ec013000203744ae83890906253a06ec0130002120c67080f701ba1ddc071cacf07122c6a06ec0010026120c07c80f719c203744ad823107122d6458240dd80020ddc6708483048617a406e80d501c618fa07cc545164903de56883891639038e445800101ee0e246308ac71612038a07bc88b00020ddc5828b1b15923fcc58480b31e6e13a43bc8193248e20d408992f9022d035643784830c5e1654780822703f203541b140dd90de120c31293e1037e16541b1888d044e035618f826c811f25741c38930810b0c14094401380020ddc0098d29129e0e2c1c1893112c202144a2862d1296251c4a28e53013a1a0c0c5886f0646250443c87390d7a023c79587530005023e0828b8f237a1f6422981e6810b004c0008d29129e0e2c4988383118e2582009c001002602f4694801301aa0b1c000803527c20214445837706a202b404780b30b2d035600080131a52014c1bb80cb9e5e18bc06591d70d060fe4a179315229e514c0fe86052c1e0262065c94122460c6c00f8e830522496498f914e810b004c0008085017b34a475940858026022c163800106ee02141a880ad06a2256c1bb8085170a29a46d7818505fe23aa056cae507162b3a045c5e90b6a18bc18d86070c12135498f40859e5e25040e5920f00561b742f586d524b20c849c5402b8bee172a009c00108aa004c0158085196a024c9c8808b011f1ddc555895b11e9022e19189410bb22dbc3d6862f1186023c2c385050dae028c44440858056004c22a8b8d0812304c5a88b15160605045a4402b80261154191894100020ddc6948cb5010a022c2ec87ad0055) (ReplayFast.packedGroup 6 0x252a049c047015e24c4054809512c225b40b1809281d700c4023895d00ae2534185809501f6042c27687cd128e310c07540af994202a602b8047129a00c44ae84831262025407d896d12c224ec0578a011b32166c085830b01d613b42ef80a9129623740778ee107a6421468281eb0e320b5c2b7850681df13b448188350812104c20a892d150e17cc34886e70b5a234a054c047012a00c402b80fb090624c4057894d12ba3664500859b127625844b6821717d202a45468c6b03da105419880ee81d725744a387cd2512373c8428ed308d502a602b8047129a29946cb856f015102be0238483126200c402b809501f624ec4b0894d12ba25b400087e513661fec3fe80a908121f342098415015e252c37282171a6e31ac42084eb0a122a32057c02d0b7502a6018804712ba015c4a6830b12da00041d18ee1210a0f92052c9550cbd02560548057008e24ec052894d27d202540f583c7172102960548057136602560008391008e00c407284a907e203ac0528947090629f4a4180ae808f011c02b84831fb20634226404d91d60f7c1be8e5911a641fc4ec90e31951011e04a804d01d600c402b800101ca120c3188b6711d21994a1a860f11d6037c26083d31a0a09e40f58cdf0e320f3c1e48b4520422b9496e81a905ae006c023812a809b013401880010fca025408686f701ca045c03e921e822f047c8eb804a821b000402b804d021a1f944d980f52ae9043604a810d0ff203ac026803100ae000407288a70dfe044c34a8e452a9620d406f91a924cd044e34a949e821b1f94075804d0062015c0008b2101ca025457f919f16b6237407a89b30dee236c06f8c8f04021b3207ac8dd0dfe21c418b85f0812b120c0548094816b2104af240a58722033c22388df06e2282490a8e4f0b8244bc84480a502ee0072026c0c5009a0004072863101ea23a43328279016a183a07ac63101ca120c062804d0062015c04a88e916ce199430784c111d60f4c68281eb0e322d145a0902115f2414c57240c580ae03d45b1404d818a013402b8001015206343da810d0fd2290c07f825318a1043602b8aeb148e2d3457f8163165d0316650804d8fca015c00089b30906043402683911ab2111c46f83711412485418b90d10e0a44ba026c10d120603ac241803100ae042c5b3802300ee1fe4400902116362be45a08ae50bbe058c696821706ae0134128832f29b6257a03bc02313661ee45a28b2115d62d3457f8077100a200c5538a8d0dca085c50287450b4a13ac42c800705b20b94842870c812b00040628094821b03ac241805713661f9401880012aea1a540728907106a0c5c32a839114f903d63518287017b02f407a4109816e2cfa082c39d01b104062f585f52c2e411a06dc7e511fa26ca047c7070f21015e000808f00ad024e0c68944811f168446b893501ca50d493391f70a4e42dc82f891f1869016e3bb893e80af000402b808f0062016c06d8a4f15de2ccc0548b0302c6024c5a840db8002015c01880db0127024c37b879b2ab603944a9913d023d024e3cd86f707221c5c4709015103a024c38e40db81d6000402b808f0062036c471868f01ff1be411e955d0be1036e0548056811f0e741038c2f257d016e0c680578062016c241894701ca023c02b89450c6203ac57b8391025e03a431390be811f00c402d89470002023c0628af680b700c4241805b05ce036c00080e50c620404a1a860f01fe037c2608f8f096243f48048e88820319948eb818507de47dc85b828f298a418c1ca810d097a3b0a07fc0eb0c6203940188001286a183c06f84c11f1e12c487e86952012527c096949481d717a42da943481b7016c241809587220004072863127d212a453e8cdf05920f4c89e91d70c1e3e3c2c68c4f1781016e241803101b62d9c04a86351116000407280eb240e016c5278b4915de2c945818b510dca3d2c69b84b9154e169450280ff0cca1a0c66d904710b207ac15c40ff81ca09cc307904709823222075c0e5090600c406d80010f4203ac8eb91f705da092c0d540eb81ca18d4139943522c644f482388d719be3d0a02dc00101d619948eb86870d0606141f7828f0792418c02d83cf02b63b0c00e855a81d7000418d86951e4d036e00080c5a7d212a416483f103fd01e614f80790bd61b5489e94fa80d72bcc0358b1e80f30a7c028807881633764a4f818129290256047800080d71b9c474817100020e8c8878e7f277e4a94035875114a627a44d8841716d631fc9c28b8b10a25212049c4451411023e07285b50c66345c30585f50bd6133403f904703fa055421c408d854e0a7c02886d500f3173c0068b190aa23002028c29f00a101ce0fc8eda80a30a5c7fb8707227a20343f0403b80020e8c5998ae116560fb4596403186d60002011c299148d004e9df817100c100060008377004600c4230924b0212008c028803b000200c407180132496237c230837710de01cc83c80b3264a491c33281e31cf22084449898923b101ce01180510076000401880e30026492c46f846106ee109c0f880f70dca021406889b280a300c4011800112ba0e244a7403b802600541258001004600c407192470dce0ddc01d863f0f1e021201dc0010062008c0098015248e1b9c925846106ee109c07b8777010900c600080230076023c5b380310026036c25480731be9)))) (q (q (q (ReplayFast.packedGroup 6 0x16d44ad84610bd22c6414a82d11e6e221403690ad21f6013ca1985fe80db3cdc5728b452a460c2c11f8b3a809f16d40188a4b000242b487d9005126624840af81bb014e05bc204804f079201b41f7836280a316d41f3807311c60ec443d8cdf011d00de44580010f7200c40028053006e11844ad80bb012602bc06183a100a2199433380e501a203ae40683f481cb00c49f080e48187000401b800501761ee4445803108c202bc049895b00a6030c47488ed0fca0adc1e983e101d603448eb828f1e660f3c431825c81d700c49f080e301ca03542bb857324b5030e1a58001006e001405d87b9111600c423080af0126256c02986650cce030c072862f0bb216540688297101a38dc89e87d10ace22b437040e581c631843ba90fb1ca62ca2071c03115de2b6416f8b3281ab02dc44340d18c5e17642ca831710ca446c2dc40c38cd2199c332803100020e8c31293e1180a14042ca86e5039e4a9438689d70bca234c4ba8009099247f438a87e503d60c5ca718b78817716d4156829f227a0f3c1e58cdf24220d041b0887a80a3001401883a1000223a447687e507a620847f8906319be484201bc005000201cc01e83e711c639e405d8865000600dc47487e5062e037c04c887b14fa065c66f83e90fbe16a49864037800200f403988e31cf202ec001886500a219944a080370f6620f41f58cbd101e062205dc3e7063210d42d84051800239e41f380310b6a0a7c02881e51126205a050c00100624f8453d8941006e475c190880f07d22a0c158407387ce2a0466f931280af291459240418f962552002c00509da030c02b8243006200040208daf019e23a4333866911d601345678b41163630145a187cb17ee0f7cab7953715f1010600284ed0186015c12180310002005402088e90cce19a40398acf168a2d0458d8c050f963cc45cc8bf72add01ce018895b09da492c47486690cce01cc3728ad1169a302c58e8afb0f963cc40d8407389da23a4026c6690cce1c4c95281cc80830e3c03981e3088e237c20d870506e217040209214800b030c02b8243009a36bc05d838f0142021400240bb9b5e23a44ad88eb02e201d49df92a50e2611040ea88d30bbe0bfa03acb4100ea2d22050c04d1b5e015c000838f116202540428542809b030c02b8243006202ec525894311d223ac332817107a6256c06880930bbe199c1ef870d0bfe266c4d180a113ca0924487804d169102860188001071e21bc0398d8b0686208418d80e7104e01fc268854f097e13f40508e990b9246e436e40d1800216d406888e31cf239ec0aa869e81a316d41c780731b160d0c410889101ce209c03f84d10a9e3a6425f831b09f902ee3dc80c300ae090c018888b008e024c068924b11d2199c33480af12b623ac05d83df16922c0c38686e50bbe266c5c940d180020a9c02b838f23ae23ac1e9834301ce209c71b807f09a2153c65540c380020f9c1cc8c27269e3ad40468827018603442768c23086e0074848809f090d0346018839900020f9c40f8057184e02740468827018603446d78011010a2b3c48a8b4881a336bc2f5854d041e1a440428b4113f22d22061c001013a0f9c1cc8c27011a209c268881f1d6a1c1473c854f097e004447184ed184600740508c5709f9004600083991d6a4d3c1f3803108624a5c5c7801104b6124424786d3111900165a28b41169200145a140a99b5e2d245a19309125101d658d830f1685015e125803100ae222c3ff88010ff22b3c51d8b4105ea02a427685df0f962fdc06180e31636031457c807501e61a2427581b3065e0cc452f895506064062062c001071e078c6ac844711be106c371820d0b8220d40d240c389da177c000803107ce0e64613809d184610dc04689252122207c410882700ea0174a0140a98ff22d04445824b000255d4b138d390b6a1a442f48b19112207e41fe405784961ee40188057120613b400a8ad5148e2d345a288050dca3d5c2ef88d317ee1f2c0548b2107122a9c502807101862bfc079832f0662048432f40c3802a2d340008031071e356446f80d1041a40aa054c4ed0bbe00c400083e7073258ac75a84a7103e0d8c84b408dac56065a02bc243006200041d18057011a2b545238b4d168a55d47ab810f0712049a046c057049600c400082a701520ddc04680f9249603dc1a5809307121a5406180950c7d02a602b824b0f72090c018895b011a02bc054809301762c0c56c90a501e618ac2ef86930d2e06cc30f832f0662048a05dc1270225024e0188b251592243c04940af8062302c2cb8b508153015c046834b0126256c1258001054e1ee41218031074602a45a48ad90c56177c40288030dca2a9c5fb87cb11a628141848071014e1d6438681391136275c26484e90e3502a61c78243024e093c5948095a3ae0352049c03100020e8c5928ac916362c747fa89570c5614aa046c24b00020a9c1918c27032e42e45b688e280af092c3f28243006200040238b4d168a55d402b80fd148e049c59040578b6a0f9c1cc8c27013a58ac0cb88210bd6209c3d58ff1105a134474c4047811a0002018c057008e253401889e7018a1e5408289308063011c018895d000202544b080a9015e467c4a38093129611e407280df1a5e080489e84db017632b2057c0a9008e00c404a8057129a13b407589470f9a24c41ce80d91806) (ReplayFast.packedGroup 6 0xc4759890d02222b6a02bc009000a1cdc0188001074655d417a83250ffe1fe440080ad159e48d44878e450f96211c447956f203214aa016c027000200143dc80090062090c016802f00ae492c47486690cce008c475824901260f7c0848b4915b22c0c31585df26fe1f2c4c34057871e21bc91b402f8dfe0f9c1cc8c27013a026c046881f0be21a0c61988270c06153c175875f097d00b600480050e6e00c4aba82f5064a1fe4567890f217e2be40749276804f000400286ff00122114006802711d60f4c53f800100620e849088cdf21960e543f1855107e9009e2da8005108a000437f80310bd21a1458c8d4d020e0a5409888a301321aaa006c6ff0b6a21143f280db103200b40a9800d0bd617d489e870f00fd0036416800d189a15449f7400980e2092c004888b000a1cdc0188001074601ac4748dd911d605c402b8667011e4f8401483df0bfe02a45778b4915b22ccc5ab8e890bbe45c42618ecf03da00bc01382aa80532b7c58d8029163d023e02b807104960024018806b11d60f4c474866500a600143178221085a13040c78e892422521c089405780e2092c004803100d623ac1e988e90cca0014000803f07420d0c069828500ad00fe2da88e113be4c0473a870102aa00fa035c0710496002444580050e6e00c412187a300d6023c9f088eb07a637640c280810cd2199c925809307be17fc0548b4915b22c0c02687cb036102a62fd8596812700c45928ac9121e2bca047c7a30062000431785d91ee623a43328241063623ac43481f904521c0c1e980f10ac60d1c75288a101ce0d8c03f85fd0b2101ae00287a300e2092c00480010b6a07642f486a50d0a23ac5fe88e900d60f7c6ec8bd50aea3a240588691041e196c7e382930ed601ee0aa822d0aa6000a035c0090062492c038824b164a01ac58d40718002001437f885f2b560024018803700e2014c03b807b074203ac01883a100021f6c18b8313041602642a7913e80f71bfc47085f10806347203bc6ff10be56ac8eb862f063610b429f4071801200dc00287b911161cdc018804303821baa01bc001008e02ea004c00107ce117400283a30012092c009808711d637640c8818502e2017c3338a53054600dc06983470686065c66f894107ce19dc33a909117fa006c219847712e6385201bc24b00624f844758001074637640c281710cce294c1598eb3006e45c403d8acf121e2d2202fc66500020f9c2da805701a60d1c3068cdf1f1e424410784330055015e0188dd9006e06045678bb515c900de0188ad315fa03cc0cc4029819a294a009c00107ce026c4a08450801300041f380050dfe217cad580090fca203471b88e907ea039c3328197124e37fc29f847b07d50026ad58369062e0ac40cb80e7076900160048005000200a401b824b1b5e033c99e83d3002648440f584ac802700dc22e8012806f00a4000800909da0014018895b00ae00dc47488eb0cce19a41e9806d03d6337c80783c900be2be42048acf15ca2d0458d82170759017e01880010746017c1ef870d13ae2fa46f3850112f101b6908844711be37fc06f887a80bf2b7c58e8f4b14a500de002803100ae118401b895b00520024276805f159e2b945a08b1b168a4084798891b0f962fdc80c956f0e1a086410a899b03ea2df202fc0050012015c0188461006e256c3dc8029000213b4481805307461fe450b8805169a2c843728aa7140a01dc1a5844711be177c5fb8e7911a601c402f8311018202e430f8dff09be3a9c148913c80bf3e4c0f68f2510b1015e00280290002002427683e7184610dc01e8dff07d2065c19380e701320f4400e4037800a00a43d880090062014c01b895b00ae017c5678ae516822c6c5a2862d016a348a02fc62500623d5c9f08c0b1b2e05e4260903280af00c417a40378c4a00041f38c23086e37fc1f481970ede1a0c6194029801200541258005006200040678eb311d60f4c4ad84ed11d219a43338daf0052004c22e83df074248443288085068607ac5678ae516822d0c57c80d305723abc037889a8027092c0028031000200240678eb311d6256c27688e90cd2199c1d1801314a62b945a08af9042e33b2014c009002a092c00280310002033c47583d312b613b447486690cce36bc014921103d61c4c6024029802a092c475800100620e8c22e8a53254a3012004c06d006e36bc1258005006200041d180570152017c47488eb0e26199c33483d307be07ac01485ff0e1a0d1c38889d701a6023c5778b5115b22d5c0f692d10bca0af4a9980090182456c264408f81aa17ec5a5406d806e36bc12585b511d223ac4ad82ff1b5e092c5a08b4916864c241c98ce680bf004c58d4057800200dc002845d00e621f4009c95b1b5e092c00083a311d2004c475404f82e2294a01bc04f006200dc52587b9000a017c230805712b618ac3e5806715de2d245a8957516b60c2c7a5904f12362a4c80c865080cf18ac3e585df00020e8c60990bf0d2a3884624841901da3b8c19d8195137e150403386670279017e0278031006e292c00080050746117403989e512b60924315890f0f962bbc5a88a31042e017c055404f806e256c0278b4916a255d437288eb05fe23a2027c0370002001402880311496256c2308057009e2d345738b410ff241f40b495e4809f00dc00280311496000402880571b9e)) (q (ReplayFast.packedGroup 6 0x11c421800f0be6258400384eb0cbd011e005803f0f6200c402980051262252c4a6800312ba286c80d84df14e216fc3178532801f237c73c800f088e20d47028ebd0d6a1aec4e7403f800a24ec0058003005e252c4a6895d00020e8c121803f12ce26cc52880cf0fda2e745ec8be912c2086c67b82da807f001449d800b000600bc276894b0dca2534018894f12da03142ef862b0f9625844698b7b065e0cc4052402f929625344a38a5512862974483869114e218bc34a8011806200042da85e90d0a3f2c3044003802223940088003000a002c4a68031129e251c023893b000200bc9a78d3b12cd0046001800107ce001449d803112961b940088437094e258404b85df00a204944b3894507d237fc8eb831a80230014001800b073e251a001c0050016253400084ed128e000c53f82dc800713b4000893b129629543728003126201cc854896080070f9c2da85e900be1a14613934f02aa07ac2a98a03007a000a005c001001609940188005129e01344ae803f00161cdc0088967127600041d18947016e018449885df0d2a18ac60990a51ada387c7678c490f7e3b8c20487cd01d2030443a833b11c20dd44dd89e309de08340f68501004101864a38c1300b7102493d87cc809b00fc00580050062253c0008e410026251c023c04700e6000201fc00b000a00444b38031129e25b400084ed128e18ac026895d1b9e016c49885e9007e25843e6828518fe03cc905905b1886251442883311ff62ada02dc031000a253c00580110c5601344ae838909da251c39b896712da0004121802d12c21f3463f80f320b60d640ec8851065e0cc44a28ffb125d01360028031129e002c008862b00260374498802712c203cc22e84ed128e259c6e8894100c625140c180418092188408d835d02ce26345fa400b800a00444b38031129e00044a5800b008225741c4804d019e2584028c005127600c44a7896d0bbe18ac07981b3065e197c19887cb00b501360028947138e3912020c00b000a252c00889670062253c4b6800107ce01340678437126e25844c289310bbe18ac07995331462187c1978331109a0102026c00b000a252c0088947009a270c018894b128e0134029838d01962b5a026c00107ce0e64b158eb5103e0d8c559400b800a252c00883c712ce24ec00083a309da251c4e3804d12ba31fc48392db12ae29bca6a8bfb0336002a026c005002213b44a389c70002252c49d804d126201cc96d821712c1013600083e7000a00442768947138e16d41cc8c27013a0d0c2f580990a9a1852008c031000a253c00a8947001200440388047921e2582008c009000a00544a387b9127600c44a780010746252c372801112ba255ca6a80b711361f544df80471262177c34a862b1826243c85f88d301820cdc43f819503da15a45164047802a00244a38001054e475c56b86952a960c6a008c0050022000403989610062002400a8947121e253a008c01500020a9c0088c27032e238c85c4009802a000401b80470b6a249c1f3805103ca17d43268aa8800b0004004800500c2021406784ed0062023c99e83d3009a090c1d0921107820d0c66f86771a1e039c1e4806b01bd013600484ed000200140308085049600c404788e90cce4cf40b8804d159e2d0c5a28c0516361f2c2ef937f07be0e04ab7404d800200140048061010a092c0678031011e492c47484ed0cce4cf40b8804d119a233c3738b5315a62c7c57e90a50c564dfc1ef907f0d2e55c2047c00911ca0012042c8dd09da1bfc07a88710be229d475e8f7900d7112c00d406180120014132800080bf536405140579286151a015c7490cc62c62014c3e70b9e0a5c7fb8dff0cb2356c158402780020f9c01888e1071a39c2011c6ff03f208a46d540098012001400083a3004e092c015805700461174014806b11d24cf45a48a4f16ae19a433386e700c100a6470805e8047015c0158027049600240028737006200041d188e9267a19a4333802300520f7c32885ff010a2bbc56c8b5716b6348c2ef862b0f9632e2042c031021217ec7ab859680bf00c400083e7071a4c4c2188c6919be3e0202bc02b004e092c00480050486015c02f88e9114e12ec5ab86e70099017e00280270496015c0158009006200041d1845d073202742b288eb00460614124866914a635ec78e8ef301662d5c4878afc80af00c4000838f11c249dc93d8165088a46f404c83488057009c12580090062015c042933d07a6008c01583a1242212ec05981eb16a62b4c5ab8b1f15d2347c83e95e48057009c0048057010a4cf412588e9000a20a433285b50002017c317831b1e021c0c1b181fd062a192c649802b21450216000824b000a35ac01f4057800a009c0048829049600040168057128623a499e817100460214592932f07be15d449940858062092c47486650b6a5284348820f0cb6466436e86db0c5e547a02bc5b507ce0e64613809d011a36342f58c33104e180c2a68591097e140c107402d8b6a0e3c01f89df1b1a17ac89e40278012001439b803100020e8c3dc8027005a015c0388eb300d623a45778b49149e2b645ad8b030cd2199c31585df11d64dfc3e5808f14a606c422e83a10109023e159837f1af501c600086ff006223842f88297046a0a8429b8b7906723cca035c009000a1cdc0188023049201ac48a8ace80d7) (ReplayFast.packedGroup 6 0x1e74000842908ba009c0148031027e00941d1804d021e43d4018804515a5015e21483e711c20e342189151229e4c4c0288c6928ea080493587d90536123c1e6819f00390136000842907ce1e6c4a98041838601fc0738d2f068e037c0a4872b1acd009e0138041164a00a45ab803115b2000c002813f004a1e74359803b16b601947988e1d199e0a2c5ea4041804e0014001802900621e742da86b30076528434885e900ad00ee01880010f36011c4a981c3074244f403f80e70685009e00280030852009c577802916ae00c456c813f004a1e740418b3316b60c1c59a8e1d17aa333a013c0050006009c214845d005200c409f80250f3a020c01d8041008a387466787e9107205c46bd8b22808b2ba40b48b2c808300a40188003000a04fc012944f15a63bcc56588e911d63da46bd8bd4807700c45a98aff15d62cbc0708ad501e63744020402980060014026802900622b6437b813f00021e74038805916662c0c1d08aef009203cc028811901a62f3c08b8813227900a60148003000a0134018813f004a00c456c8001004e2c0c07985df027e5294019842915de1e7401d8b3308123fec0558bb90426001c550402980060014014804480bb00c401290f300c101360018005009a0114018813f004a0004038805901260e84879805100ba0924030cf310211017603886f700021e6c4048d7d01ce045a022c0010dee00c403883b100b20e84028804507e2039c5e740458dee41046be807f0e9e011202cc2550fca3b9a026c0050052000c0008027006646d401dc3e70dee37fc1f485f123ae00ecb18904080770f9c1e48b8100ba37fc21486f7030e1f6c269814f1a9900a60008003005220643f28813208223a402c814d0cca1e02019c4290dee1e343cd880910be399c7b788190fb61dac71d8b71080900160018001000a00cc01d806127f21a4447186950bd20132030c03b000a00041d18a4f16a24dcc5ab8b5b0e8223a44758b9d2b223a346bd817105b615ac252403b806600140018031000200ec5278b5115b22c0c5ad88e3194618ac07985dd00c206cc30f846f0f96233c197833109d625542898843034900ee0198005000600044718ca300c200ec34a865480c3173caae8297047a08940308dfd227a418a030c6f910261f8202cd13d00b100ce0028003006200cc0308a4f16a22b649c3937316ae2d6c3a0862b11d2564444c8e8d069a35ec33482d30f9614ea030c0050066000c018800127f24eec3488e450b6a00f42f4834d00af196c107951f00ad00f62da83e722a2453c9898ccd252e080406485eb0a9a083a019c005000600c4000803d00662c945278b5115b22d6c015862b0bbe2fdc3e58f3121e6246c52b85ff0ca21c344428a930432369c10f88ff01da339202cc3cb07920534a024033800600f43dc834b000a00c4000805900662b44033802a806700141a58003007a01643dc8031000231840308025005643cc031803304ed018e018806715a900ae2da865d0bd244f40154061800600c47ab8b3d27c101660018001163a2c8478f8c032c4e41f44838409033616d440d85e9163100f60008dfd001d002e01881b9082a01bc23483d301a62f3a002c00b000a000c0188001008e00f41d0805100c2293c5a88ad915de2d5c581862b25a2085c6d894a900b21aa2030c8e300060004a5186910d2a475c026c5b507622f1c37d84e4807b00040018047001600144458031069601f403582050a3a0134030802521e602dc01e8ae716962cac66881e1009201ca01ecc611bd6018c424803c80fb000400180470016222c0188b5115b22bbc5ab862b17da081459984e922322722035c5b5069600040018047001600144458031040a1474026806100d62b9c5a58b2b19a2373c0248073109e4baa039c031004a02443ea8885134a25fc76f8073014e44a45bb846511d501ce22f846311da04740b7912880d700041d18c611bd6018c67386ed12923ed45fd88490d22535410889590cfa26ac4df87f709d60a0467a4063965a012427481a102f501865688ad31a7e2b2a028c07d041244fa026c001074616dc58e4047840e1ea42d5831d29a100f663087ba8017000c0008c9f0016000c37c8809193e1ee4002888b00024b6428e803d00f202bc0718ff518c2011c00083a31c8a304c85f85df0d2a20d40768f610329011e018824f159500f60008b2515c601e2002c003000237f422e888b000a00ec01e803f040a011c0718b50808f00c400083a308e21a54262403f86a2000a01ec5b505fa238c1d8830d0d6e0404306403b800600be0008dfd0016003e000803d07ce00c4989838d08624a5c7288b8f06d9002e47180fe800b00c40008dfd00a611743128005001618b401d87a70969002e018800107462b64568855715a500160008dfd0141000e002893b0062253c4b6800100162534001895d001e00bc276808512ce26cc06789b90702258431585df214a03cc7678aa108e6187a017c00f000a002c4a68003128e00bc4b389b314b2395c02d8a00805f00144a3800f0016253449d8031129e000c4ae896d000201c44b087cd20b603cc1978331121218ac6098dd1119e234430f877b001a244c24e8710801f000c00580051276252c01f800f136627aa007c0051276002c001802f09da252c372894d0062253c4b680010bbe18ac3e58bf711a6))) (q (q (ReplayFast.packedGroup 6 0x3c4200ac00700061dcc01880010df235f41f880e7179e1c7c05e8f71058d002e0038003000237f415a80bc800f001c001893b0eee252a003c00700064e649038b630ee600c4000800b0b4224d42ec862f18ae36cc89e916702fe1b7c2258cf28017001c001939916c600c4000800b049600542ec862f11d60f4c0c280750cca1ddc5688b5115f6528c48786910b6a2a4402f401580064e645b18001240e0e3c45880948017001c0019399240e2d8c00082a70016238c73c91d70bb218bc18d8707052e04c4831913d07e22ea426a886309fe0452007c1131691002e0018b63240e4e6400082a7071e0252003c0032732481c002c0012c56309c1cc80df1d6a0d8a001c031002a253c00280030002001c23c88dd0f3a037c0058945090a0804067893112c203cc00783a1251e0d1200ac00500060004003847911ba1bdc3ce80df090a002c0078029002d002e23c80df040203d440994bf2081001e00d8015000e29440008005019e2584018894f129625b427680030bbe03cc5188ce5126207ec4a24007800600040038015008e005c89e84db0036252c00280cf12c224c40188053129e13b42ef862b01e640e430f894509be1e9c29740078036252c0008005000610dc6fe8007212224c405f800b12ce033c52886ed1a6e258200dc00f000a000c0188001002a033c00d88d9061a1adc5e7860d0d0644f200dc001000a0054067800f0062009c276800300522f3c00b80e7040e07ec015844b0892417c8dc9167003a007c00d84fb2b4e0f3c8eb807f09b6172467786dd1796246200ec0e70d42026400e901e805700540078027000200140678003006200a400b81fb005613b492592fb21e64f840128207179e039c1e483cb268e04d42ef86810f96425c2b686931e62194444d82d1005e3a9403f84db19de1f945cc8381169500be71786a0805700c45688ad315aa30a4565402987a644f447586830fca012a013c001000a000c0238017227a207434185a111aa012a00bc001000600140678031074201442768bcf2422039c10080170cee0914064401789da0f241e5829b0192027c00e4015801e0014001803100021be400a8017004e2f3c07381db1afa410403f8209051e0144167826b00d9009e22388df1575005e89e83f103b5003e00180011bfa001421b9091000e02fc61183e709da24e41e8849502e6006c00e80df0132149c8eb906100fd002e21b8c2307ce1be46ff85f100160da490a8911033e040a005c6f907ce37fc2f8904120b258c2003c005126e005400084372122308c2768003000e05cc0cf882b0036007406382f305360264293400787ce1254a6583211c1a121c1a380e71d51001600289470062253c4b68003001e04fc3ce8945002e258404b802712ba00ec3e6894d220a310c00585f301e6416c7fd8006804f00140188017012e2584001800f0f3a251409f8947129e25b40008dfd12620124010894d220a2a94013896714b2344ca7a8f691f4a22142ff80f3128a253c49880490236059c0c14027800200c44a7890f14fd00860008dfd07ce1e6c4a980330081005e0028003001e1e744a28031128e253c38582ef0d6601c449880dd12ce012400b895d19a22a5c4cb8021129a29641b387ed234e34aa010c017000a003c03889670062000c17780dd027e0004359894712ba334454b897b0f3a25144a7893100921e6c4a981c3227a01fc0af80e722520d1c0f5825908c6304a00bc005001e000c359879d0111003e00289471296003c00b894d00421f346014021802e00144a6894b128e589c0108017000a000c1a689c08043001400b8a55128e000c0008e450055005e00b8031000a253c4a58947000608144a2862d1ca5005e0008003000a251c03c8205151d003e0028003000237f44a38021000600144a38031000237f4007805307ce252c8a88ccd00d2035c7298944801f003c0028003000237f44a38017004300bc4e140178b6a00046fe83e7071a4544045803d00a23cd40d186bd0d7600e2007c005000600046fe8931129600fc4b08217141e252c0008dfd1262258410b83e700621be400b823d25b2557401081eb0d420d1a002c00506ee000c0188001004e00a400780d91d6611840388056801f00141bb80030062000402280050052009c0018031000237f401a8eb3001e22d2014c003006200040268dfd00521acc759404d86ee000c0188001008b118492582071a3254bc89f86b707a6136c640402980020ddc01883e71bfa324c7598431252e2a040078b8f298e121a013c005000600c400080471d660d442304005808a009c01480310006001409f80250e161e740268065009e43cc02c8ad915de2d6c599830b1a3e246c798804904ae0744386899b03e901668798031004a017402c8b52809f00c400083a3163e2b2456f8b17009e2c82026c79d0dee00c4000879b008e254c01d81c3227a01fc47080e7068e07ac00c8ad915de2ccca7f820d236e1db45fe8dc9177900663cd81c312a601fc0af879d007600644708001008e222c37b8031027e1cdc026859700b317ec3238b7721f10136000913d00fe039c1a381eb00622b2456f8b1729fe08348eb8f010eda565c278860c808b00140008003085211740138029006204fc01283a30f3a011456c8b5715de2ccc0268b5b009f246c70e8ccf060e013a022c003000a) (ReplayFast.packedGroup 4 0x7c38181f904524d047528ce30ac6284c03f4005800a00360008207000e3b9c6ab858d208e00c43ce805504e100160068013000600c4002800f002212ec3c482488023004c0019079000e1dcc000838f10de020445883f106c5003e0028943000641e40038001005a12ec3c48b5b29421a443178010800b000c0029078801b001c009800320f20bc4018800d002a09243c4800e802b0004003802301be027404684d50132153c692400d8002001c01180df0026000c83c82f1006200341f981550132412474b839680270004023800700020994009801b002a00740c24015803600540c2401b8026002c44580070e6e000c01886690cce006c0ae93e1003a092c013924b11d60f7c01285ff0152091a013c0130036001c001801d04961dcc6fa8080803b00c49f0888b000e1cdc3dc85970085006e332800b000e000c3b980310002005431785d9063609047b9870303f208a443485631d4a03c4450835b297e01fa00ac1c1000d004e0058037030a002c0188001000e00dc016924b049616d40018665002a01540ae824d11d60f4c0b883df002600940a9814d1266159403f831f12c608a403d4015801607640034013a9b20f2c626865a8017004c003c0070006002c00a801b0d4607ec05e401b800e000c00080470569005e07386b71056)) (q (ReplayFast.packedGroup 3 0x37f449887990f3a2512004c0050006002c4c040058012001400380030ee600c4000879d089a254c00b913d0686003c01083a0801f00c400080070012000c002879d089a254c89e8773002e34bc1a18377027e037c23c8161004a1acc1c680188013001400182e71fb200c402980070ee600040078009074218bc2ec82211ee6135489e913f0686039c2fe809903fa0d8a004c00500620024125800305ce3f6402980070c5e10b46b5818e801f001400182e71fb2021c0034009800a000c7ec82e7000e00c4029800100ee0022002c00d0026000c83c8005000e237400084ed0ee602141258829267a23a41e986650636) (q (ReplayFast.packedGroup 1 0x1c00180010f3a011c4a287991261002600289470012001c001898100b6304c0028009000e000c4c0893b0f1e07644a240098012000c00380050002) (ReplayFast.packedGroup 0 0xc0028001129a279c3ca800d12610006000800904ca001a004c009000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438093 : (runProg 6 (evenMask 217) (s2438093,get4 s2438093 0) p2438093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h43 h58 h59 h60 h61 h64 h89 h90 h106 h107 h112 h122 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2768,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z880 90),Z3821,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1523,(R u106 Z2156 106)⟩,⟨⟨(R u7 Z285 7),Z2854,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z3970,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,Z2365⟩,⟨⟨Z506,(R (R Z3209 u122 122) u125 125),Z506,Z506⟩,⟨Z1170,Z4075,Z1170,Z1170⟩,Z1799,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z676 70),Z3425,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1384 60),(R u70 Z1940 70),Z2654⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z3904,Z921,Z921⟩,Z1547,(R (R (R u43 Z2195 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),Z2887,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3990,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R u112 Z2410 112)⟩,⟨⟨Z560,Z3256,Z560,Z560⟩,⟨Z1204,Z4098,Z1204,Z1204⟩,Z1834,Z2573⟩,⟨⟨(R u71 Z717 71),Z3500,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1426 u124 124),(R u7 Z1974 7),Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2812,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z3928,Z950,Z950⟩,Z1570,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),Z2906,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,(R u112 Z2470 112)⟩,⟨⟨(R Z604 u5 5),(R u112 Z3310 112),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4147,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R Z1875 u5 5),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u112 Z769 112),Z3559,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1456,Z2017,Z2710⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2834,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z982,Z3946,Z982,Z982⟩,Z1590,(R Z2327 u125 125)⟩,⟨⟨(R u90 Z459 90),(R u121 Z3040 121),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u7 Z1127 7),Z4036,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u43 Z1748 43),(R u112 Z2487 112)⟩,⟨⟨(R u6 Z635 6),Z3353,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1355,(R Z1903 u69 69),Z2638⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R u57 (R u43 Z2078 43) 57),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z889 90),Z3854,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1534,(R (R u106 Z2166 106) u122 122)⟩,⟨⟨(R u7 Z293 7),Z2858,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1034,Z3976,Z1034,Z1034⟩,Z1629,(R u112 Z2369 112)⟩,⟨⟨(R Z526 u107 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,Z1818,Z2537⟩,⟨⟨Z686,Z3445,Z686,Z686⟩,(R u60 Z1394 60),(R u70 Z1947 70),(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2800,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z928,Z3910,Z928,Z928⟩,Z1553,(R u43 Z2232 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2892,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1658 1),(R u112 Z2418 112)⟩,⟨⟨Z574,(R Z3260 u125 125),Z574,Z574⟩,⟨Z1213,Z4106,Z1213,Z1213⟩,Z1841,Z2583⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R u71 Z1988 71),Z2686⟩⟩,⟨⟨⟨Z161,Z2817,Z161,Z161⟩,⟨Z957,Z3932,Z957,Z957⟩,Z1575,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u65 Z399 65),Z2910,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1715 u42 42),(R u112 Z2475 112)⟩,⟨⟨Z612,Z3319,Z612,Z612⟩,⟨(R (R u90 Z1321 90) u122 122),Z4152,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1880,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u112 Z781 112),Z3602,(R u112 Z781 112),(R u112 Z781 112)⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2039 112),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2838,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z992,Z3952,Z992,Z992⟩,(R (R Z1610 u64 64) u160 160),Z2339⟩,⟨⟨Z474,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z474,Z474⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u43 Z1754 43),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3376,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1365,(R u6 Z1912 6),Z2642⟩,⟨⟨(R Z840 u89 89),Z3670,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1509,(R u121 (R u106 Z2096 106) 121),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3896,Z902,Z902⟩,Z1538,(R u43 Z2177 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2869,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1635,Z2382⟩,⟨⟨Z534,Z3242,Z534,Z534⟩,⟨Z1187,Z4086,Z1187,Z1187⟩,(R Z1825 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z695 7),Z3471,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u90 Z1404 90),Z1952,(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2804,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z935,Z3914,Z935,Z935⟩,Z1561,(R u112 (R u106 Z2262 106) 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2898,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4004,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),(R u112 Z2462 112)⟩,⟨⟨Z578,(R u112 Z3293 112),Z578,Z578⟩,⟨(R u57 Z1232 57),Z4111,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3524,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1440,(R u71 Z1997 71),(R Z2695 u124 124)⟩⟩,⟨⟨⟨Z187,Z2821,Z187,Z187⟩,⟨(R Z973 u148 148),Z3938,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1581,Z2311⟩,⟨⟨(R Z417 u89 89),(R u57 Z2928 57),(R Z417 u89 89),(R Z417 u89 89)⟩,⟨Z1110,Z4026,Z1110,Z1110⟩,(R u106 Z1724 106),(R u112 Z2479 112)⟩,⟨⟨Z619,Z3323,Z619,Z619⟩,⟨Z1339,Z4157,Z1339,Z1339⟩,Z1886,Z2626⟩,⟨⟨(R u1 Z795 1),Z3613,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2045 112),Z2736⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2843,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3956,Z1000,Z1000⟩,Z1615,(R u112 (R u106 Z2356 106) 112)⟩,⟨⟨(R u43 Z481 43),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3384,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1371 u89 89),(R u6 Z1920 6),Z2646⟩,⟨⟨Z858,Z3742,Z858,Z858⟩,(R u90 Z1513 90),(R u121 Z2109 121),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3900,Z911,Z911⟩,Z1543,(R u43 Z2188 43)⟩,⟨⟨(R u71 Z308 71),(R (R Z2881 u64 64) u184 184),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z3986,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,Z2396⟩,⟨⟨(R Z551 u140 140),Z3246,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1196,Z4093,Z1196,Z1196⟩,Z1829,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3489,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u90 Z1412 90),(R u7 Z1967 7),(R u60 Z2667 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2808,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z3922,Z945,Z945⟩,Z1565,Z2278⟩,⟨⟨Z368,Z2902,Z368,Z368⟩,⟨(R Z1079 u150 150),Z4008,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u65 Z1682 65),(R u112 Z2466 112)⟩,⟨⟨Z596,(R u112 Z3300 112),Z596,Z596⟩,⟨(R u90 Z1306 90),Z4135,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1860,Z2601⟩,⟨⟨Z745,Z3550,Z745,Z745⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2830,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u148 148),Z3942,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1585,Z2320⟩,⟨⟨(R u106 Z451 106),(R u121 Z2942 121),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1120 7),Z4031,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u106 Z1733 106),(R u112 Z2483 112)⟩,⟨⟨(R Z628 u69 69),Z3327,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4163,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1895,Z2630⟩,⟨⟨(R u1 Z806 1),Z3639,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R u112 Z2054 112),Z2745⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2847,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3966,Z1004,Z1004⟩,Z1619,(R u106 Z2360 106)⟩,⟨⟨(R u43 Z490 43),(R (R Z3205 u122 122) u125 125),(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u71 Z1156 71),Z4070,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1794 u107 107),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z668 70),Z3390,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u6 Z1925 6),Z2650⟩,⟨⟨(R u90 Z873 90),Z3756,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u90 Z1518 90),(R u106 Z2148 106),Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2770,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z882 90),Z3823,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u90 Z1525 90),(R u106 Z2158 106)⟩,⟨⟨(R u7 Z286 7),Z2855,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z3971,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨Z512,Z3211,Z512,Z512⟩,⟨Z1172,Z4076,Z1172,Z1172⟩,Z1800,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z677 70),Z3427,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1385 60),(R u70 Z1941 70),(R u60 Z2655 60)⟩⟩,⟨⟨⟨Z35,Z2794,Z35,Z35⟩,⟨Z924,Z3905,Z924,Z924⟩,Z1549,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),Z2889,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3991,Z1057,Z1057⟩,(R u1 Z1650 1),(R u112 Z2411 112)⟩,⟨⟨Z563,Z3257,Z563,Z563⟩,⟨Z1207,Z4100,Z1207,Z1207⟩,Z1837,Z2577⟩,⟨⟨(R u71 Z720 71),Z3501,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2813,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3929,Z951,Z951⟩,Z1571,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z2907,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,(R u112 Z2471 112)⟩,⟨⟨Z607,(R Z3312 u124 124),Z607,Z607⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4148,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R Z1876 u5 5),(R Z2617 u179 179)⟩,⟨⟨(R u112 Z772 112),Z3560,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1457,Z2023,Z2712⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2835,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z984,Z3949,Z984,Z984⟩,Z1595,(R Z2328 u125 125)⟩,⟨⟨(R u106 Z460 106),(R (R Z3050 u107 107) u124 124),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,Z2488⟩,⟨⟨(R u6 Z641 6),Z3372,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1356,(R Z1904 u69 69),Z2639⟩,⟨⟨(R u65 Z830 65),Z3651,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1502 u26 26),(R u57 (R u43 Z2080 43) 57),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2781,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3866,Z894,Z894⟩,Z1535,(R (R u106 Z2167 106) u122 122)⟩,⟨⟨(R u7 Z295 7),Z2859,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3977,Z1035,Z1035⟩,Z1630,(R u112 Z2371 112)⟩,⟨⟨Z527,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z527,Z527⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,(R Z1820 u164 164),Z2541⟩,⟨⟨(R u7 Z688 7),Z3446,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 Z1395 60),(R u70 Z1949 70),Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2801,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3911,Z929,Z929⟩,Z1555,(R u60 (R u43 Z2233 43) 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2895,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1661 u161 161),Z2422⟩,⟨⟨Z575,(R Z3261 u125 125),Z575,Z575⟩,⟨Z1214,Z4107,Z1214,Z1214⟩,Z1846,Z2586⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1433,(R u71 Z1991 71),Z2689⟩⟩,⟨⟨⟨Z162,Z2818,Z162,Z162⟩,⟨Z958,Z3935,Z958,Z958⟩,Z1576,Z2303⟩,⟨⟨(R u65 Z405 65),Z2911,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4020,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1718 u42 42),(R u112 Z2476 112)⟩,⟨⟨Z613,Z3320,Z613,Z613⟩,⟨Z1322,Z4153,Z1322,Z1322⟩,Z1881,Z2621⟩,⟨⟨(R u112 Z784 112),Z3606,(R u112 Z784 112),(R u112 Z784 112)⟩,(R (R Z1477 u89 89) u125 125),Z2040,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2839,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,Z3953,Z995,Z995⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2351 u42 42) u48 48)⟩,⟨⟨Z477,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z477,Z477⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u43 Z1760 43),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3378,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1366,(R u6 Z1914 6),Z2643⟩,⟨⟨Z845,Z3689,Z845,Z845⟩,Z1510,(R u121 (R u106 Z2098 106) 121),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2785,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3897,Z903,Z903⟩,Z1539,(R u43 Z2181 43)⟩,⟨⟨(R u71 Z301 71),Z2872,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z3981,Z1043,Z1043⟩,Z1636,(R u43 Z2393 43)⟩,⟨⟨Z535,Z3243,Z535,Z535⟩,⟨Z1190,Z4088,Z1190,Z1190⟩,Z1826,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z697 7),Z3472,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1406,Z1958,(R u60 Z2664 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2805,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z937,Z3915,Z937,Z937⟩,Z1562,(R u106 Z2264 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2899,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),(R u112 Z2463 112)⟩,⟨⟨Z579,Z3294,Z579,Z579⟩,⟨(R u57 Z1234 57),Z4112,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,(R Z2592 u122 122)⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,Z1442,(R u71 Z1999 71),(R Z2697 u124 124)⟩⟩,⟨⟨⟨Z188,Z2823,Z188,Z188⟩,⟨(R Z974 u148 148),Z3939,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1582,Z2313⟩,⟨⟨Z421,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z421,Z421⟩,⟨(R u7 Z1113 7),Z4027,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u106 Z1727 106),(R u112 Z2480 112)⟩,⟨⟨Z622,Z3324,Z622,Z622⟩,⟨(R (R Z1344 u59 59) u155 155),Z4158,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1889,Z2627⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u112 Z2048 112),Z2738⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2844,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3961,Z1001,Z1001⟩,Z1616,(R u112 Z2357 112)⟩,⟨⟨(R u43 Z484 43),Z3198,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u71 Z1152 71),Z4064,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3385,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1372 u89 89),(R u6 Z1921 6),Z2647⟩,⟨⟨(R Z866 u26 26),Z3743,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u90 Z1514 90),(R u106 Z2144 106),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2790,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3901,Z913,Z913⟩,Z1544,(R (R (R u43 Z2191 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z309 71),(R (R Z2883 u64 64) u184 184),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z3987,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2398⟩,⟨⟨(R Z552 u140 140),Z3247,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,Z1831,Z2568⟩,⟨⟨(R u7 Z706 7),Z3491,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u90 Z1413 90),(R u7 Z1968 7),Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2809,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3925,Z947,Z947⟩,Z1566,Z2281⟩,⟨⟨(R u1 Z370 1),Z2903,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1684 65),(R u112 Z2467 112)⟩,⟨⟨Z599,(R u112 Z3304 112),Z599,Z599⟩,⟨(R u90 Z1307 90),Z4136,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1866,Z2610⟩,⟨⟨Z751,Z3553,Z751,Z751⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2004 71),Z2703⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2831,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3943,Z978,Z978⟩,Z1586,(R Z2323 u125 125)⟩,⟨⟨(R u90 Z453 90),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1122 7),Z4033,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u106 Z1736 106),(R u112 Z2484 112)⟩,⟨⟨(R Z631 u69 69),Z3328,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4164,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,(R Z1900 u69 69),Z2632⟩,⟨⟨(R u1 Z809 1),Z3641,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1490,Z2060,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2849,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3967,Z1013,Z1013⟩,Z1620,(R u106 Z2361 106)⟩,⟨⟨(R u43 Z493 43),(R (R Z3206 u122 122) u125 125),(R u43 Z493 43),(R u43 Z493 43)⟩,⟨Z1158,Z4071,Z1158,Z1158⟩,(R Z1796 u107 107),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z670 70),Z3412,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R Z1926 u166 166),Z2651⟩,⟨⟨Z875,Z3817,Z875,Z875⟩,(R u90 Z1519 90),(R u106 Z2150 106),Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2771,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z3824,Z884,Z884⟩,(R u90 Z1526 90),(R u106 Z2161 106)⟩,⟨⟨(R u7 Z287 7),Z2856,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1031,Z3972,Z1031,Z1031⟩,Z1625,(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨(R Z522 u107 107),Z3231,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1174,Z4077,Z1174,Z1174⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z679 70),Z3441,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,(R u70 Z1944 70),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2796,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z3906,Z925,Z925⟩,Z1550,Z2223⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2890,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3992,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),(R u112 Z2412 112)⟩,⟨⟨Z566,(R Z3258 u125 125),Z566,Z566⟩,⟨Z1210,Z4101,Z1210,Z1210⟩,Z1838,Z2579⟩,⟨⟨(R u71 Z721 71),Z3505,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1429,(R u7 Z1977 7),Z2683⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2814,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3930,Z952,Z952⟩,Z1572,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),Z2908,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R u112 Z2472 112)⟩,⟨⟨Z609,Z3317,Z609,Z609⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4149,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R Z1878 u5 5),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u112 Z775 112),Z3598,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1462,(R Z2033 u48 48),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2836,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3950,Z986,Z986⟩,Z1601,Z2329⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3158,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u43 Z1751 43),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3373,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1357,Z1905,Z2640⟩,⟨⟨(R u65 Z834 65),Z3661,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1506 u26 26),(R u57 Z2081 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3868,Z898,Z898⟩,Z1536,(R (R u106 Z2168 106) u122 122)⟩,⟨⟨(R u7 Z296 7),Z2862,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z3978,Z1037,Z1037⟩,Z1631,(R u106 Z2372 106)⟩,⟨⟨Z532,(R (R (R Z3236 u59 59) u64 64) u191 191),Z532,Z532⟩,⟨Z1184,Z4084,Z1184,Z1184⟩,(R Z1823 u164 164),Z2557⟩,⟨⟨(R u7 Z691 7),Z3469,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1402 90),(R u70 Z1950 70),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2802,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3912,Z931,Z931⟩,Z1558,(R u60 Z2243 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2896,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z576,(R Z3263 u125 125),Z576,Z576⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,(R u71 Z1993 71),Z2692⟩⟩,⟨⟨⟨Z163,Z2819,Z163,Z163⟩,⟨Z963,Z3936,Z963,Z963⟩,Z1578,Z2304⟩,⟨⟨(R u65 Z409 65),(R u57 Z2926 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z4023,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1721 106),(R u112 Z2477 112)⟩,⟨⟨Z616,Z3321,Z616,Z616⟩,⟨Z1334,Z4154,Z1334,Z1334⟩,Z1883,Z2624⟩,⟨⟨Z786,Z3610,Z786,Z786⟩,(R Z1478 u125 125),(R u112 Z2042 112),Z2729⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2840,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z998,Z3954,Z998,Z998⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2352 u42 42) u48 48)⟩,⟨⟨(R u43 Z478 43),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1146 71),Z4046,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u43 Z1763 43),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3380,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1369 u89 89),(R u6 Z1915 6),Z2644⟩,⟨⟨Z849,Z3690,Z849,Z849⟩,Z1511,(R u121 (R u106 Z2100 106) 121),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3898,Z905,Z905⟩,Z1540,(R u43 Z2183 43)⟩,⟨⟨(R u71 Z302 71),Z2875,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z3982,Z1045,Z1045⟩,Z1637,(R u43 Z2394 43)⟩,⟨⟨(R Z549 u140 140),Z3244,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1191,Z4089,Z1191,Z1191⟩,Z1827,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3475,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R u7 Z1962 7),(R u60 Z2665 60)⟩⟩,⟨⟨⟨Z88,Z2806,Z88,Z88⟩,⟨Z939,Z3916,Z939,Z939⟩,Z1563,(R u112 Z2267 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2900,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4006,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R u112 Z2464 112)⟩,⟨⟨Z580,(R u112 Z3298 112),Z580,Z580⟩,⟨(R u57 Z1235 57),Z4133,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,(R Z2593 u122 122)⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,Z1445,(R u71 Z2000 71),(R Z2698 u124 124)⟩⟩,⟨⟨⟨Z189,Z2824,Z189,Z189⟩,⟨(R Z975 u148 148),Z3940,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1583,Z2315⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R u121 Z2936 121),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u106 Z1730 106),(R u112 Z2481 112)⟩,⟨⟨Z625,Z3325,Z625,Z625⟩,⟨(R (R Z1345 u59 59) u155 155),Z4160,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1890,Z2628⟩,⟨⟨(R u1 Z800 1),Z3633,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1483,Z2049,Z2739⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2845,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z3962,Z1002,Z1002⟩,Z1617,(R u112 Z2358 112)⟩,⟨⟨Z486,Z3199,Z486,Z486⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3386,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1374 u89 89),(R u6 Z1923 6),Z2648⟩,⟨⟨(R Z870 u26 26),Z3746,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1516,(R u106 Z2145 106),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3902,Z916,Z916⟩,Z1545,(R (R (R u43 Z2193 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z310 71),(R (R Z2884 u64 64) u184 184),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z3988,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),(R u43 Z2399 43)⟩,⟨⟨(R Z553 u140 140),Z3254,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1200,Z4096,Z1200,Z1200⟩,Z1832,Z2570⟩,⟨⟨(R Z709 u143 143),Z3495,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u90 Z1415 90),(R u7 Z1971 7),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2810,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z3926,Z948,Z948⟩,Z1567,Z2283⟩,⟨⟨(R u1 Z376 1),Z2904,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1685 65),(R u112 Z2468 112)⟩,⟨⟨(R Z601 u5 5),Z3305,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1309 90),Z4138,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1869,Z2613⟩,⟨⟨(R Z761 u48 48),Z3555,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1453 u61 61) u157 157),Z2005,Z2704⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2832,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3944,Z979,Z979⟩,Z1587,(R Z2325 u125 125)⟩,⟨⟨(R u106 Z454 106),(R u121 Z3036 121),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,(R u112 Z2485 112)⟩,⟨⟨(R Z632 u69 69),Z3351,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1353,Z4167,Z1353,Z1353⟩,(R Z1901 u69 69),Z2633⟩,⟨⟨(R u1 Z811 1),Z3642,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1491,Z2064,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2850,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3968,Z1019,Z1019⟩,Z1621,(R u106 Z2362 106)⟩,⟨⟨Z495,(R (R Z3207 u122 122) u125 125),Z495,Z495⟩,⟨Z1163,Z4072,Z1163,Z1163⟩,(R Z1797 u107 107),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z673 70),Z3415,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1382 60),(R u70 Z1935 70),(R u60 Z2652 60)⟩,⟨⟨(R u90 Z876 90),Z3818,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u90 Z1520 90),(R u106 Z2152 106),Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2776,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z886 90),Z3825,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1531,(R (R u106 Z2164 106) u122 122)⟩,⟨⟨(R u7 Z292 7),Z2857,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1032,Z3975,Z1032,Z1032⟩,Z1626,(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨(R Z525 u107 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨Z682,Z3443,Z682,Z682⟩,(R u60 Z1393 60),(R u70 Z1946 70),Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2797,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z926,Z3909,Z926,Z926⟩,Z1552,(R u60 (R u43 Z2231 43) 60)⟩,⟨⟨Z315,Z2891,Z315,Z315⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),(R u112 Z2416 112)⟩,⟨⟨Z569,(R Z3259 u125 125),Z569,Z569⟩,⟨Z1212,Z4104,Z1212,Z1212⟩,Z1839,Z2580⟩,⟨⟨(R u71 Z723 71),Z3506,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R u7 Z1978 7),Z2685⟩⟩,⟨⟨⟨Z141,Z2815,Z141,Z141⟩,⟨Z954,Z3931,Z954,Z954⟩,Z1573,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u65 Z396 65),Z2909,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1705,(R u112 Z2473 112)⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4151,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,Z1879,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u112 Z778 112),Z3599,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1468,(R Z2035 u48 48),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2837,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z990,Z3951,Z990,Z990⟩,(R (R Z1609 u64 64) u160 160),Z2337⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3178,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3375,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1358,(R u6 Z1909 6),Z2641⟩,⟨⟨(R u65 Z837 65),Z3663,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u90 Z1508 90),(R u57 Z2083 57),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3895,Z900,Z900⟩,Z1537,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u7 Z297 7),Z2863,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z3979,Z1039,Z1039⟩,Z1634,(R u106 Z2374 106)⟩,⟨⟨Z533,(R (R (R Z3237 u59 59) u61 61) u191 191),Z533,Z533⟩,⟨Z1186,Z4085,Z1186,Z1186⟩,(R Z1824 u164 164),Z2560⟩,⟨⟨(R u7 Z694 7),Z3470,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u90 Z1403 90),(R u70 Z1951 70),(R u60 Z2661 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2803,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z933,Z3913,Z933,Z933⟩,Z1560,(R u112 (R u106 Z2260 106) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2897,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4003,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R Z2434 u107 107)⟩,⟨⟨Z577,Z3292,Z577,Z577⟩,⟨(R u57 Z1231 57),Z4109,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3522,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,(R u71 Z1994 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨Z164,Z2820,Z164,Z164⟩,⟨(R Z972 u148 148),Z3937,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1579,Z2309⟩,⟨⟨(R u65 Z412 65),(R u57 Z2927 57),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z4025,Z1105,Z1105⟩,Z1722,(R u112 Z2478 112)⟩,⟨⟨Z618,Z3322,Z618,Z618⟩,⟨Z1336,Z4156,Z1336,Z1336⟩,Z1884,Z2625⟩,⟨⟨Z792,Z3611,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),Z2043,Z2730⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2841,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z999,Z3955,Z999,Z999⟩,Z1614,(R (R Z2355 u42 42) u48 48)⟩,⟨⟨Z480,(R (R (R Z3183 u58 58) u61 61) u190 190),Z480,Z480⟩,⟨(R u71 Z1148 71),Z4047,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3382,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1370 u89 89),(R u6 Z1918 6),Z2645⟩,⟨⟨Z852,Z3696,Z852,Z852⟩,(R u90 Z1512 90),(R u121 Z2107 121),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3899,Z907,Z907⟩,Z1541,(R u43 Z2185 43)⟩,⟨⟨(R u71 Z303 71),(R (R Z2880 u64 64) u184 184),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z3985,Z1048,Z1048⟩,Z1638,(R u43 Z2395 43)⟩,⟨⟨(R Z550 u140 140),Z3245,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1194,Z4090,Z1194,Z1194⟩,Z1828,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3488,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,(R u7 Z1965 7),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2807,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,Z3921,Z942,Z942⟩,Z1564,Z2276⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2901,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1681 65),(R u112 Z2465 112)⟩,⟨⟨Z590,Z3299,Z590,Z590⟩,⟨(R Z1237 u26 26),Z4134,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1852,Z2594⟩,⟨⟨Z742,Z3547,Z742,Z742⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2002 71),(R Z2699 u124 124)⟩⟩,⟨⟨⟨Z190,Z2829,Z190,Z190⟩,⟨(R Z976 u148 148),Z3941,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1584,Z2317⟩,⟨⟨(R u90 Z450 90),(R u121 Z2937 121),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,(R u112 Z2482 112)⟩,⟨⟨(R Z627 u69 69),Z3326,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4161,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1892,Z2629⟩,⟨⟨(R u1 Z804 1),Z3635,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,(R u112 Z2051 112),Z2742⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2846,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z3965,Z1003,Z1003⟩,Z1618,(R u112 Z2359 112)⟩,⟨⟨(R u43 Z487 43),Z3200,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1155 71),Z4068,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z667 70),Z3388,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,(R u6 Z1924 6),(R u60 Z2649 60)⟩,⟨⟨Z872,Z3749,Z872,Z872⟩,Z1517,(R u106 Z2147 106),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3903,Z919,Z919⟩,Z1546,(R (R (R u43 Z2194 43) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),(R (R Z2885 u64 64) u184 184),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z3989,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),(R u43 Z2401 43)⟩,⟨⟨Z554,Z3255,Z554,Z554⟩,⟨Z1202,Z4097,Z1202,Z1202⟩,Z1833,Z2571⟩,⟨⟨(R u71 Z714 71),Z3498,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u7 Z1973 7),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2811,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z949,Z3927,Z949,Z949⟩,Z1569,Z2285⟩,⟨⟨(R u1 Z379 1),Z2905,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1687,(R u112 Z2469 112)⟩,⟨⟨(R Z602 u5 5),(R u112 Z3306 112),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1312 90),Z4139,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R Z1874 u5 5),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z763 u48 48),Z3557,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1454 u61 61) u157 157),Z2011,Z2707⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2833,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z3945,Z981,Z981⟩,Z1589,(R Z2326 u125 125)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R u121 Z3038 121),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u7 Z1126 7),Z4035,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,(R u112 Z2486 112)⟩,⟨⟨Z633,Z3352,Z633,Z633⟩,Z1354,(R Z1902 u69 69),Z2637⟩,⟨⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R u57 (R u43 Z2076 43) 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2853,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3969,Z1022,Z1022⟩,Z1622,Z2363⟩,⟨⟨Z503,(R Z3208 u125 125),Z503,Z503⟩,⟨Z1168,Z4073,Z1168,Z1168⟩,(R Z1798 u107 107),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z674 70),Z3417,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R u70 Z1938 70),Z2653⟩,⟨⟨Z878,Z3820,Z878,Z878⟩,Z1522,(R u106 Z2154 106),Z2767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438093 ok2438093)
