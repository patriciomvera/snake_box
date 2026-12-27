import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 26940786663461) (lf 139653010145376) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 123709890961617)) (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 8560262142083443753096) (lf 130307900137643)) (node (node (lf 102814874558611) (lf 1867909) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 123708011454623) (lf 131952670539816) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 122060556427418) (lf 140203706269886))) (node (node (node (lf 1220741) (lf 3244331) (lf 1220741) (lf 1220741)) (node (lf 101716168319113) (lf 16644964464) (lf 101716168319113) (lf 101716168319113)) (lf 112713432342723) (lf 128108474179749)) (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 1679437) (lf 130307900350637)) (node (node (lf 4093878293) (lf 14630469639) (lf 4093878293) (lf 4093878293)) (lf 11511056563710617518104) (lf 745555) (lf 9445818463007429755056)) (node (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 69823350956087) (lf 8389369933) (lf 9482770506747171700928))) (node (node (node (lf 7379382255801213173892) (lf 3178809) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 13893181639) (lf 130857454854310)) (node (node (lf 10671546515) (lf 3506545) (lf 10671546515) (lf 10671546515)) (lf 132504104607919) (lf 14832738501) (lf 69826438291535)) (node (node (lf 2214846487) (lf 12885426193) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 14899937430) (lf 17249018089)) (node (node (lf 125905692598437) (lf 15704997946) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 69825364451407) (lf 3482023))) (node (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (lf 90673421238059478307651620) (lf 99135754527527676485877828) (lf 136904835915977)) (node (node (lf 101715631349897) (lf 3359103) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286613) (lf 16040730831) (lf 140203773485231)) (node (node (lf 14966579351) (lf 15302066200) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 136904298930377) (lf 2089087)) (node (node (lf 96218610196643) (lf 15302459464) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 140202699612319) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3359011) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 2031844) (lf 31338833158153) (lf 31338833158153)) (lf 6644342851) (lf 8302034753247350751392)) (node (node (lf 1812127763) (lf 3359067) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 113813212455107) (lf 1071986469458493610)) (node (node (lf 120407194820755) (lf 2031749) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 132505178595533) (lf 132507192107217)) (node (node (lf 123708011454617) (lf 100067638165556) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 6510321755) (lf 141304358969585))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 17047683198) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 918844288368394372) (lf 1892455)) (node (node (lf 810733705035423876) (lf 3359079) (lf 810733705035423876) (lf 810733705035423876)) (lf 62125695688745) (lf 5436448837) (lf 132507057823917)) (node (node (lf 10537361557) (lf 1867911) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 6107586579) (lf 811059)) (node (node (lf 11476983971) (lf 15302311990) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 139103053766861) (lf 3162371))) (node (node (node (lf 630813) (lf 3522875) (lf 630813) (lf 630813)) (lf 129205167055019) (lf 127007486173379) (lf 1908841)) (node (node (lf 1253401) (lf 3506547) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 1695823) (lf 140203907735787)) (node (node (lf 4228112411) (lf 1867793) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 1777753) (lf 16712016057)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 123710025195727) (lf 3178761))) (node (node (node (lf 1695879) (lf 3457353) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363446580124630417428) (lf 14966972615) (lf 9372026984762366017710)) (node (node (lf 53328528793629) (lf 16644243480) (lf 53328528793629) (lf 53328528793629)) (lf 33539064504349) (lf 1117015867454455960) (lf 1720444884563640414)) (node (node (lf 127005338443943) (lf 139651399532616) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 1843297) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 131956831289446) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624713411) (lf 9445746396616225063072)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 129206375243971) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 10200743943) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 123709085556937) (lf 141303419347177)) (node (node (lf 8265006124671624741008) (lf 15302295604) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298010295745849426076) (lf 6241869853) (lf 141304358904001))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 1026932878649892996) (lf 108203214782563847118798918)) (node (node (lf 10256524826167014998022) (lf 3195245) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 62126769446953) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 12684894365) (lf 2031751) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 1531274456747098132) (lf 2040037)) (node (node (lf 29140078338083) (lf 16644489270) (lf 29140078338083) (lf 29140078338083)) (lf 69823216672815) (lf 1135028616763637916) (lf 3227907))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 1646665) (lf 62129453998121)) (node (node (lf 84628054252200188107210760) (lf 3219847) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8855301943827497287824) (lf 6375989323) (lf 132507192058063)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 53332287234073) (lf 1153058409375531192)) (node (node (lf 56628003282983) (lf 15302393920) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 17114603743) (lf 3244301))) (node (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 128107668906183) (lf 136905372803273)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 1712209) (lf 1974385)) (node (node (lf 53328528777241) (lf 100066832859176) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 12765570287955625000986) (lf 141304358887647)) (node (node (lf 127005875298467) (lf 16644784218) (lf 127005875298467) (lf 127005875298467)) (lf 11806208974138999439392) (lf 53332555800609) (lf 3424537)))) (node (node (node (node (lf 172037) (lf 3424553) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 16108044400) (lf 101716168335525) (lf 101716168335525)) (lf 4899512387) (lf 15906709733)) (node (node (lf 1220629) (lf 3408225) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 4093878299) (lf 12214919222) (lf 4093878299) (lf 4093878299)) (lf 35737953542185) (lf 8265082710607389065360) (lf 9445818464107210014896)) (node (node (lf 6644080675) (lf 16644472884) (lf 6644080675) (lf 6644080675)) (lf 35738356244511) (lf 8389402717) (lf 141303956250817))) (node (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1342104577880981547) (lf 12027628456416746422278) (lf 131407277777095)) (node (node (lf 10268893331) (lf 3408241) (lf 10268893331) (lf 10268893331)) (lf 91882494649641645356941328) (lf 15906480331) (lf 62129856897103)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 14967054535) (lf 138555109966004)) (node (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 69825498701915) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 44535120453641) (lf 128108608659625)) (node (node (lf 119307280507017) (lf 3441021) (lf 119307280507017) (lf 119307280507017)) (lf 3557187603) (lf 7449862223) (lf 140203773485287)) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 15101272217) (lf 208915598639164)) (node (node (lf 56628540203047) (lf 16644571200) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 14967070927) (lf 3162383))) (node (node (node (lf 663569) (lf 3391829) (lf 663569) (lf 663569)) (lf 1433647) (lf 8560262142083443769540) (lf 8855486620552901755048)) (node (node (lf 10404368998033204142098) (lf 14630469637) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104703966975552176150) (lf 53331750395977) (lf 62129856913489)) (node (node (lf 87046200935750735069642768) (lf 123156577386536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311901) (lf 122610379350171) (lf 140754603065534)) (node (node (lf 8486322021408760414342) (lf 15705309280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9445602264933595545776) (lf 12986944728738332016672) (lf 3195163))))) (node (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 15436906598) (lf 57727112241189) (lf 57727112241189)) (lf 1597507) (lf 141302345474265)) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 1663051) (lf 131407411765419)) (node (node (lf 120407060603027) (lf 15436128358) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 101553901283135817486237712) (lf 13577312605488242360368)) (node (node (lf 106113677893785) (lf 16644374568) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 120960977551514) (lf 141304359002361))) (node (node (node (lf 1351813) (lf 3260715) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 138554572243056) (lf 128105521160357) (lf 128105521160357)) (lf 125907571876035) (lf 15906676933)) (node (node (lf 99516071190675) (lf 3162467) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 5436448843) (lf 139104127639757)) (node (node (lf 6241361941) (lf 15033171975) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 680003) (lf 974931)) (node (node (lf 87650737709102135901454371) (lf 109963377180726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956079) (lf 8389369885) (lf 9482770506747171569856))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167038635) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 12282159251) (lf 3359091) (lf 12282159251) (lf 12282159251)) (lf 106114751766697) (lf 15906480325) (lf 69826438291503)) (node (node (lf 4228128799) (lf 14630469649) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594024) (lf 14497136790) (lf 17249018073)) (node (node (lf 6641602578041397330052) (lf 131953878499386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372703) (lf 69825364451359) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 99135754527523827993837576) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 13893198023) (lf 140203773452495)) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (lf 35738222026805) (lf 123709622395033) (lf 69826975227967)) (node (node (lf 100616656707747) (lf 131954818023496) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 17114587343) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3391779) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 16913301628) (lf 57728185999397) (lf 57728185999397)) (lf 5570617411) (lf 9445746397716005191840)) (node (node (lf 5570224147) (lf 3391835) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 120410416455883) (lf 129758144315562)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 123709085573321) (lf 141303419363561)) (node (node (lf 7084274890716363292816) (lf 102266661453876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472861) (lf 68725987057755) (lf 141304358969569))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412634141899923931268) (lf 61029942616163)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 7315529805) (lf 9298240007368016167116)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 5973368853) (lf 679987)) (node (node (lf 93469629776035) (lf 126456051843126) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 139103053766813) (lf 3187075))) (node (node (node (lf 630829) (lf 3277119) (lf 630829) (lf 630829)) (lf 129205167022243) (lf 15503777987) (lf 62129454243913)) (node (node (lf 84626873552489231146975240) (lf 3252619) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7084346957107568115856) (lf 5436465227) (lf 132507192090831)) (node (node (lf 6375596059) (lf 1867921) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 6510288969) (lf 16711884985)) (node (node (lf 30239321546787) (lf 109964048269376) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 140202833862875) (lf 3227913))) (node (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 53328528793625) (lf 138548666662936) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 1794139) (lf 1720444884563640382)) (node (node (lf 127005875314855) (lf 123159932829786) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568176) (lf 53332690051105) (lf 3227927)))) (node (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 16644882534) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 6913024067)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 129207314784459) (lf 68727060930605)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 132505178579145) (lf 141303419347121)) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (lf 9298023808193998979228) (lf 68725718605901) (lf 141304358772929))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (lf 25841543503907) (lf 1630279) (lf 108203214782563847118798886)) (node (node (lf 10256632915856606773254) (lf 3309933) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 91880723694654925561987088) (lf 14027432139) (lf 9298240007367613317292)) (node (node (lf 14832378013) (lf 16912539772) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 1531272257321074708) (lf 2039989)) (node (node (lf 29140078370853) (lf 138550679928886) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 1135030266232406172) (lf 3260675))) (node (node (node (lf 1417373) (lf 3440961) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 84628054252200188107194376) (lf 3375485) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3691421747) (lf 7449731147) (lf 132507192058031)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 1549291054346862616) (lf 2072701)) (node (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 15101321375) (lf 3260685))) (node (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (lf 15906218149) (lf 128106595147913) (lf 136905372803241)) (node (node (lf 50031738740763) (lf 12214902838) (lf 50031738740763) (lf 50031738740763)) (lf 34638441930791) (lf 53331750412361) (lf 62129856946281)) (node (node (lf 53330676293661) (lf 105564391079976) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 12765570287955624935450) (lf 141304358887615)) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 12986944728738600517712) (lf 3490073)))) (node (node (node (node (lf 303109) (lf 3457321) (lf 303109) (lf 303109)) (node (lf 101716705222823) (lf 2031850) (lf 101716705222823) (lf 101716705222823)) (lf 5167947843) (lf 130307766132933)) (node (node (lf 3556941843) (lf 3440993) (lf 3556941843) (lf 3556941843)) (lf 16040452267) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 6241361947) (lf 12483354682) (lf 6241361947) (lf 6241361947)) (lf 35737953542169) (lf 8855378520966094717072) (lf 8892402629997261095088)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 6510321693) (lf 141303956119745))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082665643) (lf 113812943986883) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3441009) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 14027432133) (lf 62129856897071)) (node (node (lf 8117414157133615939732) (lf 11274616849) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 14967054487) (lf 8523800679)) (node (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 647175) (lf 3227973) (lf 647175) (lf 647175)) (lf 4094009381) (lf 48933703852101) (lf 136905372803303)) (node (node (lf 119309428007063) (lf 3473789) (lf 119309428007063) (lf 119309428007063)) (lf 3959873587) (lf 14027448523) (lf 131407411994831)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 16711885001) (lf 1711436585126035516)) (node (node (lf 88858040197222780681601030) (lf 138551351017536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548590) (lf 17114587355) (lf 3211535))) (node (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (lf 3288719403) (lf 8560226109437932765320) (lf 9150666052579047833768)) (node (node (lf 87421711769747) (lf 15033171973) (lf 87421711769747) (lf 87421711769747)) (lf 93696104730988573316399126) (lf 62127843418185) (lf 62129722695761)) (node (node (lf 87046201075363972919820304) (lf 15302197288) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570810925) (lf 122610245001371) (lf 140754602934462)) (node (node (lf 8486322024707362447494) (lf 131956428636256) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9445602264933595545760) (lf 12986944727638820388896) (lf 3244315))))) (node (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 1917156) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 123709622460577)) (node (node (lf 1543675923) (lf 3227993) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 50032947060803) (lf 130857723322570)) (node (node (lf 120409073885339) (lf 1917061) (lf 120409073885339) (lf 120409073885339)) (lf 101167352037526) (lf 101553901350691461298487312) (lf 13577312604388730732592)) (node (node (lf 123705863938201) (lf 138549740404776) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 122060489179290) (lf 141304359002353))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 99516339658901) (lf 3195235) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 5167996997) (lf 139104127639725)) (node (node (lf 85837127663781805736280084) (lf 15033491552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974297) (lf 679955) (lf 974899)) (node (node (lf 11208532131) (lf 119858981978166) (lf 11208532131) (lf 11208532131)) (lf 69823350956063) (lf 123709890977997) (lf 9482770506746634698944))) (node (node (node (lf 630801) (lf 3391803) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 15503794375) (lf 127558852591782)) (node (node (lf 12282224791) (lf 3391859) (lf 12282224791) (lf 12282224791)) (lf 132503030833321) (lf 15906611405) (lf 13503521126143398363182)) (node (node (lf 6375612447) (lf 15033171985) (lf 6375612447) (lf 6375612447)) (lf 9150418326558640242840) (lf 122060287819926) (lf 17249018041)) (node (node (lf 8412526040113556504708) (lf 16644522042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117047) (lf 12913153249393756454942) (lf 3547567))) (node (node (node (lf 1302663) (lf 3408201) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 99135754527527676485877768) (lf 128108608430249)) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608782372) (lf 14966972619) (lf 140203773452463)) (node (node (lf 8191210140627843104918) (lf 15704719384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 136904298930329) (lf 69826975096895)) (node (node (lf 127004935774371) (lf 16644636744) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 17114587295) (lf 3522835)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 17047519358) (lf 57728186064937) (lf 57728186064937)) (lf 6644392003) (lf 9445746397716005126304)) (node (node (lf 5570256915) (lf 3440987) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 129206509478091) (lf 130857655943338)) (node (node (lf 120409073868947) (lf 17046741118) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 132505178595529) (lf 141303419363537)) (node (node (lf 8264866511433774596240) (lf 105565196386356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401697964) (lf 53332555816989) (lf 141304358969537))) (node (node (node (lf 581639) (lf 3309873) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 1026930679425286276) (lf 57731273482279)) (node (node (lf 30238247673875) (lf 3424615) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 6241755205) (lf 9298240007368016167084)) (node (node (lf 14832345243) (lf 1917063) (lf 14832345243) (lf 14832345243)) (lf 136902151184567) (lf 6241804309) (lf 1666396739890462770)) (node (node (lf 1351717) (lf 15704965174) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 1135030266232520908) (lf 3195139))) (node (node (node (lf 9887797121271134814212) (lf 3350935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 15503843527) (lf 62129454243881)) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855234388183685070992) (lf 6376005711) (lf 132507192090799)) (node (node (lf 6375596055) (lf 2031633) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 6510288921) (lf 141303956185305)) (node (node (lf 56627600613411) (lf 119859653066816) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 123710025195679) (lf 3178765))) (node (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 119311039013063) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608667668) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 53330676293663) (lf 139648178307096) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 52233044189211) (lf 1720444884563509310)) (node (node (lf 100617059360931) (lf 15302606938) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568160) (lf 53332690018385) (lf 3277079)))) (node (node (node (node (lf 873787397950718084) (lf 3227943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 138553901154406) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 120410416439491) (lf 1639371844329504812)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 35737953558553) (lf 132506252353741) (lf 132506789224625)) (node (node (lf 2617548835) (lf 15704948788) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 68725718605853) (lf 141304224555201))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 56629748359235) (lf 108203214782563847118569510)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 91882494582086001678942224) (lf 13758980293) (lf 1957999)) (node (node (lf 12684861589) (lf 17046757502) (lf 12684861589) (lf 12684861589)) (lf 136902151184565) (lf 1531274456344330260) (lf 2072805)) (node (node (lf 10773096719422698307588) (lf 139650191573046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 96111964126363120197550110) (lf 1826911) (lf 3285391))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 48933166964805) (lf 136904835916005)) (node (node (lf 88520954929301) (lf 3391869) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 6375989319) (lf 140203907735759)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 15101272265) (lf 208915598770268)) (node (node (lf 56628003266595) (lf 15705047104) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833775) (lf 140202833862863) (lf 3293453))) (node (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (lf 15906349229) (lf 128107668906181) (lf 132506789159081)) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (lf 93696104730989123407855654) (lf 62127843434569) (lf 62129856946257)) (node (node (lf 53330676293657) (lf 109962437656616) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 12765561280206010400794) (lf 141304358756543)) (node (node (lf 6715398561535624495238) (lf 15302656096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197630113) (lf 12986944728738600517664) (lf 3522841)))) (node (node (node (node (lf 565253) (lf 3162411) (lf 565253) (lf 565253)) (node (lf 97318121824393) (lf 16913350780) (lf 97318121824393) (lf 97318121824393)) (lf 5167980613) (lf 15638241477)) (node (node (lf 3556974613) (lf 3473761) (lf 3556974613) (lf 3556974613)) (lf 12819226791) (lf 981897982156300482) (lf 139104127639781)) (node (node (lf 2214830101) (lf 12885426183) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 8855446076609906966672) (lf 9445818464107209818288)) (node (node (lf 3422871587) (lf 139650057355316) (lf 3422871587) (lf 3422871587)) (lf 35738356211759) (lf 68725987057741) (lf 141303419248833))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (lf 129204361732267) (lf 13490512067) (lf 131407143297191)) (node (node (lf 10671562903) (lf 3457393) (lf 10671562903) (lf 10671562903)) (lf 106114751783081) (lf 14832771277) (lf 69826572574799)) (node (node (lf 1302559) (lf 12214255633) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 14966907031) (lf 8523800631)) (node (node (lf 125905692565667) (lf 15302344762) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 69825498701903) (lf 3416479))) (node (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (lf 7315234853) (lf 48933166948361) (lf 132506789404873)) (node (node (lf 101715094446217) (lf 3506557) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 14027448519) (lf 131407411994799)) (node (node (lf 14966579355) (lf 119856968712216) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 14564270233) (lf 17249050861)) (node (node (lf 88859811084653856798556166) (lf 139650862661696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548574) (lf 14967070879) (lf 3244303))) (node (node (node (lf 1319057) (lf 3473749) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 8560262138234951729288) (lf 131407546245323)) (node (node (lf 102815008792731) (lf 15033475168) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 106113677910169) (lf 126455112319016) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 122060556427466) (lf 1153061708313116862)) (node (node (lf 8486322024707295297670) (lf 16644833376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595480224) (lf 141302345490641) (lf 3277083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727649128485) (lf 16107995248) (lf 57727649128485) (lf 57727649128485)) (lf 5033730115) (lf 9445746397716005191888)) (node (node (lf 1812111379) (lf 3277145) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 1486230763086635074) (lf 130857723322538)) (node (node (lf 102815008776339) (lf 2031621) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 123709085573325) (lf 141303419363565)) (node (node (lf 123708011454621) (lf 139649252048936) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 1810525) (lf 141304359002337))) (node (node (node (lf 73735) (lf 3457325) (lf 73735) (lf 73735)) (node (lf 8560118009301034123428) (lf 16913465468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 810733704834072708) (lf 3309923) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695688749) (lf 7315497035) (lf 132507057823949)) (node (node (lf 10805813403) (lf 1867783) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 6107586627) (lf 811091)) (node (node (lf 11476967587) (lf 123157516910646) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 123709890977949) (lf 9482761497348356702400))) (node (node (node (lf 368669) (lf 3440955) (lf 368669) (lf 368669)) (lf 129204361715875) (lf 13893165251) (lf 130857387475110)) (node (node (lf 6715326495144419672198) (lf 3424627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132504104607917) (lf 8707854109071898132676) (lf 132507192090855)) (node (node (lf 2080595991) (lf 15033573472) (lf 2080595991) (lf 2080595991)) (lf 9150449853405299277976) (lf 14899789974) (lf 16712016089)) (node (node (lf 8412526040113757855876) (lf 138550948364346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200686117039) (lf 15101321435) (lf 3383707))) (node (node (node (lf 1433735) (lf 3424585) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 114912455614661) (lf 136905372803301)) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782356) (lf 16040714443) (lf 9372026984762366017742)) (node (node (lf 1318945) (lf 131951596797976) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 136903761928345) (lf 69826438225983)) (node (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228129) (lf 9371954918371161129118) (lf 3162391)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 15705358438) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13356277955) (lf 9445746397715736690848)) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 120410282221763) (lf 1941613)) (node (node (lf 837756402579759250) (lf 139271) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 132506252353743) (lf 132507191877809)) (node (node (lf 8265006124671624773776) (lf 123157382692916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697948) (lf 8389369947) (lf 141304358904033))) (node (node (node (lf 1122439) (lf 3375413) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 1026932878448541828) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 7315497029) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 2031623) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 1531274456747098180) (lf 2072825)) (node (node (lf 29139809902627) (lf 131953610063926) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 1135030266232520860) (lf 3219847))) (node (node (node (lf 1286289) (lf 3375425) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8855301943827497320592) (lf 7449747535) (lf 140203907735783)) (node (node (lf 6375858207) (lf 2031761) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 5973286937) (lf 141303956185273)) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 15101321423) (lf 3195149))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 114912455614601) (lf 128108474212521)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 9372026984762097385646)) (node (node (lf 35736342732825) (lf 98967321215016) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (node (lf 127005338427555) (lf 15705260122) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779502624) (lf 53332690018337) (lf 3408153)))) (node (node (node (node (lf 73733) (lf 3408169) (lf 73733) (lf 73733)) (node (lf 89464347826477860678565896) (lf 139653412798566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1613893) (lf 1594330349826490402)) (node (node (lf 84672462880915) (lf 3375457) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 129206509461699) (lf 132507057873125)) (node (node (lf 1946378261) (lf 12214255623) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (lf 35738356244535) (lf 6510321741) (lf 141303956250849))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 40134926082057) (lf 40134926082057)) (lf 1342097980676988962) (lf 56630151028807) (lf 108203214782563297027211302)) (node (node (lf 100615582834835) (lf 3309935) (lf 100615582834835) (lf 100615582834835)) (lf 91882494649641645491191824) (lf 14832738507) (lf 69826572574823)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 1531274456746983444) (lf 1876149)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 96114251522628260181950494) (lf 53332690034767) (lf 3293443))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 48933703852103) (lf 128108608659657)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (lf 3557187619) (lf 7449731143) (lf 140203907735727)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 16711950553) (lf 208915598770236)) (node (node (lf 56628540137507) (lf 131954281152576) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 140202833862815) (lf 3326221))) (node (node (node (lf 401425) (lf 3375445) (lf 401425) (lf 401425)) (lf 8707709976289488486564) (lf 128107132035209) (lf 136904835670185)) (node (node (lf 10404224882845128286226) (lf 12885991488) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93696104730989123407855638) (lf 62128917192783) (lf 62129856946225)) (node (node (lf 87045020344130017658339344) (lf 119858042454056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311917) (lf 122610379350219) (lf 140754603065566)) (node (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7121298999747529801888) (lf 12986944728738600452128) (lf 3162395)))) (node (node (node (node (lf 1122437) (lf 3195179) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 17047568510) (lf 128104984289447) (lf 128104984289447)) (lf 11953832472922519257092) (lf 15638241445)) (node (node (lf 3557007381) (lf 3490145) (lf 3557007381) (lf 3557007381)) (lf 16040452263) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 6241394717) (lf 12886007872) (lf 6241394717) (lf 6241394717)) (lf 35737953443865) (lf 8855446076609906933904) (lf 9445818464106941382832)) (node (node (lf 3422904355) (lf 102266795671606) (lf 3422904355) (lf 3422904355)) (lf 35738356211743) (lf 68725987057693) (lf 9482770506747171700960))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 127007083520195) (lf 130857454854342)) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (lf 132503030849705) (lf 15906513101) (lf 69826572574767)) (node (node (lf 2214846491) (lf 12215001142) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 14899937478) (lf 7986798647)) (node (node (lf 99517413531813) (lf 126456320278586) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 69825498701855) (lf 3449251))) (node (node (node (lf 647199) (lf 3211591) (lf 647199) (lf 647199)) (lf 7315365933) (lf 48933703852041) (lf 132506789404841)) (node (node (lf 119309428007061) (lf 3539325) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286629) (lf 14966989007) (lf 140203773485263)) (node (node (lf 12819095703) (lf 123155503644696) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 16711884953) (lf 141304224653533)) (node (node (lf 88859811120685952352403462) (lf 123158724870216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751483038) (lf 140202699612367) (lf 3260687))) (node (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 8560262142083443769480) (lf 131407546245291)) (node (node (lf 120407194837147) (lf 1867781) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 123705863954585) (lf 15704850472) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187757) (lf 999920078253801626) (lf 1153061708313116862)) (node (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 123710025113761) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea4467880c97a305d418d83ec979f04e42d98bcd80ae0e4a5e5c03d01d52f262268646978f060c2004bc589da137c38f4bc38e3213843904bc189321b6c3424aad955a17e25dfc03d01d92ef634f862697770b94419c8cd10652ee609383fa976f108c20a4bb582ba0d625d9c6990d3601625d8c24306ad1f663ec8062975f12343424bad8b961dea5d5c5b50ef52ea60b385fa974f167c5d2c37d0eb12e8e146828b05e92e861d98b9f8b7e1db25cec12305cd1f5602688930fa92e6e09b86088c0b18143904b998b8e14fa5cbc44516191eb63d68006972b18d405584330a891f3e159804d0f9e20aa42dc8cb10b52e4e13f827d05e92e46124835690b3234442c4b8f8cee159c3a84093812604a40534b8d834e07125c5c03d01c52e260d48356970f00f42b380ea970b162c3aa4b838db21e025c0c6b50f012dfe39f81d70c2a18ca5bec6770ab61d425bdc24b06ad2de62ed878082a30544093818c96ef19dc3a84b758f3a145c38f4b738dfe1d5c565c8d511711ab61af83570256294a354c6a915951aae35580570d592176467885c96e307ac1804b6f85b60eac1a64b6d873626821eec1f106110f6e1ee806b07b52dae1e68a688443088c110848096d30f0c05d830296cf27041b289d496cb12fc28c4b6386260b6c1cb82f4918b23143964aa980662aa25b0c6d707a21de25afc2d505a6267a5aec3d70bca1dea5adc93100e12d660af85468fb3233c3ec4b578822127a5aac7810eee0efc3d34b5385aa0b923c1c7830eed21ee466887a8fe323343f84b5185a62c1c1868b5090cf23344334b5191b220fc17b48558022025442a4b4f8db21dda5a6c6b50d0d2d2e19d83f6969307943204a7f91d21c0c45ec8bf117921fe43f8a7f05cd2d1e1cd876a968b19a439047dd8fba018a252c4a5090d2d0e55685f4913f228444f4b418022043442a4b3f86d61d6259ec6ef0d092cee56b875896732b5c3b44b378bea1d6459ac8d511312cce03e807b017e0ccc0754b3185a60b92597c6b50ed12cb604e82e89657074c3194b218a9613fc2f9404f9642013a3dec1d30e5a18cc3de88c496530bd4593c8e7107f233441f48ad919a22b2592c0bf065603aa028c0bf01d5013e028804f0b66171c2d84b2386c21d62590c72f129d2c7e15886fe963b1ad438d4b1b83e2191a58cc1f10c892c5e24f857c90ab127c2c247c58f8a215258ac49f0b052c4e27f870496230e5c17b47ad91a21eb2526ca4d00c52c3e1b183ec961b199431f47cd8f9a0132585c1eb15f92c2604e853094930e541ab47ab8f562922583c3750eb12c1604e82e691c3018c36287e1112622da3b7c39b0edd21ae467886a871f104425a842e871b0e3c029838c8f8f1d6446987c711c228fa560c51515812c0e19481eb04592c063698aff83de190257ec32906012b7e2268ade95f7112c57d863f0a8e1b4c36880c500e12bee009844b0c7e191436981f495f3155c4fa4af7898210ba57ac6d30e3d2bce18e803701a52bc62dc89f08b57054c0af83fc8b5316ac2d4477f878e1b5c3bf4aef878a1dea576c18901d52bae2b1860e95a7110c31f483195a620c2574c721052a1c5a573c1e104552b960f1830490d322fc4344ae38b9e2b86220854495bf1b4431f4add87421daa56dc1c90c812b663aa8ad794fa234a56ac6c914cd2b4e46b8816952b1cf41d0876c876b018c1da87df116a212a267c4cd099d1f8e00e801915291eee03187bb0fc52b461b5834c959f103c2274acd821a0d7a565c6a700b12b265388906958f1cec36087689033233440c4ac58f7e1d62561c4450a852b063538720957f0f1419147bf8f7e20ca55ec7bf10f52aee1dc8302957307ac3204ab78bc62ad637187769567111431f4ab186160c0a557c769155b29f444b4aab954a1fba554c29d00e1295e52b88e0954f2a9442844cf899e1da2552c8d710612a8e2e385408fe722843f94aa18ba21dea54fc4450a892a761b08358907720ec471884e8fef233c3fb4a9b8eda13643b547db80c603e43ed87f991a21fe254cc2c907fd206e1b287588f831f0440d4a978bb212642c24a958b3214da549c329060d235646b88d48f7b1ef44554a918b6a1502191c32306052a3e2ee8546951b0cc41824a8b8936161241cc7c510712a2619e82c904592a1e4178a858f8e23843b547c38f8621fa541c2e9150321fc53fc8a1106d21e646b887894fb238c4704a7b8bb6151a53cc7b501f129de2c58758902b232c40a4a758696210e3e3884294e7006c00c82e894e31cc447f4861888a1912411c8cb10c11ebe03187db0f5e207c11b47b58ffa1ed4411823694df0b541b582e49153238c4544a6989d629a2536c24b0d1929ae0f286630c8929a6150807094cf1e243bb4a658972160a531c7850eed22be45f88ae94c30f4c2f2878094bf04342c04a5d83a60bd252dc4c50d092966364877894af1f1c43b45a98b52016252ac3d106bd294e343868d04ea12e402c4a51853a06aa527c6e10d0d29363ed8a4b809a1f3e3d787ce94931ea40034a4789361a2a522c007009a1ea446787cc8d4b238c41d46a38d4a1a8c02c4a43893229062ef857c947f1cf41d5876a947b0dd43ab4a3b888a14fa51cc495082928de0eb81d9146b001c03187ad11a21f6a519c7db00c51efe3df88d8946310443424a2f817e150a516c1eb0c89) (q (ReplayFast.packedGroup 6 0x234c53e88d9106621ec1cd83ad07560ebc16a836b14e62d4c6058bd705ce06bc04d809d123a152431d851d12831cc44e8463b8e62258228ecc110a3a30dc398863b1351247661c8941123a30d261ccc39185314743988c29135130e649b8911186930de2af87509843260c4fe83ab17b60c2c18e8c20983f307c4b44bdb8b322cfc46c883307360eac1ca82d506d60b9c04e89b112d22f6c4ec4c358836304e2de8c1288371f6420d8a3298671974559441b8f9a106c3d64c31888a151a617c25506a122563dd88950b8930b629185250f5930ae0d4824c952320f447282f70eda02ac5484c29867e157c3a8863b887202fc2a0854306060c142ec863b0782002c0fb4aa786c62a9a613c9dd072e26d2612c0bf158715745614c2383e211346034c2192d226c460fc39517b13076501886113c1306e17b89b0983303bc2c0441b8a46106c2974c178e6a2822567c2f717462b3c0584c1597ca26c2609c4cf0be5147649f851d1271304619f832d12a9081e37e82070e01303e2ad8480954f02745e88aa705cd3036120868698170b541b48c09813e0b9a603c00d001200ca602c7f9103e08dc1a8808701f1300e0bb85f68fb70a1c3ed4c0197f20d325ffc6130c2a28d25fec4450cba2fee363863e97f3202c4764bf78b36165c5254bd785aa2f5a5facbed17e7289c5f8c73114152fbe204801c950702745418b0897db1cd43978a0897d7148c29287aa97d32c844b3455189fe15442f94be7817e039a584c54d161114a629487b097cb02fc2a04be38a4e215a5f0c1770bf513e627c85f297bf260c5c38a2097bb0ac41f54bdb86562f6605f830297af0d9c0d982e497ab085c10a819503bd22c615888b0974314a429380f314692e3e35b8aaf16412e363e288ec970f0ac418c83ea96db0eac17b4b6b89ba14625b4c2a90e052d961d783ad149917e603c80750bf120ee158883a959f1fac3ee493582ee1ee44034933900205da498c86d090d24b616d82f491df23cc477492b93fa162c4f849298bc6179400644df89be13a423f492584961ab248fc4fd09ee293248dc29b053e06aa48cc1ef0c8d244e1258bb30d0d24365d98684921701bc272868d116a0932482c65d0c7d240e01a80310a8523f6063854291ef23bc47988e30e7626aa47ac39b07562682479c76d11c62db2477c9b7152a267a471c73d07561db203dc07b003d235e061830291a301fc13788cf84c61a1a466cb3f1321232e02a810e919300d40198646918f1a1445a86b2918b26c444981a90601229e0d388a6918726a4199896086270e5c18983ea917f126c20a48b58d0a09a4346483b8e7e20ea458c175063e0fc2453c265038520ee16d83970626074c17a883b07d5005647b8014914b23cc45a48a3921622c2450c8fd114d224e48488a4911f2434451488b920a2282426c8ef112501ce481888e80e32404445402f91ea2132011c023159d007e00f802e807f007c01f4041803e010200bc073002d00ee039803a802f009c00b403b804e00ea006c00d00e1002e0058070801300240384015923e005245ac919002922c64998014914f249400a48a592620052451c9350029228649680149127244c00a488f92560052445c9290029213648d801480cf019c00a406580ca005201ac035002900ce019801480d301a400a403180620052026c84d0099001e426800680c7224c03147b791261eda3e9c8b50fa51ee645a87b88f6722d43d947b191961ec2442c8cb1109203e465880e8fd7232c3f547cb91961f2a30bc8d10c2d222646888b090db2344436481f91a2207a3f0c8cf0fc12076467881c9027233c40947e7919e1f9a3ffc8cd0ffd215e46b88c48347235c0d1484991ae222a422c8d710891f9647187e48faf238c3eb482791c62222047c857011d202e42b88488feb215c3fa412591420492404c8a1111d098645f82608e5b232439647ff918e1cb23f2c8c30e59185e45286168fc3228c30b47df914e185a130c82704c1068e40581a28faf20240d141258ffe0492047c7e5011d018e3f080628fa71f7c031404d8fae01323e8c7d100991ee63e9804c800f1ee400347b78f6e001a3d9c7b3000d1ec63d8800695f7003457d4a37805628da3d4c01b0f512cce39e8ba095ef0d045c7477f806a2daa280c341170d10e61958b68856f1e443bf40b1805202c203bc077056d0ad603b82b4857301dc15c417780ea05da0bdc07502f505e603a8178856701dc15941b5803606d2059c0290165077601581dc83b700ac0ed41df8056077a20fc02d0871007600e841e807301e42804017802e00e2282c0790a09140e03c85028077005c01d4acf84ca2e3228fc08116c914762af8b328a3700d45674025804a2bda227c0810a3d10b601a844e80870094216402f805e010a28cc0810a310b36040851c814f020428d40218042029a03fc07f05990b2e03f82ca85a301fc168418b80fa062a0c8c07d032100fe017803e808300bc020418d80fa0632534c03514d1031e01880c683f700cc0fd41f5806607d2214c025085102a601080a8859f01fc16741c78046071a0c7c07d031d07e601981f883fb00cc0fe41f7806607da217c025085d10ae012842a8863009421841c5804607120e1c0230385054603e8150812700840494b57896a2d5a1c7c025071d2f4e2ab853e8f53184c30a8007036a) (ReplayFast.packedGroup 6 0xb540248047009606cc1b385990bf2026c2a5820918b61eec3ee8c710ff221d43e588150bee03e400b850306a21adc15686f9046a077c10842098d7a1b044d7896713c63094508404998ae237444f8c7511a629f43b482d506d623644198c7910ce21ec2cc8c8b0092027c175820b041206bc26b88591912316a42cc87b10b230b43ff8bef0a69135e2a584d70a6230b462d4c8b8ed20b541b5883318f20e6c1d683af17ef32245fb8c8691f3315c46e889f18ea234c53e876905aa0dac46c883318f2209c42183ad075e29bc1738bd7035e317c645858b11f131d62cc8c7499170dac16a883305ce027c3b482d506d60eb41d78c89180a316a644c6bd190f1cc45034c85886e18d2641c36b05aa0c7462b8c8191b231fe4198b0498af166459f4c4d94de315c6264c7d8006021c1b3823698f70ab434986fe98f3006400d82ea98ef06bc6254c7580f201d42fb4c73967e2cd42f9491f80f2247a633c7d511661a52627c04705aa047408a8c4d05d52a9e18d8aa69807128c5f8c72f17e12fde51987d317ee201c6014c438ab628ea61fc827112d307e1cd8b8786c62e1a5edc39b0ed90d9e16a8367189d243e639857c8947011463387530f460f944c189fd121e0c2c18e830f13622f6c4f884a318c12f6e4fe8599167e234c53e884306d60b5460f876d0ed60d341a58a9b0b6a16fc1438c3e921f27f41b582d517b6243c2cc8b3f11a6210c53e834d06961dac3b68287188516362c68c7497a30e6c1b18bd098eb03c42b84c7382ba160a601c91f180531c60bb87d3100d31be0f986468fcf07b418040b38fce02ca5cec2d517393136626835098db195c55947db85aa0b9c1a6834b0136052c3ed4b9d86d22e72635c4b114952a9e16a8aa698d30d44118868698cf305c5134001800208da5f0c91f17c131962a080bf12d1011602288f098c70db43ab825506952da635f8b6898b70ebc1d68a3289af133c26b846496db0b6c5b649438736245249dc4b30a3124ce20c852e922b0d940ba83ec91e326643dac731132101160228c3c890b12142b740458f6a2fd402288f112f224ec48a89770b16318459f83af07560eb41cd88d911a621ec4138a7d0b721da42908b090ade134c3ec8841064123c602287b517ea0c3c18e893318b627ac4d389fd12be23c43b6858f1285316e63089a513e225744788c598b32316a4a1cad7167d24ce61a8045063a0c64187830b0f6a2fd425183950e6218ec490cbd9135123c62da8c4689470eb41d782d513e224ac497894d0a4216e459f88d911a623743ff882714fa227c2b785710ed2134c20680f10f761f4c4378807090e05dc25185f6808b1ed416a8bf506d601144bc893b11e224544bb858b0b72318459f83af075a23644698833104e29f45a982e70ed223e6290809b0ffe15bc0cc8c58808b30d43da804517e917e62fc8c130bea1f6408e8932808b0b541b5804518c223e449089430b322cfc469884314fa0d2c3b5876d15360a1c2df87e298c3162c2dc8c5b967e2bc656b876c921f166459f88d314fa2bc43b6404598b60e6c1d683af05aa0dac2cc8b3f11b2234c46e8833104e29f444f8a7316a6302c5eb82e7035e026c04e8c5d0b7214843b4856f0ffe134c2068045000f121c437804d121e001a022c045094617dc0bb88010fb2317e398892698bb1cc44f64c5b875a0ebc16a836b0b322cfc46c88d313e2241c497894d1066209c53e85b90a422d4c17387690ade1ffc0d7809b18b3134c2068a34828f051c04480f898af05246204831850a08da10bc1b317ae0964418821698ab002c4494c5391ba227c2fa44f98b3a13e2628c19704a608da627c1b305d531360d7823698970eb41d782d506d616f46028a32988b06bc5224c4185aa2f5c17387b9010e1ff407c47b58f6a30f6514891d8e6228323dacbf5123a1ed461acc3b13f930a616a88d911a620cc3ff8843069a0d2c0d08237008e06cc53ac0f901360baa4bac2d506d61f8c54d88e711ca20cc46a884518162f5c59f834d0b4231043fb87cc8fc70b541b587d30fb21ff43f18b3f0eae16842d187cd17ae095453a882e8fc70b5446c88d31066210c620834c8f6b15ac16a836b0b322cfc46c88d31066210c53e834d06961dac3b682870b6a16fc2de8c430fc615242a5854d0f6a24ec48a89750fa61ff429f8c41088a0c2c4be87510d6e19c44c047b591b215ac1b587b5061e0c6431d8c35188e26823dac28710661ed23f1c599167e234c53e876d0b7a16fc3b5836b05aa210c1a58287069a2364419887b0ad61f8c6108c29127624543e98a330ffa03e404f82eb0a62065c6164c2990f630843b685bd0b7e16d43b58287106615ac16a8c45061e0c6418e8c29126e244461e4c29988e30a44d04c49813e0baa61ec7d314661ff461e4c478abe2f92622c76d0b7e1dac14388330ad61ed65a98bd7188206bc3da4c438b7a16fc2da8983187f166459f88d9106615ac1b58c3f0a921534497894d12d228cc3fc8c41061e3052620c2d518160b9c04d80f8987f166459f88d9106621ec16a836b0fc624bc4a68a330ff2308461ec0f9013e0bac29881af18593086292809b0a6124765fa8c21123a30ee39889f4987319c43a8491d923a30de398897a923b0e6c48e8940986b152428e491d923a0c74185863b075614743a38c36923b166459f88dd113e))) (q (q (ReplayFast.packedGroup 6 0x81c3488b650b820d9a20dc87b075a0ebc26787d916ca106c44184fb0aa51f864198bd71816163c64446f787560e542da8349167e161c2c786f70f5f0e6c4a046f78f36182c0c081870e6226a44f6832d0b02235c08742838f3631da013c55706d60b542f48c87004e1db447388e510f620cc45688d5108a31e459f875705160d2c1a686910236066c3dc87d514961f343fe882510e6317c2c786f70f5e08dc5f5805d0d7e0a0c3ff80f9000a026c3f0864d0c6a29fc01c845308ae14ca3d7c833035e0684175852d0ffd1bde02f806118fa03e2013c19b190e1bdc4698a7d0ed21af43a980270b1e148462f88d305aa1f94413856f081a120c53e87690d6a0eb41d78a3310da121c39884a1118e281237bcb3f0b1e009a379c6130ffd009e5c683ab004e0c74242c73113a227b44b0879b0a39009e1d683af06d60b5462f8a710336009c46c88d31066210c4138a7d14de0b9c5eb8769035e1af4519881f046e0d4408b8087149630143d68593174212120cdc7311291009e1b587570d222cfc1458a7118be0eb40138b650d7a1da447388e5106621142c78366804f0eb41d583af05aa2e7408d8835105e1f044218a7d06a21da435b86bd0dee1bcc0cd8237104a20840138062833706bc0cd820e83272fd44888bf71442064c3d78c9715551ebe3d7894d125e241c1b582d514222f9a600c20b12d12aae3d7894d125e241c1b582d50fc620bc64a47af86d60b543d78a1191b220cc64a47af87360ebc2a4894d120e0dac16a85e9167e1d5c14586910b461ee440385550ab205ec4f28969013a082c5558af28327064c18789b1063a31944b44193832628844a6892f120e0dac16a8a110b82170c5f388d911a620cc4218a7d14de2f5c1a58c4d035e1eba5f3c5c30b820dac16a8b3f051615b42c98595069a292c4058a3311da3132508ca21129a24bc4838a110fc6234a508ca21129a24bc483836b05aa2cfc3ab86910b461f8c427882f14220b9c105809912d20624600814b029a0d344238be7107e306a600c36b05aa25d46208c0118991f8e1b582d5108629f41a68c4d1536052c3f1420d8dfa08343804c658b6a2f920c9ca21129a24bc483836b05aa319441788391086237c59f875705161a440c989f10b82323a0c9c587075626c41d6894d1212241c2da85a30f9a2074551853f0afa1604061841301de00c41a88193046d31961d589b10b6a0dac16a820b18c92fde5fa891117ee32446348a20992f0c746494c6998d20dac16a8c958416324e2ac896899232fd41b582d512222884648876d11ca23544228b3f069a161c077858f13e2171c2c04c91872a0eac648830b063a26c45ec896899230eac1b582d518d20b9c04c89b1041625a40c48be6804f20540138bd4991f164c2ca8b64991b23542c78b3e9917234c413856e991316841b34c839016237a634c36b05aa20bc41c884314fa237c3b68769167e1d5c14586b50d7a286c3478691120e24bc4a68b65023631a25f3c32b17cd1cb63e1872c98ef06243054c7586362c125eec39b17b910ae234840f085529fe5198c5b14fd2e3618c8b8c98b321c401c4c538ba6173c6034c4d875a312635f876a8103062419583fa80fb05040bd404f989201f4040804f0c21312e0c485591649312603e80810c1d30a62e3860a86d30b541b48c4898232f944d04c038ab22f925fbcbef144227645c6c39b17ba2e343b64bef863227625eec36317b92f863818361054a0fda5efc555147528464ec836317bd244650889110f6929fe35f82a914fd0db62cc85f285170db410ac6930ead084e140828b042901de10a821304ae01da53fca7f0ed52846488899893c715745f2493d83a624b249bc615039a18ca488c045187923e659a85f690cf314c59f4859913e17da3dfc5f3028a17ea37cc085016117e613f82148bdb068411b44a390660b9a022c4a3008a30ea2c6c3af075a1f6443885a10b462d9463d8693055a194401c870086cf1f54412836b05aa313211ac6910df901162518045186d012646a883c808b300c2518045009231841b582d5190631642da85bf0b7a166459f88d911a6235441f8a7d0ed60d9c2958937046a157c1878a9086cf00a4015891105f60d9a295c2d511a6210c1a58287069a23644198c7900c61f4c51988250ffa30a42928c2d01f206bc62444d78f7e2cfa024c36b05aa0e541cd804911ea166459f88d91066082c4ac833317b1082e18e8b0480930eac3cc80490b6a320c2cc8235041624441b3cc47122d08d649b8c471279082e1d585b50b72135c16a836b167e23644198c7911a6210c46d88bd10f61d9c2de83ad075e316c3ee87f906ce082c04d809f01f20d442958693055a08d43808c2d0f6217b43ff84090a5d14ae16a8b3f11a6210c1b583af013e16f462d87f90b72026c07c8351075a1f4c40388d9106631e446e889f0736312c5f081a10a561ffa26bc9af188e259a105cc7905d6082c10281af185a14c42f68703190d0d9e16a836b0b7229bc1738bd7181631da104c7bf05cd01261d5836b1906304462b88dd113e31d447c80490b16317c4698a7d0ed20b5446c883318f2237444f882707360eb41d785210b1a1ffc2b78bf719121034025893118b501261d58395009224445ec89168093315c46e889f18ea234c53e876910862364419881907360eb41d583af06d6) (ReplayFast.packedGroup 6 0x2404486406592020192018c901006101a648080688067240401949039202240a01ac9010069232648088c88d53240435446ad92021ab25d9c901176516a648085a880b3240402c4a539202294a351c9010d4532de09c812d06b532d625a849c9967099412644cd825e0ff20efc4cd03bd32c619483b916e129be339875089af135c5374caf8dba1f0a656c6d90ef11c26384860c9957197c55c4adb8d6a2b6a654c5dd0a81329e2168546994b180c2c04ca3818a0c22604cc0903ed3286087858098130a7c60440cd82ea033264fc59914e21cac5844c9d89321b2c342408b8cc6022a64dc57d193313b43424c978dbe177c3c04145828605143b64c958c7a151a649c64705fe151a648c7810e161dea647c32b017e2aea644c0bf0ab22a8a63ec3cf0f0131e639d891098ef0a740fb4c6985620dd45b94c6591aa2142522c289148906760ce819505c9291613e83ea810b02145224c5b8b1e1d62627c5210b1e14c2622c4ff0e050dc61b882e51883095c1f5408f8136023a61cc6c90f4d30be2cc8b06985309241af4c1b89aa18c2608c85111aa2c1a604c2970d0d30162ac854097ef09243464be789d614fa5eec2a107c129561248a5497430dd41d082d3061a239c4768833107e1f1417282f5172708045c6c37507d52c3e127835c955706cc622437386e63022540c30d072e2c3a53fc76d15362252538c375013a1664173883311b22c1a508c5570a812426271854692032404398890892eb1e6461c49478aae1d42448c2090ead220e0fa8646829b1cf41d982f7029a1db210ac37b042921fe2dc876d0ae20e54077835890e716843aa41938aca064a10bc521042d20de08585850d060d7a10bc09d042d20d65c987028fe715742a047e3857a0a8a3f0c1e707820c1a3e1c2490d0d1ebe1d082f48e2b1adc5b9431385620c4a37bc3bf0f1a1dea311c7e511a5185e0ad83d88b8b1a8434f80588b1b015402986b08a6719c4240452b8a421624584451d90fe14ca242c51708fd117e28b8610883704b41ae440986b2099c1af436786ca20ea0b7c37902de0fc2156c15703150a0e4a3800b00122282102c5810b0a04e425b8058805b00b45258204815f1cfc35287e505ee0bd430980ad015e28da10bc36b0b1e08461738a810a6108363c98aa0840f0564063420589aa077e0a78a32828f0bdc14482f8811707ac198822a809f19bc01e847c803f2fd4488801f009e324a040c00b001a00c2027c94d120e15241b5839b075e0b542f4831d013a082c41788371072210c3f988df167e1d5c2c785a10b4615544f2803715e6033c0bd880110061fdc5258147185d007e504805b12220d245fa875301020e343ce804f07560e5404589b1003e25a20c9c18901d9022e02d891106922fd43a98081071a1e74027836b05aa032401f809d0416242441b88390fe6237c59f808b0b0e163c4f289f10a9e2bcc0b38c2881671704563408b80b6064c488408197ea016c48881df0102022c504408187360eac1ca8080811715241b5839b07560ebc1ca82d50bd2027410589d9106e20e43ce87c30fe6237c59f87570b0e163c34789f10aaa27942e38af30166022c0b3853307fa183420b87150c4d077e504839b07560e5402d891103be02064ec879d0101077e5fa836b07360eac1d7839500b60b5448885e9019202741058909129e276441b8839007e1e743f988df167e1d5c2c3858f0d1e27c40c989e50a9e2bcc059816707fa184430582c10a1e145438a85cd001a10a431341a18d8e19020c9c79d009e145c33484810c46109c38b87210d6a0b1c02c81870c22183c2c385b516722cfa040c9b1010225a2059c94d063a20dc3f98ac9006e12c457980b3023e05ec50988030c9e085c52540b3806e20dc3f9831d15e6033c4d8816701560ff41ee82c70385022e01b831d15e6033c08f817b011602cc400401f83120cac1ff826d072204e409a861101da145c00f41258a4215c202dc001007330dc4c14027833206d2000cbf51222064c0138c870072155c538819b00020c74187836b05aa17a462f805b11b2236c469887b103222f44218a7d06960d34626876b1536052c35b852b14661f643ee856d0a42207c44188150ffe068430b823703be10240d98693055a14bc2a986510422117c382405b80020c641878c5f063a16d45f3863b041a3042000c19b14e20dac16a805b024a29c4000884f105e2f741024001967e168c14585a10faa20941b5858f05aa210c53e87e3069631340004205967e168c1458a710b421ee4448836b0b1e016c16a85e9041617140a5814d069a211c41f82f70909016e02f805b00c217044ba412591b2234c419884314fa29bc5eb834b069a31340d7814b046e209462f80628073155c0138c8705aa0dac37b88d9106631e44698a7d1086236c45e88dd040e0c741d685e918be066c31d80390d221a4c10282830b82316c5b2881f013e313c07881248507081c18e85b5075618ec1068be511e9083631d879b0a3a3172102c5b50b0e0a0c3d7403985aa0dac4198c7910f60c743b383ad075e08342678c5b0b1a1f64438888306ce148420d80390ca22dcc63d820506d2292a20dc4a909f6154c2974367875e0eb444a42078ece0eb41b582d50bd229c462f819b0dee236446d88d3106622f44218a7d0416302c53782e717ae06bc04d87e10836)) (q (ReplayFast.packedGroup 6 0x26426b4c15f012d33c638f871909e21a3c67885f2856b094415a4d678e2e24ee26d893a9acb239451f4d6387560b6c17d47b58e661ed259cc7550e7a2ce257ec1e715f935862ad8cb29abf2d1c56b8cdc9abb07941154d5b83e619026a5c55b1a9535660b186410c7e13a45544d5784e20d5a0cfc19f046d29464a5849b09260414086805914a2019a5edcad717b5238653e88270eda1da42b7828d09a62382576c33f15d935564a586710a2e15844ba8607067e0cf401f8d538a6611fc20780249aa319c42b084789a9f262c16d89889a9b12dc24f4d4b947611ba6a0c30d162134f631187549a730c3418c8970920326344c58365120131c60af83d894e316142be812d021d11be398872f0e6614fc2a08d450e8229c46998d351a72138c6598413090234f43c0815f155231c40408299052611bc05c803d120606ac0e3805704e6350424f446f929614fc20984e30a8235143a287410e621cbc399846f007e081c00782270b02071425b8d4980a616ca69ec72f0e6214fc2a08d4514e234e420984e30f1a2fc439987731a9201ac05e81590dd61604341858706be264439889bd167e236443d8d3c9a930204370829b093e015402b84b7072616041ab8d47812a043a6a2c94b0ef6346c3bb4a7197e234ec39887330f1a2f9c53888d89a870c541cb89149a831e04343815f053202025f3c99116a32c1c4e84a7197e21cc45028a7110f62d42040c94b001202025a8c94b1a761504055878d0e621ccc4c889d11a7a2f9405e80b913522d441ca878117ce1b840404d3f932627dc4e98c9f12c534f6398873313ea26444e88c9f12c134ee2cc858f13d511be4a58081120634ec063446b88d611bc2634d3b98e21f9a69cc5410e5e16142be8159012a04b42d9810f098a252c3988a050d0a0e1466584eb001a01c269bc24506ad34d669a85850afa04b425e85b29a6b136c25982cc9a670e3c2c2857d025a13042d94d3183ce0c02066c09d063603320c8c18f032204bc01e80e88d5b252c12486ac9a5f04d41c94d2d8daa178c3bb4d2b87aa349a694c5e30dbe1dda693c6e10ef1349619f83fa9a470a843754d1d888214fa68bc47d08fe12ec2174ba18f1634745504a718e5e2e841ca8a71142a1cfc4d983c5079e31c44ed89c71a2e27fc3c58d1c9a2f178c399872f1336348c5f28d169a471ccc397899b0abe345e553896a94e31c943988d170bc629c439f8d230eee1b7c5024d238bc61cc4399878b0f1a1d0c4fa899113a226a44858be512c1348634786851409345e3988ba11a2e280a68fc293045934764a585570ba215043bb853f1a37057c5344d1798e21cfc39889a898e3252c1eb83d51552002c0068009120602043a5830497432e845f3c5e30ef61e043a18be697431cc43978a0b0e661cc45388ba10f161e343a28d1718e21e0468d830302c2301c0f681e71a4226443988bd913a21c9468e87311a3d34863478c091409347e1ba8725147a2364419820b12c134764bc890b12a1346e39f89a89a3300f41174d178e7e345a638cba10e861d143c6878b0e7e1c94398872f0e661dc46388ccf1a2f0c044d44ced807a08b2667c29f180d31c663889b3198b03142a04c718a82031405e8989134e26844858954980f252c6034ba18ef61cfc5d0894b0bca24a40058009114a00cc018830897431de439886e1140929c63988a02803f0b7400f400183fe000202dc76100b5011616e80448dd31cf45d046e7929604a402c45af8dce01bc37445ad8b5a01542d7401f83fe007a000c7610001016e16e805a808b1d8402244898912333a10bc2d5042d01d603a8c708f5f1cf43d7490b863629c23f0c4ed1215077e3698cc480f301e40ef45ed86521f8212ac2550bd930ae14b8c2a9967138c67641a7834e32ca103c095040d345623e84dd090101ce4a5800b001200340394d139296002c004800d00292b4e5698d1192960024006800b11912aa64a58aa8980f002c603494f8fea22024a5c94f1295343e1d5892c96630c345984d0d817e0c94182494f8e62253a685c55d090134261b588909a0f027418882e686270d941894d058b7a2b1a681c36b0ead3406125868699ff07ac05f830499fb078c1804cfb801e008267cc57b06b10be616982f899ef1af43814cf596761daa679c5990ea933c659a8754993f0c6c64f4cef8b722a52676c413085933ae2d1875899d3168420e852e99cf1cf45d08a9499cb1a4c15786fe99c715bc3aa8ce189063382176c09d05d93386347868499bf2af46274cdd86ca1d5a66dc37707d5336624d857c945b19645164cd782d617d266ac25907d5334e086835c99a304342c14ccf8d3e109434284eb0829333616487189977196465d4c77860a31dc181438584961a2a1c1c383070a0162528c67d04e629443564ccb87a233263708780998f09241ab82a10d0d09fe13f8c4886df1d543ac869106de1f32294c4c502720162293c5270a51331632f8cc383d21902660c5e5197f0f243bd4cbd8dca24fe1e38778914b24fc0058009001a2292140c76b153605141408a329977197c35949398a2e1e74308484d9272002c0068009109932e6169830d05e924064b789931312265c4c6883b13150816480820498a724046294081920202022e2c9010b89308e4808c22980f240460349139202244a492c9011249019e4808066921b) (ReplayFast.packedGroup 6 0x276a087c61d021d1886475889f13022c844e5410f821e18843f08a049ccb17242774b0f87962c3a3f0c4110d16389451883550b0a058c3f04e6384861a2a730c00b1c65397e2ed8e5d14d21dda72ec5db0a7d18863108e5b8c3a009272cce250486395e343868b09321bba72ac15f0101043e30e810e9ca715dc34284ed0ddd2406480899a9ca3271459f89989c9f169c02c4e4d8c0213ba1f1c06d07c5388615087769aeb1e4c6ba47e189da0032087ca050c42043c2bb8e4d02c6009400987e1001926161b189849ba30dac1b2898c927b20fc4e28983142624f44d84a23854237421f1c06f07c526164e389b313b62854511883b1309275e5b38758821f1884012838f00221614096815b021d188630e8620930326bc4c089d70dd2265a310c6211c960e3c34583550b05232e33886610ddd188630e86211c960e3c7108e4d11961f842be48cb871e232a726c2a10d09392e30e8a049c9300242728cd083bb06740ee4a19941e1adc50c4e479c32287c3b688e511aa27e450e85990eb137be16a8dee9c8b151c29f855f040d390e5ab8a289c831bb46884429896a10442144e3f938a28a402d89989c7b27144cc82d5069938ee16a8363069938e648889c89c6f28ac39d8a149c6b01bc1ec4e338bb2003400489029c63111c01a48838cc6220a717c9b1061a2762465c583001a0024465842e91170034004888a9c5b284c39d8a2882530254103812901d9389e39d8a029c3727441ba89909c33388c4da873f142d2d5e39e89b08c4338640098e1b1c4e18847148e2d0016042c0b1857f16ae124c12584290d0e195c33486ee9c5b0a74715c245035538a61e883d30015389e70d838f070a281270dc61d1c35389615082990d0d386e009842f071e015470d4e238e761cf44d5471d8f3a1c7270dce1b1c43058c0ad857e9c37003c70d4e1f922226f2094c129021d2b4616a8ad09c3b03a4075812f004124a61e289289c37043c2c14e198c3a0e3c2ec857c9c2f16644fa4e15947a1d542cc89ce9c2712ec2144bff820a04d41ae40af815e1f941d88bfe9c230164249890c9c1f1a1c34c8bb31c1b0e0c6bf4e0b82be05641af4e09853a0f826b1c73d1ac5381e02a8057072138163ce8d749c070e9c1d48a32911f002c4474e0187820ffa6ffc2c90cbe08b26fec6cb0d9a02026fdc71d0e2e0a3c131866b059535760dc8d5c95d7145c5754dd983ca37626fcc63f0c8e19640fa42ef8182151a0dfc1bf05dd37de29f8541089a02f4040475d8eba1a1a6fac6590c8137ce14e81f49be30f5c2eb878084cf05741af8bb504ce093a522c1f30612291429e89189bdf0dac6818ded99060d326f5c1e7060d37a61e28da69bcf0af41124de583ce0c226f1c1eb10c137862258034948b328c1848d89148a37540184ca387ae328a6efc37507d93776226877f07960f346884ddb999e19126ecc6590c89375e06283c30611375622586469ba70ee41ac4b0b83d60ca432f8b0a80fb01f40674b0b9a362c2a6e8c2930e39223e004800d111d373e04083049b9b1b7436d80809b971b4436980809b931c7c38b826f0595371e40787d09b8b17940628c94849b126c1264dc38db2222a6e0c44b089a002401a4c1990360d342c38c1884d708b4115826b059d36fe36f878098d7015409780a70c112abe32081f315a5291637186e5010124a63d38776902724a42a3462f8d9a0afc38d4389955e17da1c3c58f0ae90dc61c4838700b108062c0857d020a124c02c41dd86ea29141f582e506e208040ee8813036902161d0873d0c5e184c042428186ea214c46c88e7171a0fb451e8b0704b20a0408f8c6a855b18441568606810b0dd418682d30ed6239c47288ed106620fc46a87c505ea0bdc5838a3d06e20b9c0ce812309620212123c247001536f637287789b770e041bf80589b73195c5694db787720c0266ac25f19a9310612d8c409b6b21145b7494b8d961b340044529929614a2102c94b0409314e4a58c528b8b252c2e24c239296308a489c94b122524964a58924921b252c486400b9296002a004c94b001100364a5800c9253252c49446a992961aa23bfc94b0efd2ece4a58bb295f7252c57d45a9929616a201fc94b007d01064a5804094d3252c534405992960162529c94b14a51a8e4a586a29b671ed44cc8db18e6e28226d7c5230a4a28da6d6c94b06ae0d64121810500b136ae4a58c070012003400580350c85014619780509b5309c40e24da7865e2f6262ac94b001a31525adc94b0bbe17845ad4da5929636942f285e3001136964a585e50bc6002c49488929b4728941d089d68e13182c30784bd014d0e0e4a583828e0f1c1c3844d1b92960c143228d1b0c81368656586fc9b3f139c2c28a7b0afa36760968d469b370f441ab829b0f012ed60b18bb49b330a7c0fa4d978022003c2178057038909363458685053609326cac94b00160024006802e9b270a641264a6f867a1e645374d9189c6104c24e4d8f8b4e16026c6c013092e093a6c5c6630c81218633288609b13030c1844d878376246a6c2c6e50f01351e0ac8d469b07194c3204d818b1e1d526bfc10506b935f612186869af7173c68e4ced8cea33b26bcc79d1999204e409880c9aef0ddc15783ea9aeb06243074d738882157423f4c93889a324a6b8c6d50eed35be33a87209adb03040324d6b8e66)))) (q (q (q (ReplayFast.packedGroup 6 0x36b2281c8710a0530066dd8b90969b0e0c6d645a98b520802155c2ab19b513561be8cea88171354205841e93d31e740c48aea81a302ac068493d8186231621e80348bf332244bc457789fe27a200fc735003e28a211bc5a30b421f3200fc7370bf208dc2bb89c5144e38b44cc801f06d60b544a6892f120e0c2c194832f13b225a41cd822398fe0a0200fc2371332286c2bb89c5144e007c30d822311ca23546818e510d1e161c7738b3d1936124c73c8c551c4a235c7364223846e17e450d82f11426007c51086b70aee271430d8e2d0ed62d1c3b4839513b216d446b893d118a088c749493d89363b9c66c88758b0a04b42e242379426007c51086b70aee271432489b1075628fc47388e5115a23544228b7f0e6e27145138a21129a241c50d89991ca20a2c6818ad10a0a12c4347811b04621a1c34587d5093220943778279046d17e600f8577138a38b402d8737133102de05b803083db30242fc81ed1cad11c62a384710a81007e51487370aee286c34b866b1c5a289c4e2801f1221118e3dd887508c5007e4cc89c505aa0dac4c18e2d003e2d34419893d1912300249ec98313620c3c49e4b4d908e239c1a5876b04622d322fcc1a9181114161b582d5069511960e885f888c7118c23284a90a09186e30d810e9d5f0dac3e345778c3215da724cdbb1ba5368e3b687691b461adc757426986fe09a41ab4cd199a228a26c7c9e70b32277a6b8c5df1ae115de39a857699330f341e5800a8aef043c6c78a1b1d7a392464c85771c4a058c62a4ebd870a092c772849309321a1c0de80590dde04147128eac9c933b9c76c88928aef3264753849b0aee124c7248ebc9db304347708a5f0b0a396471284930932016476c80089dcf126c20a868509d63a9a772c385049606ac24c8687053e1bba56ccad90ed53b8e21e8414891f16042be8105091e0162770c10d14be10241ac85851c9e04e425b85b29dbf042c759c4091dbd2e261bf8b891d653b7e10283589b1f286c6ab8c9d1b1e177462a4d8f943619a46c74ed982be3b7a6c7cc9d1aae3154085858519663b645ac8d8e98ab002462a4edf826e025a76ec2011c9f16947274edb8ab2381276ccc9d1aae1f5c0858585196614fc76bc547017a15a26abce25194d070e6ab81c29d8f32cc2a34d8f994e1f5c08588371b1e10247084ca78d9a1ab23ebc00d0102329a0e6c3bb1d8d06be0d782d7039a1f5a6a4c495001919b602b8d488c3b09c41c9423f8b0a043411f823b006a111c23ac00d02161612215c9d906ea2662087c10f09821874336843108ea10ac29f48f591ea309a76aca29138a37444ec4ed394261cfc4d84e5d9542180c72e4e5b932a2c1c4ea4e47806a00c42a2466d9c8e043c2bb8e5b0bb61764769866d0cc23a9c5024ed3821e130430e84309da336ec1ad4ecf86ea275272dce47021e130433386710861391e50d8e47021e15dc7418e4a9c8f396c0874b67943e28744e088f516ce391a725c5d90bba0032087c10f08220e3c7254ecd8e820fe2765c59913f13b261ab828f07f13b1e16083fc9d8b271c71b89109d87385c3ac4ec193c2153c4b04ebb85920ca41fb4eb9849e33e614b829b0c8d03364ca89d513f203344b242bb86fe08ec15d4cd193620e844ec446993a22a544d4438f921e326c741800c821f392c0878469071e3aea087c469021e334475c857c99a3043c2348b7b0c3a33e466880709d7f0e142bd8eac9d7312d46d64e499d7615ec756835f0486092402c813511263ae47244ebd99f23a9a75dc58306a61a2a75cc161012d088e0f18301044606aa50cca190ed13ade27484ed0c8d3ad671581ef00153ace11f81aa9d63019c03480651c81368e6d189ae9d5f274c1d089aa9d5b092c1af4eab935a2a544ea4ea9801607b4715ce2b00153a9e3428e830ddd0e3e30e838e9d4b07cc1804add9a9e2b744de4ea3935e25c45c389a095bb016c4cb899312de254c4c481d30d6e0c5c1d58b29147d1ba63748adc967b3a0c64d8b3c9d430dac105404996c6012440d436792f627441b389a885a30b4413b4e9f93f2166450e4985930a276a742ce8514292eb63c58bac88d318742344bdb97b6206a6e8c81b15ae2d1a5b1c1d316c5262e3ac8dd113162c1c4db4e9d9cba2de4275842c9d173744745898a817702ec0404e9b8b8e15f2183cc0701020c1a74cc0950061309e61389c89d2f271c2cc89ba9d2b26fc1cd89d29387270c3b44c9b8932326a15dc2bb04ed091e12381aa9d2700c40198a929933126464c4e9184da0e4273cc06d1cf217742c04e8f893217242be4e8d8696052407c42598e06096437e483186a220c41a64e7f8012040c73f4e8b86ea26da5dcc12b1771133609a84cc9d1327144c18a13144227641b389b09d0f0b6c4d849199a2224644644091812200c2742c59913ed3a0e342829b0d153a064de8a3f135139fe11e8058938739fc35b89af11c6270a73fc9bf11c626aa73ec009001601c273dc1b7035539e603586ef181939de4e18b3f132d08f6370823d0d0d39d608480649ce726dc1d0899e9ce30dac1a84e6f848e1a1a606c0ff0212016460680649a9f2d7c6a74e6d86060c0401881ed01012cbe53e8b2e9cd707cc1844469808611d42348025085e0e3c2c180551a8e150a734c9fd0a9a25a2733c9c7075626ca4c0c9bd073627423f0c9c70736) (ReplayFast.packedGroup 6 0x8f469185410b021c2c0498d47024e3b2a358c7330d6234fe19e832d143f386470f46b1847a03043cc87510ab616042be8e891966151c0628d4700aa014c5dc83c10102126427384db0d621c5a11ec587143e1e6411e87231c6e386462387331316236443d8d3f0e7628044b68b09133908f650f87990e661d0c3a2870b0a8208f425b85b3026e04cc765c9bd12222efc3f34d8f85aa242a50fc5870e661ed450f8d8f0e4a38dc70c898b188e236443d8d3f0e7627745008ea1921625b26c7ca1f0e66363c06087511d3726f44888db586821f9a6c7c7331a47157c3f34c65957a327a50fca1f1c4e283250fc7330182287c19e8e1e943f24041648a1f137926164df8a15142e27dc4e98e9512c6272c632891492030d9c48085b286cf13141b34901827204cc2004367897a1c82060c0c10e5e0d9a43ac0c318ed1f9e4e889bd132228344fa896107362a9a1b3c0c10e620d9c501474f861e0c744aa461b8102002470e436781821cc41b3447181de36d21b3c8750c36030474d874f0fce19dc238855b0a7e35143c68901130a0d9c5034985930a271a3f3cd2301811d3e74d861b0182363c238855b0186031429f8441087a35140408e470e9e0f543f34d8f8182363c385874d0ef634ac69483d70fad3a6e0608e9b0cee1d1c3854e9b8c3621d46d04e898b0215f46598e449b4336844de8a0d00b6264272eca070d6e28323f0c9c7145627fc4b589db13361f845534df1898a1aca56ece1915ba28326d0c73b14190d9e1b389bc9b3b3a045064d8f81821c2c3a682d09a471c2c3a6877b05a21ddc7658d2905421f5a66ec4930b4a15f2648cda10ea924a63c6877b0eee0f1c1e486df1b29199e3c68aee8c3724a406086670c362b5450b89bf0ce619c443a88551c4e2442494c0c10cce186c56a892914192d6e16a8ea09253030433888551251283e0d280328e171c2c2a049298182199c30d8ad50e7619cc4de891110eb1ccc060461b941e0304339861b10ea24a439d89c1143f1ccc48849298c36287a43ac0c10ce221562ab8aa30e1714fc659823c8c3703043c48f0885a31ddc168877a871b0c3c4cc40c18182286a168c8551a45090674d8d8f047b15f46ce85848213070413b40c194121cd4504870b003e08f4084867b0dc21b7c30d80c08213042400f823d0dbe1b8462a83c91412007c337820d10e908f65048109003e3c6411e8c9118a908f65ad801e82132824385801f047a1b7c3708c55125233642c0857d021203fc249867d0d06224c02c81bd0e6e0e3412082d09253007c11e86df0dc231545138a090e16007c765877b0f4e39743018aa3018a056474485850cde32ca11ec9d9144e2714385801f047a336452185810afa24a40778493136233743478df0847b2824385801f0eee3c6c3d38e4f0d423c4c11e8c549cdf0e5c5534df1981a39bc62a4ded878e0f2462a4cdd85b60d9466e83971bd924a64948df11e161e0278fc4e7093d38d60368e349e3b0f543c04f1b9d962de276bc12b00b1090607f810900b209040324a7987d60fb413d813f14f13a764d389891612255273fc4eb09ce105403446eb80da01ac3754d9f8f2632fa6c7c603154521562758d9e8c3f184c00e4095812a21542c284b70b01030630f8c7f08e202040ac80c1018a00c42c281fb0d0606aa126c66d049921d643a87d70cda15f42c081591b1d21d600f87d71d9609342168ed71d39093624d8cd910ea0932737ce6f1cfe019a78cc4990c321a12789c499116924a649487809e1f12644634ccb82aa057c0754405880a18c252dc49314b532461e4878096b70f1c3c04241836e06ac10f824091470b0c1fb4711898a15f2385c01f11462d6c00f8a0911461c2c50d87350d921a5c648470b9412007c4518d71003e1cd4388870b1e26286c648cccb1c1a1a1c62a824b1e2d228e00f85db003e228c00f8f0f144e2714504866b1306007c3c7879113fa27642cc881b11b220fc7868f1319213c365098ed31e19324678c8c9107ae315278cc3d519213c5e1e98ee100c93c5625b858496b72d6c50d8d571766041452a4f138e22327450d48a394361e144514f1197663272787c8a314353c365b189b09e170f5462a4f098bb63c2401784711ae2324436b8e549e13176c0178d7119221b5c3eb8ecb8bb6057c0ad8d8f0b09275e76589d69b1f11c476349e786760ffa4dcc3d1124a019a451c6c90eed0e3e24d838e9143279c6c789b8805f176c3bb401591462284017881b00291efe05c80308deb1aec37a87bf1465007e00f8a089e0f090c6694f05852e06a40fe4f03821a01a2686cbe51a1a2f642ec85dd15513c0629f843d06523bfe46b8cfd00e13bf62c388e90c1222f427886fc9bcf07846f34efb849606aa77cc271198d3bde2d285110c0d3b6634c8ed89aff35fc0828ef585320d62141c00d05053bce1948cfd11ae3a4a778c9bb05aa263a5b2c17116c93bbe64e8eed9dda002a126c01304993bb63668e6e848306dc12082769dd70cec0c484009dd3126c45a4ee39c8e02e42a049cb937e206c4e949b99372206c4e54ed989260e1275ec493026e0162450c5991141395e1ca835e9ad33b846b480089c1b126c64e8d5708e933ae082858499b7383402c4c9b821a3b8454b835f0bba0924004434f870a2dec2498dba833f0d3c0cf834c98ff126c77148719b76)) (q (ReplayFast.packedGroup 6 0x150c54b842c831b0ffc1fc813103192ca6594876a841308243ac472d8e5a2c22707c24b1ca6383c365800b02160d7476c83829ca71b341248e0e9c77296c02c4a658d6637c45324b3d89362cf47738e831ca634ca622c64b188938de204824e91630dd44584d7f820a0d7a042c2d3061a02146bf459b87a61dea0b8c59b02e217d2719c3d31bd526e64dc810d14a937ae0858ead00d6178478b8dd1893611d24dcc6e1049226e46dac49b0d19177e2ef8c9709321b7c52085850cda37c41aa86889b3f19b46f84d9d87a21b843564d8f976a102469780969b1b1db43b483950d6a24926bfc2d307420c347654af195e23852675c49919d63c426b8cd570d362ecc1008bcf1afd063e0c781311afd35a6035810b0b02161425b8bcf0cda16cc1ae8137193a358424f8013049d358624d824b00c9357e117822b052207f26aac79d05821a5c36687189aa70cbc6f54b77867a2dda042c0850f5d117e2b0845e85a30cf41688a6e95d31e5c338851715d135464e88c7512c1352e38f851f8a3e1c626a3c009001a002c39880709a4f0f1c6934d45867e159c4ba4d418d2e389269fc4bf059934d639889bc9a470b0c0e089c89a33158c0bf860a9a1b109c02c47058e0a18ac3804399873238ea684c09f0b3614c266ec09f0a61088e1ba822286df0a2c1b74875801e21d2656c5dd1c6529161ea8a4484cf058c13343878a420e1a047c2d9011d328636c802f195a2adc3bb85e5194132d636c878b0eee172c2ea877902c6328655486471a220a643468e2509723642057c73f015d1f6e26c87da95231cf454842d18f3a0b4264ec10d1ad10216015808498d70eec764412982b204a2522c6e51489099e035826694a304dc63546818d022942640c7991aa911be5d0846e80030b7400041d58c2a0752611c00d1cf92cae39f8b2a97f30b546844b6d85a63502047c525011d2d961928d0c93731b844dc4b638bae367a0d7c615035d2bae16a8e7095bb145c6a84a178e7a2db250ac1f3184523d61a488f4925b0f9449649298b8e24a24eec06f1b1910462088cb48a5309d429449cb85aa16643118b3e93930cec68c41d58d76075431949bf8d7228ca4d7c69719390126397804893570e6c5a38bf91c7503363f880cc932f15046b08546927b156c2a0893d0a7d264e3908bc30a3101263988048930f1ddc3bd8d710dae0c9a4b6c9dd133a28ac4e48a011b1e25b24b3cccf0459251e2b289468673159419c8750928f0d043a8460587361812496c23d062a254a19bce350f010cd6099816480930124505419f8f2e145c19b87508093012406083350aae24a40cf879b10aa1ccc3a8832d067a2b720cfc04912520cd44de88ff1406281c4a489d106ca283472e873b130237446af8b470b0e168c2d0868f140a1a4c4728cd91d1e33743ea88451cf239f42c0882504f203bc0cf49298aae15045e9878b1a8921563cd8565067e1d42302c36505aa088a19ac0490f2e0cd46aa8854866b0cd402487970182155c2a088550a2e0cde19b860f0c0e04cc0a9818a866f1e5c28b8aeb0c0e03846a9433580921e5c060894685a30b24116822f034a36a40e2840104e6181211ec30d06222562024cbf100920cdc3c6877b072a199c11e830b066a0cf419f8e17137a353c46688d9106620fc50189a90e7e24b40e9896f12a20dac582423d80920cdc3c6823d12ce24a4168496780920cdc3da836b12ce234c76149678f1a03043da87510ef60f1c1ca877710862b44077858509ce0c9a19bcbf10e660cda358c9bf13ee274c4c98d8f12c50cde024823d1a961c2c2af89f5137a27444c88d8f12c10c9e2ad87d702b6057c7638584847b012453386d715aa1e246b8877b047a056c0af85850b0212dc78f841314f508f6004800d14e23c7c02a84b71941012611e86b11286261c505894313ea26f40248db51b4101261858327066e0ce470c80488d631ccc060823d13ea1ac43d28d230ea1250e19a8d3e8d63280c35887231c6e386439d8733137a311c4ce896d0b322c2455e88cc8d63282c11e87331c3e250c506823d137a166435889670d6e233456b8d9c92cf353c4cb89af12ce39dc1b583111901250e060855f08e21c2a358c23d0b3226f470f8c470d62281c35b88cd11b2236c46988dd11fe249c4a489e112c23b044c8887b117a29f444f84ff0c9602743b58537182617ec12c841d16c91ac62ad85410a7e3c040628441087a0f0473e44718ace00f46998d35090108f611e86b11a8e261c4a189ff11f6248c4a289bb1402273c39d839b06ca11c44c78ef11222088c1a0895e88e3280439d89cf064e0cdc4d3897916c620f42388580930f0c2c50a8a171d0a3a544e5898511aa311c2af83391c32353c54889aa9287351c35889430e4a38dc70c873b188e0c9c75049439a8e1ac411e8e9b064e0ce474485810ab6081c2a040498b32250c4ee89b50092261a4a1c59913a2206c46c88df107e1f144a1895516c62542765c7ff0501351e3588d4713fe23ec4918945137627dc50089cf06ca1cec1cd8733131e3bc4111895f188e157c4d38541061a02ac140883f1a81088e18d82228947128c1404d478d621ccc6a389bf142a285c74289d31d2a272c4c982d5121623544b18c470abe38644d5830d1521351e39986b11a8e1c9471b8e190e76311c750c9dd1d4226726a3c7330d62) (ReplayFast.packedGroup 6 0x140639787330f6a07b4141855b012a31dc2808a1d11da3b3c42648ed91b221ec4fc8965193e2752280c5011abe29e2452ceab11ca2354491474b9dea0d7230dc49b1c961b345fb4283812a07b439787b50e661cc41418a051c3225142da85d90bba2834066ca0b114a0332141c09503da31dc30d89d50e621cbc50582830f69186e399872f128a17642ee85011abe392c00580090e9639c2280c3cb194d11ce3908717052a0b2a141c9f912ca063e2cc88f2819b273c4d3897919ce263a04ac1ed019a1ccc1418a0108e61cbc4ce8a2b136a025447685d90bba063a239c283140207b406687330e5e267450f89f714550a0e39882831409063e2ad8733068200f430d82bf031e33b428080ed052e02e45ff8020812b1cbc2ad8733012a347429f8541068235a421e80b90102240c15f81e119d90a0e0f68673019a156c39987310e5e1ed44ce8e19143e11cc53c85b50bb2177450582831a26329c6ab8395135529e66b88d1d0a8235a40404a1f8e5e156c3998341007a287c6b88d1d1ad2186a50fc03d0bb2177430d8ca7057e2aa4676499d8ab60cc429d899d1a623474450c0c501010a0e50f8a9511ca23ac45088d5113e0a0a50fc599131223cc4aa40cd819a24724fbc8ed1369033639980cc909b3a7c3ac462f9c8a1612141c59919e617cc2fa868f09e205d4317884c819b033470c873103da281439787b5128a16d42ec85dd17ea22944e789a705060e846ab89ab8d1e2bc2452c59913a22c1c4698a7d152a1db44528395194d25166b8894486c70d8c4e848f398ca2c1a1b1c9a912c20d8c4c840cd933a02ac0f683311a621cbc399853b128a23cc4fc87e70199267629d8331151a151c4cb830303c616141e68aa9021a38c229dc3311a6214ec6af494599d635a43eb49238b32396a29dc3311a6214ea066ca1d0b32396c06688d891e70cc45728c4691db394c4ce48a191ca23542a68953185e25aa43ac1ad04511f9e2a5854d12b5088629f854119660882239c8fb124625144e789ff134e257c4c783a105a6088a1b1c2d312150b3623f847d09760b320f6c36308e607b43988733143d0d8e0f683630e661f9c57b872f0f490d8e3988a0d0e5e15ac0f680490b6a11cc1b1873113ea38646d188e511aa22842a5887486c71e9470c855f06821cc4399875113ea19241b18a0c90eb280c72e8a0712c227444f08e8102ea13fc556436393a2280c5038d4f137a23cc47388e511da20cc41f88ad108a1f144c8839b0d6e0d8c4d5834b13522a045b68b3116fe0c340b98089188229e2239c1ed0e5e1e944fb8b650e663b1423986b10e623682239c55b017e0ccc43a854308e61d425b2cb650abe07b439987e696cb27dc03d81ed0e6621d43f3c7310fcd27de39787a503da01242ee85d906621cc45be8c23140a079c18280bf00820c0414c829305423894346822504e615ec532487596ca02fc19988751c3926ee4dd8c7913ed26de4db8c7913a535362c28d4d0b01394e1698ea0812b150468e80951d2907b60f68da98e6228125bec33116f9034606885468a7717642ee853b180e2a326afc5d90bba3982698c3cb1a6110c60e0862685df14fc2a084130443081c2c241ed8e6608843988bf10ea627d40f6855b1b5210c403882ef141a357c2da85d90bba39f4005868f1d35357e6d485411a3a3a5405e8081167a367c2be86810b012cf67728cc711fb09c40e342ef8ab639e46cf8ef10a8234742be8581018a1a0404041ed84421cc45f8875313ea394c59e82ef00e21d2c0f685d90bba002c74d868f1b3e3a3c64c8e6c83db188477281ed038e19b474446219b3e16042be810b09321a043eb41ed849607b41c286870602126415086ee85df1cc45f88e53167a08843a989f50b32326c0868a970f6a1d2c2168ecb1c32283417785b511fa368c1ba862085df043454b8e890a8e0bbc6af4e538e6208845f8875313ea10c47618e530d1e367c74786b31de317642ee8ea91db309cc0e346b38a7e32cc2be44318e622cf45f8422197e21d4c3d287310862156c57b8b7d06622cf46d4890304963a542ec85dd0016078473d81ab1d361acc25f84c304413a6e7128ebe9d2b150468e8d69018d36a664d810d152e36a42ee8e9b001136a60868a970a82297c6b48d5f979e367c663808091fb386459d8da288632fc4398875313ea10c40208b3d1abe23f43a587471b523a54125800f1dca0e143438a0f09321bbc14a822c9b533bfc0f183cb04d523f60078e531b3e36a474485d90bba10b447e4da984960cc477f81e3193239ec2ec82009abf01c47618c9b021a2a5c3a587471d96357c0118da919a53b2e06183cb079a301c1824b3d8ea6126c59e8d9f19b2160c725810504921a3415083571d9309d41c94ec380e2326c0868a97085a14fc2a185dd01023a6e1248e2519a632b613a8a6488632fc43a9873113ea157c1a08431195a2b947298e958d1e367c747ce890b6a283473ece1919e6234c53e8da29ca7092c1c28687093232cc37782a11d7e14fa572c0bf15c910c624d8b3d1b3e33642c1890f1c96024c0c780e70a7a22fc2618430995b394c0384c478abe311c5ec83cb195939e659e8e7904963b941c28687038e126477c86ee9cf3156c038893d195a0f2c64d4c77988e02fc1998bd90bb2326463b4e7795520c12738c03100660c12729c0b9021a))) (q (q (ReplayFast.packedGroup 6 0x3ae465b46219dc20634657861d801a002c066423b94be15f42c0823b089a18842738e451636033211dca5f0b021ccc397810502161acc720823b06ae187475a8de10a7e1d1c24746b38b020414085857d14be336424980cd1b5a187475a462180de01b46a4857c8aef264416989a885773b840c68caf001a002c01a82ba891f191431f829f0dd90c9e49286dd00150aee6ed8918847f1bb444142218c8a333c31f419f89ce138c31f40238c8213ac3224015804624a400a40499c52222a011c0150046171c02440238e621ccc39780150b8e155c5e985410c42067c3cd82211a3a320477b80810776008a110c5c70a8218843598cb30b4a393c6dd823f06ae0ee41dd82210fae062426e860e833f00542e385570a821cc415d83270ce2067a193c0150aae171c15d8d1d0a821884040848f0e621ccc397832717ba281421d8edd1cb2231c0298ec90aed0c9e2e383268c43042c0af8eb2891f1ccc397893d133a031464c8ea9114e123c1ab42bb802a171c5e98cb30b0a042c2ab86b31c9e08fc2d385410e62188415d8a048c4300542e38bd31966161408585570d66393c398862114d222d450246218e5e171c3988733064f0c9c50240239b763acc770862106ae042c08285af0d56008a310c43b10e10e3e3108081071d1a063cb8673128d18be35a8cf48c430cc469845778d021d2a193c43b1d663b840828dad064e3b2430e8ee500e110ee02b85a504010aee6fe8bb30d11008e011805917120aec038843b18450a4e5ee829307c114ee3268b1e8877142c21d8d491cc913be2e6818c891f229c6bf861c85a31e5c33982d1128e0102237c27303890a4e149871e848b1a5c6ab423b94be091411d848f00cd0f3e12185c50d150e3e1988a8d15520c0a1a7c2d31a0d0c9e24d8cd91c9e14a473142cd828a0fb2141c2d3061a08220c6c02f02163b847568064805f01ac0368dd0802b00542ed80490dee1cbc399802f012a1e244c38e5f0ef501ce1df877a805f176c397846f031a1d0c017877b07a20f3c5348073064d06360368a6107a637ac375409580da35a2039c4e70c5d005600a8095009216d42ec85dd0e5e1ccc1a7855b031a1e646a28671050629bc70c80731d8a38e448882c113763a5c4ab854d13821b34678418d8e621ccc2da8943184606345068e1913ea270c47288d517ea166446689bc831b156c28083c106060c0429e81e7052200fc166874103190d3e3988733012a01242ee85d9002a0d3c1418e191c3e1e6419e8a6f059219cc2af8d4b0082259a141c799065a14041418c071b9d0d3e39887b50e5e025402485dd0bb216d400a8943184627d4502838f069e11c62a589e0871f0f0446b83011cda0a5c14f8db4869f27d45058599069e2cfc4de434f9c32234c46e8a7d113e270c2f9857714490bbe04e82ea85070b041e0818c80e736544478c7900e509a614f868c840b23fc49389491499025604a8da883db131435740cd806a00c42a340958e5e025400a80cd0ab609a46a282830bb2177430d81ed040a240a141c5411a3a0bbc10382831d66003c1de80c684d303342ad872f069e005413485d90bba07b4399873118460eec12486ad10e2333c02b8493038e1a2c71584c318fe240a134c55b0a7e1504220843d0506092c70587330e62308c1dd8b3d0d5a09a40e3891a8507391c0488c9b07763272066c72f069e025400a8731050603342ec85dd0c3607b4038820580160eec65341ed8bba176464d83bb00110336744866d03da0334009824b1c1e33ac0e3842d035639140fd82050e95033606684930d3218bc706803485071cbc3988095002a0e3c3978282819b0334744434f8e6228141a78731002a1cbc04a838f8bba17642da89f5184614ec1dd86ad09de3afa1a7c731071e0d3c502438f8e620054397833d012a156c33b8d1d12ea150423882071d660ef41dd8c22869f0054397833d012a3a241c782838e620054141862104960e141a7868709320eec37747e1933626cc169899b136625ac358c311165914ee4fa8c230776092464d80710936291c34684ef8d1e1ad45058599141a0f7e59c89a8871f1e64164867312010c1e036806b0216019423a824f096e3b42141cd33012a00547448d9f1dce01c40f6cc9b021a0ef41dd8a970fad03362d981050b0a265c24d8030812b00541dc832d157603141808731012a17641838ccf0d5a281204ac095002a0ee4398832d0602281443880570926080426283851811025600a832d157603141dc88d7060214ec6988cfd180e3a4c24a84470b0a15f4082872f0b6612f426084c509de22fc2d78799059219cc3904015812a01242da87330e5e033439887b50bba07b45b38bf51c32005447288ef1419005646a88451c2a262c34785871d2e3bbc1c788f50a0a0054118894b0d0d033639787330f6a025402485dd0bb20f7c762850112da0a0c4db89bb0e760332280c0bf066614021efc72f0e661ed404a80490bba17642da833107be079c18086b1060a02fc3f088ed13ad1ac61ca83df109a25b43f08e250d1e1ac439d8af087bf0f7c18342bf857e079c116484d817e140673b8bd88507274c4be89631d0a0c7c4c240cd9222063c4ab409583da025439787b50e661cc42808e19050616d450680cd143a22944fc40cd8bba17642da80cc85071cbc39887330506156c0f68a791409) (ReplayFast.packedGroup 6 0x1e02310ce2f1331178627184131a9912b619d8bca82d705ac48f44a9895a12a42f9457b878e1b843be45799c66315229cccd90afa160424980ff1766303225eccd90b0210b40ac8a7a88b30a3c34340d188661164068448f89e22c72162c2c5045e09cc38d448b87f63a441ff446b87aa354a198cdbb06b109de3c0833108e9086616183f7043209da1ecc777078e1e9a1a9c17d16950cde0f48df486631b8c19b43078d9e299a141c31912a1099e1ba8282847738d41ec8aa91a3d07be36e8cc280e31b6c787403583d60cc468d8b70801b00d400685e107a63b7a006c0350bb60032024c23b132100360248035002a02540f78071001a002c3a08ab4801b005432a804903de005401a809504ce00346e18d1084cf00d400a86e300d21acc3c18d3283df005401a8095001e043452f80090b0a1b8c24c848b0f06188204ac3d11b0901c6038800b002a00d4371844d0c7d01c601a8015006601c423a8d85001901c637184490c7d012601a8015196a1e2c2e58bad156a0f440244035812a177400a8095006a196c0878071018f2c040054071802a00d432d8095021e0884398844b08ea1bdc31c8070806b02542ee803480872cec3b4403580861cbc04a8015018e19544478035097a002a01ac015012a00d4021872f018e19544478c230e5e195444786631d6e13942768bc11e2607d434688d114ca0ee419683531d99031e08784750442112c29c8c9b12061cc4447800a80871cbc00a8871002a025408784751c8210ec2778221006a1ccc06380131d6a07bc1af83570e6215e42bd8dbb0d5623f419e822d08d6010c2e3844f098d031e00a8095021e11d4720843b159a1baa01ac095002a031c32d872f021e00d40098b01001617340858163176a3ab43998bcf060e2c5201ac015012a031c32d810f0e5e1ccc13386c717f60aec7088105006a1734426403588ea00d46d54267802a025406382670cb6043c23a848f0066002431cc43b1599123e32d810f00221baa087c4e909da18fa063c72f012a043c39880c70216058c7568a04818f005404a80c7021e1cc4005888f1409043e00a8733018e025424786551116220c4478c2302161d1c032849b121e367c342810f0c7222fa445c015091e195406380951106222c447ccaf0dba0924346857b195a1d2a445c5cd1845220e00a848f10e3195450246eb9bc20882247c0c7002a123c375822108ea326c6f046eb891e1bac00a8733012a042c426c1630e8e00cc24d890f0faf2f3c1ac474782c2058c6c746f79b820882247c0c7002a123c37b806b087611d45668de08def005406380951c82042c0b186ef9c6e0d7a01ac6dd04921a34566849b00691bae2e3809489df0a54148864088770a5c14d8640818f176404ac015012a031c193c44d17a508ee2bb8d50818f025400a823b0cb60c9c06380131602002c0858d4c818f005411d8095018e0c9e3638edd0577090c34d8686847708ec6d440c7818e37845e9423b812a005411d82bb0cc21cbc1938edd0e821d1c384815500163ad41398cae864f063419342bb8476092c04a872f002a3b7402982bb08ea042c1ae8a5304e206ac31e8bd28577063415d82731d6908ee00a823b0cc2195404a872f08763b7405384ef0dde1bac31c8bd28ddf297c78380090a5232ba375c8c90936231a277cedd00a61ccc397806b005e13bc0328c9d02aa02a43a085650c1d08ee04a872f002a10ec76e873300a608ec035802f09de019464e815f0152157c551423b88ea3b8415d80330d42126c00686dd118d031e086823b14bd025600a80950cb62b7c063467d8c7a1c6a183c0551799031e04a872f018e005432d83068c4319b42d9824f0272334a25ec4990c4102563978095097a36a2310c6db14d912f600a8731178212646cf857c84773c545a04095818e025411d83bd0776002a11dc72f002a12f432a8663012a188400980150e6608ec75a81c700ae19b458b4621802a12f432a8663012a1cbc00a87330476002c75a8ed9195d12f6063872f002a0c1e23a83bd04771ccc6b44095818e005404a83bd077611d425e8e40812b005404a84bd018e0c1c11d810b021a2aa411fcde10c8d08ee00a8733018e025425e83070e5e16142c084b70cda2f3c24f8b0f082608ec11f44bd802a195439780c7097a04341aa80cd19b2367c52344bd802a195439780c70b0a160425b849b1b3e16cc7128137193a033204ac72f018e005423a8733012911d61108aa914d21902183c2a10dd908ee14e8646818f0054063865b15be08ec23a87990e5e3b8400a865b0c4200cc33e866d060e0884006843f05821b4c6a5423b802a196c11d847596023b7c005423b8e5e3b8400a865b0c4200cc33e823b082611d42c286d3020a19042d98291098a12f438d4033806600d4322467d8afa16040858221082600d2310cee105761b1c5d988c9020a2a2a11dc72f0cda005432d86450c7e1b4c667824f02161ccc5e7835a818f005411d872f1dc21884036844d0a7e151c2af80c7065a0c04398874703e234cc73f863e8c431cbc3988a051dc200543108d9f0afa336433e892501991ace2248a3884770054398823b0e5e3b846cf8d330dd601b42268bc10a7e151c359855f018e1d1c58c46eb802a1cbc77087311a6608ec6cf86210d661ccc6b48bcf1a6e3902359c66d1d62378420a84b70b66)) (q (ReplayFast.packedGroup 6 0x2f405c80c70061147e20484ef0da6147a0b0c53d02c2088230bc55b0bbf111433085cb8a7e043c11081610a8513461b08c5a89473664322449f958630cc05e8dca806728b422581eb0cb2008c13b8d8900660f746c388a08317181c3078133031511f63cd856116ed048646a88790a42316c3aa852f04be04842578c6688f700140438387024a1344243446d8a32015c165444392d6276c4d98a2b13e605d42a685b9168633ba21fcc2711ea39ca210cc4f141510262778af487b3174c50840d3929e034a1b8c1d3086e1ae431a4315881234bc1ac42c5934e16e44d24273934e26244aa89a117a2267a138c435086e28d2134cd3b13e616244ff42658fce277c2a7895e84332f9418283030ba6173c55441bf86ea128a0dcc41301ab067c24f40cd985609a205acd231a190296116822b05860712048cab9145a0f0c534400b807a0cec2ef800b059237fc4e48c0702fa0244029827304ca09c40e082190802332c0af80e30042365c052863d08da0b12052c47b0e1a2412048c03d00160b2419d8dff13920794048817d1606177c02c81c5014a283c21f842308f602d406d840102be04d407140b58e1a37e2052c33b01420c52048c05500ae144c0e284270d5219f423d400b8aba002a040c33b007a0f64116400b81020cec01e80e9095a028c0be8091014a002c2a2843d1c8d0296048808115c1024601e80a50122137a052c081095a05f401e833b01d2028c00588c50102150a005c1b91bce002a040c081012319bc33b8a08803f01c400f4081817a157404881bf014a110404040a58aba06fc15e89c9037202e421e853d0199024605a855d067600f405280d5084202441b8843d08f9108600981b90e6e2b9c00584411a2d0dc6048842106e2016416185ca816b157419d803d0cca177c05a8081088611fc2708ab2816b199419d803d1aba157405a815f02fa01945df843f014a11fc23e84bb06e2228c02c45df83d20af411645db9a761d622e5c579045a0fdc17f81fc8af301bc03582bd045a2aa41fb41bf867600f45df847f08fa060c25d8371037e016218ac0b502fa2e2a189c4e109da183a11fc0b9047d00262a080bd00110c1e1ba82b118220faa120c37507422c1c14088df106620fc3e282e517261eba11dc83f050105064e28bf9133103663b8877302c903060a1814105ed01c6038892900e2172c50d80c10dbe126435582410eed030606080710b960c1c50d40c1943618740388787144e15e44e2879313b2286c4d8839705b6030462a80d91da6177c2ed80ab017a20f4588831512d1036606080710f0e15e43c98a1b0b962e0c30b8c71194a2a8a060c0710f0e15e44e289b105b61e4c4ec8397144e1e3c5108a1b0b9601ac37087810bb620f4428831313061bdc0608ed30bbe02ac588830b062a08ec4b4803d01b21c2a37bc0710f0e15e44e2879313b2289c3c78a2114360b6c1cb86e10bb6214418989830b961e040358aa91bea28222bcca1b137215e234dc69b119e1c62183cb4f00e2172c55083070012057c0ad8aa314f616142aa8cb2848301c42e582408d57126436f80710b9629b476e85851dd23c0a30ec0710b9618e430e85df018a002231cc6e11e3918765c183d50d55177e03885cb154629ec2aa860319b210b22edc0710b961d1a1aac69110e50c1e7108aa0849b192431340db82fa279a038c24d0e6209342ed80150bbe1b643bb878d17060c1c1aa800d01b601c430b8c710b02150430e874d0c8118763368d9f18561a1a038c6ab09322f0438880708bbf36a412640358cc600d21aac72f049b036c2ed89fd06aa271460b8a270b32286c2ef8c55049a29ec06280bd136225a416d861d1411177e36f8638849b177c50d89fd182e289c2cc8355138a036c2ed8c550dee03141eb875d157e26641b582d5141209344b4809d1562082237bc9b114120d544e282db01b631542ef8a1b13fa305c51385990bb609344b4861d8e6e26641b583110bc3027410445df943627f460b8a270b320d544e280db0bb62e0c36c8ca1089a0e546f686ab13b21e9c4d8881b06ca0b6c4698843069608c4343869714110dbe6e28ca286ab036c2ed85e106aa286c30e857886ab178406d8a1b0af21b7c24c8a97192e177c5368105021a0d541b788928bc3036c2ed85e1143518e654b8a430c72040c37b461d8dbe26bc5aa44bd8ca618fa1b7cbb3148d093671980bd051629ec25e824d08590a2e05e87f28013002430e4237851608dc1b7475d8f0230e43bd4713835207d2355cb830db20f5c68845e18bc231541e988370d551bde52d85b28bc31b7c3bb8499148216a43af82430d110f664e481a503f90d4607c835084ef07ac6fa40db81b600542ed800d00d61b946c2877707aa0f1c3a0827681b7176c06d83c70f021b8450d40db8e26176c3ae83d513b21c4c4fe8a270b32176c3ae83d1138a206c46f87c511a6210c46c883f06ca0a841ec839513620b6c1a68d4301de25a406d8d411411036e2c283d1138a0a7415089d900d601bc6a685e10dee29ec29f80c11e1a036406d823b13051d763bd87810dae1e9a389c5db14361b843898b788e8f2354422836518311c4e3bb82990eb91bde0088647082629c2375c66303dd1ace1fc83ff1b760dc413a81310721116638984588d570f4c3c04655865e00f415f463980da126453843d987b2) (ReplayFast.packedGroup 6 0x131423942ad8a2e1e5c3388561007e1214240840f055a2a0e398842e95031de46ac877694f718fc22685410f02057c23a4a7986d60d3a538c8d910f6245c29845398cc61bac3638adf145614e43554a678e62385a532c6c70d0d297e366868683c301bc0f08e2a9437121c2b744ed958615742228c6d0cae02f429f84ed1bb527be28f80b887a31ddc3bc83d10055263e2eb898e937f28143988a1a932b26a4478873d00b51aee35d89be82ab01b40aa498986c20dac1ab8d3492ff0a8472a49538b1e206a3a7c74f12a60c5c4c4496593de25944ca897f063a085a52ec0bf18962b0c03d49d793ae2cfa4c7c98f0ef504862c7812094af0a2c3554a53874a2e7a526c5d319890b361d282cc855b015428a84c1055919562ae803d0caa2c940be8be509be1aaa523c79d0592145c6b74a438b2a2e92520c78f16c228ee2eb87768e1f06043ce870f0a2a222a41bc5cf0ba61aaa321cb1b132e030c32181f3106d28e609b85b2945717742ec86aa944b0cbc67f48c98a8614fc05e88c88063112c2268030943f1b4c38d4a1d87820f0c3554159943a05640074a1d9d32056408846c1958e1b0460d4a11828a05ea507c6c70d37068434d8c2a941b170c1d2876c8f0706243ce878294030dd462d4957956611144ab8a3a939f11144e74987813a261a23dc4451731017e29085710ade11ec07b805f090d27e635f83a30ed527de69a89c4933f0ccc4cf855f017e2f6400a854317ca13a40b185e693e7030c2a349e78b7e335a4dec6591379048643c8121189d0146197855d00a1277e16c809b05d1052e0a5814f1c79276e68189d7990614124e7c555119d114e22984570a5d034e06985308fb7302c3ed4241861e0902042c73f010908ee186823a837f1cf40df49c39c46270a22cc73d16510dc639f8370860f0c6418342ed86360bb214ac73f14b905c6038891c821b0a5422c41018a9a05c2032c10100c903ee07d8064820f041c03240c381860192050c0a100c9028e051806481070434032402181060192008c011004104460088110801f003c08843d787ae2aa24aec95d18b625aa4bbc58f12ed270666f8c5a92bf06ec11282270cde010223cc50b088211e24a2c7931a562512098c131024e16a24adc95b12be27045f449cd8a422732151c2490545166e015859b1a8d271e0b383f09383257c2dc895c937b024401949bb8b322c224dcc73d136526d60f789b491af235c67e80648207040c03249b78a82151c2aa842c936b1aac36d8ad284df15545714133898a0fec1fc813304de01624d7cdd91bf1086605f82189207162c481423b847632e2172cac505c926ae1b08208934b0a041ba8bba933f0ccc2af8be5145e269446b899e934b157c517844d17ca058c28049a1940e1cc4510499f9bc214f41ee46a382c611d2237c731002a266c50286a30dd61aaa0e2c46f038a015c4c9423d847a25544c4831b1341267633189669337157c05e8ca892cf259c5594997889618fa4c7c3d30d55263614e81fa93171cf44d449879a76337c5834973961225824b7c06d0302174c384415582aa1c224acc851183d0c7e34983770e290a0e18f89590506254a18fc31f063a0c6c4b9431f931a0c7c4b74985966a316a4bec9cf161225624bcc9db12d626cc4cd89ff1cde271a4bac6df0dc21aaa496c2d30e1508f6496823d131921860f28860812f025c032427384e626d24b6ca5716110a4614f82910e31259e2ad8661088a310c4abc4ed02c1253e0c4879d0801252e1e28bd89293235442487590ae20d84077835a928f0b04700494595de2d8c4a244a3894618fa0b5c5f502d617ca4a2c5d50d55250e6948d2b16ba1aaa49ec83f1e1924a62338e128baf17542eb86aa8ebf1b2c36686aa8d1701b43af44e78d0e139c34549278db62f2225cc6870d1a12e424e42ed86ea0bb2491c329157524661e58c28922f14844f6490f956e24141e983d10d55241655b877b1b7a179435549038b722ce2358c2d30d61240666c8a5f00c90c56049831491eb337c6c045a984960d72122c9af0d2e091415d86850d0e1aac7088d6114be16a409b8c9c91e7162c6458b848e23184c5f143c987920f1c35541b7836e1c4473d48ef9daa289a476c44b119f14fc2e781618a86058429f48cd8cae23260878220918f25a42a789e4918b27d42dc89ec914b148455e853491271b6c36e86aa911f364c14c86ed877a1aaa011c64100461bb2034c5470a8211142b4406782c62d62032c06500d2019c35546998d8e1a6438d84b30d09222e6dd83bd07f9220e0c48563095921ce0f5865f034121362c789f08da71b4c36886aa906f314c2a346a3952e12642ec857d025a1b6c5e088b51e221a8c6f847f3944e010c514478b8f2632f203fc26300fd0c961928bd88323209c4694051807a2f9405f805102ae0642015c5e50bc61aaa014c02900560be448b428d8ed20a343b647878cb6198c02d478386762a623b9c4ff0b1632423b8c3d70d551d7e03783e08ebb1e346938d291982351a3a6c4a90a5d118e01b846286470c8c48847478aea129c3aa471184c608a2385c5890a422a0a37bc2c90cea2dd2355cd4718a919f643d852a8c7b19cc54444858ac212120dfc3a1061a0b4c0df44858ce2121230ec6a11af9110e4ff8269088512ee2aa8a9e88db12ec260860c8173352c2368dc88063))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed4398891d0dd6198c0548bfb0c7e1b6c355896702c2155c2af812f01f6177469988be8153055c3758663089611344b386ab008202a407d85d30aae0f646b6815303ca1c243a2826a81f700d4262872f0e66198c4b38041047a1ed4398891d0dd604bc00680fb16be25e474581e5036e299c17282cf10e904be132826908862f9c46e8a71113e02744ad40fb9ada08f40068e7516be25e4745809714ce026410440a98dd61aac01a872f098a198c36381a103ca35b41ec80a9001a177429c8e7507b6296c19a85b281531cbc6b683d90d8e259c399823d0f6a09a4221815d0a821d0c05480fb121a2ecc6b340a99a960a9404b80a900aa04bc28c81650e2e0e543478e1511b2237c43d87c5171a27344be415d8e661ed43978d5902ba025c04c831516be0a4a0abc4c50dd6198c1a085950c8207942a789971b82157c4cd80bd0a8205740ab809701d6028410e890d0d3236422a7c54f1b81165636386db0a9e1aaa2b6c74f17cd153e397855f017a1d441ec87a4898b1bac33186d9005632843a18a7a896300ac6fb448b833627ac29089fb06221cf447d89ff04d2313c10488f510ee22041be86910fca20e40b886b088f71b3c54043518f1e29045b086d5131d0d36164833b19d90bfe0328058857f19ac560426f813a153c579423797720562105c69714c907160628dcc823709fc15940f9867a1e6416486730c7a1ccc11781a5038902362aa847a803f022c4a08a2911aa022c00f8d0306d61d6425880f904ba006c046819b108a27641cd8ad102361f54459825d0d29007e046801f01f2006c0cd88d506d6340c3ac825d0962319c045808d14422114552836b0ea60b5416e83490226167c08d8b9d13fa0d34185879d03120e54245401f811a022c51088d50116007c62b89fc803f022c552836b05aa25a4105808b12d209bc00f875305ba0d244c1823713620c4415f42378f3a0ca411b42bf811625a4552836b05aa2c12137c08b12d209bc5528b5a84df260c3358a08803f09bc04580f9003602340cd88d506d6340c3ac84b104ba007c4f8859518cd007e34784c5003e2f04502426f8a1e1e7407c81ad01162a941b5875305aa0b741a48969013a082c53c82e7130626c418582c9045e089c39080410ede0bfc137425581c6039c2b1807a832f06240cb894e846f0b2450e83ff0ede060452386ab00820afa0cbc50f17861c7c5e285290e0d03e655282d506d60bac00c808d0336235468187590962048c6338aa505aa0dac46a87591282022c4228c630b320bbc514884d13fa25a41d58c891361023646a836b011625043ac85870336211455282d5191a241c51489f118ae08dc4fe881d011a2d5c2e38c890b0225a4077895105dd023646a819b0116241c4a086f1046e20743fb84d5145232341b587591a06211455282d500020234175852d013603e442b82550699023600d88d51a060dac3ac84b1042a066c42282d50f721f540b887fd1022209442b81b512a202340cb8e8c81f3235426a836b0eb2340c42282d50a5a026c42b80f9029215b212ac3ad075e09541a8456d8a0a2b442b6825492a30dac16a834d15d60a14628494191aa0dac045875900e221322bdc5d10f2615ec4a0494d8f261b641e349418f2634a45b186aa8edf0fe470386b28e9f163c4f6469b925e241c51a43c78ef21ddc1e385d68c771b24343442f8cd633320b8c25d1b8e009a045c42f011605c2087c10f0d4517e616e874f12e20c444a8456d80ba03e2045c8d50116315c61d42838d8e1a6c343408b850610bc00a8aa50ada1cc41b582d505ba022c32d866312f6082c4b08c891329022e3cd873106d60b5442a875112c2158453c82ef041601044d481ad011625ea2b6c36b05aa0c2c19f82e7013a18ea141c283128110be6468c5c85070a0c37888d5160e21141cd8ad1023628f425882d518c6066c552842f14e6319a217c28307ca2a9446a836b05aa315c217856d0e6235422b6c681187510be18c8c3685072354583884507362b4408d8a3d0962141416a8c6307ca066c552836b05ba10bc00c80870faa1f3440888250fee15b45a983190636254c62b876f12ee34e42fc82828edf1cc44b0846f13d915b60cb81b5160e046c1cd89a1170e3144427805d0d7e29f407c856d0edd10be17382eb0632006c0cb87d5085d066e0cd894c8c230b043ce8189129e0ffc2948a228b1b00d400a45118f7e2a8a262c653003d121627b85b70be511de50e830288e71efc04b445f91aa1352217c811036902ee75280bb06050ce656b8d80855b14442138480852734d4136c36b0411071e1998218830b02f41ec417f8302222a070c855067e06241ff83fb1c0e09b402c8139026a18440c9847700f503761ab80d7879a0f2c35540cd8ac2120423f840f1505009633887970a2e03340128057098611ca012c0cd055a158433887970ea2145c012845f0c0e03840bf818509be1214355840f15d21aa42174025819a158433887970ea20ab43988025081e121406b8542819b0ab42b086710f2e1d4428b872f15ba14cc07086110c1e13a439884c5019a10246e486ab0d8e17342d880530b1a11ca066c6710f2e145c2b08751055a14cc0708611098a1cc456e860f09d2035c06e833306721cbc5d080151b2216c4029812d08e6071c2c6843d0ba6025c35582931d5a033412344c580ae) (ReplayFast.packedGroup 6 0x9ce2cc88e511aa0b741398c5c85bb1d6400687331d1509ce2cc891d11ca23543ac875504be23ac44f88490a4216e42b78571094e04640b5c9e111fe2c843b740a58e6230ec0528617002a31742908e19123a16640b589a912f6258418b8733122215dc4c88d35013a2c24104887706c229f4413887e82d705ac48e80151c321d4c6a287330d3505ae48e801518ba16e470c85990e621ccc4d4899105a605ac0648c8712f60c3c50186b703a61dc41ef88ff00861da422c86930d220df447583b107661cbc322885882d726a416985b90a4238642cc89610bf2153404e8b0915921c2c47a820910ee21e412e837d14fa22640b58a06814b30ec48e8273001a31742dc85210f6a0b743988599133a1f6447388e510f62354424852b160e1d545028c5b0ade1a3c1b08483070a19dc4b089d1068200f40528cc703f91f664ce8e190ab630ec48e8273001a31742dc87310cee11443b4876d0d6a0e543ec8d8d0fb61ab464381fd0d6e30723edc91d0b72156c53784688fb328645378eaa84e71ed416e8c3b123a34d4045885111ca09cc2dc8c5d0c2e0052139c55b1a6a247447187d914de23dc0b082728fb3247430b89c282d70a340b5478793161e1a389c10706b1147e28f8178839f1afc0e784588a07133c29c85028a3f1244403408d811a005210dc2970e2502e656f86410a3e352c10d80b888f71e2432d847a8fab2b2c3ac47a98136027c3d445138cea144c24047d381ca049c04b47d183fa3c1452f47cf87560a520bfc71d0a1e14540bf86aa846f0cb455d83b9046e374a3e6c79b031234923e3c6bd0aa11ede1d88c488827104c3db423b8e7a08ea3ddc44300f1070e45381c28f7306cc1a747b7888e3a9a0edc54f102a076a3b8c1d30ee11ebe66a876e8ee333bc59387ae85fb0bf404b43d587aa1dc23d9c0ab142d1ec656f86d31ab61aaa384c53f089a1c22377c6ab079a1bba235c0bf08d636921c6c983071a26c23d6c29506791eae1868281107e02123d4c557069d1e9629c834e8d371d3c120419b83361a6a0b8c19b02e11dbe0cd8c668e5f066c49a41218336048207cc0f9033629fa35dc0f903361aea1dac0f903360ed211dc0f9033608ea38fc19b01f226920b5c0f902d51c1e0cd80f9155509c607c819b04e106fe07c819b037d118e07c819b08c51bd60cd87ce844703e40cd8222810b03e40cd80848c0b03e40cd86048dd703e40cd86f48dab066c07c88948d9f066c07c8e028503066c07c8280815f03e40cd80ae8d63066c6d746a381f2066c470452781f2149a03cc0f900f100b60cd802c8cff03e4616467381f22faa331c19b01f21f6a03ac0f900e9191607c891e8c7f03e40cd8ace8c7b03e43db461181f21eca2edc0f90f59165607c87b08aaf03e43d5455181f2066c519454f81f2066c3ee4539833603e43ec451981f2066c3dd449181f2066c3e9406381f2066c031448b83361ee2238c19b0fa901360cd804c88df066c3e844438336292a1a7c19b0f990cf607c87a8866b066c51b42ef8d0235140124241833603e44c889a90aee23fc4e8897b0482282a167ce8713890b1633289b4856f16d42e985cf14321db435582491491096e0c4855d04b509ae0be80bd01cd09a61dd835a843b1e44696821c84cb157429f407f851e01fa12dc9390a2e38143088836847b1114251421d856e1aaa0dbc4390da62aba0b0c665088a1574464415d805228120abc7790eee389401541538656252a080c32f15c903e662f892e8153066c2c58b850eb215bc2b8825f094e046463340678ab235d201ac24b0486041c07e849100b100a6054833d0e5e131401a87b50e622474375866312ce00a442a855f119211bc22682690d5602f40be854101d6039c2da86a300ce03e41b08bb51a6a0dac5fa40f99416262c0214067813209a435a8641043a0d4c1b08bf50eb229c423889f48053198c4b380a9006a1ccc3978731098a2474375804100ce112c22686ab01f200a400685dd0202054c0ab86b50c82079473a85850b02025c2498a3882af2fd469a87b50e62022c4728e8082a7131439887330152198c4b3804101f2019c22686eb0d56247401a80290bba1cbc3da800d16be34d4225833d040e35b42c081e50b0e362c11586b5035a262c0a9836b025e1f1c4aa41539cce2a1c3f0412f967e0dac46c883305dd04060c0810081f30b4407c4029805206042e981018aae1e6c38440298e5e1ed439881ff190e04bc35f826904ca03ec43b888110f21a9441c889912b6027446289a90e7a0b4c188834f0d62122c564802904b604040b5412f8e5e1ed439880fb10ee29f4462898b0ed103ee134891712e627d2033c66312ce02a439784c5006a1ccc3da8731123a1bac5358bfb0c8a18fc0e486b50db61aac0b080670a92155c22780fb04d2321c097891702a60d840ae85470b6a055c4b98c3a82af21dc43d8a7d11b21da43ac89b882a72ed47228358825f34d45af815306d6399c4d9812f12d5054e69a826902ae054c05588d911a6151c43d8a7d0b6a28fc3b487231d3905761b082690b5a382c6dd89170cfe1a0c26384170a5e220443c887b1072226446c895b0eb20d3c4d9415784d234d40a988d911ba20fc44f8d6312aa268c4d382c50aa1054e5af895d0bb6399c4d9812f8622116207dca8f0bba081c5458d6c81531cbc26280350e66)) (q (ReplayFast.packedGroup 6 0x1cc44bd87b512c20c7404e80a51742247400a800d1a6a1e1c5fc805b0d1e0a0c502408d814a2e843da88d909aa214c423873111fe24744e88a01160e28f462e85a1001a34d44c082d5183e318c3b7408b8f6a0274398832d011a1d3c00a800d1a6a022c5fc87ef0d1e28140678bc1015611da046c7b5167e1d6469a8361001a08da012c731004901260ae8014804b029405c8049011a009462e40498ce2145c177847d190200fc2e785d30092303a05cc0b91a6a02945d0891d019a11f430b87b51c4e016a066c0a5174202e469a891d0f6a033402d873b0c2e280a066c0b91a6a1ed416a80a5011a31745d085610e663a2c48e8c5b11b220cc46a89d118ea25840ac8341043226a205cc00d18ba02942b080b905de145c3cb86711af600945bb8c81007e174c2998049819a1aac2618ae8804b029401287b505de1ccc4e8858f160e0dd446c8833009100962b086710f2e1d445be832d004902e60528733001a31742c785611742247405c847d1322274458388d51af605644d48a4d071d056616983a1061a2a4205cc0a50ac2177c3da800d18ba163c22880a5174224742f4815913a202e45034159814a15846bd87b5001a31742c7852117421e6c502815913523864169897b061e07d40d4833f03f2081c2d4835906ba090c44741f9801a31742c78521014a2e8448e854107b216d415b86ab11ca0eec124894883531e6c2b08ba10ea231ac0d483d90d5507d61b08dbb0eb2082417284a111b2006404f809b0e0e1ffc3098a02835331ac46586ab11a216aa0b5c1f903f6263414f892482b30cb41dc823706060c041c081591d5a24640fb40b9960e234c53e88db117a25ec1588307140639741d283a30c9a14ec05985390e061a4462c40a58e661cc461d80a500e2317405c816b0f6a06a43c685210b32280c47f89a90aee274439f8be7061a099c48588d911a6237c04d883f0ffe209c3e286130c2a176c2ca87e90ff607d42b8820501820e7c6ef420581622db404341f58fd216dc2dd85510162051a0d4c1a9017202940388c5d187607d44f08a07140a1d746948e1b06c603ec2af85b517561ddc4bf854083eb07d405c8c3b0ab62ddc57b836283eb07d40d480b9014a26a44bd8a07140a1d746948e1b13a220ec69a83d10dc2166a0fac16b140506a6052807118ba148461d85990f1201c462e8a050eba2b5436485b500560f440ab877905323a2c347868d0eb6120c645416b82d602942628da882d7029403881a90f1a243c69a875d02d630ec30b87e70e6625920d4c0b902d630ec399873106c505ae0b586610ace255a0b5c7b50e6205ac052807118ba30ec2af8905096211ec3a08d850876321c2da898901f627820b5c0a500e2157c258806f00d61b9414e829908ea375425c8870824f29140154119824e04643c041278dc61b941b786aa8233324c1ea40fb8b32261459040b981721cc43da80a500e230ec2cc87530232199c07d887b11b22d4208cc119014a1ed40388c5d0ea6178c01583d506020a5c4c48c5b11b221ec07d4119814a1d144a18a0481730294199855f017e2f945ec83050bc60f5a052c119014a0bc461d891d0b321ed40938d35001a317429085b9017206a402181f514fa209c3b6816b0ed1010e2dc85210b322c1c1ba88d911a6010c43d8a7d104e0a34506856f0ae2134c2a887f910da021c29a8407094907d643b899f12f905262dc8a7d104e1db41468d050ae205241da41a99a6a003462e852105e20f943cc823706c2316c02188d314fa209c3b6816b851a15bc2b8814909a60ed205cc1271a6a003462e87b50232029461d891d0b321cec05c816b031e14ac4e9887b0f32236459182368173046432d81271a6a1cc405287b112ce03141e683030e8a0cb405c86c71409049e3da8731014a30ec2cc8c5711b221ec0938973133e02920b5c91d0e76267c4b141278e6605aa08cc0a50e66049c69a811902d71c8c29089110b1a317208ccc3b014a046446c887b0f6a1cc42cc8b09133e2582093cc3b014a0464006859911b221ec3da8731133e317429089728233247464387b518ae34d40068c5d0b721cc42cc875906f60d845d387550e662f9c1aa832d15760ee46e98237131203bc04981590e860494093888d10920fdc43d889900fe14ac0b58bbf12c1045e39d8b8e814b1cc40524087810e045c07b40a5814a0b7462e81a91c3226a461d891d0b7214842cc81f511ca23ac46a8849113e1d543ac856f0ae2129c08c825f02d507d661d891d0b7214842cc87690d6a07d443b887b104e23642b7875519c228120fac91d187616e43b481f514061adc50341f59876166448e85b916660a3429086f113c2280c2a58ce91a0a14bc2a8841910da2224243856f11e6202434a88dd04be1d620d4cc3b123a0b7462e85b90a4209cc05285990c52081437881a911a629f44d4873d08d106a63cc865b0eaa281434780290d8e068438b8291127607d40d48688840b1ccc48e85b913160f7c3b4828d062e0814503446996661a8a102c5990eb21d5412f86bd06aa26a44c88b33174e081218bc91d0b72166418b88dc87bf16644758317913e281c59089e085bb1ccc00a815d001a34d448e898b122109ce0528c3b123a16641398c5d001a0b7469a843f11be23543e289a913a20b6c6a189610abe2a441868d6a84e709cc48e85b908d1) (ReplayFast.packedGroup 6 0xde40b98b3683231104132407180e206140158157049229541b0868901de1d6424181910ae508660068a0882db003439c404f801a013c504415780561dd45c8404f809e1e3c36481571a8228ea0abc04f0f1e2962086ca611a020924355802b055d013e00686c904322764027869702ae00343c28a2712d201c40c28e69130e36ca027c6c90d2e1a1413c810d0cd201c410c855d02da12cc26d8d910822013c3138737114d05b62ae871b051e098c165803d08fe12042208410821b00344fe89e50a96003436486970d0a24ec13c823100e205b410c8157136227643c28a2712560aac0158249021a0a5c4e282cf0e36360c1cb8365069619ac423893d13050aae36486970d0a1e041558d4113ee0f4c68086ab055f125c27187bf0a8d0aae00686c90f0208645318a2713b20d944d882db072a1d644698843069608c450482798d2e18ea0b6c00d0d9201c44f289fd017e250c3c28a27125605b43c083d514121a5c484868482db00344a18785144e0bc410c89d90ec2241c2da802b0eea11ac13c8325130626642158759166e0c6415788d902e605b44288899106613e42f984f30a7212441a7884b17ae0edc15542af801a01c446a801f13ee0d4449587588387189c39b81c2806b00d434340978142025a14ecd9d00550a6e7748e3a82bf112c209412782c6057c2c28ebd012d04660938118853301c40c24293803e239210dc21b1be60d6a09cc13907250a0e036806b0ddd09ce5d78058841f0e8c52985f518260fa429c87b9041d037e05f8be50a8e112c6ee8bd906120f7406f82fd020e285212fc4410d55091e16c859484830efc5c1423f8c6618d4309841e84770a241da42378d0a24ec38d42358d721baa10ec4fd046908663c8821900561b5c49f42198f2232fc10e41db89ea1ae437e419d833a076a102c7190bfa1c6a0eec37504760b4c0ee40bb865602ea0fdc2c9057d00d63428249048600d4355848d13ba0bfa0fcc3bb0dd907d634887a4838f1e4c3c58b63078e1b8c35541ab82a23aea0d4c8371805064e1cf8550830b31744f8415d8e061bfc12e84ab088505663088806829f18542ca41478676028407141438da6360a075c6c70e3503862c980e0801b00345f840e580fe0d6a070c88d11b21d1a069c3eb02860fc2052c555014902e60bc83f0814b111432e8b1911da030c2a1408d8dc200aa045c2d3028d0216031882c8093383c480402986762f1a012c3a104750036399800c802b0abc18f400d814a00343cb8025005201ec0458731174224740c28049002a317404680bf1c32021419f819301720336355850f0b9e3b6a05cc189017e0b044a783ff11fa04d44c682990356024e00887be811b012400a8c5d014a022c0c28025005201ec2b28731174224742a085cf0a02386457680858b1e1d4c1204049814a022c0c2800d0f2e0094014807b0aca1ed43a9865b15be1b4c42a8751119e11d43558641061600c420482910a8217fc34780e501320c545fc8d34801b00a4052808b0aca1ed43988ba1123a0214046818501c21aac006833f0e9223b423a843b1312034c05c804915fe144425c400d814a022c0c2808501c21aac0468025005201ec2b287b517421d4c049800d019a08c414b829b01d608fc0748aa3062a317469a843f0b1e275a075c0a50116061404280e10d56033414b8029114e1cc41238a0481c3173c19340d38d1e2814343897b13a226a435a873d0dd103363da800d1312021439880b9019a1a3c3438a04819b02945d0891d0ea6009439887b5011600a4042808d012602e4006875711be1f1402486ad1a6a10fc02d873d1d4501260528ba10eae2354046808b0aca1ed4024891c81731b74502400d8ea60294012808b00520214049808d0e6201ec2b287b517422474665868b17ba38241ed83e11baa003414c856d09722354024409380f615943cd818912de064c38480eb0126173c29e86ab19f202e44bf8aa90c8d02e63cd856506be0382046c08b014a15940e340858116321c01480c90f6a1cc401280a51742247400a867912f6317442a858f13a20c1c1d088c3072a2482024c9ad02b22752014c08b014a1a046438731009231741a081ff0aca1ed40128ba1123a2784014808502ba280a042cd8111a629f446d88bd11b222b441f887b11fe163c290873b1cba192c0598ad90ed21bf437f814f08a609fc10c86310c6a14e42bb89a90c2620a4042833505e6046c04d837b112100a604580a50d021cc41a08565004a2e8448e868f140a00a4501873b1cba02344698a7d0ed216d410c853f0a823a046598413070a1efa046c731140a00a40248c5d0b1e022c05283410aca1ed40128b3f0eb22f9c69a83610f36062463587cd077a1aac2e783130a7e32cc690408b8f6a1cc401280a5174224742f4808b00923174290858f12c23b0404e88f50a621a3c502887710f600a453e88d914062cfc3ac873b1a6a0d8470d8af9198e1e6c168896f056e1aac29f84eb09c63482045c7b50e6200944b08ec112f60274045887b1066313c62e800d16b634d2045c73112f61ed44b0831d013a00944f080371d821d4c0528ba1123a17a446c88e709aa02341f2879b0116262c2bb89a90172317448b874f11ea108462d80d3140a0a4c347888110f20d840a28af9198e1fd40bd8a91019e20041d880ab0a720f6426486aa8173))) (q (q (ReplayFast.packedGroup 6 0xfdc6dd89f688fb1a5c4df447b8cb215644cb8df503ca3b8a23cc35b08ef0d441b2c365061d09fe2ac88ec810b16fc2de87670e06096413f80850235013e02789be812733ec049447386a21a12235c69d137d0a7e1a6867505920a7c04086d1001511a633a82c900de143450f808088af04140c24147807a108c0a380b48897193401c443f83f20d62184cea5087d07ce2a3830903e620da21fc8a10605020e041837880af015c029838e8857194c3d8435b86b60d7402c41fb8f3a07ea210c1f907f5104e085836f06f110460838164881f145c5a244078cd61e7416481811582222a1f5c54707d614fa1f7c31100a10fae2ac80ab00a20c4417b43e98ade30fc2fa4211986a152c12282b704f22c1c10882e511b2027c04d887b12660cb21f3cc35059e152c276812681ab0c141bc84b701a90f6635580c708760f621a0c34115f60dc43d841478306051a1f0c1eb0045024632c82af012207ac3d880c51525035e1228c3507c227dc06b803287c30e6c1efcaa707b7289402843d981060d7a1ebc0df017e39ac1e343d582160d621e9cc35059e152c24f8126879f028c29f43c786e20d1c35543c1863a0142155c8f1055609e46558038876f163c29088d51092338a1d2c5210c46316a073c33b080204d407341439552050a15cc25d0d55046e08d82b8806b340401a432f866e0cba1c9c053079d0e3e2b585b0801f15ac00741118ad604421c6c56b0b590e0e2b5849c830b160c0c243798b0206121bbce750309020e04181848207040c0c24375892a061207fc0ff0309041608281848217042c0c243718bba06121b7c5cd03090d962e4818486c7171c0c2435d8b4e06121adc5a503090d4624c8184868f17640c24345893606121a1c49303090d06009844b0945017e2c7805e81a3115c068433f8e7e1ef20aec3a10f55006e00d815c839f0ec40e743358e521eb20edc73b0d8104be16a812e832f1e740cb41b78cba06da0b1c64b03b5006600c87a882ab058c0aa43338cea1952197c277135d0cb600d8706816b19bc05a400b8cca002a193c64d06e10c961e08afc8323178c0c840bb943a02ea191c73d1a1d05c600d817083c301ac0f041338a5204ca18fc55508f10c663378d2281231964048425d8aaa35ea013c25d004d0c5e2078928862b1b4c655430f8afa0612186c57f03090c162c2818486030f3418142ff9dba061217ecc03106e079c05f832f06090bbe4d08c350092311409340978f7e025a006c00d0c410b76006838c80d30034034419b801a066a0a5c00d02950b6e00687f285a3003446342cf801a39a20a0c00d02810b2e0068ed2857f003466842b7801a10aa15ac00d16ad0abe0068e4285570034717429b801a38b214bc00d1ca10a3e0068e3e84f300345f74265801a0d1a131c00d0f41091600689d8841f00341a14201801a0d120d7c00d13610636006879e82eb00343d14139801a1e9a093c00d13c9028e006856880a300344b4404b801a19ea024c00d1425010e2f683c1064500be00683e5009e1bc44fe8a27187a166402585491cd2152c4f28bfd1c5a284c01789c511de2f6c1cd83651036136436185b50bde16fc46c88d311be14e45f2883f10861f1441482cf1e1a0fbc15a834a805f00344fe804b0a9627945fe804f1c5a39a42a48a270b3230f41f286f1005e061429085b90092010c47288d510921d642b8836101de0d645da874b0bce0f842748a2e808700344fe81850b720d24677876d13620e541928043133101260068c3d009233bc60a4049801a30f42dc8521120e239446a8849015100be00689fd144e16640278c3d005e10ac3ac88d314fa01245f2812719a218ba024c5b51456186c6c6876d0492020c72b402f9c1e00bc30d8083014611ca017ce0f024e01243af866d005d012e00689fd144e16640278c3d07ca1e8c02585b50b7206140ba80510d6a1d7c477818d02160e542c2858119ea124c341866d19b610aa028c00d009e0f943d189fd144e012c0ba8c3d0b7206142da8599035e2364469887b1066210c09388ef00a200346d84051801a289c4e28365009e30f41cd89fd0b7206142da83e51332244471e8c9f0cc603bc4b486210b0a2a2c0808873018601447634127848a04e4480820f024e1f5a09ccd011226092c15d810506ba14a410041279202083c3368139024d09160248e0f0cda083c2c28493169a0e0c093420f820a0a6c0414127952e1d2c54581270d5506be00689fd009e30f42dc81850b6a289c2cc881b13ee0914504402f831a042c017812682eb013c61e85b9030a16d4006804f1c5a1b1c504820b0ca60914507404b801a16641f2804f009638b436381750eb2237444f85f3141213c434b8dfb041505d61ba8db2809700342cc804f187a0f943788bdb13ee0a3c54a8a530ed21db41468d8d13621ad41ca826500c609e42a88825116e1b14107804b047205d46d8842a82eb00342cc89070eb22cdc46c88d311ba05d443d889f12d212a46d383250a5e260c4cc81af0cfd083e0068a9513621db41ca828d14a6098c483834f06ee1d6459b88d911ba05d41f38819113e25a42f980bf1b4e0c9428183091306266432781c9041d0996609889911aa1d543ac868f04c90a3e006859904c6241c37888e511d6235444f87550eb217cc1bb84ab0edd09e6529828d0a71099601a8a9c84c7) (ReplayFast.packedGroup 6 0xcc20b4cac90b0e167c2ce8379088603bc01a86931bde27da0b3c9a1024e30d427f8bf31592166408a411f8d7e1f1a08ec7b716661f1c3b44115822a17dc1c48899112e1afc35e88d514fa08543aa8b3303e904565d3859f11f1011e0c68c3517e60b4c06481ff07ca059c10f804706fa2e9c0b4811f022a047446c88db11a621ec419883f117a29f4421882705d62dbc4fb819505b61db435a89bf072a0fec3428dbb090615cc1a141959342049c27f85ef14fa1edc2de854f101e1fac0d68219036a000c0ca80b10a6e0bec20b824d0109087e61a8bf313422b2406483e5043e17ac2df85bd00ea1afc1d88ad90d221a4c397421f831a30d45f98127134203241f2821f06a623ac44f89a1024e30d427f836c86a71edc59987690d7a01d210fc16717e603241f285490be226fc1a98049043e1d6416d88d30d7e1af453e8b3300e9087e1b0836b07f610044fb81f9089a249c10f88c886a71adc16d876906c223a420088bd054a31121a5c6db08e5002e005806d08d10c4634282bb06860162004c83700110a9e085875f00690a7623d805284eb1da424785f284c306bc1f788f0827715ec61a4135853a1e02049c55d177e024c25640298052086207fc1050b5204ec05083450309020601888c880cf0f5435540538aba00f4040823301da1aac04981350af100a623e81af11e20c44028800d0052060c029402988d6019c130818d17e623c4014868f001a0c2c07f88e511aa007c3ab89f706c2108207fc46b00ce09840c68c3517e626841578c3d035e23c4169802905ba00341858b3304ea0af435582a702660fec07f83ab06a627da07fcc350eda26fc2da85b901fe1712153c68f072a07e43b6876b153627dc4df85b90d7e12442a8836b1a0637bc4ed85c50ffa207c46c8c51022620cc53a4275986a10041ff852904ea0e540fc876d072216d42dc812b06f109862358bf300ce26841578c3d035e23c4188805100521a3c16e800d0616062413086ab057a0d2c47283c907ee0e5415343c98616003434788f108d6019c5f981af062201440c4802904c21aac16e82bd069623944d082af187a0f244fb83ab054d0f2600683538702014a1a5c8d5003e1d5c4fb836107760fda153c76b0d6a1adc19b804884c3014c006830b035e23c4188805103120b74014806b0ab220dc1198a5104d503fe07f8378846702f4040c55d0959019e39a800d00520f2416e830b00ce0b2435387910d65019e5f9800d00520f2414c81af11e20c44028868f05ba0c2c4d08067186a34fc2c58b8511ba227c04085b500560af459081270cde272431280a68103020434789a10616003416e8029035e23c418880510792019c61a8bf305322e1446d88bd1a7e08cc15282c3057a0fd435580bd02ca098426180a7024e13fc5c0870084c31abc3738b8317161e0435a82ee8467003416e8029035e23c41888051079208cc13086ab199226fa130c17d06a602f413a8ed702c908ce34f89be83db1b9419b40a7807a19bc685408193420c2c00682dd005206bc478831100a20f240338c350ef62fcc3478299170a237444f858b079216d401585e5057a0fe41ff86b302ce381c2fb83d109fe333c093803d0cde08b2033c1890f260ffc09982bd0d56175c68c860d097e029a014c68f035e0b74006847d00520a6447882d30622014439a8bf3010217540c487930466163c0f6877d072a0efc4fb836b0eb6234c421834b0462019c28384db0d1a1aba0f6c5d50dbe13840f6860c84670b0c13a8eea810306bc4788bf306222684564800d053213241f28c350102049c09bc4ff0b162e1446e889f11b221ec46d854b0a422c846848c4f0a5e308467485fb0b760b8c170841900ea05dc3978801054e155c1198260810306bc478831100a20b4c006829900de01b416e866f01021b8c6dc40818b12148401e8b8511b622f403782cb0092020469e82a50e0a13c46b9402988fa06bc16e800d061630f4157802911e20c4402883e3024e11ac2f4868f17e6063467988d314fa26fc2e28183026e1db4471839513ee0e041fd41378b6a16e42ae8351177e04dc18743e3835e23c4188847d134200a42f48c3d0d1e003418589bf0b8a1a745f9818d07c616d42dc8351060a04b418743e389fe044c15784c907ca123435f83e30eaa234c46e8a7d113e2ccc03a85f687c7161c2c5835108ae06141f18bb8891b240c59c876906a2161c472801f08ae27da240c351061d11ee01e866f0a16158c5df84df173500a601480538b8a26fa014cc3508fa2684347805500a600a415287350d5e003416e8c350e6a2fcc0d788f1062201440c482d3055e30f426485590b9e0e2c02486b708f60ec41d9854f110a11e42908d810b1e236446d8d3d10f622f430a86130dfe066c3258553184111ee3b58ad911d2161c45e860909e21c021c5c659089a2322014c1af11e20c4402882dd001a11ec3ca838b005111ee185800d035e0154478831100a2062461e848100a6044c169847d13422b24157868f05ba07fc1f286af17e611ec324866f1976049c02486b70ed6239c47288e9107e22b446a88bd042a1bfc37e84fb0dea076431a82fb086602ac2ac85cf0a8911ee185800d035e0154478831100a2062461e8481055e0b7403785590b9e123436d847a891b06240408049024e192c35b876b1dfa2b62240c3950756)) (q (ReplayFast.packedGroup 6 0xad45f68023005209840d782dd001a0584337831917e626843b0803d08a223c4564830b00921adc75789f700c21dac1ca811d186a06342dc855d0126060c05a80591a2a0d0c753409387f60e04049411d8cde0c6401e81890ac60ab414e805880c30b4c47388e5115a235410a84d506aa1d641a7846f05c2217442d80fb08161c9c33981d70c6d017e5f68bf313420ad43b0802308a206bc47882d3159200a413082dd001a0c2c0b0821900921adc3b488e711ca21ec45688d5003e085426a8355069e122c23787f7103a2174435888710b6017c61a859905b60b8416f80fb0e4e148c33981d7034618dc11c8061083d03ee43d87ff0c3e14d202fc9f7109203242f4821f0aa614842c7871100be14c207ac54b0b7214842c48b211136226444b887b109229f4297856f0ed2047420e841909a624c2033c195195e1b6c0fc806680f30d440fc40738a9613fc35b864b1176230443d88ad00e2227c610809f164217ec2df81e1100a05da038c8ad10f6152c35b864b184214c439381170b7e03d2011cbed00460862026c29917e6049c4d08c350b161dcc35a83d10f0216d4038402380460134006802904c20b7403c89bf021201ca06cc0fb053102361248a4e80e701cc015808d0f8501ce1df820d053201cc3c08dbf12ea113c0be80bd01b203f402c8ec7070a041c21280fb871a131a03cc00d004601341df82dd03da26fc0158b82809b008c006804713422fcc011821900f20034078804d0d2623c44fb801f11320a640938ac904c203241f28c350b160f9c242813681e32fcc47889f706d60a644df8a77129a30d2026c8f113ee0dac078800d009a0a640938261019200341f285210b1613fc469884311b220cc43d88f113ee007c44c836b1592152c1b48ce901f617ec0a5872e81e30b7432c829911e200a400681ad05c6189c20b81c7186a16644528c5a80f32fcc47889f7003e22ac0118299024e26840d78ac90052003416580490c9601e44df86910d2603c40f286b50d0e08c409d8aea83cb27dc00f88ab06d60b4c5bf813b15d62b44418828505e60ea440f8c850aa104ee4fb836b0532202c46f8a77027507865bf80f50c26165207acb7f0c6618c40ec827081e3192c07980f101ea110c23786bb16fe165430984350c6101e64d081270092192c1658bf311e227dc00f88b906d6008c14c81af05a62b24681816311b201e44ed8def03c20a1c13d8b7283c303d4079836b03c2153a03cc8f113ee2fcc68188d3108623644d0801f1172049c02481630c960b2c1b58023053206bc1698ac900520b740ff800d07ca0e9c1d489bf0a72153c414807915d603d40f0c1670c2a0e920b3c5270de6165203cc2310d0e1ad45b982510565013661a80478af626fa011c9a10052098416e8c3d008e008c35a89bf0d6e0124026821880131564004404d8cb21a142148627037607bc0ea4023808e0abc61e8bf3005209840d782dd001a0c2c01182190b1e013403c876a809b0b74130802917e623c4006830b11ca007c026407997e6163c1d5804d85d627da016c7b70ed201e43b54023808e049c0b38219035e23c45f98c3d1d5e27dc4d0802904c20b7401686490c961bec024827f167209340dd81e103ca008a016c9a1187a0abc19884fb09ea2fcc0d788f105a62b24014826105ba00b43b482db11ce23944df837b06fa22b4424827f08de01345bf871110de149c50d402d934230f4157833109f613d40d788f117e60984564802905ba170c2ac89bf04fe0bec01688ab115e2354474821514861edc3dd876a85f70bcc0ec8ad919ea1544349837d088500b629085b509f60b4c31a843308a6151443b887b015629f435288d905f61edc10a8a43005909fe024865904fd0cc60d788f117e63abc4fb8261001a00a416e830b05d7087c4df4167835e23c45f98c3d04c2003402382af024e268401482dd0616059c324864b043226fc13fc04917e63abc4fb8caf04fe0b0e0dd81e51df509fe0ea804884fb000c07b41d58ab220dc0ea424d8b6a15640eac27f1dc5059e75789f703122b2406481ff07ca26fc10c821f021207540b388e511d2235445e8be10eb1059e3db87690b8617040b341d5992226fc75789f70d261a441698ac907ca0e540fc876b19ea132447388e511d20df441f88ad109222f4221846f009a1c0c3f4886f0dea09f402e82fb09ce092c12686850db601240ea87110a4e165424380890ae909364ee802101610426161837f0486042210fc18902d207e410f837f1145087e0c4835b043e0d0c6dd80ff00b1087e74186ab06de0c3a0b4c351072611e20b3cc910d261a440318551105a110c159837d0faa1c0a023c2af187a2fcc09389a1035e23c4169802904c2003416e830b186a13fc02381670b6a16e42df85bd02d2087c2a883b10f6e239c47288eb107e22b400f889f13ee16642fd89bf0a9207d4024864b03b22e5417d421f97e630d42cc800d005223c45f98c3d186a0b740d78261055e0f94185804702ce16e40b485b51342049c27f8ac903fe087c32580491d5e27dc0fa89be843f3244348869308860df45d38cf511b6234c45e8a7d010907d665781950db607e4355817d017a042c0b24195995e34043428351068a0d0c0fc86ab1b761c4a0b4c5bf0b7216d44d086b5137e1d9c08f86850d0e0d441a1823102d2275c4fb803503f2) (ReplayFast.packedGroup 6 0x2c1c16d88d315be1ad453e8c6d041a27ba029c01702da02240098c35187a2b245fa816d002e194c16489bf0d2e0f9c0904013986a30f44788ac917ea005c314816d0b32014c1228b0711b2237c41987c503ba06bc116801313ed014e0b6801700a6022648889f700df01dc4df405382da014c4df40138ca601bc215837102160a0c00980d480ef194c363820b0d2e065434288a7033e189c518824a80a70b2432986c70d2e03ac0298195034e189c2338b0c80a7194c36382ba802f05b4029891111e230f401789f7002e26fc61a8bf50b3227dc564807711ce2394475887b11aa117c44f8cf30eb20d841bd82bc80ef27dc34b83e5186a2fd42cc80491a0a01dc0d782d316660a7404485210b721da414686b50d0a120c1f4856f04e201d2044c28501120e046dd831106861b3416b40898356069203bcd0507ca0bc409485210b7205243b6828d112e0ed40a285f4802f30d45648bf50a9a152c167829f024e323c334801711ca02a44df4017835e049c3348bf50072012456489bf166634140e9829d07ca166437880a9102e20f414a82f9076214e424887c910521fb400b80b10df201dc292808904120d841bd813b069e16e407087690c561ffa054c5990de22354424875906c204ec29085b9015104ee09d81ab86620b041e3406f850a246416e81aa80a730f4029802f848a00bc4df405391e205b4029806f137e0b2461a8bf50b322b24335869701b606bc169813b02431bc40fe812111c907f62dc85990ed209d435a83b7113104ee34b81a506c236ec172813b035a130431341a5850a0cc42d48347078e1f440fc86cd054501be1648c3517ea1664478816d0cd627dc16a836b003e135c104883d113223940d6809d00a20cec4e4822703920c8c0d780bf137e30d434b82750b6a151c181843914d208da029c2c9186a19ac2a4854b059e049c19d834d139200f415081a503fa01bc02984270a250af6378876f095612bc2f9852f0b6a148419841ab9232065c35582eb079a0d62094c69707720a14094835f0d6a1a0c16f876882530a1475686870d0a0c44094824906a20e0415e40db8d2e04241dc831503563bcc27380db1b750d4e18a81ab1de636ec1ba8447084a1052199c32907720c54724848911ad06ae1dc8c8f03550cc6142830506a210fa15dc697046d09ce15d8272864b32844a182ca841b2a543b4820d035d01fe1dc8c8f1ba60d5c0a8807f07f907a60f486dd077609243f1431592460c94450421b9ba6086c32389271baa37040fc871281b32fb406c405797da015a026cbed009903c65f680f085f72fb41c7402f97da00ba16dcbed05b50bce5f686b285d72fb45e7426397da098a0c6cbed031905d65f6817482732fb409c42e397da16ca0bfc79d02fd0b862c5814885bf16d418242dd878e0d4418242d7878e0c120bfc71d02fe145460042b98f3a1d7c38b87190a1e0ae2040c08103c907761d081dc857b1c4c3554261830e098215cc2c10d550ace1bb8164829f14840a742a7988a08fa0d5c1ab1ba50a8619982ce83531e740c4894703510a7e16a82d313ee323c0d7429d86fa168c04f8208850f02fc2f681a8850b04145d982a682db2fb40b6427f86c62f7a130c38104c109ee3ce82c9065209ac18a42718cfa2232135c18107860ffa130c1f907f907ce2aa81f284bf14842c4872c84a316e407a852b024e21dc5978b96849f02fc12780610bda097a127c55d145d081e4308c31058a081c6b683450609065e1e38481032d093608586aa82bf0d140af841483e7293415c41c58c8607140f9424b896a0e0a11ec5db0479091e2dd80c10be908f63f485510162022a0a7c711029e215a11cc55900a1069e10581df034d08ce2cb874c846307246c1422d91e230f461a839b07be2442112c5210b223372106c6b5195507be122831b04f2014417e803883af0d8c29f41a38346075c36e883683cb0d8c2a041d78346071425d41a3888a31bc41b8bde832f1aac08583788327196413b803305420f820c2c2d7048d052e079839882770d0c1538184826f0dd41b24131873a064a086c50f122629b412581310702139420d860c81b7004c0378489049d015632b823c805301440d78261125a23c2011c225044e19d402040118d6a26844df86b7032a0122005c023009e002c16e800d004600a4130830b137e015410c85590f061e740c4810d059219ac2178d55032e1d7c4bf883704d61514073801108590156185800d05ba09840148023001626fc1578c3d059223c40d780db00aa19ac10c4129868a1a1202ac2c900aa1c6a06dcbed186a2fcc35a875f0d96017c0be80bd13ee07e41fb836101b60594085858b0b720b6a06dcc3517e616d41b8858b05b501565f68bf3059223c449d812900aa142406d89f700be1ad448640db859207e4486875f0e1a036a094c93b13261c34342410d8592197c0868bfb0d322dac075410d8cbe0b243c18d79032e1b4c4bf85d31809002e16e800d004600a4130800b053e0d347828687137d017e00f8d6480a719d418c80590306014a011c02904c20b74006830b004600f402f8c3d02c208643378061137e25d43438685021a3c14115822d057a069a030c17d0465017e4df8bed17e6098416e8023007a00a4006830b00be16d40308587043216642c78c35043e06242b1888302520de2030c21900be)))) (q (q (q (ReplayFast.packedGroup 6 0x23c402882970cfa2362011c0130616002c4788051063a00e418d8245059201bc3358c3517ea01b44fb8599025e06b4011822f03ce01041e380570a8e031406186ab06ea005a017c16d009230f4478829b0026002c01f802f0087032461a8bf505e20f9464789f7008a318400f81ff075a0ebc47283211a0a14e4420403f861600bc61e829b191e010c4fb803f0089010e05f8c8f008627da037c1e312bd01b61dc835280af10f42208a1d1de500fe08082c90cd602fc1e3854717b22874275844709ba1c6c3548103012d004e0278012802f10f45db401382da004c00b87230e4a0abc14d8bf511e230f421580c5007e091415b806d00ae163c2f0805080db194c5648bf50de203540f2808113ee1524028801f07360274428829d17f2147425787ae807f004c00b829b02da0abc21585d30ca6029404880eb007e06041e18afb019a01ba032cbf513ee014e478821700a100fe13d879d03120cac4a3803f00da02ea01fc6530da61aac32084bd0a1e07c42248717016e1aa40508254806320cc17488f0802f05b400b8053002600fc018805700ca031c132813b019d031e032816d0026005c029803f0062015c06380cf959206bc15f8bf511e230f4122805105a6088a063c3cd006501960b68013002e014c01f803100ae174c5ef806e806305b43298adf0da61aac215822108ea031c636899703be13bc21d807b041e00c403780cf0d5201941af40cf8ca61c6c18b81c280df23c409089f68063194c4cb8559006203a42a080a10d52081201fc16d002e014c009803f0216015c02882d117ea23c410b89f7080e01ba066c0c507ba1042035c1ad05c9015e035865315be002201fc79d0ca62b7c36986ab0856088423a80c718da265c32084090582077c148851500f61aa417984cd0402156401887d2802f014c009816d01ce23c461e8017048a26fc34b8d5700922b245fa88370a4228040ae88d9035e21ec01f8057149a15242ac8c4f013a014202bcd570ebe1aac68086851966125c4f9403f8d2e355c0f9402186721da200bc0130f3a012461e88f117ea039c02985e902da1bc401f81270b1e033402882d1013a313c43b887d110222a441387c110d21fd44df86971aae005c41b813d0302101c1de81290c1a00e402b864f006e033c055816501de03f4092838700b21704241846d025a0e142198415020d005e41385210f3a2b245fa8697002e03843af866b099209cc08680350d0a00e41c08dd30906125c13781af070e008409f82d3015d03364df86971aae03341de80f882770314180412d88c600dc0e882130c6904a61de81810f3a14543878dbb006a0fec724820081f3174c0c0879d0ab202f476d860b02ca145409682fa81c31d7c3ce86ab03f20b0413086a902fd00fe08586690f3a038407c813b007e096c0948dbb07e60d9a09dc0e10aaa19a428b879d08fe0ab422082fb0d560b0413041298f3a27a40c481cd106d03e607085550f3a07ec16486f705f6061c189826081cf004c2f488f1187a01244fb80a913ee23c407c80530026042c0c0879d17ea007c41e82d5009230f42e981210ab23b6c05e81290c16145416480e705f5042e0c0879d0a2e174c2aa860e81f3004c2f488f1187a01244fb80a902da004c02988f102162fd400f883d05aa012461e8121025219ac07c4129807201ec3e78c4b035d04865fa805105a2085a085c049187a17a433480a901f3005c4df40e18aaa145c3ce89390c0e061c41b86a90582103a029c01302da014c06a8c3d11e205b40298653002627dc07c80e106ba1aa41ad8bf5003e20f456480810242014430186010c0a1c84163824481c3004c07c8c3d00a6042c028836f17ea23c44fb801f107a0dac16a8ac902da194c04e860505ce0914417879d01c203ac0c088430c1a06bc5b78515075603bc1f581b90619048652681e50f6606ba085c16d0026014c329808081f327dc02986d317ea23c400f883d187a05b432980f9035e356c355816d0ca62b7a07cc23106450356329836315be03e41a081210216104c06a835d0d8e1a5c18841218ca6050c1ec40f98ca62b7c1b1827f03be1aac0858413060a0d741ad84290d5210c2040c559010103ae3298adf06c609ec2158a1d0682060406283dd056503863ce8653141e082a029c053002605b44df869702d20a141b18379060a0d741ad83450622090c3af8e0b136d014e61e80130bd223c402489f700a602a2044c79d0cd60b24135801680a70d8c0b688f113ee02245fa836b05aa17a406b81af1806014404e814104121a3c4df858700a5035e00f88e5107a0b541d5805f029a2e8c07c40a997ea007c472885106d60b545648245053a18141cd8b47059a0fb454d86c30a3d02264df879d0cd2145c34b8017081e06041b782c706b61832029c36308ee0c3c65983450a8e031477680c2802f1a5c15c4013805e004c61a8c3d002e16e4157829b02da10ac09e88f117ea1c9439183e5012200e414e83d300de2fd42c588f1159227dc14b801f09ae085c43388d9113206cc397887b0465005e00982af053605b421580c500da30d461e88f117ea1c9439183710a8e15042228549024e005c122859901ae2c1c01c88d9042221ec6744017855e0a6c21580c506e2151c22285410872028a009c16d002e194c5fa88f1187a30d4009858b0b72014c12282b702ea) (ReplayFast.packedGroup 6 0x2b245fa83e508a201a40d782d3053a01742e085c300da12442a78551100e1f2c037817b0076236446987f1015e02b4065406d83b20ec422c40698cde0c541dc831f08463bca033c36305fd013e0ff8055002626840248219002223c41f280c9050e013c14f81af024e019c03689be80cf192c5fa829d187a1adc56485210b1e01742e085c300ce239c4728833107e22b43ff88d50e222dfc1aa8d81047a05c44ef40678c961adc3db80630a9e1544416806f11b2236c43d88ad117a0784040809b1842116c29a405d97ea163c290829d187a1adc564876905b6008447388e506f61a4441987ff08de05c44ef814e80ab30f400989a100921adc00888f117ea0a3c4fb801f00be23940d787690ed60a1c19485b5072a014446b809d00b2161c2c789bf00630d14187401d8d420422008c013134223c45fa8c3502da063400e8011055e26f4018805d13ed00c615789bd186a2fd400f836b1132166401e805900a2026419580bf184a049c03d84ff0a962ea40714011802600c41478039186a2fd400e816d187a26844788069035e00440398051007a0d844df81af007230d45fa859900aa049c27f80f50ca23244347806680ab31b402a8893077a2dea039cbf50b32004c61e89a109da049c27f80f50ca2324434789bf195e0f1c0fa40118026268435a89bf18da049c07a80110b8a0e0408285a900e3086c124826880d3004c018828f031a30d44788bf500bb323c028803d06c201fa01ec09d0b321d6410488d90e5621ec4dd4031803a05b432c8c3517ea1664009818d187a268447889bd035e0b4c018805f13ee00f4028809d04120d8402e8127014603d42e5844d03f20d5c1ac843b049901764788013187a30d44d089bf00a206bc162825106e2081a01ecbf511e2004c61e805f13ee16644d08161024e03d44df833b03d2065c1e381f50d1e04cc1ca8ad88063196461a801313421ad44df8c6d16920cdc1978997024e370407a8d6d06e20ddc0348379060a025c1a182e2803b004c14d801d051e244401c8c3d1342012435b818d186a23c45fa803100a20b3c2cc809d007a0bc416981d30402082422c8361072a0fec1fc815101c900f604e8c3517ea16644d0844b187a1adc0c683e5035e00f44d5807e807b1664394872b137621dc43c8a7d11522264682876b0c66279c11d403180260a6c00e828f134201242258039187a1adc61a88f115922fd41f280c9053e323c0d781d3039e11641d98599053a00c408b80730b7a31ec10e87a48063074c35b803111ce239445688d5126e2cac10a83550c26006402e40318d6e341401e854f00de208c016c8d9115a08fa00ec1ff053601240b68c35187a23c45fa83e50b3200b402882cf013a01644fb801d035e00fc295852105c221da00ec8f1013a30d45fa8599187a004c4d080490d6e0a6c56483e505a60a7400e84510c96045c03880a10b7e22ec46c8090803b2fd44788c350b32004c04e82d304120dec14e8c3d1342012435b829b15920074348835516722b6446c85bf0b7a0ec443d88ad006214644dd8c21067a218c20586b10c6d0076221846f007a216c473887b01f614dc291801c80bb166435b805d0d2213f4648405d8d6e0d3c221846f007a216c47388ad01f62dfc339405985aa09b2016cc3517ea16640ff8c3d0026268402486b7053623c456483e501920a7c14e802d024e13fc32581170a9632442df86910d261cbc22185fb1056227444b88bd14fa0202016c33b186a2fd42cc8c3d0026268402486b7053606340b688f1049e0c640d7805f13ee00b4250869100b22b640c18395012500b65fa8ac911e2004c4d08c3d186a05b4024829b053e093c0d7802d0d6e017c4fb83190cde0a7419d80c90b3206341f2805d11a629f43b5803d072a110c049837b03060b9402c80b5137e06b45de405d853a166435b821500de33cc1a786fb007a239c41f805d0e5e0e242de853903b20ec417a405d8b7e030408a403d96660172016c29d0b3207fc35b83e5007a22e4472821d0f6e00b4349837b0e2a095c172403d88a20a742cc86b711aa08540378355069e11bc42d803d00ba239c4568b7f0ce6215c07d8613003101763db8d050aa100f601e866f067607fc1f2805d16660ecc37a88e711d2116441f88bd03920bdc381822b015613c40dd8147014d028602489a1024e192c61a84ff15922fd447388e511d220fc46a88bd01422e9c10a82ef043a1bd205bcbdf088a174c46640918f6e0242004c55907160022052c9bd14b902865d18834812308540378355023e00b202bc55500ae14fa044c55500ae075a040c25902361c0a03bc363180501be10a835509aa110a036c33b0312087c35085c506b60e0407f404f86760472022c3291a6226fc1e28315005636fa01fc3b9062a3bcc1a38375088e005c1e7402f811a0efc5bd802b0f0236fc4ba817d017a0a2c3898165102632cc227851b01b203f41c98058805b110c37a802d0e05008e1e088f08027008c009802f05561b1c4df402f8026008c0058b0b007223c418e805102da26fc01186530026002c58586c7041601dc0d08697114e30ac31388b5036e10a2011c04f0026002c01188f103de23c4009800b061606a4028831d007205b404489be8047004c00588f102da00bc028831d063600e4122802301b626fa011cc3502da00bc0118bf50b16)) (q (ReplayFast.packedGroup 6 0x31cc2fd8b6910f616fc2de8d0900e9004600181190015003e647828e800b008c01c40018006002c0008153186a2fd414c858b0006002c4788051004614ac01c887b008a236414b40018092086414d8c3517ea166400989a1187a1adc001800b11e20f940088005001e27dc093801f06d6000427f864b022e22e4472808519e9004661a8bf50b32010c2dc852100a225b43b4400f986a2fd42cc8013134230f435b800300160c2c478800513ee0a3c1b58cf5072a235c00b8345137d0016001800b191e008c01f80388007000c00281c7137e00140b6800305322fd461a858b0026268436c801d17ea004c007872511e20a74391800500061b640b68299186a162c4d08ac907ca27dc078801f06d6135c02c88d9113200f404d887b0022162c27f854b164233a42fd852f0b761cbc0bb841903620562007c003000a1b640b6829917ea30d42c580131342003c00ec2410b6a0edc44c8b21002331b4093400f80060a6429080050db205b45fa8c350b16004c4d088f1159227dc07882d5003e0dac4e584d700b2236441e8899007a066404d887b18da046409381af0a961214123852f083208f2002c003008e26fc61a8003000a0b2c1e2829911e22fd4192815300a20b3c01e806506c201145bd81571b3636fc0fb8dd70d5500164df80030af626fc001800f077e0a642908bf5186a162c009816d009226844788ac9002200e4225800500a20b3c584887710fa21e443d88a9117a226446c8485170a01bc347885f046a0234015878112ea04f42a882a903a20a9a002c013134201242258003077e0a645fa8c350b1623c414f8c8f02d6001400e81270096367401587811b7e1ad44ba8773017a1a3c2a3851b038500760c88d9d0056295a008c00f00060a642908bf5186a162c0098049134223c40ff8045035e0b4c0088051059e00a412f803d161218541bd887710f20cf40da86a5113202b44068247090a022c29c401197ea004c478800f000601140d782d3053a07fc1df8299186a162c0b6804913420cec00881270c960074017804d06c21a44172817107490076347869f0b8a2e146dd818311b60fdc45e82a5162500461df806112ea04d2007c003053214845fa8c350b16004c02489a111e22b244fb829705aa007c1b584d700b2272c46c88d3053a22e401e809b0c261854421805102ce176c410800f0072112c0d9832d1062087407986ba801f2b2402486150c2618f440885db17ea23c400f88b9186a004c4d081ff1bd2009c19e81af04ae094c382850509ee1b3a002cb7b1df60d84035400391e2004400182af053605b400789bf137a00ec0d18035112603142e98004801f000c14d8011055e05b40528051137a00e439285e9002626844788ac917ea0f944fb801f0fde0a7404e80590282163c2d0869304fe110c09382d1100600dc03e826e8007013c016801d02da003c0088013134223c400189bf17ea30f405b8127007219442c7805d06922b2402a81af05a6073c14e80210b82170c2a8806f0886236c45e8c7a80bb1a4427d8c908043163c290862900421da4348869311ce2394238848b0ffe21241db87fd024a15bc449840d027a09f43ef4055816e00d402e88930b6a0314002cc951bad000e61e80130022003c0b6801d005a02dc093804f00720d2431485e9134223c45648bf507ca1ad44df86bf0d7a148401a81af05a60a7400187670b86047c29c806300de200446c88d30fe220fc3ff8a7d05ea072c3ef8a11000a09bc31f400385a60a742c785210d7a1afc35a83b7107a23940a6811f00c61fe403788d911a61ffc41381250ade03dc20680030fbd00d65fa858f0a4202941dc805105a2249404e88f50a621a3c43d803511b21344038404f91e2003c016801d02da004400989a1137e02dc65881af05a619640ff8bf503d20b0c0ea805105a2148414e809d189e23d443b88810d221f9441c817105d100b60b6800f002630f4478828f13ee2fd400f883d0cb226f40d7805f15b60c8a00ec9bf02da003c00885e9002630f44788bf500760a3c4fb89bd01ae06ba007cc3d0026268402486b7043200444788055003a00e4225800f024e013c0168bf50b1e148461e86b715920b4c0e981cf053a0cfc22c86130c2a0ecc03685c10aa2066c037809b11b221ec4568c4f0a6a115431a406d97ea163c61e86b715921da416d802111ce0dec34888ad069e0c9c29c402d824e0d2461e8bf507ca06bc647805d00a20b442e085c3013a00dc627887710fa29f43e0876b08ca0ed2007c0131342012400e844b0072015410c801111e21144027802d035e003c4df402d8a4230f435b8ac917ea0b4c0e981cf053a0cfc22c86130c2a0ecc03685c10a321544431802d00dd01b65fa858f0a4230f435b8ac90ed20b6c01088e706f61a4400c846f10b603ea007c013187a268402486b700ba16d42aa8a4d0a8214fc12e81f3087a092448c80c301ba04ac007405d97ea163c61e876905b623941b088491ba603bc092404f937e00ee033803b00f20e4a01dc06706fe2ec200ec055002626840248219002223c402789bf00a202740ff8c3d0d6e17a45648bf507ca007403385210b1e00ec09382d10c9614c443b887d110221ec53e88a9117a1fd446c87690ed602cc26a806f0b6a170c401882b0aa205ec040828901a218d201dc521013a07fc61e86b70bd2) (ReplayFast.packedGroup 5 0x1a4c00c400f873e02c2002c049002626840008245000623c400785d10022001418d8c0300a100462e8864b024e26fc31c81f2800b26fc001800f0ba217a4009800117ea23c412282991402237c3e288db117a2364419858f13420adc0028725053a31d4172805105fa00e4158830707e2034c1ca81790f02200c35a801a800b000c00785d100022fd447882450532280446c88ad1066012415b800513ee31f435a8975194603140e486330c6a1ca42198c750472150a002c00f0bd2004c0008bf5000623c412282991402237c3e288d310862364419858f0092268415b8ac905aa302c02c814b074a31d404d861500a2059c17e8805000a00e2007c0130002000c09c8943137d001615880b88007004c000829b17ea2b244788245056e26840248c3d0d6e00144788001001e07bc001400f987a004c0248219000223c400185e904c60a6c05489f70026268435b8bf500020adc12288f1000e236446988df10f620cc4568a7d0f8a1da43b582cd0b6a0e54007864b0896049c6d3855500a22934176818b035a142c3558de50a7e10f475480c2801f004c00089a10d6e1da412289f905e22fd415b88f115920054007858f0a4202cc2a8854f0022110c1b9809f0e52061420285348023153c411869100ba31a40ce823e801f17a403b86d500a2076c3948c74800f2fd4000824511e22c1c50089bf0b0e0d8c018836300ce065c041861d037a246a001c29b0026000461e8bf5159223c412282b71342012435b8003000b06bc15f815d037e14b467a4003802630f44d080490d6e30d45fa8001056e0914478829b031e16640288b0719ea0b6c46d83950b6a22f46d389e305de0ac401c4001800e0004001800b02da02944de8004800f0004001800b0022000c0078023007201440248013134230f435b829b04320004005830b11e22b245fa8017024e192c00e83b902760c544918db711ae13242e7844701560b440e484030a7e0274010858f137e313c47a805d066621dc440869301de04444548827070e023c08986330c2a001a010c4470b9e00ec09b83750b5e393200ec2190536012400989a1187a1adc001800f004600e400b812700a200042f4800b061623c45fa89f7003e0dac16888651172239404e876b189a0e541d788d71382268461e86b70ed2192c36a84cf086e058c230868f137e105c0af40178006002c00088f117ea01a404489f70b1e0dac16d85b500ad003e14d80130002000c0058287001d00464a289be800300040088c3d02da000461a80130006002c4d088f117ea0f944de803900460c746128c8f024e27dc14784ff0a96194400f8c570e46166444c88b911b2))) (q (q (ReplayFast.packedGroup 4 0xa741ca87630eca0e8c002870318b6163c00884cb1915005600989a1000209144788bf5003e2562006c003002600043b08263048a23c45fa81eb144a09dc32c8033032600346f1805111260e5408789f70082056c00f8851122a2e3461a82a502aa08a42a481c100a60d6c1bc400f82da0bc43b0801313422fd400082b7048a23c40018629001e00e4147805b0562001c40b8851117223945c680d307e227e41ca89bf000a148462d858f11b221ec00a854f002220544428173044a027c0b78bd50aa6117429a4015802626842678cf68023004c0008bf5056e316c469882711b220cc2c785211342091447884910aa21ff440380110ae216e43b3817900360bb2008cbf500020adc478808701ee0b6410440058002000c00388510072004c4d0824511e22fd4002805104ca22c41848c35089a0d2c30c81c4800f000412288f117ea235458380070b3230d2007c8f117ea000c13b8033001a1ad41ca89f705261daa006c277145a1dfc019400581be0f5c1e583c68007004c0008003053223c4002800d05962fd45648245056e268402481af05a628042c783a511b2236c46f826705ca184c30a883f117a1f1404d809d0aae176c40687e90022005431682f5001e0be200ac615002e06d419a801518d1005e6bb8ce5002b1ae409840118d22) (ReplayFast.packedGroup 3 0x2740288009000d00360028c3d0232000a003c003000a30f40008013027232844df40058ec2000412288f115922fd40018629000a001c15a81af057e0b4c01282810e3e07244198203007205b46fa81dd0d6a2a144274007802600040028649134209144788bf50006086400680390ca2005409389f7184a001c02888511162273c61a40058ec2004c4d08001048a23c45648bf5000618a400282b5035e0afc16981bf050220cc41f81dd10a2213c46a8a7d147a2c1c10a89f91536053434881230f49001600989a117ea000415b824511e205b400787230e4a003401c89bf056200544fb800710a222e45c680d307e2)) (q (ReplayFast.packedGroup 2 0x2c001824506360f6a002c00711e2004c000800d035e2fd41228005187a0a642c78267013a014404c82b718b6237c3e2800f02da268400185d109da156404a80090072083c03d82b1138e03b2007c16d001a06bc0018005187a0a6400989a1000209144788bf513ee007c1cb8851170e00e40f6858f04ce) (ReplayFast.packedGroup 0 0x10c873711e2000400282790072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h50 h53 h58 h60 h61 h64 h106 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z952,Z4146,Z952,Z952⟩,Z1639,Z2472⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),Z1851,Z2736⟩,⟨⟨Z612,(R Z3926 u50 50),Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),Z2033,(R Z2883 u64 64)⟩,⟨⟨Z775,Z4044,Z775,Z775⟩,Z1510,(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3521,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z991,(R Z4162 u60 60),Z991,Z991⟩,Z1720,Z2583⟩,⟨⟨Z448,Z3763,Z448,Z448⟩,(R u71 Z1156 71),Z1905,Z2786⟩,⟨⟨(R u6 Z650 6),Z3961,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u60 60),(R u57 (R u42 Z2070 42) 57),Z2911⟩,⟨⟨(R u1 Z811 1),Z4064,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1541,(R u42 Z2346 42),Z3312⟩⟩,⟨⟨⟨Z189,Z3581,Z189,Z189⟩,Z1037,(R u107 Z1777 107),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u107 Z513 107),Z3831,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1198,(R u70 Z1949 70),Z2823⟩,⟨⟨(R u7 Z691 7),Z3989,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u122 Z3089 122)⟩,⟨⟨Z884,(R Z4085 u53 53),Z884,Z884⟩,Z1565,Z2396,Z3335⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3645,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1079,Z1820,Z2681⟩,⟨⟨Z570,Z3880,Z570,Z570⟩,Z1281,(R u71 Z1994 71),Z2847⟩,⟨⟨(R u71 Z730 71),(R Z4025 u50 50),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2266,Z3211⟩,⟨⟨Z925,(R Z4106 u50 50),Z925,Z925⟩,Z1585,Z2424,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3477,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z965,(R (R Z4150 u50 50) u60 60),Z965,Z965⟩,(R u1 Z1650 1),Z2483⟩,⟨⟨(R u1 Z379 1),Z3733,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1879,(R Z2750 u125 125)⟩,⟨⟨Z619,(R Z3934 u60 60),Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2040,Z2888⟩,⟨⟨Z784,Z4048,Z784,Z784⟩,Z1519,(R u42 Z2330 42),Z3295⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,(R Z4166 u60 60),Z1000,Z1000⟩,(R Z1741 u106 106),Z2594⟩,⟨⟨(R Z473 u106 106),Z3784,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1170,(R u6 Z1918 6),Z2792⟩,⟨⟨(R u70 Z664 70),(R Z3966 u50 50),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),(R Z4070 u50 50),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1546,Z2363,Z3317⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3596,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1045,Z1784,Z2647⟩,⟨⟨Z527,Z3840,Z527,Z527⟩,Z1207,Z1958,Z2834⟩,⟨⟨(R u7 Z700 7),(R Z4001 u50 50),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2223,(R u122 Z3093 122)⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,Z1570,Z2410,Z3351⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3656,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1828,Z2685⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,(R Z1293 u58 58),(R u71 Z2002 71),Z2854⟩,⟨⟨Z743,(R Z4029 u60 60),Z743,Z743⟩,Z1487,(R Z2275 u106 106),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z931,Z4112,Z931,Z931⟩,Z1595,Z2435,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z4154,Z974,Z974⟩,(R u65 Z1673 65),Z2487⟩,⟨⟨(R u65 Z396 65),Z3754,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1884,Z2767⟩,⟨⟨(R Z628 u69 69),Z3943,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,Z2048,Z2896⟩,⟨⟨Z790,(R Z4056 u50 50),Z790,Z790⟩,Z1532,(R u42 Z2336 42),Z3299⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3564,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R Z1745 u106 106),Z2615⟩,⟨⟨(R Z496 u43 43),Z3811,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1181,(R u6 Z1925 6),Z2804⟩,⟨⟨(R u70 Z673 70),(R Z3974 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R (R u42 Z2140 42) u58 58),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z850,(R Z4074 u60 60),Z850,Z850⟩,Z1552,(R Z2380 u106 106),Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),Z1799,Z2666⟩,⟨⟨Z552,Z3868,Z552,Z552⟩,Z1214,(R u7 Z1973 7),Z2838⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),Z2241,(R Z3103 u123 123)⟩,⟨⟨Z905,(R Z4095 u50 50),Z905,Z905⟩,Z1575,(R u107 Z2414 107),Z3375⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),Z1833,Z2690⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1322,Z2011,Z2859⟩,⟨⟨Z752,Z4033,Z752,Z752⟩,Z1492,(R Z2299 u61 61),Z3245⟩,⟨⟨Z939,(R Z4137 u60 60),Z939,Z939⟩,(R Z1613 u64 64),Z2448,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3510,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,(R Z4158 u53 53),Z979,Z979⟩,(R u42 Z1695 42),(R u122 Z2578 122)⟩,⟨⟨Z421,Z3759,Z421,Z421⟩,(R u71 Z1150 71),Z1892,Z2782⟩,⟨⟨(R u6 Z641 6),Z3950,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1386,Z2059,Z2907⟩,⟨⟨(R u1 Z802 1),(R Z4060 u60 60),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1537,(R u42 Z2341 42),Z3308⟩⟩,⟨⟨⟨Z163,Z3570,Z163,Z163⟩,(R (R Z1028 u5 5) u53 53),(R Z1768 u43 43),Z2626⟩,⟨⟨(R u107 Z504 107),Z3827,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1189,(R u70 Z1941 70),Z2812⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R u107 Z2201 107),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z873,Z4078,Z873,Z873⟩,Z1561,Z2385,Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),Z1806,Z2677⟩,⟨⟨Z562,Z3876,Z562,Z562⟩,(R u57 Z1226 57),(R u7 Z1978 7),Z2843⟩,⟨⟨(R u71 Z723 71),Z4019,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2256 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z916,(R Z4099 u60 60),Z916,Z916⟩,Z1581,(R u107 Z2419 107),Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3708,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1110,Z1846,Z2696⟩,⟨⟨(R Z602 u5 5),Z3921,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1346,Z2022,Z2865⟩,⟨⟨Z761,Z4040,Z761,Z761⟩,Z1497,Z2306,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z948,(R Z4142 u53 53),Z948,Z948⟩,Z1635,(R Z2460 u64 64),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z955,(R Z4147 u50 50),Z955,Z955⟩,Z1640,Z2473⟩,⟨⟨Z368,Z3725,Z368,Z368⟩,(R u7 Z1122 7),Z1852,Z2742⟩,⟨⟨Z613,Z3928,Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),Z2034,(R Z2884 u64 64)⟩,⟨⟨Z777,(R Z4045 u60 60),Z777,Z777⟩,Z1512,(R (R Z2327 u105 105) u125 125),Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3522,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z4163,Z992,Z992⟩,Z1722,(R u122 Z2584 122)⟩,⟨⟨Z450,Z3765,Z450,Z450⟩,Z1158,(R u6 Z1909 6),Z2787⟩,⟨⟨(R u6 Z651 6),Z3963,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,(R u57 (R u42 Z2072 42) 57),(R u57 Z2921 57)⟩,⟨⟨Z814,Z4065,Z814,Z814⟩,Z1543,(R u42 Z2348 42),Z3313⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,Z1039,Z1778,(R Z2643 u113 113)⟩,⟨⟨(R u107 Z516 107),Z3833,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1200,(R u70 Z1950 70),Z2824⟩,⟨⟨(R u7 Z694 7),Z3997,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1423,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 Z3090 122)⟩,⟨⟨Z892,Z4086,Z892,Z892⟩,Z1566,Z2398,Z3337⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),Z1823,Z2682⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1283,(R u71 Z1997 71),Z2849⟩,⟨⟨(R u71 Z732 71),Z4026,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1482,Z2267,Z3229⟩,⟨⟨Z926,Z4109,Z926,Z926⟩,Z1586,(R u107 Z2425 107),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R Z4151 u50 50),Z966,Z966⟩,(R u1 Z1655 1),Z2484⟩,⟨⟨(R u1 Z383 1),Z3735,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1880,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,Z1375,Z2042,Z2890⟩,⟨⟨Z786,Z4049,Z786,Z786⟩,Z1523,Z2332,Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,Z4167,Z1001,Z1001⟩,Z1742,Z2595⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,Z1174,(R u6 Z1921 6),Z2800⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,(R u42 Z2121 42),(R u57 Z2928 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4071,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,Z2365,Z3318⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3610,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1048,(R u107 Z1786 107),Z2653⟩,⟨⟨Z548,Z3854,Z548,Z548⟩,Z1210,(R u7 Z1962 7),Z2835⟩,⟨⟨(R u7 Z701 7),(R Z4002 u50 50),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),(R u42 Z2234 42),(R u122 Z3094 122)⟩,⟨⟨Z900,Z4090,Z900,Z900⟩,Z1571,Z2411,Z3353⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1829,Z2686⟩,⟨⟨Z578,Z3885,Z578,Z578⟩,(R Z1294 u58 58),(R u71 Z2003 71),Z2855⟩,⟨⟨Z746,Z4030,Z746,Z746⟩,Z1488,Z2276,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z933,Z4132,Z933,Z933⟩,(R Z1609 u64 64),Z2439,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,(R Z4155 u60 60),Z975,Z975⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z1886,Z2768⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,Z1380,Z2049,Z2900⟩,⟨⟨Z792,Z4057,Z792,Z792⟩,Z1533,Z2337,Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3566,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,Z1746,Z2616⟩,⟨⟨(R Z500 u43 43),Z3816,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1184,(R u70 Z1935 70),Z2805⟩,⟨⟨(R u70 Z674 70),Z3976,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,(R (R u42 Z2141 42) u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z856,Z4075,Z856,Z856⟩,Z1553,(R Z2381 u106 106),Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3616,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1800,Z2674⟩,⟨⟨Z553,Z3873,Z553,Z553⟩,(R u57 Z1220 57),(R u7 Z1974 7),Z2839⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R (R Z2248 u43 43) u60 60),Z3158⟩,⟨⟨Z907,Z4096,Z907,Z907⟩,Z1576,(R u107 Z2415 107),Z3376⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),Z1835,Z2691⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,Z1327,Z2016,Z2860⟩,⟨⟨Z755,Z4035,Z755,Z755⟩,Z1493,(R Z2300 u61 61),Z3246⟩,⟨⟨Z942,Z4138,Z942,Z942⟩,Z1624,(R Z2456 u64 64),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3512,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z982,(R (R Z4159 u53 53) u60 60),Z982,Z982⟩,(R u42 Z1698 42),Z2579⟩,⟨⟨(R u42 Z431 42),Z3760,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u71 Z1152 71),Z1895,Z2783⟩,⟨⟨(R u6 Z642 6),Z3952,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1387,Z2060,Z2908⟩,⟨⟨(R u1 Z804 1),Z4061,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,(R u42 Z2342 42),Z3309⟩⟩,⟨⟨⟨Z164,Z3572,Z164,Z164⟩,Z1032,Z1773,Z2630⟩,⟨⟨Z506,Z3828,Z506,Z506⟩,Z1191,(R u70 Z1944 70),Z2813⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,Z1418,(R u107 Z2203 107),(R u57 Z3010 57)⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,Z1562,Z2386,Z3328⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3635,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1074 6),Z1810,Z2678⟩,⟨⟨Z563,Z3877,Z563,Z563⟩,(R u57 Z1229 57),(R u71 Z1988 71),Z2844⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R u107 Z2257 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z919,Z4100,Z919,Z919⟩,Z1582,(R u107 Z2420 107),Z3384⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1113 7),Z1848,Z2698⟩,⟨⟨Z607,Z3923,Z607,Z607⟩,Z1348,Z2023,Z2871⟩,⟨⟨Z763,(R Z4041 u50 50),Z763,Z763⟩,Z1499,Z2317,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z949,Z4143,Z949,Z949⟩,Z1636,(R Z2461 u64 64),Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z962,(R (R Z4148 u50 50) u53 53),Z962,Z962⟩,(R u1 Z1644 1),Z2479⟩,⟨⟨(R u1 Z370 1),Z3727,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),Z1857,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z616,(R Z3930 u53 53),Z616,Z616⟩,(R (R Z1372 u89 89) u123 123),Z2035,(R Z2885 u64 64)⟩,⟨⟨Z778,Z4046,Z778,Z778⟩,Z1513,(R (R Z2328 u105 105) u125 125),Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4164,Z998,Z998⟩,Z1725,Z2586⟩,⟨⟨Z459,Z3767,Z459,Z459⟩,Z1163,(R u6 Z1912 6),Z2788⟩,⟨⟨Z656,Z3964,Z656,Z656⟩,Z1404,(R u57 (R u42 Z2074 42) 57),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z821 65),Z4068,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1544,Z2357,Z3314⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3591,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,(R u107 Z1780 107),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u107 Z519 107),Z3835,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1202,(R u70 Z1951 70),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3999,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1425,(R (R u107 Z2221 107) u123 123),(R u122 Z3091 122)⟩,⟨⟨Z896,(R Z4087 u60 60),Z896,Z896⟩,Z1567,(R Z2404 u43 43),Z3339⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3653,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),Z1824,Z2683⟩,⟨⟨Z575,Z3882,Z575,Z575⟩,(R Z1291 u58 58),(R u71 Z1999 71),Z2850⟩,⟨⟨Z735,(R Z4027 u53 53),Z735,Z735⟩,Z1485,Z2268,Z3230⟩,⟨⟨Z928,(R Z4110 u60 60),Z928,Z928⟩,Z1587,(R u107 Z2427 107),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z4152 u50 50),Z969,Z969⟩,(R u1 Z1659 1),Z2485⟩,⟨⟨(R u1 Z386 1),Z3737,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),Z1881,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z625,Z3938,Z625,Z625⟩,Z1376,Z2043,Z2893⟩,⟨⟨Z787,Z4050,Z787,Z787⟩,Z1529,Z2333,Z3297⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3550,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,(R Z1743 u106 106),Z2598⟩,⟨⟨Z477,Z3787,Z477,Z477⟩,Z1176,(R u6 Z1923 6),Z2801⟩,⟨⟨(R u70 Z668 70),(R Z3970 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1408,(R u42 Z2124 42),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z845,(R Z4072 u53 53),Z845,Z845⟩,Z1549,(R Z2376 u106 106),Z3319⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3613,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),(R u107 Z1789 107),Z2654⟩,⟨⟨Z550,Z3861,Z550,Z550⟩,Z1212,(R u7 Z1967 7),Z2836⟩,⟨⟨(R u7 Z704 7),(R Z4009 u60 60),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R u42 Z2236 42),Z3095⟩,⟨⟨Z902,Z4093,Z902,Z902⟩,Z1572,Z2412,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1830,Z2687⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,(R Z1295 u58 58),(R u71 Z2004 71),Z2856⟩,⟨⟨Z749,Z4031,Z749,Z749⟩,Z1490,Z2280,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z935,(R Z4133 u50 50),Z935,Z935⟩,(R Z1610 u64 64),Z2440,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3501,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z4156,Z976,Z976⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z405 65),Z3757,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1889,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1381,Z2051,Z2904⟩,⟨⟨(R u1 Z795 1),(R Z4058 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2339,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3568,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1009,Z1749,Z2619⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,Z1186,(R u70 Z1938 70),Z2806⟩,⟨⟨(R u70 Z676 70),Z3978,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1414,(R (R u42 Z2142 42) u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z868 u50 50),Z4076,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1555,Z2382,Z3324⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1801,Z2675⟩,⟨⟨Z554,Z3874,Z554,Z554⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2840⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R u107 Z2254 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z911,(R Z4097 u53 53),Z911,Z911⟩,Z1578,Z2416,Z3378⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1103 70),Z1839,Z2692⟩,⟨⟨Z599,Z3912,Z599,Z599⟩,Z1344,Z2017,Z2862⟩,⟨⟨Z758,Z4036,Z758,Z758⟩,Z1494,(R Z2301 u61 61),Z3247⟩,⟨⟨Z945,(R Z4140 u50 50),Z945,Z945⟩,Z1633,(R Z2458 u64 64),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3517,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z983,(R Z4160 u53 53),Z983,Z983⟩,(R u42 Z1704 42),(R u122 Z2581 122)⟩,⟨⟨(R u42 Z437 42),Z3761,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2784⟩,⟨⟨(R u6 Z644 6),Z3953,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,Z2061,Z2909⟩,⟨⟨(R u1 Z806 1),Z4062,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1539,Z2343,Z3310⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,Z1034,(R u107 Z1774 107),Z2639⟩,⟨⟨(R u107 Z507 107),Z3829,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1194,(R u70 Z1946 70),Z2814⟩,⟨⟨Z686,Z3985,Z686,Z686⟩,Z1419,(R u107 Z2214 107),(R u57 Z3012 57)⟩,⟨⟨Z878,(R Z4083 u50 50),Z878,Z878⟩,Z1563,Z2390,Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3642,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1814,Z2679⟩,⟨⟨Z567,Z3878,Z567,Z567⟩,Z1269,(R u71 Z1991 71),Z2845⟩,⟨⟨(R u71 Z727 71),Z4023,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2258 107),(R u122 Z3195 122)⟩,⟨⟨Z921,Z4101,Z921,Z921⟩,Z1583,(R u107 Z2421 107),Z3385⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3712,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),Z1849,Z2729⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,Z1356,Z2025,(R Z2880 u64 64)⟩,⟨⟨Z771,Z4042,Z771,Z771⟩,Z1500,(R (R Z2323 u105 105) u125 125),(R Z3261 u125 125)⟩,⟨⟨Z950,(R Z4144 u60 60),Z950,Z950⟩,Z1637,Z2469,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3472,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z964,(R Z4149 u50 50),Z964,Z964⟩,(R u1 Z1647 1),Z2482⟩,⟨⟨(R u1 Z373 1),Z3729,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R (R Z1875 u5 5) u53 53),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z618,(R Z3933 u60 60),Z618,Z618⟩,(R Z1373 u123 123),Z2039,Z2887⟩,⟨⟨Z781,Z4047,Z781,Z781⟩,Z1518,Z2329,Z3293⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,(R Z4165 u60 60),Z999,Z999⟩,Z1731,(R Z2590 u113 113)⟩,⟨⟨(R Z472 u106 106),Z3773,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1167,(R u6 Z1915 6),Z2791⟩,⟨⟨(R u70 Z661 70),(R Z3965 u50 50),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z4069,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,Z2359,Z3316⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3593,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1043,(R u107 Z1783 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z521,Z3837,Z521,Z521⟩,Z1204,Z1952,Z2833⟩,⟨⟨(R u7 Z697 7),Z4000,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1427,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u122 Z3092 122)⟩,⟨⟨Z897,Z4088,Z897,Z897⟩,Z1569,(R u107 Z2409 107),Z3341⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3654,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),Z1826,Z2684⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2853⟩,⟨⟨Z739,Z4028,Z739,Z739⟩,Z1486,Z2269,Z3231⟩,⟨⟨Z929,Z4111,Z929,Z929⟩,Z1593,Z2432,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R Z4153 u53 53),Z973,Z973⟩,(R u65 Z1670 65),Z2486⟩,⟨⟨Z391,Z3739,Z391,Z391⟩,(R u71 Z1139 71),Z1883,Z2753⟩,⟨⟨(R Z627 u69 69),Z3939,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,Z2045,Z2895⟩,⟨⟨Z789,Z4055,Z789,Z789⟩,Z1530,(R u42 Z2335 42),Z3298⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1003,(R Z1744 u106 106),Z2607⟩,⟨⟨Z480,Z3789,Z480,Z480⟩,Z1178,(R u6 Z1924 6),Z2803⟩,⟨⟨(R u70 Z670 70),(R Z3973 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R (R u42 Z2138 42) u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z847,Z4073,Z847,Z847⟩,Z1550,(R Z2378 u106 106),Z3320⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3614,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1795,Z2657⟩,⟨⟨Z551,Z3866,Z551,Z551⟩,Z1213,(R u7 Z1968 7),Z2837⟩,⟨⟨(R u7 Z706 7),(R Z4010 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),(R u42 Z2238 42),Z3096⟩,⟨⟨Z903,Z4094,Z903,Z903⟩,Z1573,(R u107 Z2413 107),Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),Z1832,Z2689⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,(R Z1316 u89 89),Z2005,Z2857⟩,⟨⟨Z751,Z4032,Z751,Z751⟩,Z1491,(R Z2297 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z937,(R Z4135 u53 53),Z937,Z937⟩,(R Z1611 u64 64),Z2442,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3509,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z977,Z4157,Z977,Z977⟩,Z1693,(R (R Z2511 u50 50) u53 53)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3758,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),Z1890,Z2780⟩,⟨⟨(R u6 Z638 6),Z3949,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,Z2054,Z2906⟩,⟨⟨(R u1 Z798 1),Z4059,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1535,(R u42 Z2340 42),Z3307⟩⟩,⟨⟨⟨Z161,Z3569,Z161,Z161⟩,(R (R Z1027 u5 5) u53 53),Z1752,Z2620⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,Z1187,(R u70 Z1940 70),Z2811⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,(R (R u42 Z2143 42) u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z872,Z4077,Z872,Z872⟩,Z1560,Z2384,Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1804,Z2676⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,(R u57 Z1225 57),(R u7 Z1977 7),Z2841⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2255 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z913,Z4098,Z913,Z913⟩,Z1579,Z2418,Z3380⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3707,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1105,Z1844,Z2693⟩,⟨⟨(R Z601 u5 5),Z3914,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1345,Z2019,Z2863⟩,⟨⟨Z760,Z4039,Z760,Z760⟩,Z1496,Z2304,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z947,Z4141,Z947,Z947⟩,Z1634,(R Z2459 u64 64),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3519,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,(R Z4161 u53 53),Z984,Z984⟩,(R Z1716 u50 50),(R u122 Z2582 122)⟩,⟨⟨(R u42 Z440 42),Z3762,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2785⟩,⟨⟨(R u6 Z648 6),Z3954,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1392,Z2062,Z2910⟩,⟨⟨(R u1 Z809 1),Z4063,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1540,Z2345,Z3311⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,Z1035,Z1775,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u107 Z510 107),Z3830,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1196,(R u70 Z1947 70),Z2815⟩,⟨⟨(R u7 Z688 7),Z3986,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z882,Z4084,Z882,Z882⟩,Z1564,Z2392,Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3644,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),Z1817,Z2680⟩,⟨⟨Z569,Z3879,Z569,Z569⟩,Z1280,(R u71 Z1993 71),Z2846⟩,⟨⟨(R u71 Z729 71),Z4024,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2259 107),Z3198⟩,⟨⟨Z924,Z4105,Z924,Z924⟩,Z1584,Z2422,Z3386⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),Z1850,Z2730⟩,⟨⟨Z610,(R Z3925 u50 50),Z610,Z610⟩,Z1365,Z2028,(R Z2881 u64 64)⟩,⟨⟨Z772,(R Z4043 u53 53),Z772,Z772⟩,Z1509,(R Z2324 u105 105),(R Z3262 u123 123)⟩,⟨⟨Z951,Z4145,Z951,Z951⟩,Z1638,Z2470,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
