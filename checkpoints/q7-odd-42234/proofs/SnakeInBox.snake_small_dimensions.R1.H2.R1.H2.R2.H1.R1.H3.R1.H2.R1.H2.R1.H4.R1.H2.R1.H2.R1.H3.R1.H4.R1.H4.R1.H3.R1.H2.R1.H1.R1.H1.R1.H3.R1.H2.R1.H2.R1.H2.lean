import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 16107315312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216672799) (lf 1135028616763703500)) (node (node (lf 1433745) (lf 3440961) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 119859250413626) (lf 4094009387) (lf 4094009387)) (lf 43435608825923) (lf 57731273498697)) (node (node (lf 3825410069) (lf 3309933) (lf 3825410069) (lf 3825410069)) (lf 3959840803) (lf 15906480331) (lf 68726792429613)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 14765695172) (lf 16175145137))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 95668787273862) (lf 10201382936) (lf 95668787273862) (lf 95668787273862)) (lf 106115691421881) (lf 778333)) (node (node (lf 1450129) (lf 3293515) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (lf 44535120437257) (lf 62129453998121)) (node (node (lf 32437673615379) (lf 3408249) (lf 32437673615379) (lf 32437673615379)) (lf 103366442524836) (lf 6375989319) (lf 139104396091597)) (node (node (lf 2214830105) (lf 1105974) (lf 2214830105) (lf 2214830105)) (lf 68723839311931) (lf 598041) (lf 139104060407996))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (lf 5570650179) (lf 106993846205060452603936802)) (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 14228062292) (lf 16040452267) (lf 16040452267)) (lf 58829979623499) (lf 59930564976683)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279136309) (lf 5436465229) (lf 62129856897071)) (node (node (lf 6644129827) (lf 16107233392) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 122610379350171) (lf 3227907))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 10994736881380318609451) (lf 12080627764) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 112713432342723) (lf 129757943210180)) (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 15704342630) (lf 106114751783085) (lf 106114751783085)) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 94300641436780481776779288) (lf 5704933443) (lf 131957436039342)) (node (node (lf 88255274378863047984037892) (lf 12483436602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401632412) (lf 68725718605901) (lf 3293453)))) (node (node (node (node (lf 548871) (lf 3277083) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 16912621692) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 1135028616360984732)) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 12027736542807803314182) (lf 62129454243881)) (node (node (lf 88520954929289) (lf 3309935) (lf 88520954929289) (lf 88520954929289)) (lf 33538661834789) (lf 14832738501) (lf 132507057873125)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 120960574849172) (lf 679987))) (node (node (node (lf 172037) (lf 3227943) (lf 172037) (lf 172037)) (node (lf 31338833174565) (lf 138548666662936) (lf 31338833174565) (lf 31338833174565)) (lf 12953575585) (lf 761937)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1794139) (lf 210015244501054))) (node (node (node (lf 79791760533807327459983364) (lf 3244337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123428) (lf 12080037940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 14630568026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3506559) (lf 1946378261) (lf 1946378261)) (lf 31339772715033) (lf 5436448841) (lf 61030076833871)) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 999920078253801626) (lf 3416479))) (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 14227767350) (lf 129204227498147) (lf 129204227498147)) (lf 125907840311491) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 1032294) (lf 106114751766697) (lf 106114751766697)) (lf 6241755211) (lf 62129722712109)) (node (node (lf 14832345237) (lf 13422862408) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 12470404363979179180050) (lf 13577312605488510992432)) (node (node (lf 125905424130211) (lf 13422960712) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 8389369933) (lf 3244303)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137507) (lf 98966247473176) (lf 56628540137507) (lf 56628540137507)) (lf 105015844126878) (lf 6376087583)) (node (node (lf 927837191354318982) (lf 3162439) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 109964048269376) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 66528037642341)) (node (node (lf 828750302635278484) (lf 3457393) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464596172608782372) (lf 1695823) (lf 139104127639781)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 1826967) (lf 2072701))) (node (node (node (lf 1220741) (lf 3408169) (lf 1220741) (lf 1220741)) (node (lf 57728185999397) (lf 102265856147496) (lf 57728185999397) (lf 57728185999397)) (lf 12953460897) (lf 7181475939)) (node (node (lf 5570224147) (lf 3195219) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 13422755912) (lf 4228243495) (lf 4228243495)) (lf 128106595131529) (lf 131957033566376)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947542) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 51133398212635) (lf 2064624))) (node (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 116560312827956) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 13134568226422340206628)) (node (node (lf 86321931657363) (lf 3440993) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605737) (lf 138553095848026) (lf 35737416605737) (lf 35737416605737)) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 4093911069) (lf 10201636888) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 122060489179290) (lf 3383707))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 15704342582) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 13208364209916567371846)) (node (node (lf 10256524826167014998022) (lf 3228009) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855234388183685070992) (lf 15704506474) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315529805) (lf 68726792478797)) (node (node (lf 2214846491) (lf 14630821978) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 5704933397) (lf 132507192107241)) (node (node (lf 99517413531813) (lf 14630920282) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 105181121517887267174711324) (lf 3358995)))) (node (node (node (node (lf 1204359) (lf 3424547) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 109961363914776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208975238779568160) (lf 69825364451359)) (node (node (lf 401425) (lf 3162443) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 12885737536) (lf 12684992677) (lf 12684992677)) (lf 4899528773) (lf 66527500738601)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 7449747535) (lf 139104127639725)) (node (node (lf 8191210140627843104918) (lf 11275395112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 696345) (lf 1711436585126035516))) (node (node (node (lf 188423) (lf 3162411) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 119858042454056) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033730115) (lf 6913024067)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 1044945627757707400) (lf 61030211084363)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 16040714439) (lf 62129856929871)) (node (node (lf 6644080675) (lf 835591) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 12765570287955624935450) (lf 3162371))) (node (node (node (lf 368669) (lf 3359031) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 128654940913716) (lf 58827831894059) (lf 58827831894059)) (lf 55531042054213) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3309923) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 131956697071716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 6241624093) (lf 12080685108) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 941365585509941392) (lf 132507192090831)) (node (node (lf 55528357437477) (lf 12080783412) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 8389369947) (lf 3178765))) (node (node (node (lf 647199) (lf 3309887) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 1032246) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670170696942895236) (lf 13208364209366475784230)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 16912449656) (lf 3557187603) (lf 3557187603)) (lf 100344827939109294114947140) (lf 62129722662957)) (node (node (lf 4228112411) (lf 1089638) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 6241820693) (lf 16175177961)) (node (node (lf 6641602578041397330052) (lf 1187942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705591) (lf 139103053766861) (lf 3277077))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 983057) (lf 1368103) (lf 1368103)) (lf 96111964126363120197550110) (lf 995415378645057692)) (node (node (lf 1695889) (lf 3522881) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 57731273498665)) (node (node (lf 88520954929301) (lf 3342701) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 86441664369572614550798358) (lf 983045) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455803985946) (lf 120960574849172) (lf 8892402629997261095088))) (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 128653061865496) (lf 95668720124038) (lf 95668720124038)) (lf 12953575613) (lf 6376104017)) (node (node (lf 1712273) (lf 3342667) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 12885934144) (lf 3288719403) (lf 3288719403)) (lf 7047028805) (lf 66527500509225)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 103366442524820) (lf 7449731143) (lf 139104396091565)) (node (node (lf 4362346525) (lf 12482723847) (lf 4362346525) (lf 4362346525)) (lf 33539064504365) (lf 991257) (lf 69826438225983))) (node (node (node (lf 1368199) (lf 3326251) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 11275272232) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 1876069)) (node (node (lf 29138736029715) (lf 3391835) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 981886983818403986) (lf 3408255) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558569) (lf 62127843434573) (lf 69826572574799)) (node (node (lf 87650737709102135901454371) (lf 983047) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 121510733373595) (lf 3260675))) (node (node (node (lf 1417361) (lf 3211577) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 12482723894) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 129757943210148)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 16107044966) (lf 106114751783081) (lf 106114751783081)) (lf 1053962173398212802) (lf 62129722712165)) (node (node (lf 10805813397) (lf 12885426181) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481642561560) (lf 5704933395) (lf 131407344681134)) (node (node (lf 88255274414894044026257412) (lf 12885426193) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808193998979228) (lf 68725718605853) (lf 3326221)))) (node (node (node (node (lf 286739) (lf 3522847) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1032209) (lf 56628003282983) (lf 56628003282983)) (lf 105565935583406) (lf 1826911)) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 12483231802) (lf 4094009381) (lf 4094009381)) (lf 113812943986883) (lf 66527500755017)) (node (node (lf 88520954912905) (lf 3375473) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 15906480325) (lf 139104396091627)) (node (node (lf 14966595743) (lf 1032197) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 120960574849172) (lf 203416228479026))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 10201579544) (lf 31339370061863) (lf 31339370061863)) (lf 12953559225) (lf 761889)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 13422608456) (lf 3154468903) (lf 3154468903)) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930791) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 106113677893785) (lf 13422362631) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 52233044189259) (lf 1720444884026638398))) (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 59930430971973)) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 13355938164705535279146)) (node (node (lf 4093878299) (lf 3539327) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 93469629776035) (lf 1032199) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021045) (lf 122060556427418) (lf 3449251))) (node (node (node (lf 1679533) (lf 3522875) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 14630469686) (lf 129205167038635) (lf 129205167038635)) (lf 125908377182403) (lf 61029942616163)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 131957099724906) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 68726792478821)) (node (node (lf 14832607389) (lf 14227767301) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 99517413499043) (lf 14227767313) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 8389369885) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 10200989720) (lf 56628540203047) (lf 56628540203047)) (lf 1581121) (lf 8523604047)) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (lf 927851487757353094) (lf 62129454227529)) (node (node (lf 828746454143238280) (lf 3482023) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608782356) (lf 5436465227) (lf 130307900350669)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 14899789974) (lf 208915598770268))) (node (node (node (lf 1351813) (lf 3424553) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 105564391079976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 7121298999747529801888) (lf 6778806339)) (node (node (lf 3422773267) (lf 3227987) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 1044949476249747652) (lf 128108407095464)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 11437233557518980268054) (lf 14966972619) (lf 1957999)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 50033349713947) (lf 16913400000))) (node (node (node (lf 237585) (lf 3424565) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 13134550210374361710628)) (node (node (lf 99516071190675) (lf 3490145) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 14630764634) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 6241394717) (lf 11274616837) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 55528088969251) (lf 11274616849) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 1810525) (lf 3178761))) (node (node (node (lf 647185) (lf 3309885) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 16107044918) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 13208364209916567371814)) (node (node (lf 10268893331) (lf 3359083) (lf 10268893331) (lf 10268893331)) (node (lf 3691421747) (lf 16107110512) (lf 3691421747) (lf 3691421747)) (lf 6241755205) (lf 68726792478765)) (node (node (lf 4228128799) (lf 15301640197) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 51132995624981) (lf 16175194349)) (node (node (lf 125905692598437) (lf 15301640209) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956063) (lf 121510733455565) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3457315) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779502624) (lf 14967070927)) (node (node (lf 663569) (lf 3195211) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 128655746220096) (lf 15906218149) (lf 15906218149)) (lf 5436416071) (lf 57731139051561)) (node (node (lf 32437673631771) (lf 3473779) (lf 32437673631771) (lf 32437673631771)) (lf 103916265447573) (lf 5302214727) (lf 139104396091621)) (node (node (lf 1318945) (lf 12080021511) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 8120868937) (lf 16980484317))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 125355600674856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5570601027) (lf 6913024035)) (node (node (lf 10403094675) (lf 3424597) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 14227914836) (lf 12819243183) (lf 12819243183)) (lf 1044949476249747592) (lf 61030211084331)) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 16040845519) (lf 62129856929839)) (node (node (lf 2886000675) (lf 1106022) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 12765561280206010400794) (lf 3187075))) (node (node (node (lf 630813) (lf 3408183) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 131953475846196) (lf 58827831861283) (lf 58827831861283)) (lf 55531042086981) (lf 130307766132901)) (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 15301804132) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 442373) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 1080978823360118928) (lf 132507192090799)) (node (node (lf 55528894308389) (lf 442385) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 6241869853) (lf 3195149))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 2214797335) (lf 3539307) (lf 2214797335) (lf 2214797335)) (node (lf 3959873587) (lf 1032312) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 68727060930637)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 5704818709) (lf 16175177937)) (node (node (lf 8412490009117514285188) (lf 15704342545) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705583) (lf 139103053766813) (lf 3293461))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 155655) (lf 155655)) (node (lf 30239321546787) (lf 1187960) (lf 30239321546787) (lf 30239321546787)) (lf 96114251527134608856825886) (lf 1135028616763703452)) (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 12483084346) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 66528037642343)) (node (node (lf 84122774184073) (lf 3211631) (lf 84122774184073) (lf 84122774184073)) (lf 92484965266054652776169490) (lf 14832771277) (lf 110016824881924623630434348)) (node (node (lf 10805829787) (lf 1089656) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 14765695124) (lf 811091))) (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 12953575609) (lf 778321)) (node (node (lf 1204243) (lf 3457357) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 7047028745) (lf 108807751488355205353373736)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 101167217803412) (lf 7449862223) (lf 139104127590605)) (node (node (lf 4362346521) (lf 12483354682) (lf 4362346521) (lf 4362346521)) (lf 33539064504349) (lf 8120770585) (lf 210015244632158))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 128105521160329) (lf 138549740404776) (lf 128105521160329) (lf 128105521160329)) (lf 97322144410151951708749891) (lf 59930430972003)) (node (node (lf 29139004465171) (lf 3440987) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 14228111444) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 58830516477995)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 5436465225) (lf 69826572574767)) (node (node (lf 11208532131) (lf 1106040) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 122610245001371) (lf 3326211))) (node (node (node (lf 1679505) (lf 3359035) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 12885426230) (lf 129204361732267) (lf 129204361732267)) (lf 125907571876035) (lf 127558718357668)) (node (node (lf 6641530511650192507012) (lf 3539301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 983142) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 68727060930667)) (node (node (lf 14832378013) (lf 12885991488) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 6107586627) (lf 1974385)) (node (node (lf 95119098552483) (lf 12886089792) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 8389369941) (lf 3162383)))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1187966) (lf 56628540153895) (lf 56628540153895)) (lf 105565935583390) (lf 6376087631)) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 13490512067) (lf 66527500754985)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538930286629) (lf 15906611405) (lf 132507057873101)) (node (node (lf 10671579287) (lf 1089662) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 1827015) (lf 8121032761))) (node (node (node (lf 565253) (lf 3326247) (lf 565253) (lf 565253)) (node (lf 31339370061861) (lf 98967321215016) (lf 31339370061861) (lf 31339370061861)) (lf 12953559217) (lf 1585318752055590944)) (node (node (lf 5570207763) (lf 3244369) (lf 5570207763) (lf 5570207763)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680295) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 725166411895472272) (lf 13422878792) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738221977645) (lf 51133398278219) (lf 1720444884026638398))) (node (node (node (lf 6198790635083801870468) (lf 3195187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 105565196386356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 59930430971941)) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 131956025983066) (lf 35737416622121) (lf 35737416622121)) (lf 129206509478091) (lf 13355929156955920744490)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 7583965261) (lf 69826438324303)) (node (node (lf 1351717) (lf 1106046) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 999920078253801626) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 3178813) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 15301640246) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 61029942616103)) (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607917) (lf 15704457322) (lf 132504104607917) (lf 132504104607917)) (lf 5436448837) (lf 59930565189709)) (node (node (lf 8117414157133615939732) (lf 14228168788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105565532881064) (lf 6241820755) (lf 13577312605488242360368)) (node (node (lf 125905692565667) (lf 14228267092) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211759) (lf 68725718556749) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3359011) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356260913) (lf 8523603999)) (node (node (lf 139273) (lf 3227975) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 119859653066816) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 62129454227497)) (node (node (lf 828750302635278472) (lf 3359091) (lf 828750302635278472) (lf 828750302635278472)) (lf 11363446580124630417428) (lf 5436465223) (lf 130307900350637)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 696393) (lf 208915598770236))) (node (node (node (lf 1613957) (lf 3457321) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 109962437656616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1597507) (lf 6778806307)) (node (node (lf 5570256915) (lf 3277139) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 13422805064) (lf 7449600047) (lf 7449600047)) (lf 936859236700815496) (lf 131957033337000)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835849238) (lf 16040714443) (lf 62129856929895)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 12765570287955625001034) (lf 2064576))) (node (node (node (lf 368657) (lf 3473717) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 125356405981236) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 13134568224772871192612)) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446953) (lf 15301656676) (lf 62126769446953) (lf 62126769446953)) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 4093878293) (lf 11275378728) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 132505178595529) (lf 110620845065368920025317422)) (node (node (lf 55528894275619) (lf 11275477032) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472885) (lf 6241869909) (lf 3227913))) (node (node (node (lf 253959) (lf 3211583) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 983094) (lf 837765199746654370) (lf 837765199746654370)) (lf 7822338331541218279556) (lf 13208337187768711561254)) (node (node (lf 10671562903) (lf 3391851) (lf 10671562903) (lf 10671562903)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 68727060930661)) (node (node (lf 6375612447) (lf 15301910628) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 46734814781461) (lf 16175194345)) (node (node (lf 125906229469349) (lf 15302008932) (lf 125906229469349) (lf 125906229469349)) (lf 34638576148527) (lf 139103053766869) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3522851) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 119856968712216) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208975238511067168) (lf 14967070879)) (node (node (lf 1187977) (lf 3244363) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 131954281152576) (lf 15906349229) (lf 15906349229)) (lf 7047028807) (lf 66528037642313)) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (lf 101716973625493) (lf 6375989323) (lf 132507057823949)) (node (node (lf 2214846489) (lf 12080701492) (lf 2214846489) (lf 2214846489)) (lf 35738222026805) (lf 8120868889) (lf 16980484285))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 11275124776) (lf 128104447402149) (lf 128104447402149)) (lf 5033746499) (lf 7181459523)) (node (node (lf 10403111059) (lf 3178841) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 1044949476249731208) (lf 59930565173323)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 3422871587) (lf 15704342535) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 12765570287405265141786) (lf 3195139))) (node (node (node (lf 630829) (lf 3424567) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 12080578612) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 128108474179749)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645356941328) (lf 138553766936676) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 981897982156300482) (lf 129758144315562)) (node (node (lf 10537361557) (lf 1089590) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 1080978823225868432) (lf 131957436268750)) (node (node (lf 55528894341157) (lf 1187894) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 51133398294605) (lf 3244301))) (node (node (node (lf 9961593105864873607174) (lf 3375425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 8412670172896167501956) (lf 62129454243941)) (node (node (lf 1677910025) (lf 3178861) (lf 1677910025) (lf 1677910025)) (node (lf 3691405347) (lf 16912466044) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 68727060930605)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 32439015923739) (lf 12544200348022960848916) (lf 16175177905)) (node (node (lf 8412526037914533249156) (lf 15704662122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705567) (lf 139103053717709) (lf 3211543))))) (node (node (node (node (node (lf 286727) (lf 3244315) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 1135028616763637916)) (node (node (lf 1433735) (lf 3424579) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 12027628456416746422278) (lf 62129454243913)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 15906513101) (lf 110016824881924623227781164)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 14295793812) (lf 811059))) (node (node (node (lf 73733) (lf 3211559) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 10201530392) (lf 26940786663461) (lf 26940786663461)) (lf 12953575601) (lf 778273)) (node (node (lf 1543675923) (lf 3490127) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366241058964) (lf 100949364644900102929465414) (lf 139104127590573)) (node (node (lf 87045020344130017658339344) (lf 12885426183) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 1549304248150851608) (lf 210015244632126))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 11275321384) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 57731139264549)) (node (node (lf 46732801122323) (lf 3490139) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 66524816023607) (lf 7583965263) (lf 69826438324327)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 122060556427466) (lf 3350935))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 13422362678) (lf 102815948431523) (lf 102815948431523)) (lf 117111747289283) (lf 129757741613220)) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 16912449638) (lf 132504104607919) (lf 132504104607919)) (lf 5167996997) (lf 62129722712141)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 6107586579) (lf 13577312605488510992464)) (node (node (lf 99517145063587) (lf 13422362641) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244535) (lf 6241820701) (lf 3211535)))) (node (node (node (node (lf 548899) (lf 3211553) (lf 548899) (lf 548899)) (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 105565935485086) (lf 8523604059)) (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 12483280954) (lf 7315365933) (lf 7315365933)) (lf 13893181639) (lf 57731273269289)) (node (node (lf 720660063086346376) (lf 3441009) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661720085) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 12819095707) (lf 1187847) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 14966907031) (lf 206716307046456))) (node (node (node (lf 1122437) (lf 3375401) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 11274731560) (lf 57727649128485) (lf 57727649128485)) (lf 12953559201) (lf 6913040483)) (node (node (lf 1812127763) (lf 3162451) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 131954818023496) (lf 7449468971) (lf 7449468971)) (lf 114912455598217) (lf 131957033566408)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947558) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 864779649745649808) (lf 14227767303) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738221977629) (lf 51133398278171) (lf 16980517057))) (node (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 109963242962996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 13134568226422340206660)) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 14630715482) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 1187973) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 7583965257) (lf 69826438324271)) (node (node (lf 24741763391523) (lf 10200743953) (lf 24741763391523) (lf 24741763391523)) (lf 139100906021021) (lf 120960977551514) (lf 3547567))) (node (node (node (lf 253969) (lf 3244349) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 835638) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607913) (lf 138554169589866) (lf 132504104607913) (lf 132504104607913)) (lf 6241787981) (lf 59930565189677)) (node (node (lf 1302559) (lf 14630469637) (lf 1302559) (lf 1302559)) (lf 105565532782744) (lf 5704933445) (lf 13577312604388730732592)) (node (node (lf 125906229436579) (lf 14630469649) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956087) (lf 68725718556701) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3391779) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 105563317338136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568176) (lf 69825364451407)) (node (node (lf 270353) (lf 3342663) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 125357211287616) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 66527500738633)) (node (node (lf 828750302635262088) (lf 3391859) (lf 828750302635262088) (lf 828750302635262088)) (lf 11363464594523139899412) (lf 6376005711) (lf 139104127639757)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 991317) (lf 208915598639164))) (node (node (node (lf 73735) (lf 3522857) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 116559507521576) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4765294659) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3342675) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579116744491030) (lf 14966972615) (lf 69826572574827)) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 12765570287955625000986) (lf 1966272))) (node (node (node (lf 630801) (lf 3522869) (lf 630801) (lf 630801)) (node (lf 58827026554915) (lf 12080431156) (lf 58827026554915) (lf 58827026554915)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 99516339626131) (lf 3195235) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 128658162139236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 6241361941) (lf 12080021509) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 132505178579145) (lf 110621361578709332567638062)) (node (node (lf 29140078370853) (lf 12080021521) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472877) (lf 6241869901) (lf 3293449))) (node (node (node (lf 385055) (lf 3277119) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 16912449590) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412634141899923931268) (lf 13208364209916567142438)) (node (node (lf 711652314142883974) (lf 3441003) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 16107159664) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 62129722662989)) (node (node (lf 2080595991) (lf 835589) (lf 2080595991) (lf 2080595991)) (lf 33539064487979) (lf 6241820741) (lf 132507192074417)) (node (node (lf 125906229502117) (lf 835601) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148511) (lf 121510733455517) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 92370185240710) (lf 125354526933016) (lf 92370185240710) (lf 92370185240710)) (lf 11806208974138999439392) (lf 122610177917086)) (node (node (lf 1319057) (lf 3260747) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 12885884992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436416069) (lf 66528037642281)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 7449731147) (lf 132507057823917)) (node (node (lf 4362346527) (lf 442375) (lf 4362346527) (lf 4362346527)) (lf 35738222026781) (lf 991305) (lf 16980353213))) (node (node (node (lf 1122439) (lf 3260715) (lf 1122439) (lf 1122439)) (node (lf 128104984289445) (lf 128654135607336) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 7181459491)) (node (node (lf 84672462880915) (lf 3227993) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 131955623329876) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 59930565173291)) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 1712209) (lf 62129856897103)) (node (node (lf 6644097059) (lf 15704580202) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 122610379350219) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3473719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 138550545711156) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115941660810297348) (lf 130307497435301)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 15301853284) (lf 97318524526761) (lf 97318524526761)) (lf 1053955576194228418) (lf 130857655943338)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 6107603027) (lf 131957436268718)) (node (node (lf 88253503491431971867082756) (lf 12482723857) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 68725718605909) (lf 3260685))) (node (node (node (lf 1302673) (lf 3408193) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 66527500755045)) (node (node (lf 3825410071) (lf 3195245) (lf 3825410071) (lf 3825410071)) (lf 3691405331) (lf 14832738507) (lf 68726792429645)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 121510330671253) (lf 16175145169)) (node (node (lf 8412526040113556504708) (lf 16107044881) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672815) (lf 139103053717661) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c425a847f0ce21e1431b85b513fa12fc6374cc392262442660c083198202043b04cc180c2019438d8a050c06167c4f48cbf8d4e2fc265ec3eb0f4d32ee3718cb699730e7417a8312996f18c432847e98fd201f2469c8d511a532d6372879298bb008409d8c5c96d32da43644cb38b2e27b2658c9d101c20d9c08b4caf87361e5a656c3a70f2d32ae4f48b89814602745c44ca98d5a2752653c6a713f218bc4fa4c9b8b3e27a2622c62f188932665be89308fa31f445024c878ece24fe49f8c819282242a3e8c08300fe187c2e089dd19362834640860b0f6a328464c842508561f443c785a30b3e27444f4836b194a27523e8c91f0fa224fc3d483f9190d3296051809d0cf61a6425e847113e932662d1859f13a232644f44ca387ca0e6c2194ca1813e027419c8341069a27644e880e1022d327e60a8796993b30543d24b1d963a1e3a64dcc81010601fc2fa861e99333204051809f013a045408b858f192f15fc25a4c958e6a18dc3384c938b462742648c2f30621319e23f8c66968b03045a24c8f81b60c9a646c34713b9322e1b680e106dd32260ed8b78990f0e4c4f04c85814602843cd87829907089c3b44c8198fa27b263fc6e10c9d2e1e2438b8700f931f62cb8a0498f7032c18a4c79841a19ca3e4c20d0f1619cc3e4891698ef0cbc63ac94510bb249442e4c73928a31c649288ea98df1c4436a4c6d8cea08344ea4c6b88fe12d2634c7330f05319e399867098cb1cdc3d24c638bea171a630cbf70ca1317e5b0865098bb137c2e84c5b87d62ea262cc0a1013a19ec34c825113a9220e4a584190f9f1f3c4414c578e8e19c258dcb1b11c131562a7876698a71d1c3394c5188ae193a627c60b0b8d31361f383309897113c2c44c498dc21e82623c6eb0f2931161068674988715842b18b3a988318c4376845b0c9d2d0e31886e30d22193a3dec92f0f79210e5a1807c8f8f210c26387c7114530fe1798330987b1b3c36484eb098d30ee3a38c1898730d4c17a839d06211f663ec805e963b2c744914c3788b2193a3ddc3e507211ee63dd87b8986b0ec43cb4c3380fa1d543f688cb121130c612a825b0b6e16d408f8125098a130459d4899925a2262617c44909fa11ea616c62f15c930ae3cb89310fa224fc59343d787b20f5a614c5070a061982613c50908e93096284847a9847183c5674b498bf62d22610c3d50645307e2358024980b215c602878e983b086c1264c1b92f61bac4b94c1987de1e9a60bc793182b2e744984c1387de1ea2608cb7d11b930366068976981f189c20e4c0d972225ca605c07d080621de3f5890710ed30260fa86a90cc5301e0fa86a90e12198a28cc5170a3130163e7892a98070efc1904c0186ca0bbc21947ef80fa1f1c3f74bff874e0e025fec7510f492fee179831497f31c7403648378f9e20da419c92510652fde5ce88dc97eb2fbc3cb4bf3927e1f4446e8652972300b40158b9097e311c433047238e421c8a5f7cb1b10a52fb639e8beb8c5e19c25f4c62f0ce92f9e317873d0cfa19ca5f2c7a5173a23325f1c2c301212f865ee887e8a3314643d24bdf90da0ef25eec93510a12f6e49a88de8e471c8c0364bd9966a20ba5ebcb170e7a2e825eac7470cf12f4e236858097a321644a0887c8f971f2c4914bcf8cda1e3a5e6c845100724b44014bcb924624944404bc9832e103a5e3c7a90a4a1e9a5e2c07d02521f9c402c92f10092f0e5cf87a897830f2c1c94bbf924e2d643394bbd88e601b241ac3a10f2d1f363e6883497771e2c427894112292ee630d84d90ba12ede393806c976b182c3d24bb38f2e2ec64908baf926a24ca5d6cb9d109d2eae59a884e8f931f244744ba98c1e1ea25d3c7cf10ad0f5e1eb806c974b248449a885106292e8e471885497431e9c5cfc91f173b250449f4b9b96fa247a5ccc76d172f248c492890e972b17643cb4b93890a19c25c8c62f0ca520a648e8828971f0dfc432c7d110c92e3617a8b8b805600a418a4b8988e212f25c3c7e9112b247444a4b8588fe19c25afcb5f10a12e0e2af896a9703202441fc907107d2dfe17a83a706212df64a088e696f711643294b798c5e19425bbc3d100d92dd6151825c96e72264496888896e31994331850b0e3e01b25b7c2730dbd2db631886e30d912dae31886eb0d8d2da649888f3928223ca5b3c6310d9d2d96280829500d92d8e131839496c3237c5afc93512412d76197867316b7217c5acc91311d92d5e1c785d096ab07343334b5381820c525a8c393032e172a5a7c13b0b952d36204839291c71f344714b4b841a0cba5a4c5f900d92d1e36b86df053a14040364b45889e161a5a1c7e71683017c3dfc7bf0fb52cfe39a86728f731ee40084b3d89b61b7259dc01100be1ee449687d896730cbc59bc91f166b250442c4b338d221942598c29507212cbe44c892d11512cb6233858096571c6438b806c96530efc1c94b2787f21e9a592c3b10f29122e24584d508992c8e10882131643004403e87bd125e1f9a58fc7e700f92c763c98b1b8f9624da58cc4490da92c5e342878e962b1a443c74b1381b6161a588c0e10b0d2c3e1a98a64961b2994585c35b145d2c2655d8685157d2c1e5828a6506a62922582c341068e2932580cb0116072b6c572867d15e52c065808ad50d0a2b62580c67f0d222b8a57fc0310176057409e807f00d9) (ReplayFast.packedGroup 6 0x34e23f3cac10b3e343a3edcd290e9a01f43f3892f0fb6349437986f100bd343e5528ac51a1e34e655e87471575343e69a8abf15820bbc39986d90cf626c44f6896d1a1e34c46848433112306ac4484d378e261b5427e86609a6b2b1439e8aba9a6706441c94d318e1a1c3c0364d2f84d60e423f2c7e500f934b626686d49a570a5413b4d298bd6349e1dc87969a4b1e543c983b9076e17a402f4d23856a0acc1974d218802347e30a87a89a3b055c18947e180be232c3f046d995821b6468b4d1b8dc2199a68cc6e50f29345e2cf8aa49a2b176455b4d1391ce2942688c43f0ce11ef63de80109a1f1b5c135878304e2155c2aa806d012204ac1c947bf85ae017c3df88469a1b017c22e87dd111b24744464d0b854e0a9419746d98db22b04684c36b19e9341e1388390911724bc4454d05817605740744d03838e07fa680c1c9072133f649f876899ef012c08a4b538bb21e4a42cc04b1435214614883908db32aec36c885110b12446108863b0ce5214635588e714a229a41798ac106821e3c490893510a2244467a48778e7e1d0403e8877080924460258113022a03042188315039a094242cc85919ea2b02476c7470f49237e139839091230e4c0d6843290b32ae436c804b022a26c4218842f10b21ab41278251038a088c15e839090b325b40258113022a058c2178ac1086206a45348413136227ac4b589ed157e2b143d88859162a0d045288b2901a60e4409f8c03038e0a445a4802500da1e8424684610a0e12d242cc73d0c5e12541128921124e224449a89130dee1be446f891111da33945f68203042611fc12381cd0ca6113c21b845d096a223429f891d0eda212416b46d98db22b0453480eb19ea239c52886ab00962b041a0878f05e6248448f89351282214442c83330406093c1268431039a2d4c08b48e783ea300a36ccac119ea2ae4562862f136225b402580f319ee2afc17786ad04a2093c0e68203038a0094111848d057a0b1425c84bb089e30bc3bd86530db2237455e89410e8e239c3394cf781e6012c07a8a6915722b04562849512d626bc4f6896d19fa2b0c1e28391072633dc37086e30f422af40b0826b169204fa67bc73d09da22443d387a5162a0cac3128cf699ff06ac08b4cfd8eca1e443d848918c5e248449389351226237c48888ed0ca21da433981cd0596080c12344ed8e7a18bc4a2894709da2494489888911c223ac488892d0c9e2fb43b38891086e14542434cfb88fe33e2276c73d0c5e25144a389251226238447589110c9e2fb43b384ed086e11720d6c18502b606b267cc53f096933de6728767190332044734cf58b46286a679c4d7089933c62ab878299df04bc1c94ced8ed21e54675cbaf121933a6237866097f30e641c8815f168d1cae38f8bf88e531ca4035872a99cf24b44484ce58c5e1cf43394ce385f60fe41c04ce1964e1e9c66fc3eb14c9103603480670e59102e206808b0815321e6438b2699bb23ac4928cdb928a1e9a66ccb5f0621335e2ff85fd00d93356034806b07bd334e2a787350d0e1b943b34cd18cfe1e3c5cd8674999f0d0c666c2fb07ce0cba48bc9170f152d76106863716b932a60f4866297c7010c5f14ca7806200d42c34ca185ea0bcc5314ba383b62e8c6444c9b8c5e18c457047e5925a1f925d1cba30621326622484de982319c4608864e991b00c401a858898df0bd41884c1f8dd61e4a5c4c67d0c9d22ee49288ba92672c6c32847d1924a23823b1cccf128d01960328a0484971bd45f68c990f25019664689dd199a28345048c6f1402018403285d313f21f441f283ef07f227944f0860919361e3c4908927126a244c49988ed0f261e5c1cd86e1171227e44ee80a1013e02740408063129e26441c983910b8604ec3b189f50c5e1bac4fe86d504e61ccc3ba82230ce608344ea8c0103fe092a3b1c9f9141a02044a78991010632843b1877504e6307c3304ca1814602843c186d50d5227f44ea8c6d8c6e1d1c63c47d1994203ac4ee8a0900c2019430489f9141a31bc5008b890fa2028c05089910106174c64d878f1242249c49189351226249449988ed128a1e4c3d386e10e661d1c3c189fd0daa136c2c9847f09261ab46538c6c994327e44ee8a0d141231bc50080a30142018403285d30c12167c6508c9b13d21e3c4908923123e24d449289411266251442c87930f4e0cd43708733041a32a43c14861910a2182667cb590ce1326e33f8c9b13e930de31786f5186d31be4fc8c6f13b93336030806519421822655c36b086531be6468a0918de1d940408083141a1d8439e8cab0f1e32846594cab9712174c4908923126a24944998945196a1e4c3cb87a7164e27f4370839b07ca278436a85c3072532365c485f519652e2603080650c0627c45028b891402283430789f90e7a1e944a289251246321458b4b89940a27e45c489f50cfe32ac4f88a0d0c1e1ebc64689e499932e7c3d24c8d99923234665cccb0f51330663987a4995701840328606971301840328b890c0d2ec641a8bb10f1d326e33d868b1955321665089dc971333045028b89140232143538c9a99972e7c3c74c6f8d0a27e25c4ccc713d228345028cc113e2018403285d30c062e2433d8c6f13f133261f789dc998f167c5024cc58e6e321c6324c6f8e7a028c04e860f0f4a25144a18925126a23ac461859f13d2)) (q (ReplayFast.packedGroup 6 0x14cc22649ad834a18b24d4c63718a526064d08980934b0fac1fc8a6493431ea44bc8cde931326244cecaf10dd62b7a4ccc97914e6319453849958e6a1b1a4c8c19102792626578897d15bd261664d86eb0c9d260653d8c1314c525f6318864e92b3256457586eb15b125e61fc87a892eb2b7c5238ae9188a29e24b8c7750ef21b524b6c96512d3167c2d18a1892cb289c2d08ab092c31a5434f8ada809f027402749598dca1bd456b49558b46287a4a8c58702d216024a7c06902791cc636a891d0e6125063338919838e246249ac69f0f1d24be0ed8b7e925b0c94191829903f5249617a834f03b60c4248ec6d5052a1b7a48dc1a506b2107a48cc29103f1245e17d83e7068608341978bd1082d24560ec8b7892271a0c5d149078cfa2fb2012c981004923fe4b6891491e3259448948db92ba241a46cc98911fd235e4c288f091ab263446d48cb92fa2362463c96911ad230e4ac88d49183254446548bf92f2231a45bc975118521ee4aa88c08123258445f405192e222da01fc94f10f500be017803e806700cc5ba404f805e0142026c02f00990126017804e806f025401b8048803b0074048401b8036024200cc019012100964e08024922b26c4012491393520092483c9a1004923fe4e4802491e3271401248db939a009246cc9bf0049235e4d6802491ab267401248cb932a0092463c9bb0049230e4db80249183266401248bf934a009245bc9b3004921ee4c88024810f021c0124085810a0092022c0450049010e0218024807f00fc012408981120092020c0410049017e43d805e802321ec008482d90f620b203ec8cb00f9228646588a08faf232c3eb47fb91961fea3efc9070fbd1f1648387c48f87241c3e1489f920e227a405c91d10151f0648e87c0916b247447848b3923a22fa411c91d10451ffe48e87fe8fef24743fb47d5923a1f52320c92f0c8120664978818860b24bc18248b1925e23fa44dc92f113520ee497883a904324bc41047f5925e1fd240bc92d102d20e649688388f1724943c54445924a11123f6c9250fd922be49a89168fe324d43f848a7926a230a433c93510cd221e4a088868fc725043f140b7928202da442c94111811fae44287ea830722140c1486b910a21aa293c8d50a4d229646a88c689f3244c27c41c39226070a3c5c9190f15221e48a878a909b246c3c5464191ae190240ec8db0c81206e46c86408ad322d42b44819916215a240bc8af0ad1205645b8568901722cc2b44527914e149a27cc8a509f111164438444860b213418241c39036070a3f8c81703851fb640c81c28fd720740e147e3902a070a0c1c80b030502de3f880b680fb1fb403e47df8fd601f202fc7e300bd1f763ee805e8f8b1f7c02f40118f8a00423e1c7c300211f063e08010849719f412548778e7a21da608c62f18212c8e01d8b22985f1a1c61b4c278c5e33425eac63717a930963418c8881e300e407842db81320b6a16cc09905b10b7604c82dc834f025c0d340cf8052033a16bc09905ad078e01581e283bf00ac0ef41e18056078210bc03b042d085601d8214843300ec10c4487807a121a244c03d09111176016845c88bf00b422f4049804e01222a8c09b0aa12dd61488d0291cf0d944734035806a309a2aec0351849124e022849288f300d423c4051807e01422adc0a30ab91566051855881cb028c2ad403180620392073c03101cd03a601880e885e30284178404d807e0132027c03f009d2a9613e8b7481ef010407b42218086088223ac03508e908060198200835f027c0d7421f8086087a111c04304450876021821c88f700d423d4477806a11da23ec03508f907fe01981fe83f700cc0fd41fd806607f20fcc03303f106b604f81ac924700c468248eb89fa326242cc035185d13b60d28351083112be25784ed136227b4203840910b20242470c73719b513b625787b115822afc5348ac507ca2aec58488eb0e7a2ae42cf84ed14a20d045d08b168db3136436e44ed936227b4257840708120244552848f0c5e2b1439e8ac1084a108c2138a6907ca25ac4d7896d18060c8c0e681f10f4e251427689250dc2238436c87a10ca6090c0b4844f00da23e62a984b491eb24fc3d3485990b22b02475c4af158a29a41f288f511d5125e24b876691d72aec55f8b090e7a2e843c748599a2e2b0435685550b46123c50d804b0975215e26c853c8db319fc475892319ca2c5c101834d10b2093a257c4af154a2aec36c868b15811f9e48988f88ee7012c08b44af94d22aec25787e70db219ec4f6896d15822c2433f87af0ee62ae45628ac311ea33bc1cd83bf07860f04528806d05e611bc33481cd0622215c442893d12961e5c31087a499df2aec36c8ac10cfe2ae42578b090ee619ec4d889ed12da19843318cef08de07cc03644af895e0bbc36c8d0f96122b02684c6d10b9d33be330866308ca07a46778024895f2b042578d1691eb0ce41a08d12895f2b0436c89ed12da12bc1e183c111ea01b2429c92510a523d633d89ed12da2aec584867f0aae2ae43958782895f2b0468486d9157619fc55c8433161219ec4f6896d11ea1e0c2ab84ae91eb27b44b6872b035633d2448c93511e912be2198783095e07cc448806c895f094425786688fcf1b6433d89ed12da34d455f82ef158a2b043f383c3078201b468b873313da25b42ab87831a62) (q (ReplayFast.packedGroup 6 0x27c45a087e1163e240449787a7128a250c42988671bae0e02497c2f5074e1d3c157874506fe1c0c4348853125d27c617a8b8e92bb27c4067485593d625ac2d48ac106aa35d4407c2f5074e248448f8baf17ba219c5ce8cad1a520e043d485e90c2a375a362c3f9145d12963a38ae489131afc12f445f87f2276c1d38489126e214c63781cd125e1f2c1fc85a914ea1e3c22f869f028a1f2c3c7867b094915062388668894b27744ae8a6d16e229ca22fc9370f961e3c34689b9074e24dc4298c6f03a224bc17a831307462e2c49d88d312622e74432893907f60ff422f85e90c42375c5a087d90f4a0e1458f88390e9a097a22fc5a307d60fec1fe845f1682203c58f81a70c261464316445f8b460fac1fd83fd05ea0e9c22f87a5094a15043a6862d1b263342252c7df163e1fe46c980cf015a02a43c586c30709117e2cf85a307f60ff417a83a70c2618943ef87ef163e1fe44478d93019e1bc400680ad0152117c3c583850d8a13e2244c3fb07fa0bd41d38cad1a521e542e985e9105a129442987cb171631bc1d18313125e07445a087e10f8a030444987f90c4218a440d85a3019e0034056878b000a122458f481b8b0a2b02244c78f0b3e1a34244881b0fb61af43d28527129120b61d38a0313d630144f9859f0cde279a252c4a507f220762d18a748cdf11c42c044a587f2256c4cf894510d232b42f483a70f2a34a41fd83fd0b520bd46e886210f4a1f6c252838505062d043f08b1f108224043a1825f0e0607045dd892e894b1e941f583fb07f20ff417a83a71bae215442787cd110e37640eb87010512376c094800b001a19bc5fe881b103a1f5c4168219094919be03e87e910361f5433784a49bb7201c40487d510521f7c5fe84a5037e08626eccb410fc21f144138847163e24044048bfd0e8604a416d87030016076c32282190469375e17a83a306261f140548dd5901204a26e8c94510d232b42f483a70f2a34a41fd83fd05ea18843d287db1ba20e1414187e10f8a210412f8dd38016003c2b44dd187f60fe41fe80b50252201c40487d51052202c3ef87c5001e2ff40eb83a30512086442a87cd094b08d411984a5006d373e3f0884104bd2e3e1d18283171e213a6e6c6c304bd372e06683169b8f184c30a8dc70b2e290a6e3c5e5195a24dc42985a9074e165c4e18a03163e20146e38dc9867a29d26e3c2f51b3e0c4c06381289b8b0fe46e1c59714e937063188a589b7f296c39e8a569b7b296439b8a5a9b7718d431987bc9b7315842b187bc9b6f00dc11b4db595460f9c53c4db3812a026411d4db18f5e2b9439e8af29b5f0aa415982349b5b0abc4214dab85ea270c5018dab109e2cd4432833119de02bc1c04dab85ea367c18980c71386280c6778dab10b533be1988d2319de03c26d5c86707022f141bf4da98e7a2a625c0c1291702097a6d3cad90e6e2b5a167c7690ece0b3c6224da58ac218f43c54da384d21b5a6d0c39d033e10626cfc2f5074a367606683129b37007400c80429b330c4c0a483809b2f011c11c4d958d9213ac3674d93900a20ec12f8385015204a26c8c7150ccd363e3c7868d15cd0b36490892b17ba219c3e782cc9b1b1bdc2a687669b1718c437686c89ad7076c3178c250ea635aa6c4c1a70c590b3617a83eb073a0b32602c1db0d3230146374d8783b6195a6c2c8530626360e06085849a7f2bd439e8ae69193252c3e7894310ce251442982f507d60e7469f45f180be23242f84bc5855e2f12166c3130702105c27684190152051c16680cf0fee1fa26c0c53311d535fe6bd83809afb1cdc5934d7b90d6252a6bcc2cb0ed935de1aa83a385ea0e8a2bac3150f0a15d43294d758f1e1a3455d4d738e7a2c9a621c1d103ae310a6b8c5610ac61ee234dc69b16f535be2b387c09adb0fac1ad8cca9ad7194c58f84f5168135a65ee83150182229c2c28b450ba61e142db4d678e0a017c4814cc58dc6153c6624d65991228bc3c78b9f12f1358e4fb89b91085358616d823a9abf076c5a24d5d8d462aa25a2cbdb17ba194c5a283149ab7167c55a4d598c7a355e2b288ae83872d6417a8637115e159c2b28d550ce61d2c3f487c104b607440e14d558416081c5904cc999921e3a6a7c39d15ca28f46a78353187208bc20b4d53839a19a26a8c2d5082d353e5728a3d06aa1e3a1d1c3a31a9b075c1884d4b91321f626a4c7cf129535164bc83f9067a08346a24d4790ba314a6a2cc7518a5350e1fc8b4a9a830b541a784169a7f0c4c1c084ed0832051c05481710252033c3fb88069a7b0fe41984d3b8c6e1d1c69cc8af12861e9269ac4711569349606f858a9a270ff41fd88429a0b049459d49f18fee1f72028c9f1003a006400d8050922f0b5448b4d0385ea22ba677c7ff0fd133964bc8cdf915e250a66dc62f115d334640781a6975b0fac4928bad0f51326664c835b06a628b264cca3306aa2932644cc8906960d545244c89945a0d045174925873a2492629c2fb065d14de296853709752fe61398bf8988b15342a38842986f038c1e9832297db2fb4517835f14252fb61a6834b141d2f4653886eb14d92e8e2cf8a3496eb0d7c023823a939b299c4bc8a7c93932b7c34c8a46938b1cac03684730ccd270616082c5039526fe53a8a8b12f22bea4ddc2731a621b5a4dbcd310da926ce04785330dbe247413a49b18a6e) (ReplayFast.packedGroup 6 0x228c067800d0ace221c2de86310a3e13226a2cca50be213cc6c3498d856a174c57e8a0b1396262c6d88af10e7226342eb8b41163e0fdc53c498d8ba628ac57e856b141a282c4c5898d0be213943d0872700da350606f85848913224445385bd0f0a1b3a0e0c1c10911334637d876697df2fbc18947638ea212143b18bfc991b0b4c37e8768977703045dd4c23822604540b181ae939b080c5f348c99126121a42ac39d1a8120761f587a8901f14ac07243a38c16172a166cd890b8d002616683a31486372400446c58e12198222fc7f7019d002652183a705ea002422f8ac118461794656893110ca2e741c0837f0f4e1b143d44009948600245678dfd1b311b161578dc68747322416683a70b2e0e8c4a2894310a61f2c5d78b7f0f1e1e540e6864d0cf61b843628a371746150451d46c5859a0e8c4a18baf195a165c362845f10aa3452362c2cd0746250c5d78cad0bb225143e580091bb50e8e166880f132e254c4e986c50f4e1ea45e3861507461e3c3108cad145e28f449b866d1a8d0e8e1d183a712422ebc65687950bd22072407c2cd0b2e203c22f8d9910aa2ada22fccd11b8a117a407c2cd1192183c0048dad1bb625bc4f7880e801315ac22f83a30ad6117c00448c98ad60e9c60282f506e225e43d4845f1b5a1764656893710a60c4c06089cc859b0b344648c8d148637246a24d4f8cce246436e4d45859a25144648c8d1486217417a8a7507f237fa646c9450f9637c41aa85971ae9232617a83711192380c16689450f96351416689451192183c305885305ea0dc46a78c891bf628e2464c8c9191937ae41c825e9b1f176c6fc4d8595da18c456d4d6587d60e7427648c9859a25143e588c91a8b351452248c9859a23242d1856b1a9e28e46c28a3d0d0a35926c2c94b0f9e250c433894510a60bd452087af146632641f5839d18720e041bf841706260a1408f812505460b6406787fb8ff6212a6a7c2cd128a1f2c4a587cf10a60d543c7868d0d3e29bc57183f90f5e353c54c48c9859a25143e588c9148a2be46a2c3551b1d232616688c91919329627b85f0991b290c53a8d4515c923262fa85a90ad632346448d65119228cc5d187af0cde2c02646c9450f96168c2fa8c8d0b5215ac17a8355119236143c7859f07361a6434f85850b0237ac3d08ded01be11c4652872315b1152e2a586e70ecd31261aa8c050d32361c1cd8c489bf3047c2db42cd859a25e46fc8a769b1306442e74c45988a3622409c1a70fbe204a6fcc2cd0f5237e43d2873d1c0f25e45374aff82ba02ec01842cd859a0bd41b88aff1c07290c57c8dfd1c053816433887e9c07183c567860b14ea0cf46fd884f1c032cd46ffc32f041a2b926fec3f914e937d653287af14e52bfe1668aff148a0d5453b8ae71a870fe45e7c68d041a1e3c59b8c5295ff183c30582f506e22bfc51c8c891bf6213c5d38a2f147a2cd449583f9164e2f3c1974aff8c160d546a1878f0d1a1a7c6fc8ac905ea0dc42fa8dfb191a172c2e385810b0a213c08c84fd02ba2cd4432838115fe0e6c03187a10e4637d26a1c60b05ea0dc4490891f17ba2cd46fd8a6b1a862b226fdc5f5191a16042c285cb0b8e03040ae80bb027a112427e8313011a01fc1cd84df16561e826fcc3f914e61ebc4d24dab85ea36aa6faca7318a6083457142cd859a37d46fc897914d137e64bc8dc29beb183c55b8df38b2e2b3a6d8c7110f4136ae1d28d1c937f13dc5a042cd86e20b344bc89bf0c83165c53442cd9be637d4309861505ea36ac56189eb135e2b04534835507f22c9c6ba8921123e0b345ee8b35152633bc1988c531a461ebc005800d014e02c41068b1f157e0c54457873703b619026d5c6130c2a16a42cb8af914ea0fe419e8b271b560e746d88a9e9bef1c443334df58b32168c5604df3948637c62cb8a369bdf094c36b4ded9452285c3d78a249bd72a443d78aae9bd30ea43ca828306fd379e1fe83fb163d379638089149a7b0bec69e4de387d6378a2acc4fb0ab1378e1d08de1834a10626efc9d90032007400d88c29a2b179468a4ddd977632b26edc78f1bb31a345644dd788e2161a6e8c165022d27362cf8a6d0b0e11c44e64dad87f229aa6ccc5d90c1e32b46c9cc150f51308e2f28cad12622e742cb8c230f5134d655d873d157d33466688ab71582176465689370f9635d2668c3fb07fa0bd41d385e5195a165c49b8931159e260c4e18a0310a622145ce860f0abe31bc18987a50b6a1e2c0e880c70a3e110c5904bc582ee02bc0944b8b85ea2e2a5ddc5d30b092e3e31786830ca520fe56282f5074e301456f883f126e214c5c5c31313e30304497c59f1a6a161a41fc3a7180a2b7c5628cad0ba6167c3378ab4905b006c43d481d85ea248448f8bdd10ce2e74637837f0f4e0a346d6480b8036235a1d1c2f5074e2e3a004c5a905ea0e9c00485a905ea0e9c65687950ba617a44f8882d17761ea44a2894310a621744338b8b06260e043ee80a91bae1fdc0bb80cf06622072004c9371262214c4328b9d171631bc1d1831307020dfc3d387a903a202a415786150252201c40487f7107e033c12f86c30f16202c004892f0b46280a5ddc62119592e3e69489371262214c4328d98925f184c30a82f5074e24bc49b893110a621945ce831307020dfc3d380c3178924be309861505ea0e9c65687950bd2)))) (q (q (ReplayFast.packedGroup 6 0x33e667c88c69d4b171c29d86d482eb05cc0ba87a8990332043b64ea385aa0ec46764ea1975e21fa74fc2f9115d3a7615882a5082d3a6e17f8563115d3a661e583269d2f177c3cb4d4d8a9e1db2653c3ad1a99005e1d68311050a105a00ac5e51959004e00b80150026329c0098015002e165c46b4e958b1e12d2749c82303c13a4629086709d1f0b1c2074e8d8762105a6cec3af1b393a2e39b87a69d132fbc3ca4e878e9a1f92742c401066205fe0bf87a89d071bfc6c38e8189e61e4a37ec3b70df939fe30787a90b6e0f9408c83929cfb0ef43e288709cf7235c1b38e798b462302210c32508420c9a73bc439098d32ee3e2887107751a5634a8cba977f221c48f4935841a0d2c5df89349ceb0efc1c84da18e6a18dc3e443e987d23682739c3fd1a3d39c63a186130f4939be0ee83ad062139b61ff8d230f4d39ae13886d6994f329c47f4e6987de0cba733c69903b6317e62f878e9ccb065c0c883949cc735c440f81de9cc318cc31a87b8830f045c0898187035d397e38586d4901f12e440784bc9cbb221c4984e5b8a66173a0c5c18b035d32de0ee8cb69cb31c54389806c9caf03841914e5587b60f740364e538266173a14ac295072d39461c982930731393e179867d0c5e3094489820d11ba0ec45be8b350ce60ccc197817d10ed245e1d089169c9b1d9c5cb878e9c970aac0dd825c9c930e4c1cb82bf1a55391e0fa86629bf72f6c4864cbb8c6237ec65d4e458fa2214c3288e438f0e0c42720c4e708b938fe6fd864e9c7707d438a871306420c940b3806c9c6f18d417b878a985f0edc3808794892f18d417b88ae84971bd4317867d0e7a30bc3d284970ce2092c638890f0c47188c3b344978e7a30bc3d2867d0c5e1bd424b85211c6e243c48687d1175e193c3c98437119213cc445857708b938e601e8e389c6f1cf461787a50a42125c01e87a71c6e060433e862f0dea37e43b387ef112e38ec32788e31272188c3c94e3b8a42320e21b8486985f1cf433e862f0dea25144a189470fa231c45d78cc316f2193c5c88be719061e4c3ca8df90ed20a2c0d984f3054a05645a087e1108e209416b8b2503bd125e39e867d0c5e1bd461787a5128a251c3e88cc3092e193a617c73d185e1cf433e86f51c7638f624d87669c7700f439e867d0c5e1bd4487890d12161f445d78b9d16f2193c5c887930f2a1e9c145845702b238dc71ccb411c6130be33e862f0dea37e4487890d0fa22ebc3278c2f0f26113c4f585d30b0138de39e867d0dea0ac41538be719021da271ac367180538ce0c680f69c6314840c08b1e9c5f0cc41588332977b16142c3816b17792dde61b8b769c5b1aac715c04b097138a65788ae9167f18dc59f4e278d321e3a712c01b003a0102711c61717f930161aa8c049c431a8c3c74e1f889e160270ec55f0b6d386e3d78a9296bf2d7c1894e19836a09fc12f4e178d2228ea0dcc1b903c1384e43489451c25385631c878a9c270dfc35d87a69c2324c444285b490d721ac49e4e0f824a047c0674e0d894e111c23b4e0b8d2a32ee0ed8cba9c131e94632873d15c1380e5a18dff97ee31926fdc8e3109937e604d80990ed937b63a287a6976f1c945db4db39b66076c4f94de18fa219426edc637115d372e17a83a51b9537261aa834f153d371e315841886b30d646f14dc59ad236243ec85e90df61e4a6c4c5eb1aef0eac3cb4d6987521bf637e879499072f9c37a8c8316f102de05b8a611aee29745168d691b12247c59a8a491912314c1068a569ad335a45164d89931a29726bbc3f9149135d611c8237050a0b6a6b4c68d14ad351e1ac8d45834a1072652c59714a131261068c52988b18ec1038672971716044f8c44909fa11da4c6cc890f1d20fe2cf8a4e90230fac6f040b78012291c05b8afb06aa165c41f40b780122bec05b86bd8b2e2b12306c54d09ea1d9a05bc009148e2bec1aa8afd016e1ebc551839d180a2b7c38d86bd12422f7430646bd8f1e167c33d8bf1156918365238afb06aa2a8c1ce8c0517162b7a2f8c2191ab502de05b800915f6291c1aa8af70d3e1e3c48f8b3505ea29e4197820d15d112265aa831486eb03042c441c3814e03c205bc00915f61edc57b80b70302291c1aa869f0f1e24845ee89270f9a2bf450589cb13160bd41b8837509122b4c3068a7907ea1fa43ea859f156a00dc57481c3041a2bc411b81cd03b62b7c2388df68913182c6fd43758012168c57d40b78012291c1aa869f0f1e24845ee82f5016e301418989f115bd02de0048a4706aa1a7c3c7892117ba35dc49488d3114e104c57e8a0b1396262c17a83a506ea168c05b859f156a122456f847104322b4c2db85670aca161c060831514f207441fa83f70f822044622448997ba076c18a80c1061e35a4569430f8bea161210cc5f50cdd02de00485a3074a0e6c52383550d3e1e3c4908bdd1aee249c3e68cc317b6247c2b58afd1416272c4c585d3131a02dc5788db10f422b7c37081db1b1a31243b386510fba153c319888d08b902de1b98375074a224417a85f10bae12246ac87dd0b5a1f5441488870c7e18dc35e87c1059e1d9c03b83f702fa153c10c80b7006e0c3c11b45f1994a17c427486ca931b00242d18375074a0e6c52383550d3e1e3c4908bdd1aee247c4538bdb0ad6282c4c582f5131a2b7c0ed83151a8a175c3ee805f0fee) (ReplayFast.packedGroup 6 0xf47184cc7887239020e0c283038132ce2988f20893f071c24f4be3817a38ca295c4b90a5612f2502c03f0036006400e88be93eb00fc00d8019003a23c24f4c03f17c5019600d8d9a807f28146598065198e27a401f866f13e93c661fc8c5299230cec6484e89873633626c1c2f9019d32c606183148063007c0184ca3804204f2649c3a71d11032e065833f062532163098bfc98fb0e9c3ca4c5983ea2e161b28320941b0fbc5bb403f807e28324f6c1c703f527961e587a093bb1f4c01b823893ab2e1425a49d184e61b5a051c0e1064d028649b8794813f007c074409d8832107c15382d88107008c23d408185e60cca03fc6350366194201fca05007e324a031c7530f4e0ac44fe403f80c6247c59a892117ba020c040807f18fa377c502803f13ca165c03289ed190a2774179809d06d627540ed8d8306290276050809f013a045408b80eb1e32328c1984063940a168c4e880630b2e1e3c64289ec80c731f4502803f13ca190c031867b0d3227541b580a318b131f6502803f13ca31f44f6809f013a168c6584f2597b6193a5ecc33317b208da78fc02100613c7664f87a69c4f17943c94c1997ba0c62504c289051e107a500c28705b1028e05181fe93fb18bc33949f98dd618c462386510736073419049e18bb2307a030c35b1c4d00fe4ee806113aa00fc4c789f893b31be43ec498f87de18bc341820d19ba19ca01fc9dd00c227541a1803f128a1f2c7138a04807f00fc4fc40518e161e8201fc07f0102020c4ee8f2300a22534399806113aa0d0c1f78413081e1cf43a3820d140227f438586d50dae281426d8f1f007e247c59a8b7718a627645e089e0929b104c3da406180c22812051c0a1013a09440e2824e8127094412781c503fd01864ee8f1d1402306439983471e3e247c5ce892117b60fbc209898f0126253403289f90c5e19fc3a887530e8e27f405186ad13d201845048c511a42304c3f2893d07660ed43ec406180fe020404189dd1e46014438586d50dae136c01f85cb0c16304a01fc07f00c200fc00f8273027900fe0408063007e04ec13a4f238c1e304a790c44b0925028e05180a10f061c2c3da4c1993ba28141a38c19128a1f2c78fc78f0cfe27e260ccc1913b93c763b284130f6d3c6e0a984189e33030418980e113b13c5e17983129e2b17bc3cb4f13868e0cd2120c6610cce090435a4f118e8a3c3e1ff87a69e1b1d4c3d34f0b928a1e92784c1cd046d3c1e1d087949e0b039c19345178a2e14943b34f03839a2de2780c4db0b8d3bfe14484169dfb04ec1cb4efb8dd6194277cc8ab0aa13bde1cd83189deb1a1c62a4ef38276173a778ccd30bca24345d78cb49ddf153c22c87671bf6193a776cd0104393bae07085849dd3194c3c383149dcf0f645954ee587960e42771c6e30d8d3b865318a8f18da2a1a76fce0506fd3b7613986dc9daf0c9419081671dad3b6e19083c9878e0f240364ed9864a0c84331866502ce142c76bc29d00d93b561cb85c50db937b61538dec9da71e4c3cb86fb07561f62768c393073205ac149806c9d9f3874452c8a5129135be2b28d6e9d9b162432f83269c871f444298e430ca5314637f8c509d97277400d8019003a236a49ec93d0c421e5a49ec93d0f9e189c20c4ec98f4e2f1c0ba82a9163d3b1e016802b0cad3b1602f89030e053b0e58a8b611685396e72d85ca9183274400d801d003223025bbc2f306760cba009c01316ed39560098e549c4b004c7124bb780262eda72cc0131cb138ee0098e3a977b004c5de4d9b8026366a4e2c013138926ee00989ba97f3004c5fc40878026021a4dbc013136d021600980848083004c020408980260222021c01300850116009804499af004c66b472b80261caa698c0131a611c8e009872287af004c1eb4b4980262d225b2c01316c92dc60098b7080db004c0364b4780262d1a595c0131655393e19e8e4e9a1b2ebc45787931a5210ec2f485e51a193aee28584769a5713f426e4cf982be04f2178c01311ae0f540428087011233e420882f10f4234ac73dc61f1c93004c02080450b25325e0b48c970c05127e148827485e339ec1ea8321002639ec46a88d70f5e0f54043803f1d760a6c191849f116e07d45db82f102c610ca67cc0131cf6235446b87af07aa00fc60183231d861e8475d8e4902ba2edc67c4ec38026021401f81691a5604fc1cb829119ae3b02695c5f51d8133e624f88b699b30d04179872999b21e3a24fc02511961cdc37086430c621ca424f88cb0e6e1e9c46d83f907de024447883c51a55127e0098691008a00bc4a289470fa2330c3278767089e127c67c4ec18b2e23fa75dc8db0026235c46a86e10e221c6401f8b2b0e16009475d88f1116e0d1c76083ef17422c52760c70b004a3b0446a4ebd8a9e321a75dc8d511ae22dc3488ebb11b622dc3488921123e2f6c5ce8ebd01222c9c760c73d117d3af61ee8ebd06ca07ec193815d1d7f10945e04ebd916e300c0e68b79117d3aee3c78597067230dc47f4d2b8026021c69587bb0f4d3ae60dd82169d6f18bc75c89151b5e3aea48acb79122a3ada75dcd55163e08d41448b409b5f082c6d786729d73076475bc1d316753ad60ea82f706293ace1d681dd06313ac630c87a89d5f0ee406483189d5b092c0124eab88661e043d84ea98e8e1e9a319c4510c66194a753c7330dad)) (q (ReplayFast.packedGroup 6 0x194c817d0190f4d12962528aeca0332b5c3a38ad4a01f186c80c900ea05b0efc3da502b95da40a66608ae4a04b409457e50278b2e2aea812cafb148e2b7c4ce8e3314c1408e1068cc0a0432b744e38a0715ce291453b8a5f082b0bcc20a501f95ee2b8c6608aeaa03b326c56b863715a9403611081ca9fe70234806865d203a396c2388473071e0e2c09981cb00da3fcc14f82e90d69407630d900d2033197404780230b8e172c265838f08ea072c3558220a01b396c1c7838b201a132c099901900d9406e5758a4115b22bcc52d86311c654066047808d0d62103c0f2901785d20a7a80ac7a920272fdc32750118f420f143db500f90b2403630d85c6a0170c84193836901cd402657a8afd15f22bbc7018adca00f2ae45628abd157e380c56050059c1628da801ca6714e629c46698a6ea0030bcc59c4fff964a1e4c2f28a929ffb0f3c0364ffb8266172c30e8019101600642cb88ff0b0a037c2d188c09d5b3ab445b4ff980da3fde26989b69ec30f247b04ff5832606341cc4ff38586103a7f8c67f13fa2e6c3c74fef87ea0fdc58f4fed83ea0d941944feb84161d2e3a586729f93006c7e44fe99cb623ac2e74fe78eb21d6c71244b788c212dc27d844c9fcb01b41e88fb49fc704e42e54fe189fe3b727efc50907a13f7658880e10b0a142466b8e551fb707c41944fd981ea38927ebcb1114d1341608f8d049aa30d6c6a84fd59242249c5d78cc31a521bf41674fd3874e31f443583809fa30e9c68c4fcf85c6091a7e6c4db0da93f2e5a289209f93006400e88d49f8f208c3ee4ced85aa33b27e2c69f14793f0e23985809f832aa45598c4715593efe5d78b529f7b07bc1924fbb83ee3b5c3334fb9891e164a7dbc75b05ca1e0a5f2cbe50c593a1e3a78e869f6b03741914fb38796279419180dd0e453ec63c08779053d0f461e983d100d93a362e585c70266134c03649bf8762220449b89451d1a10645928c3505123b240a989be97c3105c5f083109a5f0f346974faf9f5e285c1a38a129f5f0d741a68a648ccb07a43324cc18e8e33044d44def9bde0dfa7d6c1e706410dde4a2894311221e2c1bb86c887c30f9c1f04fab84de006a5dfc637177d3ea61cb818f027d3e9e1e183c100d93e963d08fa3879e3e861e6806c9f3f13044214c8b8642322c1934b698c62311c3758b6898671e9c5e38c329dff0a3c77f4f9d90ce338a7cdc13f00da063c1e68f9984ce0e427cbc339064a32227cac7590eb600627c9c6d50dba0b043ac882c9f2303542c24ee79dce28ec3468ad49dcf19fc34c8a3c807f00fc7734ed1807e3b4276bc03f1dad3b6e01f8eda9db300fc76c4e55807e39525dbc03f176d396601f8e589c7700fc71d4bbd807e2ef24e2c03f138926ee01f89ba97f300fc5fc49b7807e26da00dc03f0035006601f8018803b00fc00e4cd7807e335a395c03f0e5534c601f8d308e4700fc39143d7807e0f5a5a4c03f16912d9601f8b6496e300fc5b8404d807e0132024c03f009101b601f806c968f00fc5a34b2b807e2caa7c7c28f19753e362b0856316452ce6346820d16721e3a7c5c67f03ba2de414783109f1318bc33f864e9f0f1c2c36d4f85807e17dc2f9806c9f070d4c58b4bbf977e2c5a7c0c7dd02361fa277dc6311df507fe14c81fe901700fc00e880a9bd700fc0fa8e470cca142c76b43e1868e37ac3c743c9807e0f22009c03f1cae0c94009829902d60f8214ec29d05360ca27bfc0dd1efb0d9c1914f7b807e2cac36b482d807e00744164d33807e395438d8ce897bf065c6994415867a0834341862f03b6194c46e88e516fa2cd441b8ba713fa19d419783331b5e08d418883150a4605f4143841502aa1f945ef4f798f563dde63989fc9eeb17cc2e74c5f8d22317a7b9c6dd0daa0b0413a4f71807e006c00c801d01213dbe3fa87fc9edb00fc238866f0cc219944a8850d053601b27b5c20d0d1e19d27b4c531089613727b3c02309ae09da799c18d1e653d8e0cb8f629ecb18c462386eb183e1d3c3288c5102b20a2c5a08615163d3d8e0c785ca9ec304cc1cb4f5f8b4628427aec74714b13bbe3568eee9eb715bc3294f59907e29727abc34d14913d562a387669bd724ac3e7891f166a24844338baf07420bec41a8f071ad2314c1c0837f09ee053437287d91d3a06ec6f54f53840627f22acc5290ab13d464a18b269e9f0fe417d8336993b32743c94f4d816e292a7a5c24b14b502ce05981269e93094c3644f47997a30547834f45915e250c3d64f43993a307a7a0cc1510393cfe3a3898e9e7b2e7444287a90f4a16d415a851f18653cee52582fb1491313619d8c4c9e7339743c94f379506076c5184f3580ce1822799c0bd0279389601f80191c492e263178b889e6303cc07481169e5f3cb42e885c702c214143044f2d8a5213ec0724f2b90b217442e381610a121822794c03f0036007400c88d89e4f12e425d850308f53c8602582509ddf012c1274ee3858a019601f80649c9f1bd47274da1860e399a65bc6891b4100261838008930b1adc4c2475f8dde32da3aec03f02ba01b2302c75d011e1d7a300c60100d21812733c225016d39063498eee926b1a3449a4c438056310a6aac03b1aa938ce1aa8e669027025c4094d6392ee358a718c6311dc5329e1a78ca6936714ec4d94b758d462dd262bc63718ad37963418de49b37) (q (ReplayFast.packedGroup 6 0x1b72875d0e1161e14c47808b4f1c9143a61a3878ea0af4384587853110b2415c77985c721d21b5429d801d11fe02242cb880aa1d30b1c58c8086a19f006486750e7a0ca1042872c9430f4d438e0cb8410a0db43448368474a1c3437c7b18410a14342842e550dfa0ca2c3a848cadb15f62be48488ae4a0b7437c4a287a920b5437e3e887cb0ca61e3c86eca6d069a287a82dcadf216a416c329494f90b2253a836c06b1ee5396e16386d4961f14c45878e5b20da11ac2388fe90276231c867c59f11ad431e85190c198e63aa2836c531161e197472d906d218242c430d801d00323b0676088d6a1632d3c85b85c6a0db023c15f82bb11d63bcc2e78087071604cc23490c69fa300642998ef29cb7102c72d8b0f219e11cc238846b0816430432e853107ca19ec836841105860aec0438c8f2162182c801906b21b61ea44a18baf1f221e3c19c8585048e03540244f9195162bb457c8af31fa229724b4cf9112d1436e57d90b50f1d42c6587865d0816433c239853108d643042088087011e23ac15d82bf0b9204c486d806ca0db2c3c867847308d6102c860865d0a620f9433d86a90822021c858860b20da323e1e88c8ea1634304208808f2161436e211829ea1b32bbc53b8ae718da291286bc2f51fa5433e8608411011e23ac2058b0f0cba0f942e385cf0c16422421090d71de1400e490891f175e2e743d48f59951e433c57e4ef18cf641b43558f5921aa1ea44a289470f96330c8018ac115da3bc457c5003a11e1e3c1a09002a1af182c33d86a920db41b405b8ca1149543566ad8afa9dc32a147708a30a1a7156c29e4dbd9b7a2982868c4fd089211d2867caf115ee3f4453050cd87a20c9a865cc990f1d43265458a5d05ea0e02863c29f00d93bc65588ae51de22bca862cc7318ad430e57886e515ed430604688eb20ad42fe17a839d070142f605b8a8e971b2e344af50bb95363aa454c5037958a28ac2ce8afa961f14c41f2844f0cf63d8c81b8fe902760e2c3d090b70b8e2c3c20390158c16186c80a4b0fa06e2c3c7f450b98e8e1eb280acfc9003a3ca44659015116d42de4758449011138161c08e0510213cde79b8a4a9ebb3d7452b50b594f20d0453050158c621bac80a50b38b3e2aa21acc359103942c647590a10b9142be57790ad8e8e2b9a855c369064540de81b8fe9031e42868448584a06f216481b90a10f420e2c2e750a98c360072853c1fd053d42964a187a8a14314c4850885920ae0f9422790a7089e19ec852860b0c36007400c880b1d9611e481886ad069620b2853c5c70c16186c7e4801d0032202c46588b71c060092852c8590b8d428e1068b3ea14340dc42c84070b9e2c3e1c587a10f692c165828a7506762a7a582cb05161d427e562909d8b2e2bea818d05b21161ea44a287cb0f1e40c281bd03710b2415c208494f8b9e007400c894f08f5426e05b8a7ea06f40dc72d840aa13333e43d0508595be2bc457b8b4315f540de42c85cf0b8e40dc30583e5089e19ec8429006a12f2bec83e8a60a11302ec82950858b2e417281bc08b21120f94227867b0d5a407482e87b50846421481280b7206e292a84ac0bd17c6414c08b509392b21e52848c24b15e5423e2cb8ac2a11b2ab42cd8abca117262457e508988f211f4010894ea10f12b4281847ca10b40741f2844f0cf6109419081cd20e2418483750558b2e2ae2298c5311ec6006c8329054a1072a5c1d88a54a10307ac14f5055a0aa3fa41c587a10a623d8c00d84070f6941fe5e19072a0ab14c47b1801b20ca415283ecadf15e22bdc53c83411d8541ee2d18a2a86b335241ac50558116415400f858520a63fa283bc95920ee2b7283ad00f12d94156298802320aa41d432e907b003604e40cb85c911d6134c13984750dae1a9c3b0507b858641e613681caa0eb4154298802308f6216423c806b20ea171a83bcaef0dc62bd283ac1970036101c13689e90f6a27940e582010d5a1eda839cfaf0f1d40ce57e8adf20664162838cadf15e22bec3189060a0df28ec56a8ad714da418e7548c7318d941665238061154541562989059094e418c32e905511d6419400d819720ca006c833c1930b25419616382bf0dad415682a9067032e4192836d0690f5225143e5906b931a413a834ca4715f629841aa8a4715d22bec59c8a7897ff219c5ff50678b9204b4832c01b13d20afc0e55063804611ec42c806920a94186305865311ba2e7482fc7a90d79417681a8afaa0b723744718b9d124e1ea43c78afaa0b3008c23a806909fa415682a9057832e063c2e45055803e04f42e7503780122a345188a83206e2a1a829c15d0279414605b8a8ca09f02dc545504d83ce072a825c2f517fd4126089811502c603a2823c6370ce5411655e86371575410e39a90418c6e24d2298c531207f023c0468410a07b0f5c3d0500d95f23fce2d18a289cb7108c3d04531811e3fcc72d838f0a621974354900ca077407481cc653130a29640ed8a3e8a63186c298503195da2b6c4c28af8a01f0d9c72b45319fe6403c72d838b071e008c33d85c7099614c426c84770d5a40c281bc6eb1c6540c63d0844f206140d65768adb15ca2be47548bf7130940ce5b08988a0634074047808d003e0f942c9858501ee088407081cb204a07348188aed15b62b943298bf71d5140c680e8c890f1e248448f8bdb173a) (ReplayFast.packedGroup 6 0x2baa205c40b0a621b642248ed51ff626cc32e901516920f3415d801d20d21edc213829f071e186c2e850698db2102c76a8ffb13661974298901516920f3415d801d0892186c83442bb857e0aec14f50698ba20e3c1c58fb0a02b26cc298850908161b642248ed51ff611ac30481330ba21ed420390a897c717440b086089367102c36c8ed513662f8c23186ae9dab112436e906516320e3c2e881971da92f8e84389b30db2111c224840b1ff618143db8407003a186c29e49b38db21124205853113663e1483b86d91366118c2988f850afe111c22480230042102c284844f0cf63fec35982eb20d23e141e0840707ca17d482e901d17c640542e8838f053e07346ad90f1128a1e9c80c8f5d0ca6238c493878f068243ce2cf8a66a1e31f443e5865321db1e3c875ca6d06822952834c53121d626ce36c8449081614c44d98b4920d241de13586dca0d326cc20585311692142423e86ad0db2111c22787af079a19ec83b83e5057e0aec14f81cd20d241c656d8afb15da290c5728f3f94ea3cfc54f5069a03a1af4837865320e223724d9c9b31e5540be29e801c93671b64298850908fa12c42278197205e419458c875900391b662988509136617d436c87b120c71aa435684768db326cc36c906308e21ad27fdc1971ff5418e35886d98a6226cc2fa8f8504f615fc20585090ba60f9433d86d90cba415c87683c105da0a7c135903b20d22bb45218ae520c629d2834cc89131a2484493891f175e2d645ce90d90f4e1ea45e387930f2e3d741dc90010c2a41a2800cae1147e400453850699d521bc43a78d62a07729e453082f320d11b6629889b30bea3e142bf840b0a120f94227867b1c1a43b4203840907820bb45f18371204240ec13586d9214d40ee80e905d204a2634837892117b640ea5f1cf850782415c8078291072e17045f18592a1db14c487589b2a1c71b7436b84d90e661e9c7e45077881e064c0cb8592936714c4205867b0aba00d432e84a70d561a9c4d94b57a0ca09ac36b86dd09b21d82210c42115f126ce4d9907720ca400c87184d916ae1b72871d0650b26431e0c98e24a0ef0f94833898d123e41c65ce859721d9419e57d8aed14862b9457990c714e93a8e53886e514e526ce2848edb084710943db442195da290c5728af3153e297437287351d45102e298840b20ca108c01184211366065c00e4423881641948718422a00716fc36a853b0ec1108e205842320ca14c480184710afe17d420881930312419c35487b0a0cf013c087896ca00700d4253906708213d8e5458cad14b93bc61a58b388843008426d8f628817108c2059071032e14c432e861b003a0afc15d842116921e7c14f4e21958233ae2ca8ab0884341c4211840b08d6119430583e5084238843548ef0884314c4211840b08d61424304816b02d2197419484250f69102e29890770bea3e142bf842308e241c40cb860b0cba14242e983e50cf6108435a840b08223fb417482bf19d6400c14f90db07361ea44a18baf0f2e43be2cf8ab288430f9435487b50842388283bd071032e14c4211865d0a1200d435586a720ee2d24205841107ae109c15f829ea0ef182c1f2867b20ee400c8355077a1c21822838c53120e241da876cabd158a3aa455d50e182d205ac1935077884614c483b85f708e240fc24990e09c4302dc5438a85151628c45478a4b14fa1d1c1aa87a7173e3882875c5f50f6933ae5768af915622b945798f9119d6334a7f6c3d11fd941de2988035094e41dc2fd90e0a0ef142430481610b26064c2e88411011e23aa82dc1cb010d3b5629d801c8db309a436c801a98930e9c1d08a4c979f2a3453b8ae715f22f3c5224b0f90ba1f2c3c78a8b14862b946248a748847108c2988b0f032e16fc72d8410961f108c29885091c1a164c0c990e6884743ac3058531161e17d42e983e5089e19ec211907720121e4c49b89310fa22e743d4908a884743ac2988b0f0bea182c2bf85090ba60f94227867b0f6a40c419c84230d5a43b476a44238cf6113c1f28531161e17d4875860b0a12065c30d90310672417480e87b51f0a15fc23b86b3003a0afc21184291f6207340f88243022e416a876c3d106453b5605b8a8715062a343758ed4a1d714c458785091c1a17dc870d0df0b2623ac0c9808f0821437e2c98f330ba141c601084491ec53fee046818f11d61742587c5310a12113c42c855d00422c3c7fd85d1032e10445a4867b20c2182c803901d05760afc1f2840b07ae0a7c0e690710f5225143e886530b2e2b6a830c7af08153fee298850908fa12c42278ffb205f182c1f2867b205e2b745778afd15f2402431886ad15ce2914660903104524182817c60b0ba60f9433d860902d2059476a905d2062256419c86ad022e2fb27fdc53110b215740108f63961e174276ad01d0f2624dc49887d1173a422c327902e961f05840c7813c8a6314c458790e11ff619748328ed508d63d8c23890df1fa2022486750dfa0ca2d3c74685cb011209ac1c586d7053e1ddc3b043899b620f341e7838900da13f436e4ed5961e3fec83290e10a6243ac0cb90df08de119476a50dfa1d6065c8708b0f20ca3f4429890d10daa14ec00e90cfa19e231a82bc3c9064d3fee82b8f6321c243ac86f8b0f0a6243b423684631dab3f44044840f1ff601b413583c11da943b64f885cf071e))))) (q (q (q (ReplayFast.packedGroup 6 0x333a416c7971892292c61a8a7a85270a4c009882d0f4245441cd8b9b15162bb45728afb0e8e38842398fe91caa0f5c08c8a5d153e0bd48a94b9b8526004c41687a10cf63b542398e5507ae1edc3548b9aa2a70fac6bf8cbc9dab454468b453b923e24ac5ce87cf19c228c45448a7b14c60fbc6a84293802620b43d0915105261aa429d84731da90a4e3d091510cba1ad43ba89710dae434414989c502ce0c3a8a8c46f0d4e3b52416c0130cf620b43d886a70d52454486a9153229d455686c8c732205454e8a58b9b816e2e6c4c6515180261ec435486a7105a19ec84f8d17229f2a2c5768a4315ca29d43a3914d98da31cc5934d178b2e345a88dca87147e446c538514b9dd625b28a4c5310e8e409a87ac7a921ea1d1c7ca51479a3229ca6a1c6e50ed12e161e88b84933326646a18a8687c3282c4c58a8f15ee0f8457e5067951637f4833514595ee2bec5788ae9148e410c53c5143958a166c55a5141884e332289eca890012296a05ec0bd00812e6e5cd8ee09b6b36d45474f95950a0fac54c4f719e521e926a1cc65151120b600987b10d5244f423991411d4a350c3ad8f951d96006c5028f711f9220b488d88d6a283004c89e84730f621dd409b861d0b95433e00c90cea27f1dd409b513d80261ec435390d112e144de0049136a2770fbc49e5139874e44de5938a489d4b1364752513584ca44ce170829ea2370bec1a5911aa1f729841a98aa29b5336a454e4dd599422a3c57b8afd14c229e487d8dd501522d7a836c34116bd14ee868847520da1b5436e82c100d2007c29d808d0ec10f8655183e114f1416e36b8ee320b61d82898c37f225f05e409442898eda0a243b35129870a0e04156825e9bab35a43ca8797070a0dfc27b83f70f8a3752893c36d021909d60338131010e09d248bca8b14862b945798a9f122e29d280acfc703bd24b617d8a74802744a480a8013125a023416688eb212f134c7fd4ed587ae1eda5afcb5f0f1d24b676a9129202a004c357892d08da3fee81e87b69f5702e4020492da02a216489385c686df0dbc4964ed5a252405476a80130816113c33d90f108f62164034806b0b9e04f400f82790c0a046480e860b0c363fec3d087b7073610b41ea82c9212e080c21385cd0f4a25144a18c7110ce19cc6718a848b9b29b45388a751c0629ca29dc13d1f5614ec2e642c18daa0b0436e512d86820d5c509512b95062c9c536512980261ec2794ce070e7a29cc4bc8a889c0f381c5424ead80323ca4502801b1d5a3f22893c55d08f62164034806b0b9e264400f8f72a24b07940e55123821e044c1b581aea243022c3b0510f83e20c8279dca6d049629ca369c24b1539004e36990150026418c35684fd08f241ac187401380261acc36990150f5e1e843ba910f08da0c3c72a816707be0a4c7bd494f94f60fbc531477799c2269458789448da7113c33d87b50da6142483190fd00261dd4284855d1f0a15fc36b829121991b4e3da8013089e19ec4a782cd09a621648318f3b0eee1b4c87e858501c6036c1e8806d2102021279dc013129e0b34269906310b2113c33d858521fa038c06d8f3aa1fb02dc5458a8314623cdc5258a8506aa43f24a7c94f20c61ab427e8479223f41ac2c2511d9af60dfa87dca8f15fa2984850c3a70709253e009867b21f61ccc3ad8f950eb2006c7e4887b11ae253c850860b19920d2c76550fb80261acc887846d1a871b5c2c2906b09b2446487d826500323f245028f7110f6235c05b8eeb11b62fb46a1511b87f22ce288ccfab0dad443e42c86d4a20f09a436e4137825a04dc79dcf3b00d943f63c78b6196c22e3a87dc06d04ea0364043506b8b8e42b42e74f3b9b460212650cca11e7526ce1fc8a688027004c80a8ed520d643c423d806b10b2173c0348991003e09e4356840b043e064430d8ffb0eea26ca878cfe9061e42b60c89088a0d7004c80a8ed513e211dc23c85cf00d2264405d830e9dab171c76a8858a06340c419c8329193140c6818878f21ea43ec490891f17b62e744c290ad0f492fde5458adb15da2be453a86eb12f22fdc4be4969a0621e3c87f892117b643f2009d1070c16113c33d896909621ab480e9117223611b488c90f1221e41ac3c78eeb01c20ce40095119a20a174c88c511b889e182c88b901d0aba11ec42c911900d2173c878910f13223ccc3c780bb0672044a4b4c44f0cf627c423b847921aa01a42848f75132225a4878511995f6409477586bca22f445c83d8afaa22f43c4887911597da1e3a889ca2722231664560510f9242247c5ed8b9d220643f43d4510d816e442e54591098b3e29f287fca8d07f229da87ed0fd07f243fa883d0f90d5a43e4227867b1e563b542e9910521e219ec22785d3220a15fc23684a70b2603ac883833917da004c64451078f1e2484493891f17b62d6459a8ee121b234f487e510595be2bc457e908b1636307a881ca8d15ce2bbc53b91018e8e2c9a87fd0ff150543f687e8a6ca1ff261454350fd94e22f444be50fb95060fac54b50f993e211dc28485c6a1ef2a341f58aa0a0bb2a2c54f83eb20b943d654383eb153543c65458a7507f24172834c1db14bd40562fa855c9ff7006409e4bcf951a2be45228a7715420d2c1f38bce9dab171c850808d11d526ce3c082c88db32bb4298c5971579109e213873d0e6e2b82213cae30e8e) (ReplayFast.packedGroup 6 0x2d3c14c905a8403080401a806500263a3413585cb0272171c26c840b089e19ec1c88b4f07820a644788bf91382006a478c8d7118622dc45f887b2196076c5b0420180ca004c32e82010d52171c26c85cb02723a341358b4f20b5080600980651d1a09ac205839100ca004c2e384d90b9604e4746826b0dae3b8c32e8035169e19ec1e08f7511e2235c865891f173a021c46a90e307de236a032cbc322c2004c20590211b02173c166820100ca1e841c687750f0240ac1f1c21b059101961008013204236042e7813300ca00d433d86b30f42182c227839b079a0f14036846d213e0f8c52e8aed14862b6c7218ae487c7432c4908bdb203a45ac8b38f5d0ca6076c51e8747147d080600990211b020b348b0840b20662f0c100906300d600d400990211b02173c09982cd22c2102c1c683e305de186c00d821b0eea0b22215cadf15e245a457e420180ca00d400990211b020b348b0840b0cf61acc25882010722340448c915884034074812860b089e0e6c100916720122bb48b48af8840336042e7838d0736407481281330c16007c1e0820100da11b407481cb040610ac8149068a043004c8b0840b1c52099c1c883cd22914026865892117b640748b39039153a194a7ccc479204245a48344bc38026102c03291611786360433d82cd2022182c22790091f32424c1cd9033872209b4815c61b00353e6649b89310fa22e744c48f97884e1e925e1d0331c5110865768af922d22b6a032c013006a19ec32e9161003e019435486a7009e10843d787a1079a0f3c4e28e290316434407485cf071a072c101860b06da045c81b902b131a249c5e18b591d5a26a47cc8abc884319748b080650d521a9c0098035081619ec2108d810b9e0b347cb8267072245261e087b49f2f04cc4e2860b0c36410c1018d011f2e2bb48148afa9f2f248c099804f07c610ae3058f970b2210bc215811522da4524664516d958a167451544218b8e38a44758f75011e0882032c01322c200d420590110cba10843d98e291b020b3403291598c36410a032c21b0c360192714c5c70b9613f4676c13300d91ece33d82671eea0e44101839b078233b458387b30f1e407c493891f16b22e747048e2899db456453a47b3960e1e3c4908927123e1f2c5d78b59173a1ecc21387a71d5a411c428ca7107de2a6a3d9ca0b1316272c5748a6115e22bf44289046884319ec35a846f0f66182c6c085cf026601b4133839107360f046768427084245ae64c8cc88f67172c099806d04ce1ecc1c8515995da2bcc8ac8af8a2c3004c01a867b2162182c6c08ef311ae230c45f88cb216e23543a38cc8a16f0d0446d506f86aa3322834caed15ae296451f8a7103b6336267ecc650e6e33f2819c26707220f343d9c3c10f653e662ce8a229eeb099c0e54f0b9c1628ba782ca0b13962b7c5238a61082a29e2721c1db1b921d1c7218f0a847b08f41644a9da0d22912428ca9d15ee21445514a9d8e6e1e8c4df8a9c9d5b2a641f78a6e9cf32aac5488c3b14cd236644886c890a30ec468c41ad84e60e6201ac013081600d40d685090afe3e142aec3c910a2415a23cca6d152e0fbc837431b877e403a0d6c013006a102c4f28eeb0b0a038c06d84790aba13f47ba81ad08da1acc18d902d18021ed22aec3c900da0e441338e7911ad11e6238896c86370c6c357846d20060f247cc806c863719ec32e847108e63b6c1e4806d06720e44135826711ae231c46c88bf004a232c2a787350dca3932083c1e7003609b410d82e507220c6c12340358026102c23c85090aba00d41e4865d094e0e4c193832121c204ec2e080e7020e164a23ccf050026279423c840b216e3bcc227867b1d5a1ab47608edd0b8e0b34305861b003609b41c8839b077e40cc8b386d922c245a64c28b1b188d458657c8a4515ce2a843a39160a2cf2b6c51d8a9720324582756cf050026279420590b71de61ac480181e70b8e0b3430d8eaca2cb2bb454d8061147d458e0318842a06b2a7c81a907987de29d2819d03315f53ab6821821b1d5933b657e8ae915ee291c5518af121861cd46765043a0f2006a782c65d0026102c85b8ef313ca410c353847500d23c143da516186b63322782c3bf1c6a3c12821c01313ca102c85b8ef320861ad447387b2a2bf3b74044915d8daa0b043b0515b9586166c55951599a3224dc63887cb167e2b948748a98a0871974355846f0792415c1c883930eba09ac13388d710f6232c45f80252086236a85bc4fd10b20f2432e83910726415c09d875d04d6099c85b5003810e02240428eac905b29b41fc906e852741ac7f488eb0173023484440138cf6004c32e8293105a17d401a84a70d561a9c05c904f15e62bec572873d14862a2c5a483db0f6e29d4833820d07f20bec5939135128a400c42e8337219b03ac2c940b98bea02e484dc597213502e62fd8b490bea14241ed87b7219a0c8419c836701ce02e42c9861b0c3a16fc00c82c10c16450435e51578b3e231a416c2930a12174c009865d0cf61ec435386a9006a15fc4168a8b15ca290c57c80b7219a2a7c41a893722a721748a8cb9b14e93d067a08834905b20b48668bcf816e4422416c5d3179e02dc6678a8d12422ebc4164bcf8ba60c9c192839b06721e3c4908baf0f2e2f3a76ac835182a32f2667cb070f1d31266568a6114ae1cf489b4b9b841a)) (q (ReplayFast.packedGroup 6 0x194284847b032a11d42e8813916920f348438e0d08162f0a13cc9c314062b94521827915b52f0e3ba8eab072111d601a8013032a3caa0adca9f07622972009c06502b6004c22484750bf6065422390de8ab726946da44ad950e2a3c5428a7b1876298a253c04f224d11d60ad8013089200d40ca80650a122f8a0adcccf0cba00d40ca80650a12102c6ff8b490bf60f343db815b08ea129c2568cf90c0a2f0c62e86ab08ca19747248eed1ee911d686884750ab641dc22386050ba214f409c801c9bff0194284840b1bfe01b40998ed097872f0c29e4dff806a01942848f34999f197401a819500ca142435390d108ea111c2e88161027201b466783cd0efe1dd47558fb0999f00d403285090d4e43440ca8be297ef31b453a47b3946e0834534403580ca17d47c281950a12102c66780351c1a1abc35884ad08c6004c5fb86051ca204ec2e181390b26400c29e8e2504ce086c8924035999e01942fa8f85032a102c32e846b002600d467c87b31ca204ec7244cf9978641da667c0650bea3e142bf85f7032a14242e9840b089e19ec67c8e0d1bfe112423185d121be41dc35981391e7e333c0f89056999f441481a8ccf123e2e747cc859f1cf13e662cf8aac9e7f3e9c1c8877f0eea3aae131902e9bff0654032850919f217d47c285d30816113c33d8013006a418c1b88ed10276170c724907704ce44141c8839b1f4e3e6267cc0650bea3e140ca850908161974235801319f2174409d8e4904ce2d8c3da4cf98b863b425fbcf8504d62fda0fecfa704d6237c0fe8b6297ef3e1436e8bc38b8639425b1c2ed1f4e0a7a4c8ca4115c629cc106901e92d33e9c1ca419599f226440ca8969089e19ec5b1860b200e165c6ff8afa96c7119423ecd171c4110ae557859b157d065667c840b00ca17040ca8b49132210ac5b1876512d2142433d8bc308fa1ab43d78bf720e13a9656d8f3f148537d64c78a7497ef182c35e9021128a1f2c3c788f11bea28bc6b68a62978726444b484651c42264423289691a2d2d8e1e68b6284f3105453a41958f62019428489690c1205ac0b2816900ce33e44c880230b82182c2e9840b089e19ec13c847d220a1ab40fd8ed11d56065213cccf9132210ac032850912d218240b5816502d2019c01185c10c16102c33d865d08ca1aa45e1827920112f0e3058395056e1ed4219833917862bb457d8a7515ca408c5214bc38c161af48468cc90e8e2aac2cd8aba92d32f0c03285f51f0a15fc4c8846308d633e430585090ba6113c752867b21aa2fdc4b483391f8140a65d1834b21e53f0635981f106520e6c1e8902112862ebc2cf8fc09d4b182c227867b21aa2fdc4b490eb221243bc7528f5d1e862962752c3a7068245a4538442194ba2be454583a708412f0e20580650b823e1428485f5132210ac1318bc3072933e64c880650b7e0b04215499180ca1704284840b1da2004a215c61b0c3a0072166c5e514d1056e7d38ea500d9019603284490b8e019422480210856056c2e782cd2131056e0ad87b0832b40c482e415b889e102c032842b08920b340ca85cf004233e44c8815b20521ed4755c60b0cf63aac81586ad21fa0d9c88b502b8cf61acc1778433067243544b48bf6a0531ec4235865d0046008422485cf1322019c13c82cd19f241ac305867b0d52186c00e9009a012427c8148a8b15f22b0454f85e51e8140a681089450f960c9c8655021a1ea1e92804c6a905ce1dd47d0c21f059137fe5768adb15e61b8c6ff442b80ca112421589e5032a19ec7d0846108ce40241e28e210c161af45838ff9211940263d0842a9ff31e3c48f8b9d19921ea43a38eac9f43019422485cf026610ac7d087a0885710ac3d84dff95da2b6c5798dff12f93f461e08ea584c644ca215c06508920654166842b0b9d390e53a83ef153d2c3654b8c1314d910ae0998b0d1c8640b433d844f073610ac3da8fa708c2119c75286b29c8711a45e1cfa70f692c36205844f0cf62f0c58683911c862bec84588e3124e1e3c35e833908ce0c84148806c9c870e441298bc3203a113c33d8e4315f22bb45728adb130a1bac3a388dd11e61b22721c3911786390c23084670d661ed47c9c597095d390e721806c961b2f0c3c087750816113c33d8b0d0d5a186c00e823d00da119c84f8ea58f6a182c2578ceb1d4a43ac7c98a591eba297c37585e519393e4e1a0859b14cd3a963c78cc9124240645ed90af130a423211ec263047a0a7a586cbc300461acc0fe84611619390e13190a8978719742348b0d8c3601b400e82631f61270658688f1868e0d2c51942019536304c5384195859a3a94160801c80cb01940098035081619ec10088f1032a23c44e0806491e323c4205801300ca2f0c1004d0199b2236a5e1c38d09fa3e8c1c685c5073209ac03683c30f6923c6100860b00ca004c01a840b0cf6237c478906300d201ac27e8ef3059a235c4618087011242dc3c7891f173a3fe47e487330f4923c61008065002600d4205867b11e106561c684fd071a17140d6860b073209ac138806d02ce2f0c0ca8fd09787235c46188bf004a235485b8b618e7a3322478c60b11e23bcc16686d51f26235c46188d50e6641ba4e0cea50402004c205915d11e317141c9438d8b9e0e3436e4195832a02fa100c0650026102c2e385cb1d1a13f426c826b0402418c1c8826b0272) (q (ReplayFast.packedGroup 6 0x1a9c35488bf205619ec5e78667039a07dc0f78f7309a6136c036827514862ac454588d70262035c05f80eb15ca29d417d820d01e6289c023834917b109d68158bcf039e1c2433381f7117e07bc35386a90cf63dcc269806d161e09d451b859b146909d67b984d304ea0ce45f6834b06b63f9453242759ee6134c03684db039a3f5c80f8274961f038c68042759ee6134c03684db161e25143d387a90e66182c36b82751e7e172a80fc06d134a0fe41e88a6711b6035c1918367201316945094fd794fa2a14518809114c61dfc09880d7041a1e3c05f89270f9a03cc11b804714292f3e45f86a9179e413a7b5c869128a0dfc3d38ea784a63a9a5e7c8bf0d4e1aa45e74d97874e0bd41bf41e38b3629fa0e7c8bf0d4e1aa43b2867b03c62a3c5748af10c6e2ad45238afb1396262c5058a7905f60d2c1068b390f1e0fdc1fa83e71242249c48f8ddb0f9a2d6459a90471ed60ccc3a4848301623fbc03e87e90f7a212c3ff825b0fc6073c07882db1b2d078e45f86a90cf6455480488bf0d4e1aa43b2902b0c8619ec0f1437387520eac1b98d951a25384e3ae85ca98bb226c6f341e3a29e078c3c78bed16ea0d2c5d14b7594ce166c7eb477f94620d2c53141e3860e2484493891f0f962ebc4338b59173a2cd4770902318ba27dc4dc8aab15c229bc17d834b07f23a14593832f1bd23a1c102881f03c61dfc70987948eff2b8448f8b9d14de2c9c4dc89f705f6408c1a58b351d0a3a1c422874f1242219c5d783f91bd225dc49387cd07420eac16d901f0fb22dd43bf85ed1442174c7758aba98bb317488d502b8cb2004a811ca3d147e4404517501f93ee26e44bb8ae114de1bc417d8e85164e3a1c3ec50098cf622fc35490bd2003413c7fcc98d124e247c5ac8b9d1dc23fe452c8a57149231b45164ff99ff2368451e4ff9a2361d1c5938da1145d22fe45f87b09de73e9c744c5cf0da20e5a721c4270f4d2cc61e08b3099f30d046644b5791221b1a45fc77900491dfe4908927175e2d643c990d88b23390c57d41959f0a172a012c013032a0094333900309163f9c2c88b491b620f3c03684d31de6457a2c8c29916ae33e46d8448b8d521dd448c86d6809f166c5624025804a2bec0ca80130cf6199c0e6900314c2013c0f98b490f423a2453c404f804a013c8a24025809e065400986670b2200940ca80130cce400c02786b5123240445a4829903da3bf43db848b11ad00960ca80130cce013c012859183e61642012c1950026199c02786b5004a07b42c8cb492021009633390031232109c0fc82991dfa1edc2458025119622fc43d8637126a236a245c91903f20a6477e848b1fea1024203801c871732647fc88512001013e77681950026199c80187af0d5219ec0278ae515da290c54f8a5d1b9229d41b6c20d18da0bcc5ad8e68809f1aa400981950cce400c48c87af0d4e013c33d9009003e07b40e28b490f421dfc3ba8781079e01b428784cb203e0f941c585cb0c1616441b68581209241fa80fc399059204e400d50098d520654009866720061a9c0fc82990f42401e2fa8d16a00727940fb8b48a003400452c4ff583f20a6448c83909fcf136c29cc44d0daa14e48ae4f758cf623a448689210ce21d9c3c7849b06aa2ad43558a46982f305c3d34f5d88fe31c40324d019f0a1622669c48d0899250657c8cd315d9133e2e585c70266133c0364195832a1ec2461cd01118514f62e984bf0b8d05ae09d8b4f1ca20e4c2e88f8502d613fc30444939f0a1602245c48b0111065600986a90a7a3cac73584931f9218747958e6b1f9204e40ca866703ee07bc2e585d109a6136c0368ed1128223520cacf2b1cd63f2409c8f5d035a06543334f5d87ca40ea249c53d1cd63cac2498f5d0c3a202a0cac919032a07e27aec4930a7a1a9c35480130cf63d7433381ef0c3a39ac7958f749f830d9c7f24f5d8c3a3cac7358f5d04e63dd600e90ce9ebb2cf436b86dd0e6617147ae819707313d76305801b0032377c837887a892714f47358f2b0d52004c249880b02723d7433381f703de172c2e88f8509a6136c768860911ae25060c989409ebb3cac735880b0cce04e448c86dd1eba134c74689191eba01b40b583969ebb0a641cb480b8032202a249c53d0d4e004c249866703ee3a3479fcf851a2d25060b480be892714f435386a9002625047958b3d0dae124c2c98ff51fcd39ae3ad8e6a9a0f41946834f3587ca0e52795c4d90eb21b52776c6a721a93aae1db87968a7b1a9c29e90d4999f1d4c3f2453d8d4e14f40098ccf1cf32c444b64ccf8d4e1aa433d8ccf1386280c5728a4315622bb452e8a750c6e0cf4179820d18da330447488ef0c261854457886101020cbc05883ff0fd21ffc2d080f0999f1a9c354867b199e37fe2cf8aaa999f26344938b5917463e6462ec59f18da299a5f1c7e5108a0b6a5e1c1d105ee081c3f1453d8d4e388426ac6a71a2d11d626a801c881701ac79a423d9932432c48f87cb173a08f216fc393072e0afc13b423da1761e9c7ae823d1d5227dc4dc8977137e2b9a11ec9fb137a25ec4df8aee832b0a641ca406595ca315c5764035803a04e42e84013806a004c42c80650a12065423a85fb1c1a437c01a801310b20194284847b032a11d42e88b49210e383420583cd20ee04e45e186b10c0a14f400e82df04792f0e01a801310b2) (ReplayFast.packedGroup 6 0x2edc1e785fb0266078c38886e10cf609d4355842707462b945798ab115da18dc2a78767121a242c4488b9d0d921e9c1298f3487470e8c1fac9450f963cfa1d1c3a31f2d09d60e78025176e0f3c2fd813303c61c4421386e10cf609d45728aed0c6e0e5c1c9825307ca1b2475483e18fce251a13acc8904e90dd651f8a7118f22b8213ac427074633220f1c1cf20561c6c01281e304ea199c0fb81ef16923dcc6d884d31ca909d613a81cf0e3600943d786a915ca2a2c5218a9f15da0fac7548373a2a6251213ac1cf0e3600940f187af0d4e1aa4815867b048237fc88d87470eee2fb44788b7484833b8463984ac83c7073c38d80250d5240ac33d90010e36122c33341cf839e078c57e88bf151e2bec815867b07c20dcc1ba824115f6298485a90db04ea24821bac6ab156a19ec1f08afd15ee2ba457890c30e6a18dc1ba81f506ca0fdc36384bf0a2e24dc49c8c7119860fd228bcd19196a0e6c2e9906b06510fde39a88f7112231c448683f59c7a32521bacaf10c6e2bdc39a8afd218629847ac8baf1ee90dce45f81e3151e29e417d867b039e2bec1f08afd15ee2ba44e5898b141616a4523914506961adc3c78b3912420fdc1fa8baf06ea0dcc39f87e51b890dde2f785ed0fb10dce574820d06962a3c17d867b0f1e247c59a8333124e2d644908baf15ee24d4488863915ee2a3c4e5898b141637143dc80ed14560d9c1b9437595ee2a3c57e8a79148e0d2c3c78921175e35a448f8b9d10ce2f7457482fb16720fd44c58a0b14c231241d38c7d16fe36ac37d81d11b9e37520f1c1e315ca073c579873d117e2a2c57c902b0cf629d41fc8b27128a250c6388baf10ce24441ba86ab06ee07d428b86670dc23c1c54f824186ca090228bcab115162b9439e8a75164e251c661894086ef2a2c57c8af31406260c7c88a5d1ec635a435b8c7d2096365c27b86e1029a094c36b86dd0fc2136442087610542097a1bac1e314ea2b940e78af30e7a19ec45f8a8b164e251442e83f915f2419c5218009122e083452e8c5306720d245138373a056145c1bb424183ea38ec33341e3848222fc0e7902b0cf6078c24a86ab06ea0dcc3c78bed162215b4389cdc314d115b6815867b16221e3c1a58df08a2f196c3898ed686ef199c1bb81f703de13647b944ef81ba0ca21bbc66722ba07dc2698fe486e70dcc48f8b9d06ee2b9c57a8d7314ed0dde48f8b9d06ee3ca429287a309de29cc39e8a6e89df1ccc48f8b35173a24844338baf05f637a427786e11cb21c543c98145161e145c39e8745147a2aec1a585ed1d0a358a28bca411de22b8a277c2fb123e2cd449088670f963f9c33386d70daa3dac0fb81ef04a6127c269839b070e021c036811901ae02fc19180eb067234f21bbc91f173a249c5ac8cc312422ebc59387a70f4a28bc4cf895b13b629cc53783fb191a31141bb87950f261d9c28b83ab09de344a1bbca6f14e6276c4ad899f0dc21bec7f3866703ee07bc7b988db09a6029403681450fba38e43e086390ce10dd65428a891462298c3bf873d126a1e3c3c38927123e2d645ce8b3506e90dce21391550d6a0dcc3c78bed16222d544a18baf170e1e543c98d1b14e229bc53486370ada0dda68dc2fb069628f451f8a370ada376a5c3cea3069629043728a3e96ab109c59386409187145c290890f18e2315a1b9c4271242249c48f8baf1122330c5ce8f971c862c9c538899f12b6276c5398a6f1d4618dc68c851706e51ad65428a8914622a1c8208a6283c7090445f81cf205619ec35a81f5118636443338e59161e078c8ad81f51b22199c5aa878f067238ea5aac7130dc2248448f8baf173a1e4c78385d3170e3ca45aa8da8970f1e946708b558c16384c7f641e383c629f2461cd1b1186109c5aa8ae715de2acc57a910314ee321c4a28c710936315a5aac8c3084e2d545938943175e1e4c2e985811a2d2d565338b752011230e53e859b0b4a29fc5888a14848322fc0e782410cf61aac24a913d194232244c68927123e2d645ce8b3506ea00246df913686eb268c4ef8a851462298c39e8935041a3c4474287a50c7219dc2908b8684eb2f745d78c7d16fe1b845aa4241839e1ad413a88bf205619ec1208ca11e7e248448f8baf173a0dd487f83f914e629bc524873d074e31f465687a50dc2174c3058fe70cce171c2e581cd03d207cc26988c3026201b21bac91f173a1e9c6df8d3f12422ebc3e583a718fa1b847b54241917e328453181cf0cf622fc52583410f1e24845ee8a8515121cf4664860b0d6a09d4815824114fe0dd43338d910e263e140ca87298eba16221bac1cd03e60c547c28374848322fc33d8a4b06821e3c5468921175e09d412086e11c4d09060e7867b06821e3c4908bdd0d6a22fc8158fe70482199c0e681e904860c5463d809101822854079811284eb22fc0e782750cf61aac3948f3f084e248448f8baf173a440c89c8b27228e29c279fc78f1a03167c5ecca4f0682299a5e7ca51068229a2394c427151a29f45448a871496298c37283410a9e393213ac67b1ff1073e45f902b0cf61aa435381cf0e1209d45478a47156a1ca433381cd03ee07bc7b984d309b601b446a813101ae02fc0758afb15d229e417d820d069603cc5ec804714551ca657e8a8f0d521c248158a6105ea0e9c3338afb148e29841aa867b039a1ca213ac1cf0e12)))) (q (q (ReplayFast.packedGroup 6 0x21c43ec87a50f521d347438d1307e60eea182cad50cf616a43bb8921060a2b9c2b690268f8f1ebc75647778f1e0d2c537430592ee26e44fb8bdb175e224477d8985183e311c14584f302b2017c3ec88a304522dac30a8e868453147473b400d8366009480e86b3092a19ec2d48747060a00344a989d304521e94664894518e2315c3898a450f5e1dda389c7a5128622445d789450fa23d0c77d8985188e2dac279828b02b2146c6a58e768453274c4cb82290f5e28cc389877791e228ba389c7470f1e3fc44908927123e2d645ce8c571d5230ec29083f1030201f43f4882b112a085432d81bd115d08a64e98953148a08a43c78339060623a44a189a91d520cac51742299242249c48f8bdb175e2d645ce8efb130a307c6238c5700c63aa414584f302b238e2006d01d092a00341ad834b04521ad63d78a6484530d2c80e822913b61ad2114c35f0e8e1e94660894504521f4477d86531452113c588908e8d6b0d2c1ad8747203a12542d4877711d2250c62b8ea90d6a237447188f30e251dde1a58baf14ee188460f47138a421c4c1568b671b2a10f424384c71136224a389c521007a060403e87e910f22254201865b090e213421e837b0d9d1ad64d482291df64362181cbdb175e27e2006c747060e16a43c78ff119922484493891f041a2f6c5ac8b9d1722315c4ed8ea9030214844488207041a082c01d87471b361fa4181883b112a32f432d800d115d0c0e0c0852111220834105803b00fa1fa443c88950806196c18188ae801b003402e825d1b15196e290843f090d0c0e181837b1aaa10f45b3400d913620ec0064305804a28ec3a381b3203a19ec82a830506b60d7c54b8a1f201e2c44256c3d10a16004a182c78f124e2d6425641b3804a40743b2867b03661e4418289fb137a25ec56b8ae114b228fc71981db06aa1b843c7801312422f7432d8abd0d6a1ebc54d46b583b60d543c7892117b6194c22a8e3309ea249c5ac87cd1b5e24ac3e7891f173a2f7435a87510eee0fcc389477786aa1f9447e870500b23e2c17c8eb68e273bfc38288fd12021f943f08175075e106235ac1db06aa1e3c4908bdb0ca611544938b590f9a36bc1aa878f124e2d6462286710ce6247c5ce892119921e9c29081811b3635546dc8e9e860b00940d9901d0cf60c1451e8a5715aa38cc0ed83550dc21e3c009892117ba409c32dc5f50b121e840608ef6860b06cc3d781b3004a19ec182856d8bea1de41c5c0130b010c16865892716b226a448f8b9d1d520ac43a3916b18ae148401d87cd124222445ee8bdb193240742d4847917220e2c4eb8a2d149a29446cd8c6d188a0fac620883b113636e4457800d860a003426386c70d9e1bbc725438b85620604290803b0ebe0e2c4e98a33146e1f9403e83ef18821f6441580cd1d6a08521c5c75f056214846d98da11c66076c1c545179c961b3a0d9c0250cf606cc2098517138e281c5738add15de29148578a5f06aa1e3c6648ff1124e247c105820d16b22e742b68c568a2f06cc012901d0d6619ec28b8ad715c2296451f81db06aa1e3c4938b590f9a36bc4908baf1c661bfc380897b13f6104c24a87651a5217b63f087dd10961f5416d823b0b4600da2b6cea90a4206046d08c0a8a771d446b54517931a24845ed8517147a295c56a81db1df5145e4c6892716b22484644901d0e8e3324305823d095b28ec63c8a6c8717366c32986ed1076226c21b8e4b098e2d9a11ec891175e307c29e8b6a836719ec01285a92196247c5ce892716b224844488baf17b608f480e8479071626944288ead21b240e40318efb0f461bac4d48c57183e311c21b84f3051606cc5b586c90a421f1c12e448b891a011213ac597157d073e0358fba8243165c54940258242073c815827509161c44012866703c642f40f981e916923dcc269903c8917073c13a848b07aa316425644ef83ea0c82256c121039e09d43d791448917048457d848b217a1aac6ad448b82422bec0e782750f5e2bdc5748af10e6a19ec01286e1228a42d43558e4d0a9e2ad21fbc0db0b1109d63db81211dd9078e1fb84ac8243073c81581e304ea048438886670916145c54587b709de02da245d02b039e0484388866703c609d4245851783d207cc7b98b49212d122e81581cf02421c4433381e304ea1edc24584ef87aa12b60fb8b491b61122e38889190dba134c81e85f521350fde14c871103de39542698f72874707dc5a487a0851329fc65e8a92848317d42c0412183c6109c13a902b0cf609045728af31516419c5768a7507f208943558637164e2ac44a28943128e217463888671986019433989110a96120c242812107ee1b8475e412184262a2c50189c3130629741d1854f0eda0a2416b8845108e1f943dc8b4102420e9486443a385f642fc6268177015e2c8a120c1cf20560e8c12086ab07ee2edc3938b0f1a2d0fde0fa866684830e8c0f18275039e40ac33d8241176e196c39383dd161e122c21386b50f1e2e7c1fb448b867213bc5f643f7884e2c9c3894241884e122c3d0839b07aa14ec12083f7134a252c3e784ad11e21e3a256ca73145e3544532448b9692108e0fb86668747073c0f1827507461aac803902b0b021aac68b43f799c212b21d1c4270cf6263435a891f173a44da13ac1e3039e00945db87250cb604cc13a8edb08462f0213ac1cf004a) (ReplayFast.packedGroup 6 0x329c18c891b1b0507f6012867b026e28ec4f68a5506aa1e3c48f8b9d001a1ad405b8a8300261acc29d860b0f6a2d5439987a707ca07f450bcf851d1927b609b80250d6a004c5888954934b09a4840499789b6334a09bc00d0d6a04dc2fa870b071504de3bc813692a704cc779482b9f0a0cd60718584826f04dc01286b3001a1ad433d8335147a20ac05b8a57150a0d543c7891f173a21443da482b80262c442f6c5a314410cd633d80250eca1acc00686b50a7604dc00983350bda20ac05b8a3110a225143e5898c90a31ea41f2895290572c442d18a0e8eef2c3c03645ed8cf600943b286b3001a1ad429d8137002620ac4c680b70eca14ec19a8413092a249c48f87cd173a21443d483e512a63cdc525905106aa249c5ac820b0c5e22fc4908bdb17221f345d788db1bca17b469480f90fc21ddc3ee49538a7625067d389ec905719ec009833516224454317867b1242249c5ed8b59172222fc7f9891f173a1ea41f2882b1ace17b65c38d4a866b0cd44a9899713a6291451985a3141e2c448658c9922d628b449087cb0ea21d4c4df8baf11b60fcc54d85779a52210a19ac62f0ad6125419a80b7219632648b58921124e247c494892b0ea21d4c5ed8baf0f9a2d645ce88d30f9e2e4442888bf0aee293455081db1a523a0c61785ec8eef212c3ea80371ac115de3d483e517ba2f6c31786b707e62c7c3f287f5116222a42bb8a8d14be2a747198b8f196a13d417c89ed0e0a0e6c02c82d11d66246c067457797b6236c6f28576866b2c4419a80610b46285a19ac62f1242249c48f8bdb175e2d645ce8b91117e2ff43d483e512820acc46d8de5066a278c5bf8a7a866b35b46a542b3879227b209bc0250d66003435a853b0c1604dc3878f85032a1d742c241378cf60094359800d0d6a14ec09b8a3d0eee247c59a8b9d12422ebc30a861315ce25dc4dc89f700261ed419a8a85016e362458889510b02288403685d306be09ec3c986ff1ac6344c3d382b318a629ba19ac013066a14ee38684d30aae11b42f9850e826f1de400980250d66003435a867b026e14ec52289a50c2a184c4e9899712a62484493891f175e236c5ac8b9d00c62c7c03e87e910f2225469f8a311b122d044a8827b00d934fe5ce84130c5e12541b88b550e6627f43d386710806196c1968886934b274c4cb8953146626942d190cb1622283a4d2c921124e247c5d788db16b22e7454d8063134904de00986b50cf604dc4a287cb0a771e3c69f898c826f004c012800d0d6a19ec09b80610f1e0d2c1aa8a650a763d3469fcb1117d914ee00983358eea2d5209bc0130c5e009400686b50cf624844938bdb175e2d645c888bf04161ed42098d3f026e1e8c3388c7914ee379446d89db0a42060403e887916fe100a09bc62f124e2d6445f892117b62e443e68baf0f4e04dc05b905110a2292c6f28d290c2a14ea09bc7a70e66249c5ac820b0c5e22fc4908bdb1722182c58881371f0a09ec19a8d511acf168c4e743359622182c514835f066a29da6a8cbc7175e236c30a8b1f168236246a5c5a3142934fe7d38b550e661e9c1f289ec96ab3e9c3058c4916aa3a34176826b1b46429a5aacfa716a9323604b8099083904de2e58f0107ee162409b905298930f242c08b559f0a09ac64686da8d6b409c35a8025001a1acc5aa8c4920a901467d180509a3702dc5414c499be21c2c009867b189132d63178e3306b601844908bdb17ba0c446538b8f075e13d46b345158a2a19c2624cc7f0b2e312470d4c8d8b860e5a624c0611ada247c53f8b9d0f520f946244c7f8e16134c2ab85f90a1d31362ab850e989327b46978ffc988339543d04b55804a41546f889c7129a1ad4006859715862a4c5aa834b14d12e1e490891f17b62ebc46d8b9d1bca36245fe8d130f512d5633d8cc90e662d544d7896b19921d443c78921175e236c5ed8de5123e2e743d48b7f14fe0f944158a511a5214ec2008a6896ff36246894b75915215425aac0691fed2ce62f78d7690570f444158b2893db0e4c415c3910266240235ac00d105627b48138df10cf61ad459c878e8d6b0d6c1a586b4967319ec2cb8e1b0c162ce41f283eb14fe34bc2564b398c5e182c19a8a6893db409c4f68df095371c041d9879493db19ec4f689f90f1d27b641580250d6627b44fcc34b0c8127b63b2894d211e271c4908bdb1bca19ec4938b59041618bc45f87cd092a165c30986150fca1f4c42282db0b4600dc3d98238938f165c4f549a58c26185458f8b410bd60ed43cb420b84161d4c4fe494187ca43dc1e4839111be0e4c13581fb0eba0c9a48bc4f70c9d2406135806c91e324ac3e78921175e0ed478d879691b72ebc5ed86ff1d023e2245fc03d007619d2428c9d706aa36ca415c02520a912b65a48e8c83670ee478a400d804a40740d9800d15ae14c44158a3f0cf645943c7833906be288c58884ad1cad20ae4908bdb0f8e2c442d18a228f8f19ec2278c7f002515de5a085510bd6068c31643bb852227b219ac91f166a249c5ac820d0cea0cd423f90cc860b003c10384870ce9076622d86ff0c9d00360d980250cf6003451e8ad5060a0eec0ec8ae70f8e1ebc3d48a99128a1f2c03043bb8cf624843bb41d992ee26e44fb830717b62ebc77d8985183e311c0ec844f09e605641dd89450f961e3c2bb835f15762c4451043bb8f8a)) (q (ReplayFast.packedGroup 6 0xfe46158ea71b2d1cbe3098a5d15160bd450189c31306182c7b185d30bd2172c5bf872f02322ffc4a149bf94ba2be450189c31306182c50b870f05d6004c01a853d14ea0e6c1e082f3153e164458289bf10a60c4c06085868eef268c305800d0d5a009454d8f851e02171c87c84d30eed2a6e00689a30d5a1c3c0098e78946717a437f879293db3ccc659859293470034356813d1c4109e638782788e5f184c30a8d8916fe1f6466787a68a7b09ac77e81e511ad04f6012800d0d5a42cc00686ad21de215c09e8025001a1ab429e89ed1346004c285872e93db009480e860b001a1ab4035806713da004c75d8e0d0f8e27c4370802311c624e43c985d32162437a4f6c6ad134719ec73c8f3e8aef0f1c887453da03a1de44908bdb0f8e1ab433d853d12421ab433d823d12422ebc54385770e531c041d487948aef19ec48f8b9d124e2d644908baf13f626f44bd8ae1150e236c03186130c2a3624421453d923e2e744938b5912422ebc11e89fb137a25ec57088db00c614f47c2872914b230bc2bb47298b120384394453d924208f4175853d134508f65d78bdb0c161bac11e8ec70e8e1d344fb89b91eca2aaa4d1c27b123e2e744938b5912422ebc4fd89bd12f62b8452c88db00c615de30986150aed14f6035892111222ebc30583c703e2415c14f80e104a61ca43758c1f0a7a1b32394caad0b4a288a09ec779027a004c30588571f0a06542e384d30e51247661787d891573cac00d875b223104f6012800d0d5a42cc00686ad027a43ba1b9c4db089a319c4db413d8c160dcc42b80131156172c09e80bb0b1104f62e58f0100ce01ac89f813c91570dcc42b827b001a1ab433d85d3123a3cfc4908927123e2ebc5ac8b9d0f2e1e4c37f86130c2a22ac65683ab14ae275c4ab899b22c522ae4af8a4b1346277c4558a84923b004c3568e78808707c465781e5010e010a0f2c1e504d20a7a48ac4db1239010e0488085011200bc0218835048e0d944fa43738ef2009400686ad06e642ca458c4d31db90dce00686ad10ae37fc3058a1704f209ac03588b103ca368c8928b6306e522c63058a1704d600d48ab91491df922ae694916290af00343568d16806b136c7958e6b00691c0e7b0806c8d6b368c89287331ea50dce3998203160e3fc213cc3c705d609ac0f8829e801b1de4006417382e618b20ecc3c91d11056e4558702801b056c3d78025001a2b940ec8ea515d907660ad8013001a290c0128adb15ca1acc63f81d904f217d43d787a118822a7c2c48a5d02ce2eb403683cd151509e60ad87af001a00943598ae502b607645218a9f04f22a2c1b9881c84f300340ad80250d66004c63f86b514ba0dc43c88a431b922b6c0ed8a9f15822b9453a859104f208341798b7710b620ae5ee857b8af60c5235ace5518822d243ba826b1b462cf435a41d98026090456d8ac10f5e182c00989970c2a184c5218a031386125433d8a9f03b22a2c53a862f041a2e6c4c782fb10b6217c3a988af16b21fa42b08be9112a121a0ecc4ad079a09ac77e88d711be368c1cb81391d1d056e009800d1486009456d8ae515f2056c0ec8aed0cf616042e98c1f126e31c45fb445595ca2bb43a38a0313061c4c3d28c7300c90766560802515b62be4521867b1306270c5018ae515da29d4375862f18da23a45ed8baf1d3626140ec8c1f08aa17bc48a430585e629d2110cbf91f9a235a0adc00d0442009400986b302b602dc5458857060a265c46b82d1827605ac5dc83990c3a09c400c415b804a00345218adb14ba076c57c815b1b920b42182cedd11be134c7d342d1953e280c4e1898314ea16446488853137d08860068af9004a004c56d8ae514861acc1688b11144e0c14545822106b22a7c29d83d1132e16042c38f8501b60bb44d288d68443182c4cb85810b0e3e1406d8e4904d207ac6d181cb0eb60882182c53b07920acc1f283050f52252c3e7882b10ae2a7a415cb11144e351c16589970b02161c7c280db04d6420446b43058a76312441587331bea2a7a168c00d15f2009456d8ae514861acc33d8ac10f6a0b4454588b10c5e1254182875117fa2514638891a860b04dc31781fd1406260c4a9894512862ebc6c4805f0fb2225c182495392f229d248dcc7914e90c1663889c313060c146b8892d0f1522c60068ae5004a2b6c5218af915821acc31787b5026e0b44545867b03fa280c4e18983092a182c30986151bfa22c42698970916318bc458875319ba082a458cb1f0fd2225445841379bca1c0409b48b190761adc5a081451b120eac30489371262172c638886502320c1412f838285a30efc42b82b316520e4426982d1027209c4795801c90af3cac428482b8c16265c415885105662ca426982d090a3101c204880a90571d642aa848f10ad1c0e58f8551033e18b235acefd11ad0b4676e813b11ad07f637f81d9026f2c6c71340519bca2c6c54d400d804a1acc33d800d0d6a14ec09b8a3b00a21b84385870f1a622b747c2882b14aa0d543c78921175e2c9463e8a9712a62a0a028c137004a1acc00686b50a7607f42fa8c4100a2346a0fec025026e28ec56a89b513e61ad42b5800d0d6e1acc3b2867b15ba27b452a80b706aa2a0c3c78921123e24ac5d78bdd173a1f3c69481fd199221445fe87a90ea62a5c1f98b1f164a0ec461a87f5116217a438181d705a2) (q (ReplayFast.packedGroup 6 0x24343388cfb0ecd035e22a8025001a1abc35884f507aa035c2b687a1081a0d9419082430ae9160e1ea856d0f4210340258365064215d60f8806d0a0e142c28084b50b1a171a06bc45509ea009400686b106ca035c1ea832081af15b41b281e718420f543d0871716561c642ba80d720d6136c178457582663424381456d86ca0f548878b488a770d941ea804b0a761e8459580dd19fd14ee1ea8b490f3607c4174823d226a079411144f5801a1eda267c1f100d9124e5d787950612343222ac00d0f610fde5888eeb1fbe403a1e0c21b1f9d0c66019824685670d0461f426f84e6072a01acabf04962b0a006c00d08aa00d43d7800d004a2bec01a8a4715be2ba4317867b15460d6c3c7892117b61f1c120856c806b003457d83c10069013e05680ce806b003457d8035151e013c05b826f213d00d601286b3001a291c01a8adf15d218bc57d867b009e15b42678a61204a0d54719853b0f1e1b847d3892700262d64159861b0c3a0fda027c025001a291c57e8adf15d218bc57d8aa3009e41641ad893712422f6c5ee87c70d7a168c5158b1114c20ec40ed8319018230d42e98582806b124c3d7800d15f60f04006856d006a2a3c2498afb016e09be137829d9dd641ea137c00d016e3e1457d85a314562c440708367053a004a01ac00d0926009456f8ae90c5e13d401a826f204a115635690d484df2d3c1378f011f4e235438688b0806b13d40068493004a2b7c574862f15f615d45628f85006a40941e0c6ad1ab500d61e0870f04d600d422a83968aeb003484e44f5801a124c57d856d099f0c6c83d4493801a009456f8ae90c5e1ed427a8493099e2a3c1cd8afb0cf615d453090fb05ea30143c78b5f148e24840608bdb0f8e162435691428aeb00343da84f5099e395439080130b0215b6006909e8927003484f87b509ea0f347d187210026124a27ac7b509ea1de43d044f5801a133e57d85f50d79132e13381eb1f6111562e1813b220e2352137cb4f1e02235413988df072e063c0998d311155013e012800d15be2ba43178afb0cf61f2c82c878f0d5a43ec55a826f009d0fde4558fc911aa09c477e43f585e618bc0ed833d18da0b4447442bf857e0e4a1c5c8f311b90dce60c892085a32f6c5ee8575115d08f61b281f1048d0036006856d0479088641c8e4a83b32aac4768aac82d7166c4f541079c9630f2032c39d06a6105a021c65309ea1c12006c0250cf616a40328043001a2b6c22a8af8801b009400686ad2166003435690ef001a1ab46ff85a90cf600343568065008605ac08389450fa231c47cc89850932315a0a9c153013905ae4b389e7155a1d1c3d287132189041e3d287471f31010e0b581d9151619ec00686ad1562019457c8ae5004a2b6c31787631406270c4c1823d0ad61adc2d4804312a625144a187d118e22ebc43381070f8e31443948d890fc21f14420822114ba16241fb80e320d60dcc269806d1a62235c13486b48443202417a904b1b2e1e2c05a81290ad201dc007825e820f2f6c5d78c51020d010e545867b0ba63e142f985f71e821c3c1758a9f0026254c4a2894318e22ebc1b98f6303e2323c02141d98cf608f40b58ae5004a2b6c31781d9128a31c43e887c705660e2c16888d707ea08821c5c00d004a08f40b58af903b2250c5d7867b15ca2b6c317894518e21f443e382b309960e2c3ac875b1016065c7f1438b804a08f40b581d90cf62b9456d862f128a31c43e887c705660e2c46b813b177221443da44cb8ba63e143cb870f05d60e6c29e41d982d608f4032800d0d5a00943d287a90e660f94110813b1ca20762110cbf90442235c3878d3109b63e14729416b804a0034356816b21651086525881d14990fd60d68771027222aa1c5c27316de26ec36b84d900ce1b8450b8b790c3a07344f490428567136c1b981330bee173a0b5c59f02d507667c28581002627c47298d3082d708f4032800d0d5a19ec55981d905660fd45278a7d1556279c4d589670d6e2ff40b58f3e85671ab453e8aab0c5e09bc4a2897914cd09be3e887c71cf1076600686ad15662aac11e80650cf6076452782b31242247c5d788db173a30bc694826e85672f643c7426f92ce279c3ec89ab17fa1e943d487530fca100453341d984f23e140ec870d071507667c282b30e0601b41c78b0f03b2004a11ec00d0d5a215c710416b85ea0e9c490891f175e2f7443388db173a32b439487a91bce344c41d8157029a0c5c09ec1d52251041e3948b7e80cb009400686ad0cf616a409e89c314062b9456d8ab115f218bc1378aed0dd61d1c2ca8ac1020e29740b58a8b084231f422b8451126e24e44988c710fce2e7403286c70f4e148462e84c682d72bb40ca8ae50e8e18bc5588a031386260c1b8823d11d2250c03289a90f4e1484158818100fa1f94420816a832b1d7c58d8c2e82d71bac7258b690d920ee447b87d90fa23142083cae50e8e2be4375810715163d1c54f83650606250c5938a74820f2b943a38af90c1608f44a187a707ca05ac3978f85032a133c71485c70b1204e446b8b110eba012426581068e5f01ac0f88b850b2109be09e8af90c1600344d1877714ba26fc54582f50e5e3e140ca8f010b8e046426984d900da04b4098880b11ae1d6c172826f07c622ac1f286e11fa51cbe5458a5d15ca09ec387872f0c4224c443283a714ea) (ReplayFast.packedGroup 6 0xd456246d38da62a5a627c2fb19c90ae60fa89b3049b094412682b9044531261e8832103ee3f02463c019003a006c4634c2b8e6a2af260cc50701c9301617481f3083d2ffe237806c8df31be40ee8b78892700ac24947db8e9e1f6a5fbcd691da52f8e025912287131c441c44143803e050a5c3c5f5170d2f363538d3297870f4c7bf4bbf8d12428a5dcc3691fb90b3e6fc82ce976b026476441439f36050a258c67d09612eb604c8be286db0d3c1b64bab8056398a5c8c18d21292e1e8788240970b19fc031420f8c76083a105c68304152d8e0358b628abb01ac2ae4b818c6e3faa5bfc2f519252dbe2fb8d40847b0ba411e4b698c762f0a5aac2f52141156e1b8855a8453139c1144b05860e2c125a7c08f1ecd2c3e2738e76953b1124695441f86d63c8204bc0970132107a3a0c7110cc5083e3a0820f0ce52a6e0549128932f1c4433089970cc529f61f58cbd1af642fa4fec5010e5927560fb8662939b1b8c72049bf900604a241ac8351d42378a4d9c1ef1db1268e3a38ddb21c9265e86889958582127c36e4035806a2ae2073c0bb02ba039a1fac68307e9259e52a86e314b1254e6a48d6485ab0b545f0492583aa1cc248bc1191f39235e5d5892491ab0b0c11148b195b21cf456f4883811a448242bc9b314fd214680c8ade8f8f2af43a38ac48eef0cf452e47718a6a137a398c41708320a8c0b88b8089e713cc48b472f94aa18bc52b471384364132306c40b0b95160e31b89948aeb1364398456d9d9643a44fa41898312064c08a453b8e260b5a27ac36503ce0ca2265c59714fd12b6174843288ab454457241e5878e132a06bc129179a0b62012c0f30081003600681e5004a2bec22a84ad213a2b142fa80d714c21604227907c895b079457d8455095a2cac2fd8597158a350483d44b196b2330c3a089fd054a1da2256c4f508aa0034009860d03ca427a21bc713098d079601281e515b6255433d802503ca2b5456d800d0d621abc22a843715ae2b6424a84f50b0614ec52a89b513e623b47548e710c2a29b487582f307fe1e3c5df87ef124e225c5ac865b18ad10de0f2802515b625540f28025001a115456d8ad515b21cf433d8437096212b429dc9450f9643b2256c7190f4a182c256912a8963009422a81e515b612c400985970b022ae2258c5f520a910de22a8025001a1abc358853b0f6d079622a8025001a1abc06b81e5086e2b945798a270ada2bb437185750f3612c2389c8a110951ad64418ea88aeb10dc0f28a2708aa004c2ba85990b022b022bac5f5222115b621b8ae5001a2bcc0f28a2701ae115401286af0ada1b8459585fb09631664560873d0b0216142588aff0aea2ed42e5456d88aa003400984f50ada18362fa8589202240f4269906a8adb07948898437886e07942f6443788aa035c0f2856d086e14f42c2858115fe3fa221bc67b004a0034357849508aa035c0f286b50dc22cac0a28f5f0e2610dc896878e886f1cf4490892717b6330c5ac8b9116f23e246fc87670c1a241c0ee854700be10dc44b84868e2700340f282428d6b079400986b50b0214f235ac1e508aa15b62fa853d8b2e33d2149cf2d01ca14bc36a42438b4628920f2c455004a003435786b10cf6012c27a836b05262b94579873d03ca2bb429e860b04861e6c2e384bf1e5a38c447b87d118e215b229ec6e31f2e330467e894504060b2c29e42438486004c006829315e6079457686e315ca1cf401286b10d5e012c33d857511da182c2e384bf1e5a38c425a8f5d11ed090e006829315e607945768ae5004a1ac4357845509ea0dac2fc8b4907ae0ba4121453d8fa23c0c123424380261b8c025867b0486073414f82470a1f0af40e4822283cb009400686b10d5e115427a836b00961c4c012800d0d5e0a4c57286b108aa13d41b5804b01ae004c0f286b50f4107964cb8af30e7a0dac02585f50bf22d241eb82e903ca14f446b8a8b01e6044c4918bb901ca12d453a847f164e31cc4834293804a003435886af08aa13d406b829314ae1cbc570842715c619ec287879b0ee21e3c1a08a6e8ee3248448f8891173a38c463284bf189d1cbe1b5804b0a1e1c4e38b8b2b0bf61cba287c0130a1e160481346b5878a0f5c1ec84d30b9e41ac79981128a1f17d48134293804a003435886af08aa13d4149850f0e2618bc1b5804b0ee2165c35a858108da1f1c39688dd05d20a6c5be89cd048d1c4e00680250d621abc22a84f50526143c009804b0ee2160438947718bea1c4e2cb86b58e7a12bc55e8a7f0dc615d45938a688a1f009400686af08aa13d42878025001a1ac4357845509ea0dac02586b50e261c5c595872f8356045c08a80df02ba2ee407285cf0b96216474a47138d6a1e8422a46b5804a0034358845509ea17d42fc8b490bf61c6417481e500260a4c012800d0d621abc02580d70cf6265c35a878f0e07165c5e746b59242249c5ed8b59120e15b423f8f2d01ca14b42e890df02760222149c00d004a1ac4357845509ea1ad4575862f0b2e2afc2fa85850b02037c23682930f8e23745ce8ea9002601b41f28b308d6b1ad4287c3d7007e17e426980130a1e154c8ae46b586d6012c35a87a1165606ac08b80df04e91ad62fa82748d6731c44d445758cf625144a387d118e2330c3b3853f0adb19ec317873d0f8e2752121c62f0e7a2de446e8bdb16fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1234079806d03e20ba420f823d001a187a11fc23f0082012c1b5811301a603845d08a29091a0bc211fc0410b2503ce23084b9096a1ab42a98c190a0a1e82020c36b00961b64355800d07ee03cc5d08af507aa28a4020848d18420c8408181f1047e01b4219846105862dfc25a423d811e14b411184b5047a118403642c381ea03cc36c800d174204fc1b5804b11f20b8c1618247047a079c036804108c2134466948f99c4a104424783bf072e09ac139806d0082118447c4ba186d603745c3c1ab0ee52dfe843844d09f614a42704b3b95e62b9459f8aec9613423c57c4035806a165c8484af58db21ab43d84a2983ce0f5480546d981ea1b641b5804b01c203740818af51f5628a424684b895eb008c0f389b3183a006c2478f2694533eac23083d100da0ba45128223049d2896047808b05c6093c4f4843294330f447ed806c8db30dac3b9836b0d3b10bc19145f186ae0be465844cb8156055459d430f8abe2b4a15cc4cb151509065458b7f14b908b61f78ba121d10866082859283b3182c3db822d03b22bb457d8a7515e61cdc632894518e2086456082410cf616642ca861d0c36289c558880b15ca18dc5df8a4305c6012c1b58503049e11fc101867884832b0457d8af30c162bb4632894518e229d42cc85950c36289c558800d15ca2efc62b8d0d1485086657c85f504820c3c5c38fe9202205745db41d983b209d40ec822d15ea167c10c8aae83b3076411682b9086f165c58442b98c82182c21b86bd001a45042d18d1706720d2c2cb8a1b057228da21bc60b0d7a165c5e78d4d19910766116860b03b22bbc53b84370d0a2b9a21bcafd0e6e167c6648ab306820d342388a5f162228a20ecc22d086e182c0ec86850d3a086455541d98bea167c0ec878f0b46086450c8eeb17b1076648f8b9d0432076221bc5f1045b1edc1168aed15f6182c53a84130b522bcc39b8adb18ca250c4488b6d1c62251c661894518e21b8c5808ae519fa36343b384b1120e2efc13e82d70a8e10f421b422d8f6e104c30585a90db22bf45778af515ba368c11646d98f6e289413a8a2520aa289458086d8944b2c0430585f519f22bdc5398427144a3322750c59f155d33e62fa8b010c1633e47508eeb12a933e6752842716024074209860b0b5208b45388ae1126a28fc67c830706ca3a9a67cccf914b11b6635e84130c1616a436c822d8e6e319474f86310dc633244a28943128e33f43e88891198619447188b6d0ece08b41428513161e0a8c29d4a25869a0d045128eeb14b53ace587825d0d993a9e2fa860b04820c3c5c3844f1fd24044285875d0536300c52a8e9f14b13a962fa8a7915e22b7c75290b5069a3bac5154ea59d86113c1204ea384ea2bca750cadb15be35ac8758cc888b311645604e9f8c621b8c8098c64868b0d145134e95825244a26b4cdb314dd2fde37886f30fb9232e00e80190036232a083c83d113a041a38fc71f0f050dde6b4837717ed08760e4821c9d1b107c0e282229d1329cc1a08a5a9d0704a41c24277852209da71dc133176d385e37482d30ed1369e34e869f146925864b08af31c762b624b0c9611c2e290a34bc69315e62b6434b8aae8d27369c3498ab088b32ac422c8ada8ef71dec4554e818b2e39e655d8a9314d22ae433f90e89a8b0b646a24da78d22369a15cc04b057139de5b881f300d92c2e1a38b0a9cc71c443a0902b0ccd0ece1d98cfe9caf1a5c56a4ce799ce121a729cdcf15561a745714e519dce1e3a723c04b021d38f63538f6c9c771a645204e1b95ba2fac5734b07960a2c1c52e46658d561992508d12d1eae2842709c10b096933de1b58cf69c1b07bc3334dfb8cce19ec0e68ba5974a1e3a5b9ccc716e62c3a6faca5b0d22295250bcd6d142d36460fb8d90918f167c4634deba25e0e126f1c789070137566d9868b0d1a1c247238a349b9f1a143458aae9b8737fc6d9c67f0d162aa26d7cbb700da1e8414c86629b5703841944da986d237aa6d3c69d15511a4e3498ada9b472bd43488adc995706a46554d9b95da2b6c3758af89b171a5c34c8a34878f068c20c41afa0ae0f1c148839682cb006400e802e82c706bc0b181650b09360e2a78e0b1af737ec3b349cd8c6227326bbc85d0675327e64f87a49a9b353455f4d6d84d61c3c36b4d6b9b4e2b7a6b3c267072d359639b86e30c62358636383e10f4d11d6047808d08ea171a6a8ca5505e629b26a6c7371579346e68d8a289a9318dc3644d47841a31da69fc2f319bd30563d48c150f2934ce5418a85151e2a241258a8c9a5709ac72c86dc81970bcc0654d1b944228941258a1e8da71b4c54c4c5d94f231745374d0d809611fc281482d905a2a0a684caf70dea2b7a4deca5714c2297c7a58a548f8f1f1c55d497b92f626f44fd884299ff25cc4da89f3108533ee19f8c7a857f0afc1cb4cf58dd62962100c2011d5a1ea2100c8ed0401339639586608a0712ec25c850301c930fe2b8831292cf259c52d433b867630fa66eca6d14e21b8c5394ccf8e4a1e8265ac4690cc131de63b87a697df2fbc3cb4cb385fe1f0201ac035157532be38e8ce884df07bc1374ca780ce07dc5b842df879201b409982de99330f2476d832303ee03740364c938e22400c009c6670026198a647c6871a9931fe3e987d9006e075c11d4c678f521e941f2873317f1317679d8a76806b) (ReplayFast.packedGroup 6 0xcb433f885112b23b9c177867b0f22267457a89551eae010420f803500960dac2cb808f011600cc6a8824f1e5627a477183e3040607fc63b83f91ea60e5445f80bd01aa044a45fc48d08c638aa196c791065a1e3c2cb85a31e563c841fb8cf506822bd2196c791133a12542098f3f203a306c7a68921124e247c5d78b59173a22fc6428f3515ae27cc37988ed13523aa462b8615056238e43f78d89112e302c32d832d115d3cd63c8899d1e7e32145d78c1b0b46165c7908f2b07ee33d46948f351a422bd27abc955006a43aa693c5e31a4d3ca62cf8f289ea72a1c3758a829e9b1bfc3788ad69caf36cc72b4f4b8c3a186c00c4f3f95aa1bac57042c385fa0b0a79dc25718793cde23685869e6b1bac38089fb10862b82795cabd0dd62ae2794caad0dd62aa267accf514a93c8651186eb143d3a46748818d003d3a4605e818d027d2ff65fe87511d213c6e5258a8b14c632848364f1583aa194a781c34105e63a126a3c751172534761798341077234745d04a158ab21e0a30cc61907e61ea23bfca8b068e29ec5458341069a1dfc525803514290d3e39e834f05e60fbc6a34ebb8bea3fea154c52505521f926eac7531ba9210e46d8b85108537561f887a69b9f36ec328864f03aa3aea5d9cc7d10d721ac6cb408d8c5e0232265c02909950a7614e8afa96b71a345ad46f98c6e2eca09dcdd51b9d036e33e86f8810b036c042412f825e021209ac13501090346068808481ab035404240e98276021205dc0bb01090296052808480430084074413f804204fa00fc01f027d03de00f80f6927f24fc62a4ea39d461c4472c8af912a211c48774ea38e222c22692cad3159a2b24553873d1de9327613882c897eb183c564413182620212552caa514b60f545798ea3201e090a465c16919ae17d406d829111952a961798a72867b0e6c00e424d8bb2327211ac2f30c5e0cf43418d5e84171a0c106883110b623a44a182351d0a082c1268bac843f071410f488f88e21e6c6928bb687bb0f74191461180ee01e43aa43df97ea0c4218fc889111e20e43f287b900be2a9430885671b1d061e07081868533059c14c831f07bd36661fc8d988da71b4c5504d1b9a3628aa780cacd0c1e264277ec60f11d93bde2618f9e90af215c5624ef3952a0fac54040bf817e02126e0cdc114a93bb654782f514c10c3e1878ac49db70fe485c48a187963a641cb80bb02ba232a114c51d04ba2104450807d0c3208a26f0cde1121d32be3538cae9db31c446fb8e631da53b5e39b8c8698e731cc63c4dd181ba374276ac8a50b6d3b4e5e887a09d9b183c6324ecb8e4e2752764c0e706453b0649f8c649d7b3e8c6d845158eb21d6c00c408d8cfa1cfc28a8766811302340444ebb8f7a114c5a04eb78dae14d436e4ea79a7e304a752c79f17a639520c7c3970722063c2074c9d8c1e3272747c16100d9036606c80849d1b3e9c1c94e7f878a0e4267dc2f319f539f65748aa314f2291c5cd8a8e9cf709cc1cb4e498ea60fec3d34e118bb238445a94d578c72355a332c4710cc9389623184b29bbf2be457d8a9f1daa2a2a589cb13010936d6331866103ee11cc0364da994561cdc511453d8a7a444a6d1c60f12f135de3c98afc9a9f2b7c3078ac69a9b10241c84d1588120062686ca2b069a29e267cc73715e51436285850d0b0133a61b28c3707a218fa669cac10bbe2b3a658ca49145a3224615c20d184d307657c8c9f15f52fc62cf8a9096b731b45ad856c92bb07540058eb5062205544ae4a058d5636a24fac039007602044cf42b58f4a0ad43d449418d562fc247fcc2b157d0226047840e810f16042c2850b0eb902160448087010a0062465c3cb1f523b92281c5370a05231e5ce88851cfd230637983b70f2922de378879290f71094601480b862a0c440aa828f1cf915b61a5820d1e3109365fe87510a4219da048c7890f0a1a3463c87a31de101163888d4e805f16ec2758792803b2cac3d0401b8c1625e200cc02f003a006c00c800d1cf500be40588c71016006c00e8019008a00bc25c85971c9223fc502847101210596033826b1ef502467e4880b0c3e231c405801d0036006445b867f1d9602443c7856d06960d041a6887b1bbe09344604091803a006c00c8ecb008a0594305891f173a23b44bc88cb0122304c3d489f507ca3c9c236894098332b142f28afc97ff038c7664bd18a120c9c870857f0c052ece26187490d8d2e865d9878e8aef0d942bb40a19c8a0282166c2cd14ed2dfe5ce8f22929f0e5c1c8818f1d1d156e6da855b129d2bd65e88a76933b267457e4a2994d60fbc54a49d98ab6314a47cc7930f2e13ac0a58f8e8def304c1f78d7712891b665448a83120e2a1231fd10f00d9154e37b89d889171c6c65f44858906121459043c18fa2387c7c442f19a2a2b442ea8ac2858718fc457423d980a2ffa079c06d176e33a2069c2ef1ddd01061b5804b1d1a093a01ac04106d6012c0898cf701a606a401a80f30586164c2468e4881e700d40208fb8806b03cc020804b06d6044c070823d0a6e1aac3568034847b010467b81a900960dac08980d30586122c025836b008233dc0d482c3174208f412642c383ce0f0400d424d80960dac0208113047f034c0708ec0847b008c30f800d049a12dc26740f3808233dc0d4804b06d6044c06980e117420f5451482f1047e)) (q (ReplayFast.packedGroup 6 0x2e6458b40d393b6282c1f789e3093e02544e9807300e201bc02b805300aa247467f80d3140e1ebc4ff8b150d22249c66185791ac5034e02a805700de01c40398053012a274c48e8cff13b6282c1f789e30b46273c1b58d630496034c4ff491d8d563db240dc12f00d9127e24f89e3068e276a24fc49f1bba275a3b6c7af140d15e604c809b0e7a1db204aca030af201bc038805500e6014c02b8d6301320254501868d0f1e249c3e68239041a276a35fc68d0f1d19263078f968bbf118c2c045738b3616942b9449f8b2e168c4f583f7139d078e3a081e31d961c443308995093e13f48688cd71881078e64981e28af30d6c1af835513c6273c4eb859707ee27aa2b9c9eb01c2273a1bbc59f13cd0b5e6f682d686af2bf48578e1a838302142c2415786ca300a080c13316a1001e18380b702ae0894080802b002a219c5d783a705ea2e5463e8797051a13dc3e28f73101222bc03a8007001606d46f54157975e362203acbaf074e1e5c08088671b2e412c0da85af000d00165d783a70f2e17ac5d78c7d074e1e5c27b8101051a00ac00a886705ea1f143ee87e11012208c4208009044a3dcc457800502ae001c00581b506fe0e141fe8128800f04045d78c7d051a0e9c3cb84f7002a00ac3f088410fba208c3e2880910ce0bd40f08c47225202d4094807702f23e42002c00500ea001c0f08b95188e3a520dcc5a31439055e0808baf18fa0a341d3879709ee00ac00a8f7519e904065ee82f5074e0c5c0148c6f037200544338baf18fa1e5c27b81570202190c0e085730f8a3b1440487f90af20d5c45786bf06fe0e140bc80a906ee04a22bcc01503722ebc1d3879718fa13dc5ee82f5062e00a4080864302ae15cc76281c110ce2bec53a88af07f21afc6cb457397ba0bd41d38317175e1e5c2bc8bdd05ea0e9c18b8867175e31f41418385015237a40bc879702ae31bc2b98357019e1fcc4018b95025115ce5d782f510ce37a46fe8afa83832f7417a83a7062e2ebc3cb81570ba631f40608c6f002a219c2b980ad0bbe0a0c6f4838502f216bc09488070fee07022efc0ad0ae6055c2e984f7018200a43e287f90383033c1ab881a82032f7417a83a7062e2ebc3cb8157005231bc0e08573015a177c08080ce8bbf2ebc1d3879718fa13dc00a886705ea1fcc3fc88030f8a30bc1418de915be0e141fe85af025107065ee82f5074e0c5c5d7879702ae31f427b802918de005445781c106ae030c4e18adb1cc224720e0c2f5175e31f401986b717ba0e9c18b8c6f060e070424bd0eb15b50dde74b80ce83832ebc1d3879702ae31f427b8029002a219c17a8c2f092e1f143f088090ff2210454d91290bbe3d9a0dcc01510ce2f745d783a705ea31f43cb8d190dfa13dc0e0856b06ee178c0dc8c6f062e00a43e287e10ff221040808a9a83730ddc4338baf074e346437e879718fa13dc00a85e300561f844208f850b5e209417a88af1b4206e21bbc3071cce0ddc7418baf18fa1bd41d387970dfa34644338f9a86ef2ebc63e86e10dea0e9c3cb85d3038215ac5ee82f5159e2b6c324881a83832ebc00a8f9d13062b041bb8839100606cc57d8cd3074e1e5c63e886717ba0bd46d08f7f062e15cc0638f67115e07041c04f9d99a62ebc63e86f50dfa0e9c68c879710ce3a0c6d08f9b9efe05345aa8f85036a3a4c41e4f7f80562ebc63e86f5074e1e5c27b86fd1a32005443382f50f8a1f847b98809104a210445781e11f0a02d40da91309ecf2ebc0d983a70f2e31f443382f50ae6031c457812902f23d9a741cbaf074e1e5c63e84f70dfa346400a886717ba0bd41838c6f062e0d5c01481570f8a1f8440487f910822a6c2b980c7115e3d9c85a81c187f60ff40e08e829ecf365c8258f670381334e5d783a70f2e31f427b86fd1a3200544338bdd05ea16a474b85e319a625ac4d787c50fc21f743fc88411b423dd4637831706ae2a6a7bacbaf074e1e5c2f18c7d09ee005443382f51eea3dfa7c8ce191b2d3e161d382f507022d541568e189eff3dcc4574b219386260c5904f758b5e35bc0da8b549ee70a347e381b89ed707343314f6780ee04a27b2ca9d0b0100565018bdd074e0bd400a80c1062637761a089da802b00544f58baf1bb919260608317039a004a00acbaf002906e632481b89ec3178c5d04f5fa16236042e74475881611d25a6c13916993d761d291289eb31e242db4f57801a12f23ccc3b90bd61e62794cb110b02161c4a8804d010a01b42468f289ea73ef40124b97972e1dba7a6c0e3176d1486243851b0a4216d21c6c4d30e2e17e41c64f3f80463b8a79ac5f50f413cae3078acc895312a4087449f8e821c444ca8661153a11bc232808f093e3b8a794c50509692ef60708bbc9e4308d447447619a0e1d82771c6d70dba14d426e4ed3847e02fa4a9c95318b51b66493891f16b22e744ba8b270db13aae33f8ae896a32d4415f85cb0b9e14cc00c4b5182722d42718c7371c612ef619281f7177a0c8a54dc0cf00162a6a71cc7430c2e3322712ccd707b63892715c46b0ccd2ffe5ff8e2599ae17d43cd81f71da6199a5ffc9e517fe2eda68fc5d91d5533d62f187dc995b0b1c863486b90d632b260dc937128a34843ed418786d2061a57ac3f31a3d27a628b8bd492b30ed42f58ba0806700cc1f1c7910f690cb62468e2480671e446cd8f291e7e) (q (ReplayFast.packedGroup 6 0xf4c259847f091a3d4c16443d380d23ccc27e85090b9d0b7e2ab800d01f232bc164847f096613f4284906a8593005401c8ee70f1e2484493891f16b22e7459a897505920bec593897907f204247428525001633ba164ca85150630ac5184109802a00e443382fb164e25e41fc8d3d1cda3a142928cef00fa02c40578841115e338c1c382811b990266095803d012e00d41b381ab0352087c0068109059211fc246848f00320b9c16f810b047e26cc773878f124e247c5ac8b9d12ea0f4c2ab8f570a1622ac3c180991dc10f4e1e883a380da07ac19042df86ce1a72164c00d02120d9c16485570976042c34e42c983560fdc1b383d10c1201b4191810b0972329c42c906a84db164c0818322821306a4125826d1e9600642aa810884db0efc1b38407057e0e44131827104da0b7c19180e9021612da125c3bf091a123c00c8407057e0e4413680e88213164c00681090975087e3d8812b807a025c01a836707aa092c3d783a3035606a4610810b020600341e98fb90b260c8400c847f0256087c214843107763b9c1c882c887a7163428143a386ce30843d783d5012e0d9c06e83a3064204ac1e987a1059a171c14d89fc87a70f541b38321006a037409583bb0f5e2d243cd829703d610cc11f83e5091a2cf42c9800d1dce041425c878f089e248448f8bdb173a390c84243a38f5e0f543c8836703b23d2c1668b2b169216fc1708e5b0865092e3d7824b07aa00d41b38c210642042c08183a3091e3ee429b852d096a197435843a384960d9c610810307aa0c840d48035007a025c30f80190b2611fc24684290862087c11f81ef038e3b9c77282c985921e3c39986d88497092c01a83670f360b3437083d5012e308419080dd05362edc7e089fd0a16141c0e68ee7203a0f4c3c7847f1242249c48f8bdb16b22e7432889751a9e3e5a125c03507ee0f541b387a118420c8406e86030a0a142427f83a307aa025c01a836700ae45743c78927123e330c5ac8b9d07a611fc246823f03de25d47808f971c86189412543d389661ac40f7844d047d0e8e24784b3096a04147dc86b103de26c411f4377847e0c8a166c3d51786007215bc37f070e052c5e2424b87ca1e8c6bc84328137101c1c882b7086500f6125803d0ba63bac166403d849629dc04b803d17420e6c04d403d806a28bc33d86990079092e1ea809a82bb07ac11f412b976e0e8a04dd00f0c81025e1fb89f9012d00f634f8a6d007a29ca04bc035012e37c204cc733164d025e070900f1e6e0f4201cc039137100f66578ca71f8100e601c80991336270c2cb85a3135e0fdc4c9403b86ca13bc35481f507a62dc201cc039013626ba01cc9c3134e00ec01c803d0256309c4da8097123e2cd44cf8f1307de272a095c9a713860d1c4cf409793861e3c33d868b012d026e2cb89c28133270c04c8341133d026604c891f166a27d204cc03d0076270c61389b50f1e165c2cf867b135e025e7b689aa812b15040f98cd680e700542ec8b530f2e16d42db828f09d6052c762407185fa32ca037ca7f151a3a5c54040578cf61984580405584e609ac09a812b09a201b2029c08b031d0056501805500ae01bc038807300a6026467f80150cfe27da00ac0150406127c02a805700de01c403980530f1e249c5ac809512f6282c4d489f6812b127c3c7891f166a005410189db0496025c4f1805500ae01bc038807300a6026467f849f002a080c6b18ff10e66143c04d89ff0f1e247c59a89db012a274c1bb83e511aa0cbc4dd82f30786275c1cb815d09e90dde02a805700de01c40398053013233fc24f80150406358c7f88733012e278c287837707862d1a1bbc0150a1e0e4204bc49f002a080c287878f12561f3c48f8b3513b6333404b857913be0e6c3dd424b93be3c64505409b893e1e3c4938b5913ee015402b806f00e201cc029809919fe00541018be71415026600a849f00e601c4037805700a6015412589ff06ee358c342809913f62c5c4938cc31bf21ccc28786d68133092c4ff806f00e20154039805300ae358c34280150406026404d873519022cfa1bbc9f70dc2092c4ff849f0132026c3428b97162d092e04a89d30d52165c4f5859f1eda279a0b5ce250b1211cc72a832681a71a443718e4c80eb0bbc1bb40159416034c4ef806f00e20154039805300ae358c4ed849f07f200544f18c8d0af2220443e885d173a33343368b26802b034c4ef806f00e20154039805300ae358c00a89e700ea27ac12589ff012a274c177859d138d01d604a89d313b60fe412589ff0d5a0bec24f807300e201bc02b805300aa247467f867f0c5e15e43c789e31242247c17787af115e2e745038075164e3aa44eb873313f633a43868cf0802b01bc038805500e6014c02b8d6313b61a2c50583f902d600542bc89e2802b00544eb89db07f2092c4ff868b093e02544e9836519d230dc3c7891f173a2c9c754873313f626dc27e85730b0d00564ed83f9049627fc345849f0af21e3c4f18921002a1db22bcc9db093e15e24e3c9cf06ef0dac77740d380e601c4037805700a601540698d631416092c4ff8377128a3aa44fd859713d61e9c3d487330c16285c4f7437786ee02544e98a0b049627fc356849f0f961e3c33f89f31eda271a125c49f0132026c12549ef975227ba2bcd0e917963232069c9c701a60dda125c73d0d0a) (ReplayFast.packedGroup 6 0x4a0f6ca7505e60c1c112877715162bec0e6872703da0e6c7d183c505aa0c4454f859115e6213c5f0800d173a0b2c6148c690f4d07b6572830715160894393891914ea2bec10681ed0f5e2a7c2c88a0d10ba25147548aed046f253c36b41ed94ea08345458307044a1c9c48c81ed03f209ec79a8ac1039a0bcc3bb879115f62bcc1a786890f7620bc427823706220c5463d8155077a21cc3eb8595006d1c9e48c87250e4e1e743f781f883b31e6c0ec81330b9507b60f687ef1692333a3f7c1ed19da0e5a3ddc22512321ddc53a87bb1c010b5653a82f3060e08943bb839b078a2a7c2c882d48fd31bcc378826c8fcb236448647e18b7a16e429785db05751dde6448a430eee29d23efc1ef1c691f760d1819f137e09b23edc3bb0dad0f1e1d783c68f03231449b89450b6e16d44bc87808fb30e8c136407185e209b201cc03900e1005600a8b208f8b005476247c38072005460d431f8072005418f47c1802a00e477b47bf802a00e46e742a9802a00e4154420b8072082a3dec039002a302a3dcc0150072210a114c039002a08a22a9c0150aa51e8e00a895c890b00e400a8484899700e400a84ca8f03005447c477b802a202a3bcc01520291db600a8bf68db300543df46b1802a31fa34fc0151975124e00a84928d3b00e45d6465d80722eaa0adc039002a056a306c015007230ca304c01500723fba300c039002a34122dfc0391cc1163601c80151fa915e601c80151d0d15d600a80391f01105600a8039082915ce00a8f8e8a8300547c645338072005479e452f807235ba283c0391769140e00a8dc489eb00e400a8e4e89df00e46dc44eb807235c225cc0391b750b3e01c82ce896f00e400a8de6895700e400a8c42893f005401c8d1288eb00e4409443180720054677401180720042208c0390f85102e01c87bc87a300e43e043a380721ee2194c039002a2c7a187c039002a1fa2178c01500721f92176c039002a1fba170c039002a1f7a03ec039002a01f216fc0150f890b2600a87e080bf005402f42bb802a1f7214bc015168109b600a87d8849700546aa421f8072005443b41e5802a00e43ed41cf80720054618415d802a2c8a095c719010d042e1df8d4c8137362c6ae8a3a813324b454540979c0e2ba2041cafb15162b9456d8a750c5e313a037cb0115e62b9456d8a4315f629d439e820d07f23de201ec3f7012e04ac04c80830736026c04183d1006a025c01e83f7025602641df806f195e0fdc21b41058d1a2b8a037c39b00dd026e1788ba1211d01be1788ee70f1e24845d7879700de2b445618ae715ba0bec2af8cda81070d9c190808300d604ac01a809b03f632bc3d8409b839a020c1fb812b0132025c01a836703de071c04d8f7d0b1a3b9c30582f10f1e247c5ce810502161ac40e785571c25042e25985570f6104163c7892117b6113c28584fd0dba4074882865310a2332205ec1a901ea044204dc3670646071c0f7812b0362008c041806901320fdc01e8097006a0d9c07c80bd003e0e5c04d82c908fe09b204dc0f909d60b2423f8593020a3c9c358809b0e1a439a05ec0f901ea35342c9847f0591020e04c836703ca087c04181a90c3e14dc08583228107087c04c83670106044406e832100da0a5c14881eb086610c40cb813f0496187a041c21f02ba02640f2812b07ee180401a836701ea187c29b852d020a12cc19482bb00da020c0b689b308ca02f215dc36706520264033829705223a44219824b872e40fa10fc15d025602640f283f705e2025c01a836704da164c07a832306423f0406e8105039a0a4414d81f7052e3a4425c8ee708660e5c22788590f1e104472d8921203a44145ed8653105905760f2812b007a025c01a836708fe1234247821f035601b4191815d0641087e1b380f9086226cc164821f01ea0064203843305ce1ec210fc11101ba0e8a041c08303f5079610f81ab00da04ac3d882ed0d4e025c1fb867b0f1e247c5ce892716b2248404c81a9007a00d41b380f90ef210a43ba81e504da182c30f853306420a4436d901d04960e44770424b85f625e418788ae83cb1dd4353847f091e0b2400c81e504c63e8210fc12b06ce087c246848f095610c408a811701ea037400c806d05c207ac21982bb0ef21ec210fc67b013204ac1fb803d012e00d41b3878f124e247c5ac8b9d166a087c2c980eb06460c847e080dd05220a6c0fb82971d221ac4219839707ca1dd419886d705f63b8210fc3670c16073e3d8809b07ca417a04dc78108650266006836701320b7c1e8812b0496140c24f843108ea006404d83f7012e00d4277860b043e0b9c21983e5058e073c7da806c839f019c20589151946173c47581cf1dce1e3c490891f175e2e743d484b689df140c1e8836706463f04844860c88eb0fdc30d84751f81127e095809905be0f44125850307ee00f404b803506ce03e401181b1136611ec259849f09d613d4277450381ea18742c944f58aaa14bc2ba44ef8ef60392275cee70f1e247c59a8b9d124e2d644908baf1dc2042425bc99d183235da24fcb4d01363d2c00c85551e5d092e01e8097006a0d9c07c847f091a003421889b305922d3412542df813204ac16f87b0886308fc1e9c02502210b7e0358367001a155c16f83bf169a026c1258f4b0966142471442df8aae003401e8097006a0d9c07c82df0222)))) (q (q (ReplayFast.packedGroup 6 0x13a63468b810c6e2ff46368ea911da06043de44cd8f4e0ab4274405584e209ac02a8019099a2d3c40d44e98d921b2c31e84e90a3a21cc2634855973e2c52203c4071a29208e6ec8ace8e731bfc14b46af965a07022a1cacf0a8628e41a58a6a8a872b3c4bd8acf01a60c34567818703710f9e3178bfd0f710c365678a53068229aa117c65102e30c343ca40a981520f9c535414f959e034e2cf8aa681530e7456783530d5e24ac3e7841905ea24845ee8313029e08bc42a8417002e30e4433896f06fe42fc0da817101520a8c3988129100e202441182df05c207842a1873901a51abe1178acf1f062b22117cacf15a60dc42098ef301ae32f41ce8353103a2f1c11789f7083108be1ce82f5110221fc429886706260dfc85f82af02f602a40a486ae81af0e7417a8353128a250c4a588530f96219c3e78c3906261e3c1bf90bf0832005c20b822f029e0a8c0b880a901ad27de31389f693f3211416c49f7959e2a041ce835313f21e3c2cb859f156e2a9c4ff89f7109d280e7b68ac693ff0bd456783130182375c4fdcac70cfe2b224fcca81123e27de5ce881d15a504361b580d1021903662c0858508da0364036402f8bc200ba4fac4510c9d27ce5f780c11bad27be2c2858101be11cc6d749eb8b061be4262899a91af235c22a48c59582157c6ed402f918a24dc01749e7970614ba1f6c21307da0cba4f1c91f173a0fbc5e38dd513be3bc418782ff0ffe03c24efc35b0d1a08343c78b371e25009e013802b0475117e1a382f312422f74189892b0f9e247c59a8017056613b415d80a708bd276e1a383ef13ae188460949d792961f3c6e349cf85e638ba4e5c0dd16e1177626085dd0b6923263d78426840b247c59a8b9d12423c6410281088efb1df421948b7947a23b451f48a185f2049a44ec5e9116d210e1e8889c8fcb029c198477f804200923b0c4110ff11c5e3078b9d110a1ea415a8c850b6e05e43de46af82522014194467d94ce3c8c548461f8c5e1f2228cc1350725135e30c82b5065108263a2820918ed12e628c82f116e9124606184b8889718bc7908c78857b19f4474890d17d62444046840b1191087615e821c88931124330442d90760ca2063c0c7019a1f62149c3671b55092612483d520e901be0378a8a832f065c795410187aa1ebc08082932022335c1358d2f114210944658c2085271c445958717186e038c67484251d320eec77241018bea040400e42498f5e02f44b642199b6207267e183d6832f1cf45fa40bd8fca07240cb8cd70bfa17d43cf8219017a443210cc26b20ee059477184d70ec107263f281c920220f1466b85fd0bea269c135821901aa00941c88429084a044210cc463091a12442c382931086086425a41c993ae272c4e78a8b15122a04547860f14c61dfc5b08a84832f1f943d0858520220e6c06089cb017a02dc78d40bd86d602f43d085810b0a10b41eb846708e613f406a86dd132a07243578248817b0dac4e785ff19ae17f44d3879f05d202f42bf80d50922065c00c861f20ca0b042568f690206164a0cbc0f51956065c22585928923124467940bd85d20dac2c380bd0282276c23584490dba2654357850f0491276e01280be93af0dc44e780b706d6012c4e98b2b13ae276a089c0d5004a044a4edc01d17a60f5a4ebc5fd134e0a4c4eb85870226118c01249d781aa123464b49d381be26d24e7c5f516de447c00e84d307ad272e33d8b01138f1c443a0866108e611ac1eb8ebb1dc636c44e1c29119ad26fe56f8af11d862bda1b9c3730f1d26e62ff8722828717f466b85f51f46050c6b349a78bfa335c2fa82691e7d0d561aa89a6936f1ab42ab84bc936b0dac5c349b38446143c3ad86d6830f012c1b480351dd637440c349af8592212a4d5cfcb0f1d269e34c81db1749267e0c2818d022921de43b848693371cd42c18d491b1a1da418f8cc69327183c535497b8b2e2ada4aec7430651082e34182d1041524567bb87a68897112c248915c8d431a843718d8287bb05a41ee48f9861e20a410a48c386922d2a455c3d7202d1f0612c82550f8121de44a830e90e7226413648439cca187a417c93f1df902563558094905b1aac04a866e9027038466b879f0fdd202e10686288fdf0da47ed47e58f36350459547d78f420a7c66b40958f360252390c5fd0e4211b462647bb8c16183c6318ace8f3b03841b481f506491c9e23987268c533c8c63a8e688847038c211806c8c470a64333442188e2250402242a588422982001c685000608ae31b873d11861e944a2894318e22244338851b0b05000e342873d0c52319400187e7112224e448686230f25000e34282a50f3a0604187882905da228c194873d0b0635240018937127231c43e58cc313521e3c3b4832b037608ac10a40038f2a1e4c0ac828109d216ac14b8003098d18a63428943128e2ebc66186290f251e76342873d0f4e305c4a38cc30c5318a43b342a58c6e1cf415289471d1637b415687e51a850a9639e8cc316b21da415289a88e4f1c7433441d783ae0edc66c446983ce055a1c6caed14b20d04538434f8dda1dea16acee7163907b6019879283d32bec56f8ff115d1076667c8aec80272be46238ada801b0dc4009800d0f3a1e7c7d1838d0cc23d7c23480e880272a2c1e58a5d05aa07a45218a8b0f2207b40098e63176e1c6c0ec42d58f3a) (ReplayFast.packedGroup 6 0x24ac3e7891f173a24845ee855f0a5e15942b38849081610443fc84d7151e2a8c1ce809d062606940d180ce89af183c5d487a51f2a1d4426b84b714f514ee1e6826b053d036666b80d88a6b22fc06a80251c8e02fc0c2816286a70d4c737429f85d60a7a27ac8391132097458786ca88633634136420583b638cc1aa831102aa154a0dcc7a11f863e8a0b5c58902d611cc32f8c4082770a5c77c40618d0a1cfc7aa402380c2008c3da40ab816210c2030cac9159e168c0118a9515a6018452980ab123e2e7457a813b1472278c535413b959e008c54a8ad3123e2e7457a8dd5190a0bc4422892b0f9e24845ee806114a60d4c1128a6b1452177c1798c13002e0b6460740ab959e008c54a83530b2e1e3c55b859f10462a9c51c882d13f501865678061037102a605587e480c32b3c4bd8acf00462a545698a2914d60d1c07c806115023bac58885090792140c51c8823027614ec30a89e3159101865678023152a13d429a8ad100462a5456780a914a62b4c2cb859f0b462adc5538a1d030e3bac51c8e25158e01841028a6a82132f1c17d8109001610c22a1c3eb13ae188440e453580462a5456983eb0a860e8449e87a913ae3d0212fc25f056d140e07090aa89eb0d1c535401180222052244c161072d0ff642184c687f71e84186c39104d6335a0cbc2f907a105f60a186130651053e30a86110f49050e490891f175e2e740f287a48047008c564408d9d720ada011cacf12f6008c568808d0f5e2b3c0a180bd0371034e33986770c72121a046ca6b159e050c529802315a2034c3d78acd159618dc569873d0d0a0dc4209896f05e60d0449a8b17011a33245eb8a391242249c56386150c260ffc5ee8cc316b220b403e8911154e3494412854b0dd207843bd40d3959e25ec0698ac70c5e2b3c33f814314a62a0417a802315a21ebc5698acd1b421cf40a789ab17ae33247f881d507f20fec1fe861311f1023631787350119053e0a1830c81a72b3c4bd814f1502008c568814302fa025405b40238286294c567854300462a0417a8007074e165c4908ab70276034c2cf867f0ba62a9c4f98ac680472b3c0a18a5312de37cc55b8ad30046034c4908927123e2ebc5ac8b9d1a5232140cb8ac7185e1ee46908a6a87130ac43de421f942a1b520cbcdf3156e008c0becacf0b3e19bc55340d3959e04ec2cf867f154e19bc56340238ba637cc55b8023159a050c5298a6b15a6034c69089450f96065a069cacf0b3e2a9c0cb8acf12de2484493891f175e2d645ce8d290f261e5c64286e1076e32fc3dc8ac680472b3c4bd80230e7a2b4a011c023044a2b3c0a18a530a862c5c48f8b9d124e330c4908baf0d0a104c0be82a70dfa087c3cc86e10dea2b1c4a080d2854f1534668421f92de1b6415387a715a505f656786850ed2323c37086f5154e2504563402386e228e45358acf0286294c2a18b17123e2cd44938b5912422f74342841312de0bcc5df820d09ea075c197833315962b1c0be8023043e244449a86391a3a163437086fb05760f4405280a708d612221a5c3ff1e190a4e1df832706460d940fd4219872e1b6c0978d3082872b3c0a7803d037104ee56785430f1d03de2ff81428047008c1f28ac915a604ec13980f715a2065c490891f175e2e743d38c670e661b5c37081e78c421e4a0cbc543159e1e3c2cf867b0cfe280c55340f7827603dc0cb8ac681ef2b2409d81e7123e2e744938b5904e62b4c01183e50a6a2b343d487b7120e182c2048101017a11fc07b859283cf04ec5648acf14d6079c0cb8ac70cfe1e3a0cbc0230e22269c1c4858082772b4c01183e515922b3c540813b158e19fc10c8ad1032e25143e58292832f2b2401183e515a62a0409d8ac704322b443d487a720c2065a10ccacf0cfe25bc2a1853b0f1e18543098921124e247c5d78b59173a36241a5402395922b3c4b78023158e19fc10c8ad10a861e3c4908927123e2ebc5ac8b9d15a632142818a530c7a2a043948e731b121ee231ecad317f209cc3998e7514521e9a281cacf0cfe150c3c7891f173a32144938b5912422ebc4b78c2f000e34a454087b90c2a319a10cc63d123e2e7410c8ad3159229ac29a8acd1ae6140c54045358e16269c36e86d70a6a3d9231ecacf1592008c563867f05270a4c3c7450397f2237c0d68883079e007a10ccad315922b3c0118ac70cfe094c0e38273150209a466b8219152a1ebc56682931b5a2f5a149c1e714d508665698acf082602a452987b70e161e841cd821906720d7419280e1143908661f58acf0f1e248448f8867173a0dfc40e82fb1325008e011813b15022fe446f81ad02be007c72c863d110611cc3ba86c482772b4c09d8ad11d4608644d381ef188211cc6fb421995a604ec5688ea3134e294c0548219152904ee5648acf0a8604ec490878f0cf61a2c149413b8a862b3c564896f175e001c529813b0f1e247c5ce8b351ce6321472482f10a062b343848c09147215b4535434b975e1ca43dc413b95922b3c33d88230cfe04ec51c8665158d0a4e7b68aa683cf2b3c1a3834d06960d0454a8a1d1472294c1ea81e70525177e5678a9514d60d1c5148bd681b3177c06c41c18bbe070240dc8910d9d14ee6658ace811b2c5c4908bdb01b6249c5ac8cc311221a1470586e31d861b1c3b4808d096214ec587463d92023b8a28ec2f31cd9)) (q (ReplayFast.packedGroup 6 0x2bb437786ed0c62260c370811d09861e944a2894310a6224436781270ba6176c3d089e505be0b241cd8a5d0ff2210412e800b05ee06d4188831706a2033a093caed0c1e1e944a188a7098601e454589830b6a16e40c185670346049a0c1caed0986183c3d28be5128615144538891156216e4367811904a627247d18396823b04d4560812315162bec3078a9f0c86366c57686ef0dda1b8c4c186e115ca23b44a2894b18e21f3c180837d17ca0de409d8551115222b417888b3023a169c1f9818301de29d21bec1a3033e01c21bcc68109362faa180ca9f1306174c2ed87a113ca0b2414b839b14ba212c19483f3033e163420d8dc905b104d62528afa82472bec54f8a0b15f62a7c1f583710c1e190c6cd8aed0dde1bb431889830dc2219c45385bd02461b0450c81350ba616c43d0839b0705048e57d8a9f07d6183c4c18aed0dda1bbc2de87ab128a2244453886706e2190c6cd89ff0c621b843678a1704b2096c2e985db0df61b6c3d08297086a048c1be837906520c0422285111caa2ac427187208b7b229c433860f0e9a1d3c35d86b9142a176c14b8329024616f43c48386826b16dc09a8f4494331e242d98386942f1b3c2da825b0aca1bea50ac74d0e9e1ae42dc8123023e01c2240c41b04b20b62228c8a710ce363c08f8de2888b1bb437782bb052e18c41bf83810d82096412d81230c0214bc194845109021112180cafb153e2a2c1f586ef0dda18c44c18a5d05ea0c0450a886706fe42fc35d85af1e89285657d8a9f14162a2a180c3eb0602282e4a18c5a86030bd443388a706fe42fc0e7825b0aca180209aca8b060204d2503c8a7140e13142da4a07914e22bc70e83010c01280e7f88ae28d47369c52086a3155d27fe5768af30dc62b6a4fdcaed0dca2bca107c893112e102c10782ec93ef167c22e474b8c6e3a743a547498c6e1d245c9482f83e60a7a3f2c6610cce1aac48c46f9992a30444748c7117b6229c448890f0ca21b1c5b686f91b1a1da42628cc7036a0b72303ca5d0b2e167c3f244b38abe397474b4343961629d41a18a42863f11842ab84b285bb0a8c18f42d785ae0b72000c2f7000102ce3c480b280ab274402a40038dca000a301c0671a5516a62d486068b9f16a4301401f8b52007a09fc5a9027d13862d484e089bb16a426e44e38b52138a0a0c5a90281008e2e780228b8f171c01145cb8b96008a074c0e9004504c609880228be717cc01145f78bee008a2fdc5fb0045170e2e180228b8b1714011412d825a008a2e0c5c1004504ce0998022827304e401145f58bea008a2fcc5f90045187630e802289b31364011461b8c36008a26dc4db0045134e26980228d631d94580431f84fa0c7a013c0270d61112e341844a8f471cd4417400180021e8a28ec3410a3908261ff82088f7f3b1c3df45bb8b762a2a405c343101527ce6588a5c92eb39e4560486f90de25d24f5c6a91ced05ae712816a8bbb157c2ee48ab80d622aa063c029018d014e6a6805293c70f2c5ff423d8d5608f23bcc02b0ef106be03581ae93af1aac60249d586ca28624e4c5fd17a51c5638a89d49357125472b49939bea29724bdcbd9156125be5e78ac0925f3e645764907a16a2bea441d0fb15f521be4e48afa904b255456d48239746290a40ec4651c5917262e480228ba3174401147e594a232fc52743e1884e2bcc5728aed15b623b41f08b6c8fc32bcc5728a430d122cea398c1bb0e61091601282448fb30e7488e400592f200144a145bb950a309c54140b38b6a16ec0bd80b28c7b08444888c270a461d5a093c63d024d1f063c785ed8cfe17b23ccc1270b711dee25f85b8868b3ebc53a8345153d14ee16c83d11091129e63887cb0f1e2cea17cc2f909ad0cf62278f2480ab1b5c02a86d4848b034405f416386ba28aa09ac98315162bb4092811f09ad044653c8afd067a2bdc3d78aa314562bec4c5834702222b7c0b18a6105e608644908bdd11220d4c09a80c101be0d5418a8eb506261c8c52381cd07360ebc79a87a10046335c29d829f15e2094c31888af0ace14bc26b82bb0dda1b3210ccafb1d561e3a09ac58715f604d42318d5a826b2bf4515858501ee161c22785ff0bfa0cf457b816302220dc40128477017e04d45748be31e09058e0888adf0f5e2bec7758b110796140c07080f70bea17f466b85ff089e2f444e49059077606bc2ae81cd1242253c029808917b604fc54e86530432326a088cafb0e3632fc6ad410f8e3632fc3d785850b0e17f42ff846b01ee009405f813502c6044408784a7048a39da19eca2b15fa2bec3b28a790ef6298417990b5067a2b7c3db83c5125e030406f8bb70f4215fc6fd86608ef70c6c3db433d94c22bec34886430eca28ac57e8371131615ac179833d0bea335c3db802304f6104c05e878f15e226fc49086e30c6235642278c5f0b0e07540608b5f115e159c29783a310de22241de859f00b6117219ecafb0b0a160406080df089e2d7c19e89be8e7f378462a46fb8c021b6e3f085d70b711b2e36487c10d8d19ce309876284ef011c6ba41c7838e09da216c42d04b9199648889ea8cbf3dbc07844fd89fa160231ec80304d9177e696806c80ff01fc4f5458d833e0fcc20c454b819e0c5a006cafb0c1e008c305800d0f4238ec2e544d7898a13043ec409d923e2e7404e88870c5e2ba47ca8ba8813b) (q (ReplayFast.packedGroup 6 0xa0c76f43dda0f23aa21d7c0f906890eb61cd83b10f422be212bc3ad075e041a063c257018e0f8a12bc01f15b62be41ee809913c6095a21ac5fb03450fc61e583230642039c0e343dd8a7a0f7456080c7003e2b6c53a809905e629744f187b487bb2bec370801f15b6165455884a515ca031c3c38aed14ea02642c882f31d5229744a28a0518e2290c1ee8c79041a19ec3f08663194e32bc0f7806d025e09121eecae508ca123440e8661148619ec48d431d960e28141a142ff8eca1eda17ec6e90dce09b2083c05f12061c1a063c099018e007c56d86e114ea0bcc52e8e35077e0d9c3ef8c9906ee01a417e87a10316041c0e342fd94ea0bcc52e801f15b6031c1b38c9905fa2b0457c89fb195e33aa17ec099018e0c6c12bc30514b9031e00f8adb0dc229d404c82f314ba0efc29e82570ba6389457c89fb05220bf406381c685fb1b8400f8adb013229d41798a5d0a7a095c7128af913f60a448708e2b0b521b8400f8adb14ea0bcc52e853d04ae14247068b12818f046406342918be617dc03681f716c6099c82b8e2b0109095e00f818f15b506ee33d8256818f2bec25280c6831f14f4337896c823b12fc2e340ef997e25b2063c7890c1e3b543d2401f8c86366c4ff87af01de0c143708aed0dda1bbc3218d9b023a031c07785910ad62a2c57d8a5d13ca063c00f853d1d32030437089e50ba61e241b48a7514860fc44a280399d522b9200fc339151629741e58aed0c620c740c581c7003e058408c85d3153e2bec53a803900da17e43078ecf1e4500e654f8afb0aba07c420782a10071007e0b0801f03d6068e2fc806c807329d417f82fd148605840e685d30f12190c2b5898303f601ac2e785c301d210d401c840b057606ec0d1894512961f4445d87cf0d36106455884cb0afa1234227844c831f031c54586431b361b844f285d307962bb408e80ef0b2215ac190832307ba062c0e380e7031e01b42fc813f003e08fa0e3c397057e071a0c7ca7505fe0bf419180c106422a7c3c48afb130607c414881eb1486063c11f82a1086a102c0dd894507e322ec638857d0c96095e6368ae483772bd45e383288317022c0e38052820f04fc2fc40ef8c86366c4ff80ef0f5e1642077ca75023a06ec57d84a515ca031c5458aed0c8627fc6cd86ef0dda1b8407786130f5a25144a1885d18e222440838f79066e0cbc5ea86810d0603ac19c847f1562290c3d78345160e012c08a89e51ba2062c2c9410795f6184c2b08563094a2b945768983042213ac1e8826d107a179c7258b670a261ebc54f81a317c903be2b085630c62126c377898304ae18543d68943112203bc10883d1020d03be30a87ad128a21740b78f79066e0cbc340868301d603bc19c8ab11486289c02587af1845095e24d89830a8243042b086ed0c622f544d486810c9a121c4498897113613bc17684c704ae2d9c3f588fa83772bec57286431b36031c08e8aed13fe1bbc318878b128a3aa457d8aed15ca129469d86130c2a18c445788e90f1623dc24d87af153e0fbc1f88329061e20ec44a84e304ba06ec0078bd513521a0424344e38652226c3188b67187a003c21e8c5717aa1a0c47c449b8c1e157c69d40c78c86047457689ff1b361bbc37680c715f6184c30a860f125a2bb431889830f5e2a7c1f58ae5094a3aa44a289430f16369443388910ac6126c12c825b0029126e1bf8c3d073e21ca240c61d0c3600621fac3a504d9032e53a83f906e22a7c3ec8980818f2bb437186ed0dde190c6cd89ff023a24b457d863113062b942528a751db60fe44a2894312963d1463888670f9e031c18387af153e263c065811b09de13ac423826d073e068c240837e8237096c24d40cb8c9a244432e40c794ea18c476d89431d36219c4a28da518e2214c1fc8f4512961bbc376898314ba0fd452184e309d6031c13683a51b96338c065837f0c9a046c51382591ef22fac1018485156201d409344e38c62096c0ea849b84221faa1b0c98309de13ac431826d0b320d846cf44458b32289a08ec64313fe366c3d7811c8323229c44881910b6616bc50b4191914e219c1c286c104b61b6a09ac191028104763218d9b15822bb437786ed0dc204742fa8135017302e42c243838bea060c05cc2f90172160217cc5c7215a008a05ccd8111d602e42e541838bea161209ac5f50f420e6c57689e502463e8a093ca5d14ea2c1c78b41238bea2a7c57d86310c86260c4e48581156227c42e387bb0c36187400c82a115ca23b4340894b0ec6164458387cf06fa106208eca9f0c86366c5608aed15f61bbc37686e313061b843078123026a047403d83f10f5625144a189491296217445388d30f9e049c17c81830542006457d860f153e0fc43d58ac112961f3c4a2885315162bb43188a2706f227941e580a319ae0a4402942f995f6183c54f83f10f56250c453894b0f9e2524469894510ba214c545863105f2289c5608afb01120de44f283cb0146270c772437994ea183c54f898314ba2c1c7538001078e0c0629782ba85f301ec54f8983030703e40d289ad0b4204ec53a8345083210740a58f591a15049e57d860f07e21eac4a18891114e25145458aed1306174c2ed89e505be0aec52e88090bb618c409385ad1c6e0be43c5412780ee1b3c12b852f0db622843c5411d826a190c6cd8ac102462a2c57d860f153e) (ReplayFast.packedGroup 6 0x27ac28485c6828f1aa42e585d10bf617e422484df0ee201b429482eb0e3d04a6370801f15b6031c00580950322041c5768ae50c6e129409483c50f5e1e8430285fb0bf201b40f98fd1115612041298267028e0f941c78ea90ba2250c25f881a828f3b443318667027203a42e186ab088e434c00c4129803e2b6c063800b012a06445768ac115ca041c4738a5d044a129457c8a750c6e260c09489431d52321469083ff05da0bc419488a30fd206cc1dc80cd126e24e44298da50f161f9c18b84ef036a30f2094c6f10de61b944c18baf1bb606cc3f4876d052e13ac45a81291d52321469083ff065104a6108894518e224445ea849d0d49041e00f8adb018e002c04a8191094a2b945608aed151629d40838b2712862ebc0948af913f6179401d8f62825318dc59389431d36219c4a2878b1b4a21741fc89830f5e2bcc37486e70252338c1bf825904b613ac1e882fd0aea179c0a3819e82530fe4370839b0f4217ec2fc806d03e622ac129838702960bf440184eb056e08447a74107951629d41fc82250c6e2b6c4c186e1153e08c46708791128a250c4a58da50f16219c4488e9b0f9e08cc094839b073a0a3c1cf87a114ba17ec2fc87b703ea01b43b2829f020e094c6ca412987f2338c1bf812904b20a0c12d86e707a21f742ba819f8c26151c5f241298ac60dfc1c082590506096c27583d1108a23f440382d90e0e106c02d819f025108ce3c886e10ba613dc2f387a10f6e0e6c3b2837f0506041a118caf90bca377a0c8caed15ca126c5604095894a2b9406380950023290c53a8591041a00420a6c7af15f1025604a8a8b14862bb45728637094a002c56080c7003e2b6c53a820d02360f9420083ff029a1f2466089a90abe158c2b0861311d223bc194830f002a2f74448886111361ffc61e8253036a39d452e8777010233ec078414d803e2b6c04a8a8b15ca290c3478ab10d122bcc0c88a75018e046c1ff8401041a104c0058ac115da260c0a68a5d0f5e2be42f28599046203341dc8bee84631bc437987e90eda0b2417887d51096184c642803705b634ec4a284ab106608ca0a6c00b158205341b38444829b2a2c0058ac1003e2b6c0a68444832329d4521833906921ddc513814d995e326208dca4315ca29d410684a515da3aa463b894506720d243bb8c71144e0efc63687e117aa1f7c64c83230cf61a3c23f823f063e2ac204aca4315da2b9431b84a500162b04063898314ea0fe41068011012a2be42f289a31e3a2c9c8a68c770756252c11887e9023613aa04ac7af229a1a24579401194ea2a7c1a18c768017031c00f8adb15da1b840a6809515f227ec37986f100162a2c57284a5002219ec3548a43229a29d2008cae515f232fc3308ab108e6004452180b70d1e36d461b833914ea0fe45ae401195ca260c01d89eb14ba0514003829712863aa464284b68017025457c89fb029a007c56d80c715da12940c88ae515f21bc437986e10016290c008800f997e2ac2005cae50c6e0dc42b589830dc200ec3548a5d05fe002c65480a501d2081c4a28943001e1e2a103c7a51d52182c1f285cb072617cc7d3400f8c6e1bc43798baf112234a43f482df107215a4220843f13d1002e52e86f10de615ac4c186e111d22ebc6ed8d29040e1fa4005800f102d004631b8af90d1e0a445ac801110990ab61298e74802315ac4c182070016003c008420796b2251c3d28615190a3aa447488910c6e0dc410381b108821b3a148c6371235081e31b8371130623a45ac8baf1122251c3d28ea9190a182c30a81b10d9e30f425f88a30b8e017c1488d2914b906c6156842c802318dc2b480111032227c1038c45198223a430a861311223cec194419195ca18dc57c8adb0dc23bf44a2894318e2376c6ab85670322290c65f8ab10d1e246a0c8cae51dfa250c5d78adb13061b8401d86a914ba34a43f483a30362064417f8351075a1684513866101aa11cc2c28e8f017d0eb656d891d15610d467d580251bae259217fc46b0cc10646035806713d502560a6801f15b61b840c883c50f421ebc2e98cd70bea03dc57981d90c1e3e5c4a28c71039202540f98ab11c56153c2d08be5144e066c06a836b07a507265728af315da290c5df8a74832306440a6801f15b61b840e487a083232a2c0a6801f15b62bb40638ae50bea183c66b827b1c4a29742e989830c6e1d1c3d78af30dce31944a18867114e224450b88af0d82130c0c88a19074a127a0a6c01f15da031c1f1814d15ca129454f83dd12961f3c4a489431122219c4a2885d144e2a7c56d89830dc229d42c882ff15162e6c521879d14ba2c1c53e8b7706760f1c1ce83ed1dfe0fa40578211082e0dfc36087b70eca32fc08382d9156213c4422848505e2184c29342ff8b2229d431b8af9153e2b6c4c186e113c6297458387b7078e3bfc5a58765020e290c2728d951f46094c3d0882f19ad05361f18af9003e2b6c07c814d14ba095e712818e829b2a7c1a8814d0b2213b20a6c3e315f2007c0a682ff153e06944c186e104ae0eb427885f50c1e12945f2435195da21f45ce8591007105363db8a9f003e031c1f1814d14ba13dc4c1876504ae2a7c52e8351034a2bb457285910d69053627b8af9153e2b6c4f18a8b07d61edc1d784cb029a056470244cb8eca260c265828f020d132e54f83eb13061d941d781071022))))) (q (q (q (ReplayFast.packedGroup 6 0x319216bc6e10e8a24fc788422f83ba0b5a01fc907092a03445798a5d130601fc24b86e100421ddc5838339212208bc01f838d03b210346c282c705b6157c3078e9f18ca33f44a28943128e2b941f08c71114e224466184b104fa199216dc04b0dc20af456085f517a61604036844f05d20a6c4be824711ba080c5be8be715c90af624a89830ac61584572822b057a2f6c4488b890ca238c40ea8843161d0b1e17988af110e213471f890d128623743f3876918ca2c9c328875f0d9238c46f6825983aa08a201fcb070eee008403f849701a2241c8488af314ba0ce4595803f13a625bc16385fb04b10b1e179855f0c1e2b94142c62f0e7a34e212cc9d30356012c05a8cf7058e2e442c785ca845f01fc0688b0282f72f6c5d7822e81a301fc0108341137a340403f80210682264c74480d1071a36f46e0849500420d04530895700fe125c370811706e205b47458c650656183c52b8be70b2e23a44b78bdb0bea387c5a1416d928a250c4a387d1114e22446618b431666165c7188b6d0ed21d9c6c68439050a331c15181b50a8e222416e84f4822f255c6508a4b07f235f476b8d65128a250c4a385470a9a1f443c588a71122330c5a1859708822db43b48b73198e096c16e40d19a021ddc58382db165502d60998e7b02da034426d802280ff1ddc03f896f016a24744bd40b58b3e02d203fc777022e25ec355807e822f166c05a407f816a1ddc2b58a1105ca2c1c19c809f035601fa04fc04b19ee0e7c08b8019013e059c51240b585ca190c0108777160e0ce452e82f3067e289c48382e305de1c6c395871d0e122be40d5831f071a051451389830dc208941c384071516001c1d38c7d21ae2ecc4a18c15126e05ec12a825b04b21e9c5e3885305e20ca436187f3103e1e2c0f084ef016a152a1c3c1ab05de1b84219839b0f2a24c45ce84a50f4d0b8e3d8871105ca0b8c1f28907160e008452e833f144e2edc0d581d907b22bcc37087a7128e330c1c3838f15610e1e0108a5d067e289c3bb8b070672012c3558a25073e0062171c9070e220e34583802114ba0cfc5138bb7035607641ec8af305ca1ddc19c843305960b8c00c83870a9e2ac41cfc0f519ed00366be87a5001a2a2a1c3c6e10ed60e1c47a435180961aac25e42e586a21b840108777160e0ce448382e515e62974179833f144e0e7c55886ab1eda1ec43888bb7071a07640d5879b075f012c047848f15ca01043b984bb0a6e0b2c491853f0a521dac2e488c512190e7e1a8839f0e221ec21d6c4750c590e7e1a882e50042297419f8907160e0ce41c681d90f622bcc2a78a270dc22edc0d583870f4e251c661838f98aa1a1c57243878e4a1b841fc831f15160b2c3cd876b001a3b02172cd0105ca0d4474480210682241c5db8e5914be0e340018a5686a31b8438d872b0e3a1c24483838d0eee1aa458382ef011e00841a88a11008234021a8c33914ba2be419f8a2703560bf418f861b15ca12947548637182e250c6b085d3000e12fc2e4813315150c7e1f283f908663e9c54542fd894a0932010ca7500423402175c4d30b8d0ade3998f7a831305d423a40e587b203ca010c02114ea0adc3bb8b0701ca125c3558f6d0e05040e07a81a90312267c30e819881cb29d43218c5d07ae165c4e48a68804329d438182eb089e040c53a8a110eee29bc15b8e89160e00840d589070e7a01fc24b862f18ba1a14025849512b615ac05e858113920e3466e85f501ca31ac37c42eb856e29d45088e89160e00840d58a6f120e1cf403f8c5d092e1a14175410394ea28443bb80210096123c17e84b50a5a164c08185870e050bf615b8a7514223a245838021035629bc483873d00fe317424b8685089e0bae17580bd071a33742e68b430c4a35ea175c70314e901fe508877700962c1c4eb86ab047a01b425e85050cde1c0a010c2b705fa317453782eb14ea28443bb804b160e0ce467b81170042027c2c08cd704f612b41f2807e813f027c3bf407f892e29d415b8e89120e1cf43428a11092a256c583856b017a16041c68cdd0bea3a2c3078f79128a250c4a38e030fa2229c4488cc3096201fa010c33914ea28443bb804b022e2c1c67b82b705fa317424b8a6f05d63a24483831f00da12b41f28021017a15fc1c68cdd07822382010c02108f50c7e2368461013e009217ec2eb14ea28443bb804b160e0ce4355823d144a33dc2958fd885d729d4172ca110eee2c1c16dc9d30e050b1e08b89230046216479684b4856f2c1c3bb8a7514220ce4356807500960bbc12881c5056d0b1603a86ad05de0b1402042b7809629d42cb8a69117e044a148c6ad05de023c020428f8266008a00fc04b08ca007c11e42838d121a145214267860e3222131c407072508ce07485ca8463157c4c188a7140e38745458119072d06ee0238349047104a6354812883230a8412e41298376290a086c33f144d041e30585ca818f2c442358b111dd614242d490e102c207bc122400b80162bea04ac6630cc22464284879f0912173a00fc1ab0219002e00580c7003e2b6c57686e115ca129404a8191020e04a43da81b38c6e1edc3548ca9028e182c24088ed05ca250c448819f036617ec2fc879f00da07cc131829e83671e840118fa3097e13ec367878304a60b1c1cc419f8b8203a43d08cb51f45051e3548ca9028e04cc07484490cc2) (ReplayFast.packedGroup 6 0x171a074c3bf064e0c8c1b283bb072d03460058aed15f62b9425288ed0c6e411c62b8bfd0d8e352430a82ab087a21da062c6cd0d921d34263407f9f5a0212034c055165100fe09981a9137603a2010c07f06722c1c3bb80d1007e01a4148814d15ca1ebc57c86b7120e2ac41778a5d1306008407a81910cf61aa424b862f0ce6066402c80c502ba04346908329052e30bc38081dd1265043601f81a900fe2c1c03487af15f20a445588a5d01a2250c0038a8b13a2009407480bf01aa04320d4c4db0da905ee5f5891108fe120c1d180a509b62c64226415d87fe1d4c1098914818b34a44988b9d069634a44988b9d1a420bcc31789370f16214c3e885eb07720514339832905c20574319831716f603142b4415d90761adc70c80b515160fe443540598c5e19cc57c82f3130617643078d9902f601641dc8d27183a24dc49887530f162e742b385651a420054194815d03aa1f8c41d826082f7183c31781990ce605ec49b89451a3e348415a807082f718bc0cc87d102f61c040ee865082f70bcc317878b1b320b2415d817b108214bc3a9826103aa08443f6419994662c6c628417b8c1e09343d2817b12890646177821e82f731c431786810dfe1e2c488830082db1aa416b40f58f5e2be439985150eb20e1c0d480f51516101c219839b02da066409c85d90c1e30720b6caf90c1618742ec8c1c829b241c03f802114ba12940b68a8b070e01a4583807f029905b603f8069160e0534483807f094a2b94034800b071a0a445588a5d007e00843bb817b15b61aa40bd8adb06e218dc1798983049a08bc4a289430f162ebc44888c11a5222743c98e270d920b7c164816d1ba621040c88480845f09343d388ed0656182c0b68793175e23a4823849d17a905b62e985e502da2b020bdc6370d0205ec4748943045e411a148c777160e01a4177807f14ba00fc068802106721ab416280750082107c3c1850f043623543d782910aae241c57c809f03fe1b5c252838707222a2a1c3c0071ea1027e35689d71c7a01b40d5809e86830ebc04f406980d21ec2172c4d322b9040e2af828480d32c1c01f806907ae1e841cf80d10eee0b940258b070672040c66b82e906322c1c3bb803f0206335c1cf849700fe22ac0e68c2d00fe2c1c0688103120e17d4307839f092e2bcc05e86b1001631847044103920e25bc1cf8497160e01a403f877701a20b940258af300422974179898306720e3c2fd806d05d20e1c57283190e7a18bc08186150c2610a473f8a8b164e2514638878b0a822f9a081c77700d217ec036803f160e0ce406882e500960ba41cf83191156073424b807f15ca18bc579873d0d62040c1a087a5128a1f447ad4341807e2c1c03f834101060f0475b801887a73adc19f43c18bf601b4047833e871f173c0d5838e873f2c1c03483d70eee034401f82e50672275c03681ab0f420e3e0b487728683008403f8a5d05e60e346c28cdf18c901a61a08b0701a21ddc172803f067201a44e48387085e1e8218cc50f06310e1e0258f3119ed0d06483807f0eee00fc1728af30042297417985fd0bf214244b7855f0c1e2b941428adb0d56198219fc26b20ee101c2e18968863f245c01142e5920e1ec403f8ab115e62c1c1728a8b078a043403f8ab115ca1a1c01f8b0704921e841c6800b0f4617d2172c07f1562153c572873d0d0e00845838c870016092408642e38a5e38541e842dd9e2234844ae87a485af0bfc65480d507a508be19587a6816b1b546b684d300d901fe010834114c21c0c03f80b51b7d05b617f8ca9046501fe3c6807e822f17d43d0407f8e061ddc010834100fe045c2cf897b123a26f208bc703016b1ddc58382ef01a2167c4bd86ad011701d44e988bf083e01040e2808b004a03545f1407f960e1ebc68080d10eee1254010834114c23a244ab803f160e20b405e89c9092e1cbc52b838d12ce40f42fa8efd022e0dc40b6403f816a1ddc58380d1007e01fc19c82ef012634020f3c64f0cae18d41458778816b2c1c3bb80d1007e0ce403f82ef01262ac405a810d8b2a25ba05acb070eee034401f87af120e2be452e833900fe0bbc04986e1004204343868d310356037c18f81e7182a1ea41cd83a712862a2c7df85f70169079e305860f0bee171c4f8858a821b2c1c3bb80d1007e1ebc483810d15f20ce403f82ef01262ac452e8983092e1b84010838d045e237447187d1173a24e43e181e70f4908be4be81718d022b92086c0d1007e113c03f83390eee2c1c177809308b2043457c86e1004205c43868d31120e06ac06f831f0b16174c2fb82298f26183c6c9409380961ab4049829b04a105c6227807f15621164251849901a200fc0868af900fe36141c68a5d092e1b84483817b11d2315c572410d93721602068c0211422043452e403f80fe125c370802101a22974579803f15621a5c4838171071a07646c282d70a9e08a20b8cb07007e01fc068817108b202f43d84171920e01fc01f869701a22ac45798a5d092e1b840108777044a2c1c209854f0b2a2b0405e8af905c63c446908171121a315416e876f0e8624dc17887d1108a08bc32b417197b605c2171c94512861f440b8cbaf02e2195a16ecaf314ba260c209854f0b2a1dbc56080bd15f230bc5198d290db108a676b8c550e7e243c486890b03aa07743e88891173a193c3648e310452)) (q (ReplayFast.packedGroup 6 0x2b94252821109ae35820b3cc1314e9022601c85f50111048e0b389450f96168c01c8b070f1e19ec04d8e5102461f0450f4123824603dc29a416782ce183c04d89c91f4600e45d483e504020c3409180a282cf026c01c85f501520226091858101121612091cbd30b0a3e8c06f818a815317d43db870b0f4205047d1409ba1aa048c01c81710136008401c856b014f183c54f8a8b07d629741ce898114ea059c4a989451286252c37b885d08a21f3c05380a907d2197a04dc56b0072048c0b88b070c1e32842ad8981128a250c4a5885310ba1f2c43387cf0646168c3c7910b0b3e1a4c04d8a4f1552299c1128353073a42fc03283131c1e342c3fd82d882e3048c2fa85850b0227c417c41238f220cd401c812306de0d0c56d896d01f229745588a9f0f6e1c2c0108a750b223c8c179894306f213947d1824b04d630b40b8829f9abe2d1452181cd053d0de60108a9f14ba29d4791894b0f9e0bcc4a28853002e15ac616837886e726ac4fa436f824600e42b5834315622b6c0058aed1b0a25b407c8a5d153e008453a85911e460bcc4a289471296214c3e7801706f2115c26085490bae13e21a1c039160e0d0c4a287cb1b861e3a1a1c1230b3e19f2091c79102460cd657d82958b460442091c5f50256187424083350c160a5456d800b15da36141a189450fa225b401c8a5d0bea16142c080df089e062c32a839b1f4607742728122868712943d243358bea09c43db83730e16134c7d2429580722c1c2fa812b0c1620fc4b6858501be03040c5839b0402251442987cb06261e3c1798d6882cf2a7c0938a7516fe213a0a0c4d3004600fe01f81390a2902fe57f839680631604236803115fe02fa09ac9f10db903662c089ef08e619647d240bf9f460a4414a87a081471614018caff0146059c1e6803101b1028e00e8e7b00ce0362044caff035d021675b84dc80a7059c0af81af0b1100e601c8e550bfa0cd201cc039011202140708327014617d466b85ff0bfa1edc0f5858700a6118c01280bf026a05042c98185095100e604280a31c4a17d401c83430f6e0e7c41285ed0ab61e3c48f8b9d175241ea051c0850f421c2c3db408580720d0c3c8808501f2038428180a3071a0eec0e6836f0bea161c22783af07822b7c0888e7d166e08621e0cee7203a2ea45f98478875f0f94772855a86df3bac042c085071a0dbc0f88cd686df02142c241af804636042e5408581120e340d785f50f6e00e41a1808520f60ebc4a287cb0f1e0d862f68824810b15fc2fa89c901ee232c64580850d5a1234196855509c211320d7c0e303170d843d0413f86c22792044d14b19ae062c38c8e250bfa17fc2fa87b712da03840298b1113e2265405140539a5e09ac0d78053011204fc26e83728317452c71285fd0bfe335c2fa8039068625b4070832b01362c4423b818b0f1e156c48f8b9d1752356a0c5d057031606ba0f8c32703d60c9c0f8836e875f183c810416b9e9a05aa1c7c6230b110cd677587b712da3a9419a40398f6e00e453a8a9f15f60e3c0708eeb0ba617d466b879f10263c8c3078a43128a250c42e88a7075e115454543af84d606bc4a781190ef63e1a1c7c59115f600e43858765071a29d454f89830686289c0d2838f0bea335c791860f04f625144a1894b10ba1f3c20e8ae5073e026404186291aae342c4058567042214ea1cfc70b134e1e7c66b82791916232c1b7438f94ea279462087a101322a2c1cd881110fe21f44338b9d07023c8c08c84d3004500e657d87b7007217d453a8a9f1e4625143e88cd707b60e346c2800b15b60e3c588844f0caa0734051438f94ea2a7c01c85f51e46252c3e789431122335c4dc83ef071a2b6c1a18a27034a107416583db15da002c57284a51a92263c1298a4303e21f5a01cca9f068629d41f78aed0072252c3e78eeb144e069420c839b066b1e8419a8722871b38940b589e301c62edc62087a108e6188a1b9c5151f0d0d8639187b68317062c09f4343868a2ee418b432b87b61fba191cbf1153d0c5e1a189c1153d0c064ce8b2515f90b5e3078cc885571984333867b039a0dca054c0a9019d0a46396824a84ab40744c18adb15da002c57287350df1092e0368cd70b0a059c3d0421f93060c3c00a824b112a311433c868f090d073e0e7860f04a9073e57286b71192087c560800b13061e944a188a71122352412982550abe17540e785b7151604641e2839684ab2bcc57286b700162bec14889431122160c25f894518e21f442fc821f0c6e171c305825514ba0f543d0872515b62c045c4865117ce33f422c8227006a290a12ac5f915e62b9435b800b15f60a444a188910b0612fc01181190b8e182c4648d49128a31c442987d1043e2b0431b84e50826095454590110e4a2b6c5808b89184a19445f38cfd08b2290c0e682030596012c1b5824684ab219c4c1825504b6340c6d0836109d60fd4671429195e62bec2fc8c650c16171c2809011151635f453a421f8d6e002c57285fd0f5e2bcc39a821f15f624344858891173a160c63284bf0f7508be34387a2843f2bcc5e98ef5156106661ea900e83230f5c2fe83d5021a25143e5802117a6160423986970f1d04365d485f50f6e04341eb87a90c1613f42e3410d821a1ea20a6c02316ca0e52086cba90c160432095cb8b0b8d04362fa87a10b9604ac72140f589b2) (q (ReplayFast.packedGroup 6 0x165c4b58a9315764114534818d032e0c745ad83ef128628dc0538a0514a1065e35e853d1a2e14c44b58a930f8e2aec8228a69031a183c18e822d0d1a0fbc4a28943129628dc429885d11221f3c5028607141a0bcc75383c7002e08442b389e709ae20f428b418d95263c8c534418b816e0ae208fc0390d7a14c43db802d0a7a345c3b2818b0572165c5498abb14d2047c5ad8a05146d062e2cb87b7005a1c6c01c8a930f8e2aec534822d03661a3451b415b8e3627942fd85f900da07dc4e58e98828f069442280d481bb1c6c0a386a9195212040cf82bf07361e7c64881af1aa500b601c802d1582002c5768d8501ba165409fc039158217542af8afb0c1e2a7c4c187b70eca164453a87a9189e3a9c4a189491516297445388911d360b0c46983cb0bba38742da8119098a130c1cb840b04a6056c3a786c881bb00b457d8aed15b6361401c800b15822a7c4c18ae5094a16642c88a7502be03744c789451286252c2b085630ade1f4442e88910f9e19546a481b504fe13bc1e8865d0ffa20f4582833b16ee03c41f48e4a81bb037452e8afb14ea34fc0af40dd95f62b6c54f87b7007229d40af898f128a250c521878b112202646a483cb01ba094c1cb813301ce04fc0f881a2805b00e401686bc81bb0f2c1b490ab1f660c8406e85f9099d00b601c802d024105c661d8a6c805b00e42cb802c82cb01f41be884b01a900b655c8abb0f8e19fc1168a68805717e41754029805a00a40158ee912ad057e2c887a6825b3b3452c412797ba30fc457412386b61afa08fca7f14a21f1c1f580d70511043e30b851b0b6903de0c0838881ab10745008418815306f410a40658c622cca029c2730a3100e6032803909161eda01cc05315f600e452e8a9f00ca035438887b701522a2c17a839d07d603dc62d894310ce0dfc12986dd0dae3adc3ba82ff0cc211cc26e40f78072014c52e8a9f01522a2c1ce82f500ca03543db871115f617d46d88cd5071e11ac07b8a4315ca2a7c1f584550022216c39988671bdd03de38886a913d61d046548131132a172c2ac8fb7090102a603280d50f6e1c440298afb0072297454f8ae5015229d4179880b14861aa43a0866103e611cc66b8ebc81ab014c57d803914ba2a7c0058aed01aa2a2c17a83eb15ca129465e863714fa35844a2878b023212fc2d985f5004503560298afb15da2ac401c80f70042035207bc05315ca00e452e8a9f14861a3c1b68a7481ab014c57d80650f6e12940058aed15ca18dc38d80d51dfa250c44886c70072297435482ff1952029457d8efd12961f3c4a2885d10a62a7c4c1859114ea2ddc1e382f30422005c26b40d5823e019205dc16519ae1c443d0839b1f4611cc2c480c10555014e02980650f6e1c6c2cf8cbf1521014e03287b70e3632fc06a80bb0f6e014c6ad80650e3600e458380f7109e247c3c7910b0cf63dac61c40f78c1e2e744c0405381aa02ec03287b70e3600e458386430bea1e841cd8cd5021e2484493892b01ee2f744338b590f9e2ad454790bd1dda2ba43458c3907d208943548581039a1d0402981af15e201b408c874b0e9209ec1c2830f036a3a4a087c5f50f1e25b433d89ee81ef00e406a85f500ca1edc38d87a119aa247c5ce80f70c16187424090210a2a1b5c132824a81ef172c2e3815f13d9035603287b70e3632fc6ad803900ca2c1c3db812301aa247c5ce871b0c1e1ea43d2812d07ca1ccc0b38c671ada3e8c1e7812681ab1c6c3c7896d0cf6036417f80f701aa043a096cdff02463bf44974127938a34dc3548ff4824b0bdc0cb412380ca1edc38d811f8bea06e205dc0650f6e1c6c01c860680ef01dc39d86ca814f0e7417a8bdd10ce355c4578c39062642fc1bf8567023e06d42d184110ff2013a04ec2f50a5e180441e8f5d0575026e2cf8486811316042fe880e80cb02240328adf00723bb44418a61151e2a8c1ce821912422f7418980c115f630e40ea83530f6e1d9485e82251316161404e85f480cb022401c856b00ca026c01080a68137026c01c806514ba2a7c0448a8b073a0fac2fa8585018202ec30587a9128a214c09340bb8bea16042318585017227242e58119211202ec3ae812d14fa09a415b4065811200e458381230c1e019454b8981128a1f2c100878e80cb00e404481230c1e05c4583856b031625144a1894b10a61f2c43387cf171a1e3c2d181cb05ea0fac1ce8c39217e0194189837f036a04941518e0f0fe620e41d18d591c31062e04481230c1e26020b8cb0714aa0a944a287cb03161e3a091c1230bea161401c8b07011205c44a288530f961e3c0c68a97040319fc54c418d80722c1c3c780c10112063465c81cb950619fc542418d94aa062e33f8a5682e3182c4c04123813617d42c084630b0a022405c89c900722c1c2e58119211202ec3ae812d031a09a40c585931942156c7bd839b053211fc39981cb040616ec6bf8ce08113022457d87910529022604d803902462b6c4e48fa3011202a43db860f0e162b9412587a104d603dc0b389451286252c42e87cf04f618bc3b2860f14ba2a7c4c180210b2229d41798a0d1d4e0fb411a829f0422290c33d852f0a6a21246a28a2682cf1ea41f283fa8113026c0918039153e3614044860f02ce25144a5885310ba1f3c3078aed0016297454f89830042164453a83c705e6283475380170ace) (ReplayFast.packedGroup 6 0xfe46a540a38486209408f80a30012033c5f68b151242249c48f889116b22e7409481268273157c2ea88c682533a2c39b83e5055a2db2093c961084e40741ba4121962a247c5ce8921112228fc6328e311d8639c4307859f16e5047e0518371019e2fb44b0800908261e444c6892117ba047c4bf8ad915d6290452d901b154a076c1a7411f819e25844c6892117b6028c08f8a6d14e23c2c524411f8a7a033c4b0898d12422f6c051891f173a22445ee8bed104a04341f28009078a2584014811f0bea1e8401c86e1081a053451f8a591b0e2bfc625411f88020ffc307812d1c720b5c63282dd05e60bc46d48a3f06aa1244102410780120f1446f81068147028c29e411580120f1406e85fb0bf201b41358d2f072e1094764410780122ca469780e70525028e05180f58bea0372051c0090202033c4b0898d123e2e740518248819f033c29e408d9ae63c6469e82fb07f20232053c0a7157d006607a85cb02720062079c0dd001217ec2fc8b2b00da09ac1e940dd80120f143d0801d051e136436884071cfd033e412896d01ae008406e8243162a247c5ce86490bea033c05c40dd92da035c01088250f82247c5ce80f30bea033c06e40f3814603ae3078f7081bb16147b88aff020d035e00489c919d1033e0188584814700241e280a30f36183c0b340b5816a2ae2053cab910aa029a065c00907aa316205acabd14a212bc80240a7957a215c745403998ca38c4305811c805b3194745860b07ca171c59889fc8057102c3fe832901e2273a00dc21104c21fc200bcabb146e2afc82288ff1269004659785508013002401c801b004200444c18a9f15f62b0453a8a5d0c1e1754791855f05e6166437b8ea7128618a40df88a70b6a387422180af02ee104440080f0802300e435e80390242006c0108011002e00243db870b0072345c2d186410c0e1a9c3a08661039a11942cb82f307de25ac0c68abb0c5225144a1894b1aae1ecc10888530f9e32a45fd83c7014a1d84067401b8022005c00487b70e1600e4603801b153e2bec5608a750c1e1754791855f1286229c2db85b50b32046425f8a270dba397c4b8821d0a2a1d640f1826f07962f045ef8cad0b2a00ac558401b80361edc008801700720dc426a81e28037004400b87b70e1600e429e8d1705721a9c5e689e5046e1c5433080f304e611940b08244802f00243db8039002e006c0168afb15822b6c53a860f0abe30b4627402d8d7a0dc43b280a6802f005c54f8afb15822b6c53a8a5d0c1e157c6168ea6802f005c35e401b8012004401c801b153e2bec5608a751516183c2ea855f1e460f2c4a188a70b2a16dc2cc8ab10232289c5e08e7b057e2f2420781930057164c2468ed2803700e435e80090072005e00b89450f963a0200bc5970319002600880170f6e1c2c01c80eb005600b452e8021153e2bec53a8a8b073a00243548ca9132e1d043308caf039a07cc23289eb18de04c4427811f173a006a016c039024200e43db80110e16005c075802b005a02dc3548741195207cc4cb866108ca32bc4f58131023e182c2ad86bd0eca268406b8606805b00e415c402b8e16078c353897109a643446208d9101b9005e05a8adb00722b0457d8a9f00221adc2c88a75005a297401082f3005603ac545839d0f52032c4a289431296214c43387cf185a32446ce801719c63a6c49240eb8f6e0044385812700221edc385803f01d604548328bc8822b3e8c1ca826b01ba1e82015c0b514ea00b452e82f30042164456d803915822bec54f898300221edc3b2860b0c2618540158ae50c5e03ac54588d7073a04a44348881128a0dfc20b8cbd055e09f415489f881d71c2c01f8fa3023e09ac1cb402d816a29d42c88afb0f6e0044385802d151603ac19c8317022a17e426987a1073600ac3d4831f128500ae305802a822b1c2c72a8c410bf618fa075c0b515f61edc008802d15162b6c572862f013229d42c8803915822a7c4c187650a7a1654558813f0f52313c4a2894b10ba1f3c4ec8d3d17360fb410880eb148613bc1b4804b108e04540cd80d4827f02d401c8ac10a7a2bec3db8011005a2a2c56d8ae50c5e026453a8591153e260c385860b0c4e184c30a802b025239546208881128a17ec20e8cbd00da0b2c39989a5035208fc19587db064d04a642e878b0a822762093c5f90281047e01585cb01bb17ec03640b58f6e1d9401c86bd024202d4053c597014d02d601c86410d7a0fbc2cb87b7002200b4583870b007e00e435e853d0eca25ac55c8a69157625d45288921123e0bcc5ed8bdd173a2cd41f6833116963e2c06e87ab0e6606a44e882450169037649587cf0c16184c30a80dd05c213942d188011f4603c42e88e7b09b6029206ec6130c2a0592053ca9314d22aec4ba83ef068e248448f892b173a2cd43e78a7f051225e45cd8e491ce6149408482f1028d00b6385803f079627941cb85fb0bf22402008c039014e2b040058aed0b2a2b9431b813f014e2bb43db802d00722b9431b8ac10b2a2ac457d84a50a7a2a7c53a811f063a25144a1885302522974179812700220e7406e8a8a8253029c01c8ac10b2a2ac457d802d094a2b9429e8129140a02640084129805a1edc0538aed14ea2bec08f894518e204a401c8ac102b6111208fc0a715f612940af40a7823e1edc016871b007214f468b86bd0a62)))) (q (q (ReplayFast.packedGroup 6 0x2bec57681d900162974579800914ea2b9458082c7004a12544e483d7006217d414880270f42019c1b582da8063002c5768ae50456260c12a860f0ace15942438cc1112608442054025802e2bcc558822f0bea2b6c5798ab10d2e04ac3058cc4803f00943888017003e290c57d8a5d15e6260c0108a7505e600c4560904f0112404430785950abe175404a867b15ca1cf410687a50f9231dc4a289430c72100442e8c71114e020433b8e1d0a42043c057820e8063005c00f904f002e009400480bd144e1c441e2901119ae09ac05f85a11bae2ac2012c01714ba007c5218adb03b62bec5798791004229d405b82f3004a2b04572820d082a2f9c41588e8804b005c53a8adb148629745798ae50e7a112a00fc01700622b0452e8009004229d402e87110b2a2ac43558661195216642328a27004a007a02ec01715e62bec572873d05e6260c56d8b010c5e00e40798a8b07f235cc63b8945128e08443e888530f16330c06d8d9f09d610c201cc60f020500c635b801715f6297457989830012017405e8adb004229d41798ae504922c0439e862f004e17d43cd8cd70c1e09ec3d28285128a250c4a3856518e2219c5a28cc3122207346c688ab013a09ac5454027801227241eb801715b62bcc2c085850f42113c01886e117122a2c46e8b9d1ae5005e00b86bd002e002401383d50b46403c5154027804e03e400b87910d7a00e408890bc8073005c01c891d1ab500e600b8af715be1a445308a790042436c4908927198600e44df80270d7a03e456f8af117b61b8c03281d5089e1a443af86311122229c5ee82f313161e442b5859f0b0e160408880c10bea2a3c1898d59074a2ba403b8061133500e600b8027019e1af2013d07b002f009c01c8017010a002402bc03d1a2d0116004836719321c942fc9010802f011402b808d0c82165c00b4057811a008402280570072009c00480a713ae10d405a80b9128a1f2c21b878e8173266430585cb0b8e248c79689b5047a0d4205ac009008a3e4a053c0451a2d023601380570112011401c808d03150226388800901ba10d42fc8088811b002468b89d70d560232022c0570bea009c0228039017217d406c40458bea002402e8db107ae11cc269804480af015c01085971a1e34d416b4057816a296c05d802704ce029c01c860f1d42223c2388057132102ee05a8027123a3a8205ac0bb0042039401c8027016a223c238842700ae0b5a05ac6a3016a0b5a072c0cf007102ee010802700ba247405a8e5305ad02d639b892e811b10d404640a7801201744e380850cf6296c89e80f501761ccc16b4039807214f2051c00907aa0fc4212839301ce04cc2ae8bb7086a4042044c33f09b2180a01cc02704ae00e2042ce2500120f540b587a08073009c01c85f5031d00e60428039009a009c32489450f9625b423880890cf62632042c0270e220024124866f08e2375c4e484210bea17fc3f28f1f010902360728db080bb1c440048941049100e629e8027105a25b2015c1cd17f500a61dd823f03f601ac36e85cf09b5007600483d501c617d400e40278012028c01c8027007a3a82013c03904ea00e40148027004229cc54483f9014600240c8802a805300a401cc0390146002402e803d2165017601c8a6d004e2a0c1fc802117ae2b5201cc009014600e401e8d170332002201cc02700422c5448f8b9d0072266430783830b2e029a01cc0390c8200e4013818b004e008458a8ca1007201741128b151242247c59a8b9d10ce39c47888e8506520c3c4028829011a0ae202ec91f173a2ea42cb88568073033c0514027814600240138039007a0c6c2154039804e00e45398009078a028c01082750057296c5758ad900ba258480d802b0dc2045a02ecaeb15b200241b5805d0bea1e8405a850b0b3e1cb455782e90536012c1238203084e280a05ac5f50b01017656c8b010057183c179863112fe03e43c78cc91242247c3a68d59115e2e7459a85671a4200ac0ea8b448073028c004813f004e00a60518009017a09d2013c0090146051c02e802715ae29b405180210052258451d898d124e2d645df8ad4805335ac00480291f2600241b58ad7078a17d43d0859f1552012c5e9872d05d20a6c1288247005a19ec10184a7128900a658082d6804f017405180f9001204340a38691001226344908bdb004e165c05a40278d2200844c6892117b62f74014891f173a22441b8856b024204b42fa803914e229647388026825b0084348812d1c72382c0138a70821b028c004810d028f00f4093c31b1a2d043602e8021162a247c5ce8009024e3e4c00483c50bea04343d083e5081a05345988086824f2c5448f8b9d0c9101760518009027e017405180cf20a901760518009028e049c051815b00ba002405e864082b700245e18e3516560eec73a8eb7080d0176051812706e203e40ad80f5162a247c5ce8e710b2e2c544908bdd0d222f6c014805c82b72c544908bdd0d222f6c014837101f238e42cb80cf00bb28dc5288027962a247c5ce8f11166a249c3e68cc312422f6c348800908261e441798f0303b60d541788cd902aa21b41de82870aa6017411d876f1b0e12840134147804204fe01e81011a2d049e05180090b2e12bc08080ce823f120400c40cf817a0022051c243104a028c2d18a12814714f40678bed162a247c5ce80a3021a) (q (ReplayFast.packedGroup 6 0x25dc3b2878f1242247c5d78007173a2cd45198d29185e2a1414b826d120a016c04288af203a18c42df801d029e02243098d63011b147453740899992319c39980a509b61b7c2e88271090102161798a6e80b72e7430789e10bb2053c29940438012104c3b280170ad6297c5738afd0cfe18bc3c78921124e247c5ed8bdd11222d645ce8b3517fa018c04287891f1602241b8804314ee3a1417082ed00fa374c451884104ba023435b801d00b63e2421d8569015a02c45af82b307360f9473d8395014a09c426d84810ba1016e33f878f123e2e74317892716b22ff40318b350f123a14176890305c221c43fc892117b62f747c5870500b60ef418980938b46013a046c00915fa2bbc8578357087e30f2021c0090cfe1e3c490892716b2247c5ce80630c5e2ff477e80431a4229da044c00915ce19fc3c7892117b62f7404287891f16249c5ac891f173a018c3178bfd166a219c5468e7305c201f4404884114ee43fc78c8d3d1d522ea4108825e80871594021408580122b9c33f878f124218bc022c045115d01de33f878f123e2e744938b5900c6248446d862f17b62ebc037892b0f9e01dc0ba83f311e226bc06a40778cfe18bc5fe806307ce01f41da884b02a62e82037c7010f2a0a2c32840678cfe1e3c48f8b9d124e2d64490806707563d82033cbaf0e5219fc3178bfd11b61ee424f8eb0808700245ee8bdb0c5e19fc4c382ed061e240c09288af1f1614bc0ea804316f1000629785a30001019600487b480c317dc08f405d83fe0afa02bc1d5036100c60048add0f1e24845d78795076e247c5ce8891163a17ac2f489730062050c0f284cd19fd01161798a7680532c9c36482810d3d005e00480170052424201fc3b703ba391201ccc8f01a500b60048b08804f00243d840178042005c0048029129a2a7a00bc029158233ac004802914ba2b0429e830508262be42f28adb0eca2bec572862f14ea00b452186ad05de0b14013804b06d6107c18c81cd0dae002c0f68017126e15c44298314805b18bc09b81db041500a6010859714a22ae45628009158625ac55d867f0f1e2484493891f175e2d645ce8b35185e34a464287b91e0629a2013c2ef06d6024a012c3b90bde03345f7401d826634c401f4017910e2374427857b0ca900362e384db04650026004800d0052009c3d7801715f60094307801d0305009600680290012009c3d7801702020214012806e804f00340148085001a00a400483d5004a00e401385f5002e2bcc4b087a100162bb456d8d8515f60e0c39b805d005a07344a18c031122109415686c8807300e45768d8515b6002c0128a4315f6183c0138af312c2319467e894518c231c411387e0805300340148009008a1ebc1ea8db10e223b640f781f70a7a0d9c7e0837709fe142429c404580722bec0128a4314ea2bb40228a8b004e2bcc0328d7c808b00e45768029158200340138af315f6015c08c8061008a028a030c5d50c1e38744528c6480af00241ea8bc1038e21ea014c039004a290c53a800915b61ebc579896115f600a404c8a8b00ae2b9439e861e80af00243d78afb004a25845798a4314ea1e14572873d18e635ca014c057001a0094004806101ba04543cd84350bf60d9c71a81eb00523082030c00d0072002402b802500c214f41668bc31c6a2cac2e78fe1005101860048afb0c1e2b042ea80e9184204641b38e1d020e229c1f290a480af00e46c28aed00162b6c5608025148629d44c1800d15f6009c579896103b2015c030809915160fe476b8d7d1aca151c2a68945128631846d28e9b03a60ff2030c02512c200241ea805d039a38d4190832701ce3afa02ecc610ca20e2c09440578072009c5798ac1004a290c004800d07aa17543078c6519fa3a7c4a182d308b622447a48230803f015c29e400d8012007c030803915f601740128a4314ea2bb40138af303b20194632800d0c1e17d2032c94518e22efc57240618012007c01c8a5d004a290c56d81db15f6002c5768d85004e2bcc4b081d91c161a8463088dd16fa23cc068405d8012007c01c8afb00ba297453a82f3004a290c0108aed004e2bcc030904e80bb002402e801f8f5e007a030cae5196e2b042b0856314ea0bcc0128a4315da009c57982090016002457281c902360a0c106822b0b2a23a44778401002a0c3c5ee883703a21f5467d8db680bb00e45608a5d14ea0094010802715f62bb46c2800b14862b6c0ed82f313062bcc4b081d904121a547058c6105a234843d285630ac223944868613002a2e9c70b8eb5019a0b3a01cc0090f5e005a018c6130e9a3322012c0090f5e0092013c7af0011009601280cb004a005c57d802700162bb40ec80311602035c00b8adb15e62ac401c8c550f76243425f88911c6100e656d8af315621a5c6624031802e009c6c28009004a2bec0ec800b15b62bcc5608e4100622ac2013c0250012009c06b8248804f00240128027006300d429e4027802e3882012c025002e2bec00f81d915da002c52e8af3001229d417980271582165455886ab0a7a0dac0e789d700da06ac4da81690681009e00b8a75004a2bec00f81d915da002c579891d15622b94343822f18aa17d44858b9d0019009600b8af315b62bec00f81d915da009456089cd156236140058a5d14ea0bcc5728b0100720af416340258ad6005c56d801f1b0a) (ReplayFast.packedGroup 6 0x1f419487f71082017404487950482028449b89311c321e2c4328b550292013a044c3a705ea1c0401c8d290bd624c45f783df10ca052409e405d80122be452e8a8b074e260c01580390f2a09040508937018607743e887be80731c0439c402b874e0bd42f580c917dd00060008a5515aa00ac56c8b0115be22c40048bd715ba2c5c48f8b9d0f4a06044908baf0dfa249c5ac8cc312e6321469482a719fe0aec6f682b1112a00e2021c78f19922c7449085ab16ad00ae004800115ba00ac8418a55152e2b7c0218009152e2b744a18a6d22762c32021c00915ba2ebc61a89db14d900ae0008ad5002e00ac33d8ee71b662094018c2ef011500ae004841300022b7456f876515aa29544b9878f1242247c4948baf173a234c6948c8500560b5c30785d916a6347c77e87530f8a13c431685a3031100ae004800115be2b7456a878f123e2e746428a551242001c5418b35002e104c3b289730062027400e8fa71cf629b46a8802b06963a1431c863b0652102c052808d011100c60048add15be214456b803319921854018402b8012000456e878f12422ebc56a8a55002e15ac5368d5100560edc3ca828d19b100ae0048add0f1e2484457891f173a32141a58b351d0a0b846e982f1101a0ca441087f5175e34a449488d3124e2d643e68bdd19fe1a742f4879309e200ac0f0809317f500ae048820d047218b419980fd034d006e179862f05760b24297884103aa006a000c0090f620024000802b15ce295c5748a990762010c4a18a6f1d5a24f4609404380122b9c1d88baf186a276c537402b8012000400b856b0cfe1e3c4908bdb175e30340158afd14c22a8c0038d29012a30d41808a8f0ba6176400e85cb090200244908afd000e2a3c1d8827114f20e641f2845e8057002433f878f123e2e744938b5912422ebc5ed862f0056297c526806f15ea25641f3402b801200ac550867f0f1e247c5ce8af50b4619fc3c7891f173a249c5ac862f17fa2cd449080430f1201141f787a701560aca022c00914ed010e0048044805700ac33f878f12422ebc694402b8cfe1e3c4908baf0c5e2f6c037891f166a2e744938b5907ce3c0c57a8a648003005c02180010056017433f878f12422f6c606891f166a026c0548a79015b348c10981e881530024317867f0f1e24844578bdb175e01bc694809500be228c164890910f2210415d888d04da001c4938b59112215ac054899d15e226243288b53087611740ea87491d6502a6317867f0f1e24844578a8f123e2cd44938b590eca1adc53c80a907ca101c19782b30a22084405887571a220f42054c67f082602a4202832f042214bc05140a98d6e2254317876502de01e428a875717f219c4488843f090e14bc1d1817b014a34c426d85f7051d026e1798a78812b1bfc2f48b1c80bb19fc3c78921000e18bc5ed8baf00de303448f8b9d124e2d644538bdd002e15ac46d8bfd170a34a41f382bb0592017c16f826d0c2a34843fb8829112a210445187a911da09840bc809500ba029c6e98215184e10fc04d40a78aca176426485b880bb1e241aa805d009d025600b867f0f1e24845ed8c0d0c5e2ebc037800711b6247c5ce892716b22ff45c28d2907ce185469087a907ca0aec44a8829082622bc0928085012a08940548c270906320c7c480330146328204ac0170f520f94650809501470074746809d8be61c340a04095806638cc45b40858bb21c5a02ec1db16d22e3c2f8843b074500ae02180010cfe18bc3c7892117b62ebc0378c0d1252234c48f8b35173a249c5ac88a70eca005c2b58a6111b62ff45c2805d0f1200ac2f58c1f0f2e052c0a8801114923a1419482e1010a20844458dd3044a077c329843b13ed023626d860b0ba102165248789145a27cc1068333087e02c42b440118bd6183c2b285b90c5a13242cf801080bb2984000867f0f1e24845ed8c0d123e2ebc021802b1b1217ac52581ed0f2e0e6c463805b803a0e4c15f84070902010626c85d08057298433f862f0f1e24845ed8baf00de247c5ce892716b219fc1f38d2114910006021801715d2000449087c10f1e39441b5867b1b860bbc04a400180b6005c2b58a5712ee2ebc5ee8a331a5230bc15d87f7010a19ec7738dc305de00044a287cb0f82168c20f804f005629ba000c0170ad6295c02d80851b863b9c177867b0f1200041508a6f008239b459b87c08003005c2b5876514ae2ebc6178977146634a416f805b17ba0aec042867b1dce0bbc0008dd3000e2a146e1869904da226441c8297120a209c4488413042e097404e8ae1029e0074306808d07ca1f040d6841f00ba010204ec7850dd61b3422080c4811b247c59a8977052e21d43fe87890eca028a042c4130eca1e3c48f8b9d166a02345d78c2f12ee28cc69482df114e001c14b890504da200c04e8dd30f1e247c5ce8899107222445ed878504ba02140a786eb130a3bec0628373092502165d78c2f12ee28cc69482df114e001c14b890504da200c04e8dd3104e0aec3fb8085042e1e3c48f8b35173a21d43fe8789014705f43068403066602c42d180f0813b1e3c48f8b9d0c1e0b5c4f085670bb20ad43aa851f0c221e62042c78901260d5202dc01714ae016c33d8ee71b860bbc042892101161f0204ac075117e012c020821b0225021602d8baf17ba021445786450c8e1e4c5dd831480b7))) (q (ReplayFast.packedGroup 6 0x24ac5d08baf173a1f3c2f585e90c4218ac7ff88ed14121f12015c0050d7a00140038597005501562748a0e80571d945288abb146e1a343c78927123e1f345ce8b35190a28dc346808d0826168c2cf8a690f660d2c78181d705e21a744ee4007800a001c015804b81522a7a015c02b00010106384804107363e9c1ef8141039a14243344041803a006c73d861b090226cc203875b193900ae1778ac10d52165429e8ab106d601d420f804b038a088c047809f08de26da003c0050d7a01940028f93000d006e00e85d109b2098a003c005194a0ae400385970119001e2cb8007157624843c7802b14d1001603280790002297400280b715f62a2c5218ae514ba260c04880011c7a2ac4347804115da002c252863700aa25144a18c71175e224482388c1003608843644055812229744c1856b00ae29d2020ca43000238f4558868f082629744c180910c861d9435b80410c1e176453a82f300aa25144a189490b4221746388baf114e3efc4698b4b1a52347c039840107fe1f143c284f11a8e0eb202ac7090f4a01543d4400580ca2bec002837115ca260c048856b123a29d404482f315da002c2528637049a015c4a2894310ba1e2c5d788911a522274460801b0d921b1c02f88390882392c40a80b10665015e126863705e632146908ea900ae0ffc170801b126e24e4429878b0fce374c36481b104fe0edc188401b9a52227400d40059516024400284a5070e29d2002c6a90e121b1465482ff08e600144f5860b0c1e17dc09885ca80f301e4032407b8bee01b203cc00100f238f46ad407980f202dc03d408b8f1e249c48f8b59173a13a203dc001082601ec0458e3d0172247c5ce892716b224bc2cf882309d22aaa045c0011c7a0104000808b128a1f2c05cc78f016b167c411868d1555022e307870917521e9402acc6707ca1ccc6b6805503f227141e1839280f72a14518868d0f1e249c48f8b59173a13a45438709197e442a03cc06500f220fc71e800080f301e400086a9011611c402ec59f00b901e603d800100f202d42398fa712da0dac4f580df035602e42c2816d15d22ad42e986e10d162c7205cc36b01be06ac2c2816d0efa174c2fb86e107ca08a205ac0010d52022e4a88ce481130bbc35487090d8a32a417f847313663e9c4f5812f048a0e4c0248425049d01ee00086a91ed901e671e9109000e24843c7859f156a2aac0158a668037230413640179d5223b407b89a8802b35b42ef400180ca009c000801715b6005400d8ae480af15e478782f0803719ec57d8a5d012215ac31786810d062ac452180310036002c57684a500f209341b8807b126e24e449887d10fce2e746a48b6b190a23b47548b730c2a19540ee805680f70dc40488983185e28cc69482c900be0a5c420889700f625144a18c71112235245b58e4b17aa146c21e848680f732144768ea90c2a0ca41ff8a748037289c3178a5d0122260c35b801b00f20dc40208b53049a3efc49b87510ea619b442d894310a629d41798e8506660c3c19480ed05c620ec0ea87ed06220a04130407994ba02445458a750057001c42d83870cda3c62002c091000a29d200dc6b70d021d942098091130619340158a8b0082006c49b893110a62e74757808a8037183c04885d9130600ac37f87010c5e1d942098d290072022442e808b12862524469807900f629d4179801b0f1501e64c1876501221764307807902760ca431680fb139e29d203cc079033a04ec316408b8072183c2ec86ff0e02321415a813b01160ca446680b4811323444a28c85056a022205ac1750c5900ae37f8701000e00ac4a18039190a39cc24f8f0d06510056000801715b6005457240098012031a059c0090b5102ae0048d32815300244a640a780124032009c009002502960048d1a8147002436940a18012317204dc00921fd024e0048aee8123002457c408d80122b0a042c00915cd018e0048afc80bb0024559405980122b72027c009148900fe0048a8c802b002457d8a5d15f2260c317801500162bb42528195007e013c49b893912621f4463887e7173a26143288b6b1a92018c12c87a4809f09340ca862f1466307c69485d305920a5c420804f0c16184c30a85c7065212fc6b08b6b05621acc47b404f91da33044a18e4b11b100fe31782f5000e0e9c1c3891311d2250c0508bfd1352018c73981d511f100560048afb0c5e1d942098a5d15f215ac35b804f06e20104307805d1f7e2d4c12688cf128624dc49887510ea61ea43e8803f0ca2193c0ea801500b2021200ac00915f22d4c49888851306139c2298e110db6159c0bc8014810b002457c898305760a5c29783291a42021202ec00915f6183c1b886b70c5e1d942098af913061bfc02e8937126224ec6388b9d11a62ff403187a90116016604682f10f7a22f402c80090c1e2be42ec84b90c5a06842d3408d9a4229d2045c60f173a1ea444286ff0e02176402f803911460ca46908179014e1c5a02ec00915f21bfc38085d906e21adc57d8765130634a43cb803900ba016453a405d85be202415d860f0c5e017446788e912862ff403180898f5204ec0b9832880bb22343178bdb00ba355c457845d1e2a14ba02ec8a717ba2f6c059830b0612331c774404181460074203861b0081013e004862f14ba2be44c18a8b05ea001c1d388e912862ff40318e73061e) (q (ReplayFast.packedGroup 6 0x13cc04982df1ba606dc45740418092006411280170022010483983451242247c58e8bdb175e2e742f085e30f2a022c56a8adf152e388c30c8dd50765022e58e85e30bc2174c03fce1f0175012600c8017002202b401b80a3039a012480e806121ba194447180b11272174c3c94061963a174c0584049806e1c34024401980c21bd456a876500661b8400b8011014200f468488b117ae0fbc54b82d70031018603080170485018601986e100ca0126008808b002e016402882ef015a00dc057807f1cd6119c268844d044612340248971049d006602c8051015a00dc04a80af0be601fc1728d070032119c4d840418116027400e807500da0afc030402f87de2f5a014c041005d00860108028817700840f3400198120002034c069000101fe03f80008013002400040b98e26000205bcc07000102c63578000815f0a4c00040ad88d20002055ce75000102a67948000807700ec00040a382ae000204fc10b0001026e5948000812f1c5400040958aee000201ac0350001024e0108778811f0fdc000408d80421a7a045c2790001022618d8000810f3bac0004085a0ae0002040cb11000101e67e0800080ef00842b9407587920002039cbc30001019e61b800080c7239c000405f9802000202ec0e30001016e010836280b30efc000405783ea0002028c3650001013e1b38000802f005c032404d923e2e744938b5900220dc455a8a35155613a45564017802e00040938010808b00041df805a805b00b4051835d014901063428fc4807f28dc1af8a1a80230044013403d81420d34052403799d20002018ca1f06ba2a5a016c163154500460328011014e004400b805c803f0104000401b98920002008c0010022006c5f6803d2051006e000801f0022006c1fb896c803700041778339007a1ab46868ce9006e155c236850d065a1e0c2c085870e66174c03f839b0c1e327a00bc03d0001004603280270022005c01f802d0002021401d804f00c601145ad80931d4632fc02e4017802e1af400b8011005641ea00bc0270002005c33d8011007602d47b6801a805f04145204017802e006e00f8000802f1e3c00b891f173a03ac0008011005600ec00d4017802200ac00b896c805700041b38bbc802f0004238866f1bae00dc21185d3002d00960e08000804700042f984d305f22654192401180224154011802f0ab600440128ae9158a2a3c5518a790c5e19fc1d082fb09661e3c490891f125623c45ed8baf10ce3a6c59a87cf00de311c1bf83810e62314a012c011204e008c017802b0cfe1e3c4908927123e2f6c5d78b59173a3034012402b8ab62a144af8a7b14c619fc015878f00a2277c4908927123e23c45ac8b9d02fe0f9a017c001003e004601180111dce39444908bdb181a247c59a892716b22ebc017803115d229e456f8a4710de18bc17d80951b12379463c8b4b052e148c30440319dce39444908bdb181a247c59a8b9d124e2d640188ad5147615b45364031975e1ca40188a6f012e02546c48e7305f639b4309807080632ebc012c729004900be0008ee71ca224845ed8c0d123e2e744938b59150a298c5478a31150637946908c850f7217ac5d0839b076a29ec8078d4a8047021401f806300b2011404d867f0f1e248448f8b9d166a1e9c73985a30211004611280110056008c0008dc3030e255433f8ae9074228842a18834804700041d084130ab61e3c5d88921123e24ac47885d317b62ebc5ce87cf181a3c1c20b84191dfe13dc14b850705390046008804d004600bc33d8b011b8600c41b0402f8f1e247c5ce802f15be368c536402f8f1e24845ed8c0d123e2cd45ce892716b22ebc01783a90756015c5748a79004e18bc17d8765012a278405688af05760b2429789090c79015e033860f012d013654c8a971546258c33f8056804700040118dc3008333a401bc5f317a5008e000804d06ca1e3c4908927123e2d6401b8ce900d617cc26980410046021c160403797b6303480e8825173a00da02bc78f12422ebc394891f173a249c5ac8024809b00040708eeb0bee17cc4ea4011804202ac53d8a8512be298c5478a830eca18bc33f878f012a2484493891f12521f2c5ed8baf114e2d645ce88d300de2ff469087b9028a17ac5d081ed183e0e6c0a8814b1a62013430780110f0101360008365064233a42698994808317cc24082ea806f00045d78bdb06062b84578806f004900be2ec8ba0805702ac542895f151e2a0c3b2807680430c1c000c02700420002012cbaf1b1239cc1f3401b809a25b43538dd708e219bc0b484bd0aae02ca00bc6e11639001e3478637000e23a44a18c6d1a8e005a003cbaf11221e4c36385d30239001651b8abd0d1a022a000c001000a001c05b802b14ba2bec0258a8b1582260c04885990b2a0c1455886a70036250c5d780410016389a00dca7515621a9c04885e514862b944c18c851a42006c576800b094a046c31b8e2707fe3ce449b85610ac631c410f401b9a4232141068025082617943b280411062216c5a5808107fe0bc417087d3108a200401b80f1038635d42b180af17de0e6c1db801b04da183c01787a50cd61e2a020c6b70bca190c3b28baf114e1e5c1cd801b0abe183c039401b8082006c17384808057001435e87650002190c00280070056165c528808d12d62aec5498a370762048c3468921123e) (ReplayFast.packedGroup 6 0x4e000c0258003000a2bec003800b0002003c006400180ca0014001800715f6002c0018009001a00045218089144e1c2465f8ab1008e2b94347800715f629d4307820d0692004439985150f4a00b44a28e2b10663c22008c069080e109403380148013000c0258003000a001c57d80090017002c17e400f8006003a004c003001a0024007cac119d61a9c657809700f214f2004c0031516003c54f801300062a7c003800d15f602dc5218005000600243078359144d003e0018a8b001a00ac53a8099001e289a003c0650006001c57d8ae5002201640228aed0016129431b8003000a2b042f28e27182e24e41f287e71e920e42008c003000e2bec5728a8b002e2bb400584a5000600440028637158217947138c17127224c43f38b9d0d92321412d837b096e13bc79c4017800600140088a8b000e2b04006803b1486190c57d8ae50eca1adc53a8099041a0fe400c8b2718ee250c1a48baf10ce289c59c8de91c4e1f1427280168033003438480070e661b54269853d002f013c00d4007800600340158007144d003e001800d0076290c1a48ae5041a104c57d876507f2314c63b885f10ba12943a887530f9a25143848e73197e01f4558884b0d1e09da003c003000a003401d8a4315f62b9400b804515da002c2528637000e305c3c983e5127202ac3f38f48800f0014008863706e2104c2f585e9000e250c5d788910f2a1b24140808c800f00140018371082623b4103860b0266001c395800e802f0014001800d0076290c53a834915ca08342098afb0eca2a2c04c83f918a631dc42d885f10ba12943a88753175e219c3e689450e1237a47398cbf0d3a2ac434781ba801b000c006804a8027000c0028afb001612947a3400d800a0044001800d08262b6c57d8ae50eca17643078013002e0dc402c80191582157c2ca8139117224c44668e2714663a5c380808d02a205540a5862d0afa387432588a714ea05744a18d2109710066001860f15b618bc53a801914861a0c00f8733003a009200fcc730f490076002860f0dc234c43878fbf00ba250c63380ae80330164056802f0a2a102404d818500bd005e001800d15f6183c00b8ac10abe020a00bc00315162bec0068ae5002e290c53a80990032289c040808700e614240594017800a00440018a8b15b6003457d860f08262b941128a750132020c1fc89790ace15944a2894310ba2ebc7df8a331b121ca401c826d10c60e8c1088c53066e03fc02d40138006001457d8aed094a3d0a006c003000a2bec00b800d158217940098943175e01140f6401380b20114001800515ca2bb400584a503da3aa449c83e50fce0e441298d48801b000c00b841315b62bec5728a75001a290c341801d15da31b46388945000600440028adb126e28cc47b8ae50c5e2bb400584a503da004c2f58020801b003400bc00315ca2b6c3178afb151629d404c8017158211f424a802914861a0c1068023128a250c638878b175e31e433a8561003e1d446734029806a14f200fc003000a2b6c519801e80470014001801115b618bc0fe815d07f239cc64287a905e20bb444b801f126e31c43c585410cb62fa200fc003000a004456d8b390e5209b200bc003013229d45458afb15ca005c5218019011e289a00cc003000a004456d868302ba08341fc8349118631dc42d885d0ea22f6c5d789451bca28cc6c48e7300e1005e0018005002208942b58afb151629d41fc8ae515b618bc00f8ab10d02005c576800b094a3aa460b806f1285005e02880370e1a008a008c0031305001604880038032001400180111ca624740144011800a000c33d801100023db405a40058006005c1b04003800a000c0188017068900c600b801100c62fb2002c027000a0192000c0570d520004393872b00ba0212002c78f0826000c0088063000a00c42ce8032806300c4001400580061e3c0088063082600c400280330b4a38f40264033923e2e744938b59002e00441b88a2b144201545114031802e14f4384801701dd000e0018017014d00be6b68025015e0174698400d815a003401b40259ada01a44e88407015e017400a400380060062002c01700220dc401f8ac5000a2aea001c025203a00cc001801717da005c0498824804b009400b85a30149009600c802500c9007604e801d00ea0afc1cb811f04d601ea016c059013e1024029402580220114001801717da39444908bdb181a104c1b880250ba60b545d086e1104a00b437f814500ed00b600b801112da02cc03584ff0a123b740544025802216042c2805d1a6200944dd8273013e1452012c0b1004a01b413581348007000c00cc0170a7900362f980b08007006400b8031001a4074017802d01262b6456a8adf00062b5a017c0310032005c00880ad006e00f4030400d8062006400b8011014200f458e85d30082003456c8ad515be00bc54b400d8022006400b8031007a2c742e9878f12422ebc3ca804102b22f6c112800d0bc201fa006cbaf0f2a0e6c2e98011023e0afc138894f0dbe02e42e2800c808302b405880368063006400b8049008240740458031068a024a018d01d002e2b7c56b90190062010a049cb1d0f1e174c490833d0b01022e80e8049003215ac112801720e60d14490891f163a2f6c5ce8c0d00de2b5456f8a9702e22b5a037cbaf0f2a05645ed865100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h107 h112 h122 h123 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z4008,Z897,Z897⟩,Z1553,(R Z2376 u112 112)⟩,⟨⟨(R u71 Z302 71),Z3616,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z4081,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1747,Z2650⟩,⟨⟨(R u44 Z543 44),Z3816,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1234 57),(R u70 Z1941 70),Z2771⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4026 u115 115),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1614,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3668,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4100,Z1110,Z1110⟩,Z1812,Z2666⟩,⟨⟨Z592,Z3859,Z592,Z592⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1976 7),Z2793⟩,⟨⟨(R u48 Z752 48),(R Z3950 u91 91),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1485,(R u48 (R u44 Z2241 44) 48),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,Z4044,Z992,Z992⟩,(R u1 Z1658 1),Z2511⟩,⟨⟨Z421,Z3733,Z421,Z421⟩,⟨(R u71 Z1152 71),(R Z4120 u124 124),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1860,Z2710⟩,⟨⟨(R Z630 u69 69),Z3881,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1379,(R u48 Z2013 48),Z2813⟩,⟨⟨(R u1 Z811 1),Z3972,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2306,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1028 u5 5),(R Z4062 u127 127),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1720,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z463,Z3778,Z463,Z463⟩,⟨Z1191,(R Z4153 u115 115),Z1191,Z1191⟩,(R Z1902 u69 69),Z2753⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1400,(R u57 Z2072 57),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z868,Z3988,Z868,Z868⟩,Z1531,Z2337,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z903,Z4012,Z903,Z903⟩,Z1563,(R Z2381 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1770 u43 43),Z2654⟩,⟨⟨Z558,Z3824,Z558,Z558⟩,Z1274,(R u70 Z1949 70),Z2780⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3501,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z953,Z4030,Z953,Z953⟩,(R u128 Z1623 128),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1829,Z2686⟩,⟨⟨(R Z602 u5 5),Z3863,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2800⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,Z1490,Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3547,Z163,Z163⟩,⟨Z999,(R Z4048 u91 91),Z999,Z999⟩,(R u65 Z1673 65),Z2548⟩,⟨⟨Z433,Z3749,Z433,Z433⟩,⟨Z1158,(R Z4134 u115 115),Z1158,Z1158⟩,(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3885,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1383,(R u48 Z2022 48),Z2818⟩,⟨⟨(R u65 Z830 65),Z3976,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R Z2324 u105 105),Z3331⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,(R Z4066 u91 91),Z1037,Z1037⟩,Z1725,(R Z2593 u122 122)⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,⟨Z1200,(R (R Z4157 u115 115) u127 127),Z1200,Z1200⟩,(R u6 Z1914 6),Z2757⟩,⟨⟨(R u70 Z677 70),Z3916,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R Z2086 u43 43),(R Z2881 u64 64)⟩,⟨⟨Z875,Z3992,Z875,Z875⟩,Z1537,(R u48 Z2343 48),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z913,Z4016,Z913,Z913⟩,(R (R Z1586 u91 91) u127 127),(R u48 Z2386 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3642,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4090,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1783 107),Z2658⟩,⟨⟨(R Z576 u108 108),Z3829,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1291 u58 58),Z1958,Z2784⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),(R u123 (R u107 Z2215 107) 123),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3509,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z966,Z4034,Z966,Z966⟩,(R u128 Z1633 128),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z383 1),Z3699,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),(R Z4110 u124 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1841,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,(R Z1345 u59 59),(R u71 Z1997 71),Z2805⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,Z1494,Z2285,(R u128 (R (R (R Z3311 u112 112) u124 124) u127 127) 128)⟩⟩,⟨⟨⟨Z190,Z3564,Z190,Z190⟩,⟨Z1003,Z4052,Z1003,Z1003⟩,Z1696,(R Z2563 u58 58)⟩,⟨⟨Z448,Z3760,Z448,Z448⟩,⟨Z1174,Z4138,Z1174,Z1174⟩,Z1884,Z2736⟩,⟨⟨(R u6 Z647 6),Z3904,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,Z2034,Z2823⟩,⟨⟨Z847,Z3980,Z847,Z847⟩,Z1518,(R (R Z2328 u105 105) u125 125),Z3341⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,(R Z4072 u91 91),Z1045,Z1045⟩,Z1733,(R Z2615 u59 59)⟩,⟨⟨(R Z496 u43 43),Z3795,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1212,(R Z4161 u127 127),Z1212,Z1212⟩,(R u6 Z1921 6),Z2761⟩,⟨⟨(R u7 Z688 7),Z3922,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u44 Z2121 44),Z2886⟩,⟨⟨Z882,Z3998,Z882,Z882⟩,Z1543,Z2354,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3481,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4020,Z924,Z924⟩,(R Z1610 u64 64),Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3661,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4096 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u44 Z1801 44),Z2662⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,(R Z1295 u58 58),(R u7 Z1968 7),Z2788⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u44 Z2236 44) 48),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z4039,Z976,Z976⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3707,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1849 u108 108),Z2703⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,Z1375,(R u71 Z2003 71),Z2809⟩,⟨⟨(R u1 Z802 1),(R Z3967 u115 115),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,(R Z2300 u61 61),Z3317⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3572,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4058,Z1019,Z1019⟩,Z1707,Z2579⟩,⟨⟨Z454,Z3773,Z454,Z454⟩,⟨Z1186,Z4149,Z1186,Z1186⟩,Z1892,(R Z2749 u113 113)⟩,⟨⟨(R u6 Z653 6),Z3908,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,(R Z2059 u112 112),Z2835⟩,⟨⟨Z858,Z3984,Z858,Z858⟩,Z1523,(R u48 Z2332 48),Z3372⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3611,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),(R (R Z4076 u91 91) u127 127),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1743,(R Z2620 u59 59)⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,⟨(R u57 Z1226 57),(R Z4165 u124 124),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1926,Z2766⟩,⟨⟨(R u7 Z700 7),(R Z3928 u115 115),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,(R u44 Z2130 44),(R u128 Z2896 128)⟩,⟨⟨Z892,(R Z4004 u115 115),Z892,Z892⟩,Z1547,Z2363,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,(R Z4009 u124 124),Z898,Z898⟩,Z1555,(R Z2377 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3619,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,Z2651⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,(R u57 Z1235 57),(R u70 Z1944 70),Z2776⟩,⟨⟨Z709,(R Z3933 u124 124),Z709,Z709⟩,(R Z1452 u61 61),(R (R Z2165 u105 105) u108 108),Z2908⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z950 u91 91) u115 115),Z4027,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u128 Z1617 128),(R u48 Z2437 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3670,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),(R Z4101 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u44 Z1813 44),Z2667⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1977 7),Z2794⟩,⟨⟨(R u48 Z755 48),Z3951,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1486,(R u48 (R u44 Z2242 44) 48),Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3525,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z993,(R Z4045 u124 124),Z993,Z993⟩,(R u1 Z1659 1),Z2541⟩,⟨⟨Z424,Z3735,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1866,Z2713⟩,⟨⟨(R Z631 u69 69),Z3882,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1380,Z2014,Z2814⟩,⟨⟨Z814,(R Z3973 u124 124),Z814,Z814⟩,Z1510,Z2311,Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3582,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,(R Z4063 u91 91),Z1032,Z1032⟩,Z1721,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,⟨Z1194,(R Z4154 u115 115),Z1194,Z1194⟩,(R Z1904 u69 69),Z2754⟩,⟨⟨(R u70 Z670 70),Z3913,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1401,(R u57 Z2074 57),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z870,Z3989,Z870,Z870⟩,Z1533,Z2339,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,(R Z4013 u127 127),Z905,Z905⟩,(R (R Z1582 u91 91) u127 127),Z2382⟩,⟨⟨(R u71 Z311 71),Z3633,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),(R Z4087 u124 124),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1773,Z2655⟩,⟨⟨Z564,Z3826,Z564,Z564⟩,Z1275,(R u70 Z1950 70),Z2781⟩,⟨⟨(R u71 Z721 71),(R Z3937 u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R (R Z2169 u108 108) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3505,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,(R Z4031 u127 127),Z956,Z956⟩,(R u128 Z1626 128),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),(R Z4107 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1835,Z2689⟩,⟨⟨Z609,Z3864,Z609,Z609⟩,Z1327,(R u71 Z1991 71),Z2801⟩,⟨⟨Z777,Z3955,Z777,Z777⟩,Z1491,Z2278,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3550,Z187,Z187⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,(R u65 Z1679 65),Z2553⟩,⟨⟨Z437,Z3756,Z437,Z437⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,Z1880,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3886,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,Z2023,Z2819⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3977 u127 127),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1514,(R (R Z2325 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3596,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,(R Z4068 u91 91),Z1039,Z1039⟩,Z1727,Z2595⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,⟨Z1202,Z4158,Z1202,Z1202⟩,(R u6 Z1915 6),Z2758⟩,⟨⟨(R u70 Z679 70),Z3917,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,Z2117,(R Z2883 u64 64)⟩,⟨⟨Z876,Z3993,Z876,Z876⟩,Z1538,(R u48 Z2345 48),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z916,(R Z4017 u91 91),Z916,Z916⟩,Z1587,(R u48 Z2390 48)⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4091,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1795 u115 115),Z2659⟩,⟨⟨(R Z577 u108 108),Z3830,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1292 u58 58),(R u7 Z1962 7),Z2785⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3510,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z4035,Z972,Z972⟩,Z1634,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z385 1),Z3701,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1846 u108 108),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,(R Z1346 u59 59),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,Z2294,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3566,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z4054,Z1004,Z1004⟩,Z1699,(R Z2565 u58 58)⟩,⟨⟨Z450,Z3762,Z450,Z450⟩,⟨Z1176,(R Z4139 u127 127),Z1176,Z1176⟩,Z1886,Z2742⟩,⟨⟨(R u6 Z648 6),Z3905,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,Z2038,Z2824⟩,⟨⟨Z849,Z3981,Z849,Z849⟩,Z1519,Z2329,Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3603,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,(R Z4073 u91 91),Z1048,Z1048⟩,Z1736,(R Z2616 u59 59)⟩,⟨⟨(R u107 Z504 107),Z3801,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u57 Z1220 57),(R Z4162 u124 124),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1923 6),Z2762⟩,⟨⟨(R u7 Z694 7),Z3925,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2124,(R u128 Z2887 128)⟩,⟨⟨Z884,Z4001,Z884,Z884⟩,Z1544,Z2360,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3483,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4021,Z925,Z925⟩,(R Z1611 u64 64),(R u107 Z2419 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3663,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4097,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1804 44),Z2663⟩,⟨⟨Z583,Z3839,Z583,Z583⟩,Z1307,(R u7 Z1971 7),Z2790⟩,⟨⟨Z739,Z3947,Z739,Z739⟩,Z1481,(R u44 Z2237 44),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z4041,Z977,Z977⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3710,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4117 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1850 u108 108),Z2704⟩,⟨⟨Z625,Z3878,Z625,Z625⟩,Z1376,(R u71 Z2004 71),Z2810⟩,⟨⟨(R u1 Z804 1),(R Z3968 u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,(R Z2301 u61 61),Z3318⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3574,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4059,Z1022,Z1022⟩,Z1710,Z2580⟩,⟨⟨Z457,Z3774,Z457,Z457⟩,⟨Z1187,(R Z4150 u124 124),Z1187,Z1187⟩,Z1895,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z3909 u91 91),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R Z2061 u112 112),Z2836⟩,⟨⟨Z860,(R Z3985 u91 91),Z860,Z860⟩,Z1525,(R u48 Z2333 48),Z3373⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3613,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1744,Z2647⟩,⟨⟨(R u44 Z534 44),Z3809,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1229 57),(R (R Z4166 u124 124) u127 127),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2767⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,(R u44 Z2132 44),(R u128 Z2899 128)⟩,⟨⟨Z894,Z4005,Z894,Z894⟩,Z1549,Z2365,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,(R Z4010 u124 124),Z900,Z900⟩,Z1558,(R Z2378 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),(R Z4084 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2652⟩,⟨⟨Z555,Z3820,Z555,Z555⟩,Z1237,(R u70 Z1946 70),Z2777⟩,⟨⟨(R u71 Z714 71),(R Z3934 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4028,Z951,Z951⟩,(R u128 Z1620 128),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z368,Z3675,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u44 Z1819 44),Z2673⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1978 7),Z2796⟩,⟨⟨(R u48 Z758 48),Z3952,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1487,(R u44 Z2243 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,Z4046,Z997,Z997⟩,Z1661,Z2542⟩,⟨⟨Z427,Z3737,Z427,Z427⟩,⟨(R u71 Z1155 71),(R Z4122 u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,Z2719⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1381,(R u48 Z2016 48),Z2815⟩,⟨⟨(R u65 Z821 65),(R Z3974 u124 124),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2317,Z3327⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3589,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,(R Z4064 u91 91),Z1034,Z1034⟩,Z1722,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z468,Z3783,Z468,Z468⟩,⟨Z1196,(R (R Z4155 u115 115) u124 124),Z1196,Z1196⟩,Z1905,Z2755⟩,⟨⟨(R u70 Z674 70),Z3914,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R u57 Z2081 57),Z2859⟩,⟨⟨Z872,Z3990,Z872,Z872⟩,Z1534,(R u48 Z2341 48),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z4014 u127 127),Z907,Z907⟩,(R (R Z1583 u91 91) u127 127),(R u48 Z2384 48)⟩,⟨⟨(R u71 Z312 71),Z3635,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1774 107),Z2656⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,Z1280,(R u70 Z1951 70),Z2782⟩,⟨⟨(R u71 Z723 71),(R Z3938 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R u123 (R u107 Z2213 107) 123),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3506,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z962,Z4032,Z962,Z962⟩,(R u128 Z1628 128),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3691,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1837,Z2692⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1333,(R u71 Z1993 71),Z2802⟩,⟨⟨(R Z787 u112 112),Z3956,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1492,Z2281,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3555,Z188,Z188⟩,⟨Z1001,Z4050,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2554⟩,⟨⟨Z440,Z3758,Z440,Z440⟩,⟨Z1168,Z4136,Z1168,Z1168⟩,Z1881,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u48 Z2025 48),Z2820⟩,⟨⟨Z845,(R Z3978 u127 127),Z845,Z845⟩,Z1516,(R Z2326 u125 125),Z3335⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3598,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,(R Z4070 u91 91),Z1041,Z1041⟩,Z1730,Z2601⟩,⟨⟨Z477,Z3789,Z477,Z477⟩,⟨Z1204,(R Z4159 u124 124),Z1204,Z1204⟩,(R u6 Z1918 6),Z2759⟩,⟨⟨Z682,Z3918,Z682,Z682⟩,(R (R Z1423 u91 91) u124 124),(R u44 Z2118 44),(R Z2884 u64 64)⟩,⟨⟨Z878,Z3994,Z878,Z878⟩,Z1539,Z2346,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3477,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,Z4018,Z919,Z919⟩,Z1589,(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3645,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4093,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2660⟩,⟨⟨(R Z578 u108 108),Z3833,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1293 u58 58),(R u7 Z1965 7),Z2786⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R u48 (R u44 Z2234 44) 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3512,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z4036,Z973,Z973⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z386 1),Z3703,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),(R Z4112 u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1847 u108 108),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,(R Z1347 u59 59),(R u71 Z2000 71),Z2807⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,(R Z2297 u61 61),(R u128 (R (R (R Z3313 u112 112) u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3568,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z4056,Z1013,Z1013⟩,Z1701,(R Z2566 u58 58)⟩,⟨⟨Z451,Z3763,Z451,Z451⟩,⟨Z1181,(R Z4147 u115 115),Z1181,Z1181⟩,Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3906,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2043,Z2829⟩,⟨⟨Z854,Z3982,Z854,Z854⟩,Z1520,(R u48 Z2330 48),Z3353⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3608,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),(R (R Z4074 u91 91) u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1741,(R Z2618 u59 59)⟩,⟨⟨(R u107 Z507 107),Z3803,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2764⟩,⟨⟨(R u7 Z695 7),Z3926,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,Z2126,(R u128 Z2890 128)⟩,⟨⟨Z886,Z4002,Z886,Z886⟩,Z1545,Z2361,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3486,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z947 u115 115),Z4023,(R Z947 u115 115),(R Z947 u115 115)⟩,(R Z1612 u64 64),(R u107 Z2421 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3665,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4098,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u44 Z1807 44),Z2664⟩,⟨⟨Z584,Z3854,Z584,Z584⟩,Z1309,(R u7 Z1973 7),Z2791⟩,⟨⟨(R u48 Z746 48),Z3948,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1482,(R u44 Z2239 44),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,(R Z4042 u115 115),Z981,Z981⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z405 65),Z3725,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1851 u108 108),Z2706⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,Z2005,Z2811⟩,⟨⟨(R u1 Z806 1),Z3969,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,(R Z2302 u61 61),Z3319⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3575,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),(R Z4060 u124 124),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,Z2583⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,⟨Z1189,Z4151,Z1189,Z1189⟩,(R Z1900 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z3910 u91 91),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R Z2063 u112 112),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z863,(R Z3986 u91 91),Z863,Z863⟩,Z1526,Z2334,Z3375⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3614,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1745,Z2648⟩,⟨⟨(R u44 Z536 44),Z3810,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u57 Z1231 57),(R Z4167 u127 127),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2768⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1445,(R Z2142 u58 58),(R u128 Z2900 128)⟩,⟨⟨Z895,Z4006,Z895,Z895⟩,Z1550,Z2372,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z4011,Z902,Z902⟩,Z1562,(R Z2379 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3625,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1768 u43 43),Z2653⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,Z1269,(R u70 Z1947 70),Z2779⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3500,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,(R Z4029 u124 124),Z952,Z952⟩,(R u128 Z1622 128),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u1 Z370 1),Z3686,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4104,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,Z2685⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1320 u89 89) u122 122),Z1979,Z2797⟩,⟨⟨Z760,Z3953,Z760,Z760⟩,Z1488,(R u44 (R Z2247 u43 43) 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3546,Z161,Z161⟩,⟨Z998,(R Z4047 u127 127),Z998,Z998⟩,(R u65 Z1670 65),Z2545⟩,⟨⟨Z431,Z3739,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1382,(R u48 Z2019 48),Z2817⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R (R Z2323 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,(R Z4065 u91 91),Z1035,Z1035⟩,Z1724,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z469,Z3784,Z469,Z469⟩,⟨Z1198,(R Z4156 u115 115),Z1198,Z1198⟩,(R u6 Z1912 6),Z2756⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,(R u57 Z2083 57),(R Z2880 u64 64)⟩,⟨⟨Z873,Z3991,Z873,Z873⟩,Z1535,(R u48 Z2342 48),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z911,Z4015,Z911,Z911⟩,(R (R Z1585 u91 91) u127 127),(R u48 Z2385 48)⟩,⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),(R Z4089 u127 127),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1777 107),Z2657⟩,⟨⟨(R Z575 u108 108),Z3828,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1286,Z1952,Z2783⟩,⟨⟨(R u71 Z726 71),Z3940,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u107 Z2214 107),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3508,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,(R Z4033 u91 91),Z964,Z964⟩,(R u128 Z1629 128),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z379 1),Z3697,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4109,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1838,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,(R Z1344 u59 59),(R u71 Z1994 71),Z2804⟩,⟨⟨(R Z789 u112 112),Z3957,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1493,Z2283,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z189,Z3563,Z189,Z189⟩,⟨Z1002,Z4051,Z1002,Z1002⟩,Z1693,(R Z2562 u58 58)⟩,⟨⟨Z443,Z3759,Z443,Z443⟩,⟨Z1170,(R Z4137 u124 124),Z1170,Z1170⟩,Z1883,(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3902,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u48 Z2028 48),Z2821⟩,⟨⟨Z846,Z3979,Z846,Z846⟩,Z1517,(R (R Z2327 u105 105) u125 125),Z3339⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3601,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,(R (R Z4071 u91 91) u115 115),Z1043,Z1043⟩,Z1731,Z2607⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,⟨Z1207,Z4160,Z1207,Z1207⟩,(R u6 Z1920 6),Z2760⟩,⟨⟨Z686,Z3921,Z686,Z686⟩,(R (R Z1426 u91 91) u124 124),(R u44 Z2119 44),(R Z2885 u64 64)⟩,⟨⟨Z880,Z3997,Z880,Z880⟩,Z1541,Z2348,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3479,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,Z4019,Z921,Z921⟩,(R Z1609 u64 64),Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3651,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4095,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,Z2661⟩,⟨⟨(R Z579 u108 108),Z3835,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1294 u58 58),(R u7 Z1967 7),Z2787⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),(R u48 (R u44 Z2235 44) 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3515,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z4037,Z975,Z975⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨Z391,Z3706,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,Z2700⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,(R Z1348 u59 59),(R u71 Z2002 71),Z2808⟩,⟨⟨(R u1 Z800 1),Z3966,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,(R Z2299 u61 61),(R u128 (R (R (R Z3315 u112 112) u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3570,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1017,(R Z4057 u115 115),Z1017,Z1017⟩,Z1705,(R Z2567 u58 58)⟩,⟨⟨Z453,Z3767,Z453,Z453⟩,⟨Z1184,Z4148,Z1184,Z1184⟩,Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3907,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z2049,Z2830⟩,⟨⟨Z856,Z3983,Z856,Z856⟩,Z1522,(R u48 Z2331 48),Z3357⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3610,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),(R Z4075 u91 91),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1742,(R Z2619 u59 59)⟩,⟨⟨(R Z521 u91 91),Z3805,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1225 57),(R Z4164 u127 127),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2765⟩,⟨⟨(R u7 Z697 7),(R Z3927 u115 115),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1433,(R u44 Z2128 44),Z2892⟩,⟨⟨Z889,(R Z4003 u115 115),Z889,Z889⟩,Z1546,Z2362,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z948 u91 91) u115 115),Z4025,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R Z1613 u64 64),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3666,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,(R Z4099 u124 124),Z1105,Z1105⟩,(R u44 Z1810 44),Z2665⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,Z1312,(R u7 Z1974 7),Z2792⟩,⟨⟨(R u48 Z749 48),(R Z3949 u91 91),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1484,(R u48 (R u44 Z2240 44) 48),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,Z4043,Z990,Z990⟩,(R u1 Z1655 1),(R u57 Z2506 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3727,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4119,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2707⟩,⟨⟨(R Z628 u69 69),Z3880,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,Z2011,Z2812⟩,⟨⟨(R u1 Z808 1),Z3970,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2304,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3577,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4061,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1717,Z2586⟩,⟨⟨Z460,Z3776,Z460,Z460⟩,⟨Z1190,(R Z4152 u127 127),Z1190,Z1190⟩,(R Z1901 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R u57 Z2070 57),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z866,Z3987,Z866,Z866⟩,Z1528,Z2335,Z3376⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3615,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2649⟩,⟨⟨(R u44 Z537 44),Z3811,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u57 Z1232 57),(R u70 Z1940 70),Z2770⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2161,(R u128 Z2902 128)⟩,⟨⟨Z896,Z4007,Z896,Z896⟩,Z1552,Z2374,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
