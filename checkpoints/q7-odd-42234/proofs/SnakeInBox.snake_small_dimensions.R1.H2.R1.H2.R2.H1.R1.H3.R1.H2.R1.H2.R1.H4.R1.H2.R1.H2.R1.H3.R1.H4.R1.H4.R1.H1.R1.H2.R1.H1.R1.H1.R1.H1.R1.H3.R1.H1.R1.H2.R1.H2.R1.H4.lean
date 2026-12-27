import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 117661166649416) (lf 6912548903) (lf 6912548903)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 630853) (lf 59930565173291)) (node (node (lf 1261021641035644936) (lf 12482723845) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228276263) (lf 188022327394326) (lf 17248936169)) (node (node (lf 12819095707) (lf 14228267092) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 69825364418591) (lf 3547567))) (node (node (node (lf 73733) (lf 3227973) (lf 73733) (lf 73733)) (node (lf 57727649128487) (lf 119861129461846) (lf 57727649128487) (lf 57727649128487)) (lf 40136939708425) (lf 13208337187768711561254)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 6375989319) (lf 130857655943338)) (node (node (lf 50031738740763) (lf 15704342533) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 123709622493337) (lf 811059)) (node (node (lf 123705863938201) (lf 17046839422) (lf 123705863938201) (lf 123705863938201)) (lf 1441185969645944864) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 136354475212896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668971721) (lf 66527500754985)) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719401) (lf 12396576851988690042896) (lf 15906676909)) (node (node (lf 1286173) (lf 12483354682) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 14967070923) (lf 892989)) (node (node (lf 11476967587) (lf 109962437656616) (lf 11476967587) (lf 11476967587)) (lf 1663171) (lf 123709622460577) (lf 3244321))) (node (node (node (lf 1679505) (lf 3195229) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 129206509478091) (lf 136904835915945)) (node (node (lf 2080579607) (lf 3408255) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 1794243) (lf 17114718439)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 696349) (lf 17249067257)) (node (node (lf 125905424130211) (lf 125356405981236) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182403) (lf 7181459491) (lf 3211569)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 126457259802696) (lf 96218610196643) (lf 96218610196643)) (lf 113812943986883) (lf 129757943210148)) (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 15906480331) (lf 13355938164705535279146)) (node (node (lf 101715631349909) (lf 14227767301) (lf 101715631349909) (lf 101715631349909)) (lf 170428463464486) (lf 999917878962077846) (lf 15906709713)) (node (node (lf 14966841503) (lf 14630920282) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 123710025195727) (lf 3227913))) (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (node (lf 10920940888539839889416) (lf 128657222615126) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 12101532526851584983048) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 14027448519) (lf 59930565189677)) (node (node (lf 87421711769747) (lf 17046683653) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455803985946) (lf 136904298930377) (lf 25233924200)) (node (node (lf 1008894837687255184) (lf 109961363914776) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 175926021586976) (lf 8265145767599913156766) (lf 3277079))) (node (node (node (lf 79791760605864921497911300) (lf 3473749) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 57731139051561)) (node (node (lf 99516339626131) (lf 3506553) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 15101206735) (lf 61030076833871)) (node (node (lf 2214830101) (lf 14228185172) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 122060489179290) (lf 210015244632158)) (node (node (lf 29139809902627) (lf 123156577386536) (lf 29139809902627) (lf 29139809902627)) (lf 55530505150531) (lf 1153045214564909216) (lf 3309861))) (node (node (node (lf 1679517) (lf 3211615) (lf 1679517) (lf 1679517)) (lf 3288703019) (lf 129206509461699) (lf 15638241449)) (node (node (lf 5838725143) (lf 1105925) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125460) (lf 5704818709) (lf 17114718383)) (node (node (lf 6375612447) (lf 17046757502) (lf 6375612447) (lf 6375612447)) (lf 103916332482716) (lf 69825498701915) (lf 141304291852512)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (lf 125908377247941) (lf 57731139264549) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 117661971955796) (lf 783718705347707014) (lf 783718705347707014)) (lf 127007486173379) (lf 1892455)) (node (node (lf 139273) (lf 3211625) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 1062963875027697860) (lf 131407546245291)) (node (node (lf 6789122479188201341064) (lf 14630469637) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149972701069334) (lf 123709622509769) (lf 17248886961)) (node (node (lf 53328528793625) (lf 15302008932) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866527) (lf 140202833862871) (lf 3260685))) (node (node (node (lf 1105927) (lf 3490121) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 125358956118106) (lf 101716705222823) (lf 101716705222823)) (lf 119310502125765) (lf 127558852591782)) (node (node (lf 1220755) (lf 3359091) (lf 1220755) (lf 1220755)) (lf 11745452199) (lf 14966972619) (lf 7315693613)) (node (node (lf 120407060603027) (lf 1187975) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 9150593986187843240136) (lf 141303956185305)) (node (node (lf 3422855203) (lf 123155503644696) (lf 3422855203) (lf 3422855203)) (lf 5033730115) (lf 9371950412022486253726) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3408215) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 58829979623499) (lf 15638257893)) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 8265082710607389065360) (lf 69826438291535)) (node (node (lf 499741) (lf 14630838362) (lf 499741) (lf 499741)) (lf 4094124061) (lf 745549) (lf 1720444884026638398)) (node (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 55531042054213) (lf 6913040483) (lf 3408169))) (node (node (node (lf 385041) (lf 3375457) (lf 385041) (lf 385041)) (lf 3288703013) (lf 1053955576194228418) (lf 16712016073)) (node (node (lf 711652314142883974) (lf 1089553) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447589) (lf 14295802005) (lf 140203773485231)) (node (node (lf 4228112407) (lf 11275477032) (lf 4228112407) (lf 4228112407)) (lf 4228341807) (lf 69825498701903) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 119859250413626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172895966150788) (lf 57731139018789) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3457347) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (lf 8486430125394151096454) (lf 56631493189671)) (node (node (lf 1187977) (lf 3441003) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 7449747535) (lf 130857723322538)) (node (node (lf 7969822190145161576584) (lf 15301640197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 119311441666201) (lf 1071986469257216176)) (node (node (lf 6509830169) (lf 15704662122) (lf 6509830169) (lf 6509830169)) (lf 139650795946142) (lf 122610245099727) (lf 3211535))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 139652607492186) (lf 128104447385737) (lf 128104447385737)) (lf 128107668906183) (lf 66527500755045)) (node (node (lf 46730922074131) (lf 3506547) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 16040845519) (lf 15906726061)) (node (node (lf 120409073901723) (lf 11275395112) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 1794139) (lf 140754200363192)) (node (node (lf 6644097059) (lf 136349643374616) (lf 6644097059) (lf 6644097059)) (lf 13624713411) (lf 1585320401457250336) (lf 3244315))) (node (node (node (lf 368669) (lf 3539287) (lf 368669) (lf 368669)) (lf 129204361715875) (lf 12175256455500821782594) (lf 16712016103)) (node (node (lf 7822230220957683957892) (lf 3473789) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 417827) (lf 1745043) (lf 16040943847)) (node (node (lf 10805813397) (lf 15301927012) (lf 10805813397) (lf 10805813397)) (lf 499757) (lf 6510256157) (lf 140754603065534)) (node (node (lf 88253503491431971867082756) (lf 116560312827956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681115943859833552900) (lf 7181492323) (lf 3195179))) (node (node (node (lf 9961593105864873607174) (lf 3260771) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 630859) (lf 9150634525732254580904)) (node (node (lf 18143619768341) (lf 11274616837) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 52232641372183) (lf 16040960233)) (node (node (lf 10805829783) (lf 12483436602) (lf 10805829783) (lf 10805829783)) (lf 516127) (lf 52232909938719) (lf 3416479)) (node (node (lf 2751782947) (lf 128655343566906) (lf 2751782947) (lf 2751782947)) (lf 56629748359235) (lf 13134550210374361710628) (lf 3506487))))) (node (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 119860189937736) (lf 6912532515) (lf 6912532515)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 1433735) (lf 3506533) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 893005) (lf 61030076801067)) (node (node (lf 1261025489527685128) (lf 12483338298) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228276247) (lf 1540282755446259734) (lf 16040927441)) (node (node (lf 14966579355) (lf 14362001425) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 105784551419033653416149022) (lf 3383707))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 123159664394326) (lf 26940786647049) (lf 26940786647049)) (lf 12101532530700077023300) (lf 13208364209916567142438)) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 7449731143) (lf 1941613)) (node (node (lf 50031738707987) (lf 15704563818) (lf 50031738707987) (lf 50031738707987)) (lf 94902964506261946789871642) (lf 136903762026697) (lf 24831082546)) (node (node (lf 725166411895472272) (lf 92369177608216) (lf 725166411895472272) (lf 725166411895472272)) (lf 175926021685296) (lf 140202699579599) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 139653010145376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 12396644407632502292496) (lf 1067481769849749676)) (node (node (lf 2214830107) (lf 13422362631) (lf 2214830107) (lf 2214830107)) (lf 4094124085) (lf 14967070875) (lf 25502253116)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 141302345441441) (lf 3277089))) (node (node (node (lf 1286277) (lf 3277149) (lf 1286277) (lf 1286277)) (lf 1053944579064430763) (lf 120410282221763) (lf 128108608430249)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834789) (lf 1794195) (lf 16040911055)) (node (node (lf 2214846491) (lf 16643981319) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 12839366270349736509468) (lf 141304358969569)) (node (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 128656283091016) (lf 127004935774371) (lf 127004935774371)) (lf 127007083520195) (lf 127558718357668)) (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 14027432133) (lf 13355929156955920744490)) (node (node (lf 119307817394325) (lf 14228168788) (lf 119307817394325) (lf 119307817394325)) (lf 170428463464470) (lf 123709622509781) (lf 17248919761)) (node (node (lf 8191210140627843104918) (lf 15033171985) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341871) (lf 140202833862875) (lf 3178765))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (node (lf 10920940892388331929608) (lf 136353804124246) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12101532530700077023240) (lf 130857454854342)) (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 14966989007) (lf 7315742797)) (node (node (lf 102815008792731) (lf 17046741118) (lf 102815008792731) (lf 102815008792731)) (lf 11584825526706189451290) (lf 123709622395033) (lf 3080313)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (lf 175925887369248) (lf 9371954918371161194654) (lf 3375385))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (lf 11879686313) (lf 14027432137) (lf 61030076833839)) (node (node (lf 270365) (lf 14362001415) (lf 270365) (lf 270365)) (lf 33539064504349) (lf 6510305365) (lf 210015244632126)) (node (node (lf 55528088969251) (lf 125355600674856) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021443) (lf 1153045214564843680) (lf 3162407))) (node (node (node (lf 1679533) (lf 3244383) (lf 1679533) (lf 1679533)) (lf 3020251173) (lf 129207314800843) (lf 136904835899593)) (node (node (lf 84023517438318590189256710) (lf 1089543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387137825643986964) (lf 186922681532436) (lf 140203773485287)) (node (node (lf 2080595991) (lf 10200743953) (lf 2080595991) (lf 2080595991)) (lf 103915929829532) (lf 53332690001999) (lf 3162371)) (node (node (lf 125905692598437) (lf 109963645616186) (lf 125905692598437) (lf 125905692598437)) (lf 7822338331541218279556) (lf 59930162520101) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 119860995244116) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 127008023044291) (lf 61029942616103)) (node (node (lf 270353) (lf 3342697) (lf 270353) (lf 270353)) (lf 1433647) (lf 1695823) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 14630821978) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 136904298930391) (lf 15638077617)) (node (node (lf 6509830175) (lf 15435874321) (lf 6509830175) (lf 6509830175)) (lf 105015844126878) (lf 123710025162911) (lf 3293453))) (node (node (node (lf 73735) (lf 3539273) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 126458467762266) (lf 97318121824393) (lf 97318121824393)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 16040714443) (lf 13429720636300764741676)) (node (node (lf 120409073885339) (lf 10200743943) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 8265118743802991411352) (lf 141303956054201)) (node (node (lf 6644080675) (lf 125354526933016) (lf 6644080675) (lf 6644080675)) (lf 5033746499) (lf 1843297) (lf 3522841))) (node (node (node (lf 237585) (lf 3424599) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 50033081278531) (lf 136904835916005)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 1761493) (lf 69826438291503)) (node (node (lf 10805813403) (lf 15033171975) (lf 10805813403) (lf 10805813403)) (lf 4094074925) (lf 745501) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 139649252048936) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 7181475939) (lf 3424553))) (node (node (node (lf 647185) (lf 3440993) (lf 647185) (lf 647185)) (lf 4094042157) (lf 1053962173398212802) (lf 16712016041)) (node (node (lf 963853893275631750) (lf 1187973) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916265447573) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 6375596055) (lf 12080021521) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 69825498701855) (lf 3227907)) (node (node (lf 8412490009117514285188) (lf 123157785346106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172896167501956) (lf 59930162274341) (lf 3408183)))) (node (node (node (node (lf 1597603) (lf 3490115) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 128657088397396) (lf 22542605918217) (lf 22542605918217)) (lf 8486466154191170060422) (lf 61029808136231)) (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 7969822190145161560200) (lf 15301910628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716906541208) (lf 136903762043033) (lf 1153052362329948336)) (node (node (lf 87046200935750735069642768) (lf 16643981329) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228358177) (lf 140202699612375) (lf 3244303))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 101716705222793) (lf 125359358771296) (lf 101716705222793) (lf 101716705222793)) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 120409073868947) (lf 12080021511) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 6376087627) (lf 140754200232120)) (node (node (lf 3422904355) (lf 139648178307096) (lf 3422904355) (lf 3422904355)) (lf 1614019) (lf 123710025179345) (lf 3277083))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 12175328513094859710530) (lf 15638257865)) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 417811) (lf 1794263) (lf 17114718443)) (node (node (lf 12684894365) (lf 15435874311) (lf 12684894365) (lf 12684894365)) (lf 499741) (lf 794701) (lf 140754602934462)) (node (node (lf 88255274378863047984037892) (lf 117659824472116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 117111478853827) (lf 6913024067) (lf 3260715))) (node (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (lf 7315365933) (lf 7315497035) (lf 1925227)) (node (node (lf 18143619768329) (lf 11275378728) (lf 18143619768329) (lf 18143619768329)) (lf 101167217803412) (lf 188022797295686) (lf 17248936173)) (node (node (lf 12819112095) (lf 13422362641) (lf 12819112095) (lf 12819112095)) (lf 1040447) (lf 69825364451407) (lf 3449251)) (node (node (lf 56627600613411) (lf 136351925076026) (lf 56627600613411) (lf 56627600613411)) (lf 47834058006599) (lf 13134568224772871192612) (lf 3522871))))) (node (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 123158724870216) (lf 6912598055) (lf 6912598055)) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 1695879) (lf 3539301) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 14027432139) (lf 13355938164705535475786)) (node (node (lf 1261025489527668744) (lf 13422362629) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3422871575) (lf 1540282755446259734) (lf 17248936145)) (node (node (lf 12819095703) (lf 14362484822) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 105785658228184424664121374) (lf 3178761))) (node (node (node (lf 303109) (lf 3211591) (lf 303109) (lf 303109)) (node (lf 10920688686960707141640) (lf 125358687682646) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12101424440460528091144) (lf 13208364209366475784230)) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 7449862223) (lf 7315742821)) (node (node (lf 10404224882845128286226) (lf 16643981317) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051498) (lf 119311307448473) (lf 2039929)) (node (node (lf 1008894837821505680) (lf 98966247473176) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 175926021685280) (lf 140202699579551) (lf 3227925))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 126459138850916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7969930299079227113608) (lf 66527500738633)) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11215841098488869093392) (lf 14027448525) (lf 1957999)) (node (node (lf 1946378261) (lf 13422878792) (lf 1946378261) (lf 1946378261)) (lf 4094124077) (lf 122610245001371) (lf 2089087)) (node (node (lf 93469629776035) (lf 117659019165736) (lf 93469629776035) (lf 93469629776035)) (lf 46734143692867) (lf 1153045214564909264) (lf 3178789))) (node (node (node (lf 1417349) (lf 3342685) (lf 1417349) (lf 1417349)) (lf 1053944579064422562) (lf 129206375243971) (lf 16712016101)) (node (node (lf 5838675991) (lf 3473791) (lf 5838675991) (lf 5838675991)) (lf 29140480991253) (lf 981902380739608722) (lf 16040911023)) (node (node (lf 2214846487) (lf 16644104312) (lf 2214846487) (lf 2214846487)) (lf 103916332548268) (lf 1826911) (lf 17249067233)) (node (node (lf 125905692565667) (lf 128654940913716) (lf 125905692565667) (lf 125905692565667)) (lf 125907840344261) (lf 1876069) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 136352864600136) (lf 127005338443943) (lf 127005338443943)) (lf 127007486189767) (lf 129757741613220)) (node (node (lf 927837191354318982) (lf 3457383) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 101715094446217) (lf 14362001413) (lf 101715094446217) (lf 101715094446217)) (lf 170427658059798) (lf 119311441764553) (lf 17248919729)) (node (node (lf 1318945) (lf 15033573472) (lf 1318945) (lf 1318945)) (lf 8523341855) (lf 123710025195679) (lf 3195149))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 10920940892388331913224) (lf 139652339056726) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 12101532530700077006856) (lf 130857454854310)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 16040730831) (lf 7315742765)) (node (node (lf 120407194837147) (lf 1187847) (lf 120407194837147) (lf 120407194837147)) (lf 11584834533905444192282) (lf 136904298930329) (lf 25233924200)) (node (node (lf 2617548835) (lf 117657945423896) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 9371954918371161129118) (lf 3408153))) (node (node (node (lf 6198790635083801870468) (lf 3539285) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443753096) (lf 13282128667113555558440)) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 15101206733) (lf 69826438324303)) (node (node (lf 4093878293) (lf 14362402902) (lf 4093878293) (lf 4093878293)) (lf 4094124085) (lf 794715) (lf 210015244501054)) (node (node (lf 29140078338083) (lf 126455112319016) (lf 29140078338083) (lf 29140078338083)) (lf 46734412161093) (lf 9445746397715736690848) (lf 3309863))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (lf 4094009387) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 87421443301523) (lf 1106053) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 14564368581) (lf 131407411994799)) (node (node (lf 4228112411) (lf 10201735192) (lf 4228112411) (lf 4228112411)) (lf 1564735) (lf 69825498701911) (lf 3187075)) (node (node (lf 125906229469349) (lf 116560715481146) (lf 125906229469349) (lf 125906229469349)) (lf 8412634141899923931268) (lf 55531981545509) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3359043) (lf 1597575) (lf 1597575)) (node (lf 1035923583082487942) (lf 123159530176596) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 127008023109831) (lf 57731273252903)) (node (node (lf 401425) (lf 3359083) (lf 401425) (lf 401425)) (lf 3288719403) (lf 5436465223) (lf 131407411765419)) (node (node (lf 7969822190145161576596) (lf 15033171973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280873) (lf 123709622509721) (lf 1153052362330144976)) (node (node (lf 2214830105) (lf 15436226662) (lf 2214830105) (lf 2214830105)) (lf 139650796044462) (lf 140202833862863) (lf 3326221))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14966972615) (lf 15906726117)) (node (node (lf 102815008776339) (lf 10201653272) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 9150593986187843240088) (lf 136904835801273)) (node (node (lf 2886000675) (lf 126454038577176) (lf 2886000675) (lf 2886000675)) (lf 11880144576919061954627) (lf 6510338081) (lf 3162395))) (node (node (node (lf 368657) (lf 3473751) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 139653681234026) (lf 129205167038635) (lf 129205167038635)) (lf 58829979639883) (lf 128108608659657)) (node (node (lf 7822122132367603810436) (lf 3416479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 1794261) (lf 13503516619794991923246)) (node (node (lf 10537361557) (lf 15033491552) (lf 10537361557) (lf 10537361557)) (lf 4094074909) (lf 6510256205) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 102266661453876) (lf 55528894308389) (lf 55528894308389)) (lf 97926090784102505085681668) (lf 6778806339) (lf 3457321))) (node (node (node (lf 385055) (lf 3490145) (lf 385055) (lf 385055)) (lf 7315267629) (lf 1679437) (lf 15638012073)) (node (node (lf 963857191810515078) (lf 10200743941) (lf 963857191810515078) (lf 963857191810515078)) (lf 103915996881045) (lf 118761551593620) (lf 140203773452463)) (node (node (lf 6375858207) (lf 12080783412) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 52232909938767) (lf 3326211)) (node (node (lf 8412526040113757855876) (lf 125356808634426) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1630279) (lf 13134568226422340206660) (lf 3424567)))) (node (node (node (node (lf 873787397950718084) (lf 3178821) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (lf 8486466157489704943750) (lf 13208364209916567371846)) (node (node (lf 1450129) (lf 3195245) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (lf 136351858458792) (lf 123709622493385) (lf 1153052362061512880)) (node (node (lf 123705863954589) (lf 16644186232) (lf 123705863954589) (lf 123705863954589)) (lf 4228259873) (lf 122610245099679) (lf 3260687))) (node (node (node (lf 1237127) (lf 3178833) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 126458870415456) (lf 128105521225897) (lf 128105521225897)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 1712209) (lf 130307900350637)) (node (node (lf 837756402579759250) (lf 12080701492) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 6376087579) (lf 136904768684216)) (node (node (lf 6644129827) (lf 98967321215016) (lf 6644129827) (lf 6644129827)) (lf 13624729795) (lf 141302345490649) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 3440987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 12175328519692063703115) (lf 15638257833)) (node (node (lf 1677910035) (lf 3359103) (lf 1677910035) (lf 1677910035)) (lf 3959840803) (lf 1761475) (lf 16040943823)) (node (node (lf 12684861589) (lf 15436144742) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 794653) (lf 1153061708313116862)) (node (node (lf 95119098552483) (lf 119858847760436) (lf 95119098552483) (lf 95119098552483)) (lf 125907571876035) (lf 6913024035) (lf 3309867))) (node (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 5436448837) (lf 61030211084387)) (node (node (lf 18143619751945) (lf 12080021509) (lf 18143619751945) (lf 18143619751945)) (lf 103366241058964) (lf 1540282755446259734) (lf 16040960209)) (node (node (lf 14966595743) (lf 13422960712) (lf 14966595743) (lf 14966595743)) (lf 8523341871) (lf 69825364451359) (lf 3482023)) (node (node (lf 3154452519) (lf 139650460008506) (lf 3154452519) (lf 3154452519)) (lf 56630151028807) (lf 13134568226422339960868) (lf 3359035))))) (node (node (node (node (node (lf 548899) (lf 3375425) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 98531217821735768159698950) (lf 129757943210180)) (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 13758980293) (lf 13355938164705535475754)) (node (node (lf 101715631349911) (lf 13422862408) (lf 101715631349911) (lf 101715631349911)) (lf 4228177943) (lf 14564384967) (lf 17248919785)) (node (node (lf 14966579351) (lf 14630469649) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 123710025195735) (lf 3211529))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 10920940892388331929636) (lf 126458199326806) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 99135754491495030974873608) (lf 128108608413863)) (node (node (lf 3422724115) (lf 3244399) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 14027448523) (lf 59930565189709)) (node (node (lf 10404368998033204142098) (lf 16644087928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051482) (lf 136903762026649) (lf 25233924200)) (node (node (lf 1008894837821472912) (lf 102264782405656) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1441185969645944864) (lf 9371954918371161194702) (lf 3227927))) (node (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 8560226109437932765320) (lf 66527500738601)) (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 14027448521) (lf 69826438324327)) (node (node (lf 237595) (lf 14227767303) (lf 237595) (lf 237595)) (lf 499771) (lf 14698504347) (lf 69826438225983)) (node (node (lf 1351717) (lf 119858042454056) (lf 1351717) (lf 1351717)) (lf 55530236715075) (lf 1013431976446263456) (lf 3227941))) (node (node (node (lf 1417373) (lf 3162463) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 129207314784459) (lf 15638241481)) (node (node (lf 5838659603) (lf 3539327) (lf 5838659603) (lf 5838659603)) (lf 1387141674136125476) (lf 1744981) (lf 17114718415)) (node (node (lf 4228128799) (lf 17046683655) (lf 4228128799) (lf 4228128799)) (lf 103916332548252) (lf 53332690034775) (lf 17249018081)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (lf 125908377215173) (lf 59930430972003) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 139651399532616) (lf 127005338427555) (lf 127005338427555)) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 1187857) (lf 3506535) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 15906480325) (lf 131407546245323)) (node (node (lf 119309428007061) (lf 14362386518) (lf 119309428007061) (lf 119309428007061)) (lf 170428463366166) (lf 136903762043093) (lf 17248886993)) (node (node (lf 2214846489) (lf 15301640209) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 123710025162959) (lf 3244301))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 123159932829786) (lf 101716168335525) (lf 101716168335525)) (lf 114912455614661) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 13893198023) (lf 7315693645)) (node (node (lf 102814874558611) (lf 1105937) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 136903761928345) (lf 25233924200)) (node (node (lf 2885984291) (lf 119856968712216) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 9371954918370892693662) (lf 3424537))) (node (node (node (lf 7379382255801213173892) (lf 3359063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204361732267) (lf 136354877866086) (lf 129204361732267) (lf 129204361732267)) (lf 1663051) (lf 13282196222757233557544)) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (lf 434227) (lf 15101206729) (lf 69826438324271)) (node (node (lf 237589) (lf 14630469639) (lf 237589) (lf 237589)) (lf 4094124077) (lf 745557) (lf 1720444884026638398)) (node (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 55530505183301) (lf 1153045214162190496) (lf 3375401))) (node (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (lf 7315234859) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 118208171548823) (lf 1187845) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 14564368533) (lf 140203773485263)) (node (node (lf 6375596059) (lf 11274616849) (lf 6375596059) (lf 6375596059)) (lf 516155) (lf 53332690001951) (lf 3195139)) (node (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (lf 8412670170696942895236) (lf 59930430971941) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3391811) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 663569) (lf 3391851) (lf 663569) (lf 663569)) (lf 3288719399) (lf 6376005711) (lf 130857723322570)) (node (node (lf 7969822186296669536392) (lf 15033475168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 136903762043081) (lf 1153052362330144944)) (node (node (lf 6509830173) (lf 15704342545) (lf 6509830173) (lf 6509830173)) (lf 139650796044446) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 119311039013063) (lf 1908841)) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 16040714439) (lf 15906726093)) (node (node (lf 120407194820755) (lf 11274616839) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 9150562459341049888920) (lf 140754200363224)) (node (node (lf 3422871587) (lf 128653061865496) (lf 3422871587) (lf 3422871587)) (lf 13356277955) (lf 6510223393) (lf 3195163))) (node (node (node (lf 630801) (lf 3490135) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 139654620758136) (lf 102816082649251) (lf 102816082649251)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 7822230218758660702340) (lf 3441021) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 483379) (lf 1745091) (lf 13503584176538449985582)) (node (node (lf 12684861595) (lf 15301640199) (lf 12684861595) (lf 12684861595)) (lf 499765) (lf 794709) (lf 140754603065566)) (node (node (lf 55528894341157) (lf 109963242962996) (lf 55528894341157) (lf 55528894341157)) (lf 97926681079912863791333380) (lf 6778806307) (lf 3162411))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (lf 4094009381) (lf 5167996997) (lf 136904835670185)) (node (node (lf 1253401) (lf 10201636888) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 10805829787) (lf 12482723857) (lf 10805829787) (lf 10805829787)) (lf 516143) (lf 69825364451415) (lf 3350935)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 13134568226422340206628) (lf 3473719)))) (node (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 139652204838996) (lf 26940786663433) (lf 26940786663433)) (lf 1646665) (lf 13208364209916567371814)) (node (node (lf 1712273) (lf 3309933) (lf 1712273) (lf 1712273)) (lf 4228243499) (lf 7449731147) (lf 129758144315562)) (node (node (lf 50031738724379) (lf 15436128358) (lf 50031738724379) (lf 50031738724379)) (lf 136351858360472) (lf 136904298930389) (lf 1153051262549885104)) (node (node (lf 123705863954585) (lf 17046683665) (lf 123705863954585) (lf 123705863954585)) (lf 4094042145) (lf 140202699612367) (lf 3293455))) (node (node (node (lf 1368199) (lf 3211601) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 128657893703776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107668906181) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 53331750412361) (lf 15906676941)) (node (node (lf 981871590655615122) (lf 12482723847) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 1558297154224209946) (lf 1153058409375531192)) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (lf 1630403) (lf 123710025179297) (lf 3211553))) (node (node (node (lf 1286289) (lf 3178845) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 120410416455883) (lf 136904835915977)) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 1761427) (lf 16040943791)) (node (node (lf 846764701413228692) (lf 15704342535) (lf 846764701413228692) (lf 846764701413228692)) (lf 4094074909) (lf 696397) (lf 140203706269886)) (node (node (lf 99517145063587) (lf 123157382692916) (lf 99517145063587) (lf 99517145063587)) (lf 125907840311491) (lf 7181459523) (lf 3178801))) (node (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 663629) (lf 61030211084331)) (node (node (lf 1261025489527685140) (lf 12080685108) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163456660) (lf 188022797295638) (lf 16040960177)) (node (node (lf 10671579287) (lf 14227767313) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 69825364418639) (lf 3514795)) (node (node (lf 56628003282983) (lf 116561655005256) (lf 56628003282983) (lf 56628003282983)) (lf 56630687899719) (lf 130307766132933) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd2570c8e9003e18dc5704845908a1de25edc1ed05f5296e5f18bdb17ca1eb447a88e9003e296a5f2c7790f5a23d41898bce97c723f4593877897c3133c2254bdf8e3e2f76157871497b724243bc8b2396462d525ecc8c10e4d2f5e4718bd596d21c9a5e9c8af105d2f46371862a979f2c9c47e4bcd8cba18b25dfc909177e2d525e5c6e10c592f26316836f03ee0c225e3c38517092f1649086a512312b5601380210c7e2b525e1c29b07512f0658a88c0977f212c5dec7290efe232259acbb716692eee1fa8bb983ee18ca5dbc6c50dc224a45abc37b0e952cd65ab89190c8e2cd45cec1f70c592d5e474801f07ce18ac305840b03ce136400e4ae18c8e24641f3860b03ce136426b801c91030c5c39d4849862e1ce23f3cb0711a11de64928ae10f5a23d444088fd10920094011831911f20b3c17587e70fda1de43bf87d110962d5c39b8527170d2d7e36d8aa896af0094010863716bd2b864928b9d15c22d5a5dac6710e792b8644088fd004a008c16782eb0fca1e0c46e8ae1176715b45d74b9d973a24925d8cb950bf52ebe1bd874c975b009401082010c8608a25d5c56d170a2ea656e84fa96cf23144294a8391be213a440c7ad11ea0c5c54188498e721cec293890916aa21243be888117492a0e5708b6715060dec3b38915170a23743c1887b17492a0e57087ad11ea0c5c1bd873d0a4e14b4484891516aa2a0c5c24b5f96be08a25b3c90d0f5a23d418b851b16ce1cf25d3cac310f52e9631b86590cca2e6e5d2891c96cf19cc47c8637004a00845b386590cca08a448e8b9b12312e9657d8918974707b433486088f5b03943d64b7987fe1872593c02500460b3c5934b3183da19a435a860895cb125c5bc4867919a219a422cae50e551eb63d688448f4321bc3bbc0790eee1e82422c9250e5623043bc8845121a2d5459847ad81ca1eb25d0c34d064d1eb648687ad0a2624542878ba08f5b24345ce84d312122dc44828557122a1cdc31b8b55004e008c01088450ef21eb44158105085a063425e85ce9743155c4844b9f8da21d225cecb9d1212155c5ab4b9d89a624325cdcb8315f52e6635f806c972f1ad438c47d3918a1f4a5cacb0710f52e4e58d8ac095f7009c0128afa97230f9c3034b8f8d7e1c7a5c6ca630fd12e2e5318846971317443104b8796aa24225c2c56d0e992e0e43e87d097031bcc3ab4b7f881e18aa5bec2b701192a0e54188dc96f72ddc4044b7989321d225bbc8d50fcd2dd631f872c90fb235443e47cf94e21f3a5b9c8c90f6321dc3d84b718ce21cda5b7c3e70c152db6363862496d71fc446f880696d31dec46147b5919a1ed25b3c6590ce6247410088f896cb19dc5894b6383120e625b0c74d094a1d2a3ccc079024e1e643dbc8cf0f6d2d7e100865912392d763958b090e992d6e27d84a30e912d663c188dd0e992d5e3b3891496ab009c01184ea96a7199439b47eb8fd608a45a8c77d0fa92d3e39187e511be22c25a6c6e10eb12d2e4608b4991aa234a5a3cb070fc92d16287873c9687143c39d4b418a262cfe3b3873a967b196439b4b3b8a2e1cda59cc67316252cde2b4874c966b00940108b3395a208a257ccaf90fa92b96013802315c92cc62698908965f2bcc3f84b2d8d8a18b2595cb2105cd2ca646e874a964f0bac590cb210fcd1fbe3c087ee964b1b843ab4b23908a2c863bc8b1f91821caa58ec77f10952c6e2758881115e212258cc84b162f21dc3f64b1591aa2112589c3150e792c4654687ea961f144c5654b0d868e0c92585c74b161322fc583c8df11b92c1630e8b03958622fa580c5f915ff2a7c3964afd87fa187257dc5d10bf12be645788c695ef1d2c57ac8dd15e71e0c578c8bf0e552bbe152874a95db0c943fec7830ff92bae1688ae9804a008c1754ad195a21f52573c6530e6d20c63bf883095cb23042698779121221142754ae38a461cda570c76112512b7e20184fb094a187256ec853118a238a56dc5930b992b662078630904f22f44134ad78bb21c8a56ac3ff08512b4e2ba840309f52b463be88c70e592b3e3c188bf0e592b36370871c953b1cb454e87e695971d9c39b4ac9881e197c3184ac78f761f6e45487da958b0b441a682e69587237c4434ac187a217e255fc5d10bed2af63b1852d0e752aee16788dd11c61e0c3bd87e5100e1fd417483a501f20c2a55cc29504952ade3058609091e1b040364ab58c16182424783ea955712dc5554ab384ba1a82558c20b0cc218c2557c6d90d412ab62e986a50d09225646888df11292aae15d808c95531d843ab4aa789120a0c0364aa584ae0cfa551c4ff01ca26c2550c6e70ead2a7e43e8a9d91aa230254dc0e901ce2a4a54cc9b1017a277a54bc3090c3e2a563fb888d915e2232549c203040a299e53380089523071c3064a8f872216943af4a8d8efa2202545c0e506152a261008308950f26c42978a04950b1de43f382e895071e0c4214a818d321a84147848900d929fe36d869894fb07dc0e381c48f1b1e643b8c05d0ee21e323b5c76b001129ee236869e94f302fc53bc00900ba1dac466878a94eb0c24539c8bf14e3237c3f84a6f8f2e233441e4a6d870a1d2a535c3570e8529a61e88a0494cf01e43b788cf0f3129963cc807894c71dec46b4a619162237c45f4a5f87721a5a52ec20b0c61296e26b84d901a2007452cc1df05f5) (q (ReplayFast.packedGroup 6 0x105a20dc04108351066020841887df00bc1f7405180760142268c09f09a1035e01580d681ab00ac06a40d980560362166c09d0599068e04d81a2834f026c0d3404d807601320d4c09b0351013e01d804e957309a455c4aab80822aaa078c03d01e103ce01e80f2842b00fc10a4211807e084207ac03d01e90fae01783ea83eb00b40fa41a581360692109c03f04250fc601783f087db00bc1f643f3805e0fca0f9c02d03e507c601681f0996f121c65b4367805e0d9a69cc30f181707dc60586329a6f1c8416c81d90bed34d60cc83a495af01ac1b548b391aa22cc56b4d338e2e12b438f4d318096112a697c46b0975226e457889a9a5b347c3954d2b97da306a694c04b0235349e57a8c2c9a4b0b9c3f4c8c50fd1348e2bb8a12912f235444b4d2187ca183a68fc8d3118134760c183389a371adc35c806c8f2f1e5c03c4d198506098268bc5910eb531861ff8c6087b310ac21683af07b1345615382a50611344e1c68d118ae61d32687c14f05d11e4e02e886d0f2534362bb84fa9a171c5c246871c9a132d244284d078ba2285a3b7c76f0011208645e88209a0b0a6414b83089a070d0419b481f919e207a680c6770a5e1cfa67fc04b022133f60e1833699f7098419b4cf9809614bc08c4cf781ca26aa469c8d511a61d0a67ac52f0e7933ce362875e99e318c40fb830c99df080c2ee861e99db1b1c3a44a6f94de01e2675c25d066d33a63d5810299cf19b439c4ce5899e1c72671c8e30e9133861f2860699bf0cfc19b815715012e663608b9899bb0b5c1c2832698ff1034318439798fe30221cac397010e0e52608c38d0b021d32445cc111115336e20b84a9096e1c6266cc6390e522c0c3104cd785f60bdc0ae80d499ab0d1c4fc4ab5956a00bc3054cd3891a1342668c2d7199f0dbc1844ccd8ce630ca665c8b30e452a5e2ec8a96999307843044b7d807e2df2663c6e9071e1d62662c2c90dd21c72661c51716e133061e88cb98e4617d454688b698b3075465c8c58997f25940464cbd8a920f042384cbb8ba2174c5264797919a1e5a65ccb1105cd32de1dc8470996b28dc2918a02996718745d385f498831c8c62084fa914723344514cb185a20b9a657c2cf151532b63b0873699571b643154b97813e027436c8b96908f23144234ca98dd61d5a43fc8c510fd2ca646f8b288f5f23143d74c9b99362392416c8c51059329e3628b56994b027c04e86a30e361c7c36c865113321a944c84ca38bb21b1c6274ca191ae1fd418547fb90261fea64fc6c5193b0dec57b4c9b911a187264cc3ff09f6187464bc88d10a932565eb874c99272f5c3a44c9191c62eba647cc4b0e913236105862c99171b143a54c898ca618b2643c767133932163c1872e9907199c5c84b1783da195c305484b90962c5c1744c8181ca30dc1bd8c7f98860c2a63ec0170036139263dc3070c4531e61858a9b06111e6e3cd80788edb18dc3b64c7781ca31d61ff8500960b2c143934c7396961c9a638c6510c0d31be2b38c36959f1b1438d484f909e18fc567487590ee21d244ac8950d0d31b6351860898d72a0c4384c698c6e1cb260cc5d11831319e46d87ef05cd3196068811a98c71cac4ce4c618bb2187262fc2cf05cd317618f82fa98b70c74068831e98b3075455f4c578a36220262acaf50e91314e35185f498a302f41754c4f8402187a626c8e30feb23143fa4c4b91c63126462888a988f07541738b11158131162b288dc9887215c43b87f89883214446a88b295e713fc579884e987f2a0c45f4c3d8c961cb261dcc370eff215c072836f05ae1dfc3fc830a977b2ef442b485385d22a0c3f2477b90a61dec61cc8e3176530de07284fe986b191457f8ac098670c5439c4191832216e2530c72314c21cb246ec72b0f0722fc3c188dd175d30c657f85f69023239c1d287818f022042617c6c70c3930b62b6874894c7298c43f4c2b8c721c9a614c3ff0c41309e363861e984b0c2410c83a29847034417e43cf879e17d2610c3c707ee10a260fc0e5183b0dbc1854c1b8d4a1d0a60cc2010c412ca61bd8b288d4f174c35383d30be91fc63f888df0f55305e2e98c158d4a17d2609c3090fea30463bd88e30e95303e1bd830e8843140421081008edf233c3b74c0d832e1e363c6807898170fd42804c0981ca1402603c0e506193016167830a88f71a34343847b08b1300e3528a6a98031b1c5ab4bff89aa2602443cacf110d2ff605e84ea97f70d0c1d24bf98332040a3c5c78b00b92fde2b285ca97eb19141e885f497e70f4457f85f497e31d944d04acd8542092a3b6c63f159a26523b5c76d0ed52fbe1ff84fa97db235c461c77b11861caa5f5c0bd05d12fa603c86d50f3e21b44554be7962217da41ac8cd10690d9e1dc848707e10d961b3806706c92e3e2668b8e97cb1234245860697c71b94107862c97a310545e84bcf979e28142898a00979f145c2948a22976f1b9438e4b358c6e00b401789070c922b86305891a95ab010c0824a5b908a282432489cc908b18ec31e89c0905f14ac2e647d5881a18aa3beca5b15c21de447c89050c962114486802500421cb4463877d0faa009c417842907ea2b5448e822903ee22fc3c188dd176e18d2570c77915c22f3a591c65b0c592b863bc8a5b11f200940108b2312122b8439688bf118e1e0c3be88dd0faa08a4100891d0cb6) (ReplayFast.packedGroup 6 0x15fc5d48b9e9c33174c4f24e178cb62dfa70ac5d70baa1dba6b9c5651ae5384e3638a3e9c230d0c1ba82d10fca1fb45bb87fd160e2c744048327064a1d2c3a683a5074605bc15084a502860b0c3cb87bd0f16066c05e848109d5383e1e1860a9c1b369c2098ab49c17070c12f4df5868637d26fdc52f1bf53826409887b0bed381e04880950459381614d82a5044d380e2ac8a649b030c2c68a8d8101d5380605d84ea9bff0f442fe4dfd8a2e3652563c127158e09326fdc66b0e6d37e62978d949bef177c40c4df5817a34d45bd82e89be7094c34c4df181ca268a6f7c2d1069637b605f82e89bd70054008803e9bd3010c1154dc58c16181c0df8dc49bcf1ad46f14de5808610b26f1c6510c1137860ea8647153a32c26efc1d50bf91ee6473878111c21ffc47187e905a20dd41a187b89bbb0a843cc4ddb8d9e1d2a6ecc3c309d515662ac85550ee10d26168834896a7146c5a94dd78a1e2cf2203c3af080d375628787369ba7264c4ad878c9ba3192c5034dcf8d8e29b26e6c5df10b5372e0ff81fb14cd37261a182e89ae335c43944dc78c16181c6e2c28d03e1370e5f284d09b831ca45274349869236fe0e882e69b7b20d43c54dbb86ea35aa6dcc2111b6f006c0df8ab49b6b1e044734db398320e141008c4d1ad536c61008d6a9b5f199430447b985d20c9c69a83a5028602940b1812701861e943dc4dad870a0c2a6d5c5d90d8e216c47087489b5312dc20b4da78ca618aa6d2c6510c55368e25484d0984b0b4460c88e311ce1fa43fa878106ea0d0c6128cb09b430e241c3878c9b3f238c16b88189b3b048c53b4d9b8cb21ce26ccc4830f15365e45586d49b2b197c39b4d93812e024c2dc4d918cb218aa6c7c2cf10b526264c480150022004c44e4d8d90262bc2004c3d70012208a6c5c7e512a13626168885a9b0f1cac51b4d759aea04926c2c3cb0809360e24f8a649b031e9c3cd4d7f91c230626bec85b11c135ee2e8885a9af3191c5ec4d7793ba159c4ed4b4786ea25445a3874c9aeb1edc5324d738e5635c645f8b07183135b66b68d6f145e15dc5114d6f8ad215b45104d6d948628b42b38a389ad70b5c1844d69849e1a726b3ca410a9a28da6b2c4ab096a112a6b1c36f1ac30d1c1d14d5f84ba337a6aec36f064d2d2e5a58c1a9ab7060c09f4d599486355e2a68a389aab292c32389d29aa72e6403683e90c19354615a82b90389353e10786349a9b097468d86989a97346c34b4d498cce181a6a3c65b0c55309e2ec8c269a8b28fc2a68a349a8335046a1ca550d4a292a6a0ca551a7e292a60accbb182934fe2e985f498330e143a645ab9496274c60c8a508b4f16ac04485a681331c04383869680a302640284d37947615345184ccb81ca26ba62cc54d144525a64818743069a277c4b2c54d13b9258613e869892bb22742a688ce929b005c4a64959808200fc31a49558c1a248e0e0892292a30754562494d8196252617d82f9051607ca4a2c65f0e7925060ea82e6927b0dbc1d149398a4624d6335873c92631a5c14186a0925f06641d5492384fe07c2489c2d706de08041848b6b0745240e4f988f38a9a27c2476c1d3157d23a61678d3691bf18f462c401d921e007246ac90b11a9233e48b88ce919b249c46648c59256231245ec923117922ee48388ba917323fc45c48b791ee22da45ac91f116922c648d88b0915f23ec45748a9920622a244ec91311390236479808c90f323cc43c486d91e221b201dc029007500c64758030900b007c402405180520142026c0290099013e014804e808f0244023404581220112024c0910091011e0198046808b00cc022404980660122046c8ed0119005600a808c8027004c04640118022023200ec94d003923564a4801c919f255400e48cd92ca0072462c969003922f64b0801c9177251400e48b9927a007245bc935003922d64ae801c9163256400e48af92720072454c941003922764a8801c90f324c400e486d925e0072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c900b23a400e4085810a007201ec03d00390176402805c80132014004407990da01e22f1c8a90bc51e4645487908eeb22a43ba4773917a1dca3e3c8bd0f8d1e9e45e87a68f4b22f43d24789917a1e2243bc8cf113921864678860906f233c41b47d9919e1f623ebc8cd0fad1f2e46687ca9033231440c485b91aa332a3cfc8d50f3d205e46a885a8fff23543ff481391be205a3cac8df0f29200e40988028f67204c3d9479d90ee1e7242bc87710ad0ed645783b48e4722ec391481b91721c8a40cc8b50e45205e4588722902b22dc39145e390f2178a1dac81907691e7e40b83b48f3b206c1da4795902a0ed203cc79f00f11e463ce807880bb1e5402e478f8f1e01723bac79100b900263ba80088ee71dcc0044c478c92311a659c5d119652a6e01a8a9a952700dc5494d3d8e56290266dc04119b533662e88cd896db17645b64d018632340269dc65518fd33e618c8cf881d700d407542c5812a0b120cdc0930335030e01180c2818b008c06241d9804a07620edc02503b5081e01b8206880f00e42034405807210121ebc02707ad0f5601383d4808f0084023404580420112261c0970985130604b84c08093008402440c180460302669c09f19a52e5e3288b96883b010420e44178082))) (q (ReplayFast.packedGroup 6 0x3a660a388649d2f2d9c2804c6d838e31b274ac2a114c938c605d8e309d27200447183250cfe1d2a401c80311b5385670a8a648f431e842c14e159c2a204a748c3bd095e105a747cb6717dd2c6658c84ea9d1b02d42754e8b951a205256ac0bd15a93a2670381d5131d3a1e1e684229d0b026c04f85ce9d0700e401a85009cff1e1402340a5814a39fa740c9dd09b6276a73fc9df0aae15344ec84d513b939f632c873c9cf715742ad878a9cf30a6c152822a9cef09e43a14e758d5a1d0a739c199075107ee2ee81fb0c3d39761dc848707d938ce32a8b90814b02947124de19486155c6f04e2b8aae287a713c66b16dd38965218557143e384626a8d58968f1e243c749699cd6108a3dcc3f709f50d2605180ea828b0a6411540a585a205143dc8953122a262c4e4834d06ea029450a83490e9a2d843a58e2b1c4a25a446b88d111b61fa43fe87811bde0c9c1d2816f15db39740cd4969922a262c1a689530e861a8c7088951158a28ec0e38dae86930d3416888e311c2239c3f487ff0f0237bc19383a50a9e157c0b18e26814b0dd42738349014a14e42698d6c8693139c1ba898b122a1d345a388e311c228ec3f48b49158a0d2457681c7039214e44b44e25869a0b445f587e50ffa0c9c0b7854f1c4906f60de8e329cdb1fa41744e2983aa38a470a4e3f8a5e24d23dcce3f0f72155c4e147b99c7e0dd42a687b9170a134c4e247b989ce1ee271fce6d06ea155c2a68e3f142539c6304860d0cd60faa5c6cb8d05d139b67368e6f89a613546b64c9b8da20ff464d8b9e9cdb139c1ba854d0f721d32735ca83105139a628d873c928b14bc4a241458ed20512733c6b50c0d3996491869e9cc7294c2e98a489cc30dd41a18d349cbf010c2144e5d8f221f0a72dc44f0d2d39663ff8808880f10ac203842c9caf08043948a7394e635aa1a5c2d10695343e32a8b7e86970d2c6874e5589061dc2724c3f5085537d61ba82d11be925961238698828b05144ef8e4912c9394e1a7874304de0c92728c389070e299225fc4bf07f610aa727c6b111d936b616b8dac9c9b0dd46584e49828a3922725c4d313b5392671e84d513b138f62ab89de9bbb12142684cb1868e34d2612c3cd08592d4e4ba8011002a004c45c4145828a35640a28b53139215344e34b53828a0b441a68b53145e0dd465887e50ffa3092658c3751bba38ec50a834d19620d244a881c7039228ec4b488d1160e1d343328dd51ad925a6517898b122a254c168834d064225a435184830aa61e3c2698d6d0e9a238c47088190ffe0c9c30481230ca61dcc2ed8a3c9c77153c5174ddd945e29041a682d10e56230445f87ff184b2c1c193853d0e992d4e0a283750aba1534488894f130e38ec3958a3716a61f943f78b0711b638f43a64b538a9a261c4a789110aba0b441a6832119620d244a881c914622d4c4d78ddd0e9a238c4708b490ffe25a4193832509061e4c71388190fba01d47194b538a9a30944688b07170a2d4c5104c258a9a261c4a789110aba38f46124e438a9a34f62ab8a12828b34f40a28de189aa287a590c7750f760c2c0b5c16b0152049a3ccc1750ad629922f1c5d10c7a17e20a2cd3d0a72390c4e48375014b262c48a895305a20d342f18a4115da235c46887e90ffa2c1c17483270e961d345b08145014a38ac0b7879895db0b441a6874309062bb44328147029e0c9c17487e91001178e4c5891505a20d342f18b2111a21ff4583832702de1d32590c2d1069a1d0c2418aed118621944008147064d21962b1877510c5178e5f6834d1bc2262c48a82d10e86230c40085e3029e217e59082e88bc7120c168834d0ac6217c43288630f6a01741a4826f0d5a1f943f7832b1196049c3948003000a19042f188129c8734f41ba8e4309aa270a723c013115d391600988cc9c87135471f4e418e56258a71fc55d12fe242429c82d1069a38fc3a688e311c21fa43fa87ff06160c9c0b5855b1c4d38fe2b684db142137762b8857305a20d3471e88d711a21fa43fe8b0705d20c9c192874b016e377271ec5710ae60b441a687430ab62bb43b8879314ca227c71e874b11c623843f487ff1c4e0c9a71ec2d1069a1b3c15083250d6620043f4895095db0b445764e3b85a20d3446088bf16ee1ffc583855d064e1d342ad85731c4d38e653187429c6f1b1c5274e35897e16e2719c68104991eb601180210f5a0402718ccb1069238be0e48a769c5b02a427f4e2785a20d241748775014a1eec0934d3d9a7a388e2ab8a429a7b0dd42ab89c91a7a388c168834d1c4e1d3447188e10fd22d9c3ff82e912a20c9c05e8a3b02d626c427f8b531445389e168834d02de16041938a2310021fa41748951017a28ec5a989b09c4734f44e485391c4e262c48a82d1069a38ac711874a9c570b441a686d3054228f419286591002200c3f488db196225443a181c718da28ea713c9c9131624544a985391c4d38a605d82ec9c4f0b441a68e2516c2388e47188e10fd21ffc6f78349064e157c71187b50f153896168834d0f221e5c3dd8e250e86157c2b0878b15db0d241378aed0fc9389616888d711a21fa43fe8e23064d34f6168834d1a7a230445f8b490ffe2c1c3a183250e961a8c33f82470d8a1a6451f46838d060932711c2d11bde0ba405d81269c43223440a4e1f8ba2311a5adc57f16b5387625184fa9c37) (q (ReplayFast.packedGroup 6 0x16542cb858b1e9d0d5612d838f067d02361ab808d06aa24ac3b187ed11ee14b47ac8f0312150d561aa800f001a002c3f688f7011a13dc2968f53063222bc7ac890b059e0b84032806306f60dac1fd874b16c2304433e87c1061119f647888eb14ca21dc1ab801f0fe62d245bb885b14d60b9c33e8e2904f2157c35947c1801e003400587ed11ee13dc7a98319115e08040fc88f111d60dec1fd8b61182201e44558a650e960d5c167802b0052007c1858f5b01ce044c3b7818d074a202c6fb86d487f70d5c1bd82cf11c6239c3f487f50f020b9c184821903990d56007800d00161fb447b808d09ee14b47a98319115e0b3c1bb82c103fa0c243fa880b039b0d5c1d1408d9eb2242c2d987ed11ee0b3c007800d00162334046852b120e2b8439688c1117e232c5bb8a710f020d541e681cd06ee34141d4819b0f7e1f043c48c24879b0b3c1bc80e9061507361678f591216003c006800b119a1fb447b808d0a562b8439688c116ee0d5445f8a83118e2f4c48388f111d607343c38a6507f613ec280849701ce108c21583cd078a01146f6835705cd37b647888eb003e1e160e88e2e839b0b3c7ac890b001e003400588cd0fda23dc046852b15c21cb44608b7706aa22fc54188c717a6241c47888eb003e30943c287890f2e0fec27d8501092e039c21183cd078a1e3c3b78353039a0b9a1aac3551bd930961ab8c2495c3241c017802d0c6e19145704f498eca1d5a612c72d1182231c5bb8bd305d20b9c05d88f111d6007c7a4876f039207340228c249e9323c400f83c507ee108c214847f1e9201127b0c57f1ebf0fec27d4f2986f60b3c7944c258ee211fc612408d9eb2003c006800b119a13dc3f688f7059e00ac01484e5011a24ac1bd8f5e811b0b840328063001e0034005858b1ec20db41b7875f11520dac19c8337027202327b0c7ed11ee0b3c01580291ebf1cac45f88cb14e21e0418580db022606347aec35707492fee1b78bfa811b0ad404686ef04c11f7e3ef82c49eb713dc167800f001a002c06d80f502fe0c2c0c2836f067222a27acc7ed11ee14847524f53805600a4005811702363ace0bc80f490bf198439e47ed9ea6245c005800f001a0b3c3f688cd10be2354269890f01ca0d5c47888eb003e1cac46088bf16ee29c45418eb305ce0c2c75b830d035a3a942808c370a3a3ae44838eb50edd3d5e3a68b610f41217e1ab885e9ea716cc79c47ed8fda3ce648b800f001a002c79c4e358ad638d27a7cd5b011a0ad419f47ed9e9e243c07282cf06ae3d4c28f85291216241c210c0bd10960ba43f287ed15061ec42104f558e761cdc339831a9ea70d5c7a7890f01ca0b3c017802b09ea242c05e885305d215943f287ed14e21ec418580ff06f6063449587630b913d4639d87370cda0c6a7a7c51309a6242c3b383571e070b3c7814f4d82021fc41864b1983aa2c625c6cb8d0e853d2e37282b10c593d260e887709e8f1b343cb4f458ca2182a7a1c02f005a18dc305438d871a0c2c7a0c1730e99377e35784811bbd3ce679c895c9e7f0e34070830a9e7b1cac61fcc3f0a011fbe017802d0cd2183a2f8c81b0e46216c58e87ef118213ac17585f10e593c7601780290c6e3c7459a4f3b8ba2310279cc00f001a002c2ab84d511a9127e24f8f3787621162785cf0b0ff13cd607484fe9e6730fc61b4f318c3a188c2ed8a9a9a230e246884f2f82a2052c1d24405875e1012796c58b0eb53cae1c58f299a2a1d2a793c25b0d313c961bd830896532ca445f4f2389d20baa70bc6d91c2d3c8639588cc953b2a741734f1f8dc618b278ec4cf08993c6e1d288c39186202a782c6e91e093c663158f178c621b941084acf8ba208046b587f30fee21f45a88bd3111a17d4115842d0c3e1a8c15f84bd159d3c562ea85d70ed52c661e88b1905d53c4e18c873a9e230d5c4254f0f8b961cc42e34f038e6e1994781891a9e1b206c785c8571811214e05e8853186d2dc62948b709e13046c08b817903493c1e33888ba9e0b1b9c0464f03801e003400586590ce619c445a88af1c3e241a780c3d3079629da77fc81311a11af60c083928b7f06a40d185bf02f61d6a35dc6bd0d7601b277ec2010bb60c3407387729df70c5c77cc0d105f13bde03480670d853bd61a082fc9de7140464bcc970c413bc610080e507fe190c0218c0910aa21645a887b30ff608ac081839d061d3bbe1ff8043181239ac2154eed877e12a420e4eeb8802100c5334ee986de3b6c1854ee78a023b9642d88509dc72064770c8d70e853b7e0d085ce909702f442584ea9dbb0edc20e4edb90b61fca76cc6c50e2d2a1654287f29daf0dbc4fe4ed5859e0d5c1744ed386720a0419f429d853a06d41254d1986720cf41598d189da307b43044ecf86ae07547654ca186f60b3c6508a6a9d9b0c2c75b83790f2d3b2e43f87e90bee3b2639082e69d8f05f40d14ec588ee0f52761c98d002600444674ec18bae0b4c40c4ebf86ba1ac43a14ebd8bae0b4c42d4ebb80721dc475c40f182fe03c275cc4a102ea299275bc30b05460c3275ac3f70a013ace05b82d505d13ac602584489d5f180430184909d5b191c3944eab8026005401e4ea98af62e7a753c6d90c593a96015802f09e93a8e1f48c709d43025c048842d12f53a7e2bd87489d3b15dc512485f817a217a74dc1af04d60932714ce2914c9) (ReplayFast.packedGroup 6 0x1b1c3a548eb878e17542fc47ef8aee13fa319cae5098514663628698852f1d943ad422386fe1e320cbc5770e9902362b384fe80cb1bbc2cf875e805f059c0b4874c805b1d7c380875a80572fb453540298e86007e5a48808801b0a8c006400f836e06b4173400d852e0e8a005c02b001e0034005802d011a23fc03288cd0052246c17e8341003e23ec33e87ee803f003c005800d005e22d404688ff005600b4014891b05fa0d043198065119a23c4475801f1e861cbc46388bf11962234538878107460e9416182c104020c24390830f0c42187c0b282230946052c28c402f8052246c017802d1e89018e62185008053003c006800b00ca2334319808d11fe00a4016872b117e232c5388781124e0e8c1d282bf032e22ec031890f11ee19d4495824503ee0c4c71448f78c66003c006800b00ca233439588cb0f02249c1d18c2104ea23c400f8e6b11ee120c3c748f7801e00340058065119a1cac4608b15117e29c4541863311961e0449383a518420e8c13a8197117623dc031890f115e0b0459a890b1cd6245c32388c716a20234475801f0f121e9402380c109d617cc1e5822903f21dca48bc8f111d6007c072818f186e140425085198f2e3662031c063001e003400585190a2222dc0cc891691ef18cc007800d0016018c16d830b01ba039c47b8519003939ae007800d00160194466872b11961e043198f2e98bb0b6c42d4c21924e088a59ac06500c6023447f802b005a149462e492b805200b433a823e832f249c0cb8223801e003400580651a5a23320cbc00f001a002c03288cd0c8a18cc39588cb0f02249c1d283a3117e29c44638bd3118221f404688f111d6007c13a814b09061e3c3c587c7032e0c3c18481650e420b6c16c8773078e17e40ec8223058210b421484950f2d065e4788483003e18cc007800d00160194466872b11961e0449383a304ea0e940a58771107e1f8432288c717a60a5c0cb82c51216087c1e8842d085216dc25fc4950985065e478801f032e1dc43f0802b005a023447f82fb00ca018c14b82c5042e0c7c29084bf0326245a0cbc063032e065448b852111ed12fe015802d011a23fc17d806511e223ac00f878b0ee21e5c3df87e1058a085c10f831f01ee134c0cd84bf121d249e04688ff005600b477a4907814629da3f6c3d109d519f63518d2c8c670dec495867d1e710196032892b001e002c00680630fda18cc1bd800f0016003404688ff005600b417d8317116e0c5445780630e6a1ccc47888eb005e007c072856d0afe160448b851f0a52242c4838b350086182c48d83d117ee0c3c18581f903fa0b6c3cd8773184239ac75a463386f6003c005800d011a23fc015802d05f60c5c45b82fd0682018c5d788e311ce2d9c3c083a50332245c2898c37121d0196031802b005a023447f82fb0e660194007800d001618cc1b6836f11521d64663875b1e0a1b6c1308183067d18ce007800b001a018c31987ed8fda0072319c00f0016003431988b5011a23fc015802d05f60c5c45b8315115e018c49389170a523bc44834927801e002c0068633116a023447f802b005a0bec18a88af04020c5c45b80e5061e1fd47524633801e002c006808d11fe00ac01682fb062e22dc18a88af00c61cd4399802f0c161b8448d8927121e03947178eef122e147c294890b120e2cd41e88bf7061e07dc31984171e3b16543ab4bf780861fdc3fc8bd30f62215c6f2810309fe12f40c68bf69ddf018c015802d011a23fc17d87350dc2249c487800f0016003418b88b701ca1ccc7178d391d4b202c17e83411a6934e63fa8b671a7138be1b68b4c924f018c3f6c5131e71018e79c808d11fe00ac01682fd06820bec031892b06f6002c006800f1d4a242c2a7889d0fda249c18a83170ece2cf445788b7116a3c741008e2f0aca161c5d7890f11c603943fa830e9c5f003c005800d116e171425e84cf120e3bbc26d801c8fdb3a94485855f0ac2018c495837b11e223ac00f872b118222fc4658b49160e1e043a1874b16c21d341d283a3053605a413a878c80c7002c006800f011a23fc3f682d71152018c752890b0aae153c48b889d0b163c841a08f4f119a1cac46587811c5e19f63b2867c9e9f1d8c440875b0b920e440d14e2f8b1638ba790c08d11fe00ac01682fc9c5f0e940c687650b9138a645b891f81ca0c3a3f6cf390fda0dec49587650fda0dec33e892a8fdb023447f802b001e0034005802d0fda1fcc3fb87f50ff621f4446880b11961cac49382fb05fa0c5418b8341115e22dc1d283a305820b0c0c78199032a245c48f87671e3a2cf445a8e2f123617443108f211c522352790c8f111d6007c310861f09462994783c77107a70f4c781c4830be938be017802d0cca182a714c00f0016003459e88b509a6243c1ff8f070e6d1fb6007800d001638a44058b691e420c2c04688ff0056003c006800b005a0bec18b87ec9c530c2c06d808d11fe00ac014800f001a002c01682fd06820e940c681130fdb22dc07287ec9bdb136c44e491f811a23fc015800f001a002c01682fb062a22bc100891f1b7f1d9c59e435386a636fa682c35305ce09c613883a2811b023479c4c258f8e076a570c4a10c390236005800d001e02343f6c01d001e003400584d309b6242c2a7889c8f830aec1cc467d80c6003c006800b06da0dbc3ad87591152)))) (q (q (ReplayFast.packedGroup 6 0x1ec4d08fbf09a616c2030c061125a2682030c91b133a01844bc834700be26042d9808f11de0dd44b68119130925b602f898100c225e448d899d013e026c2858d730b8d24b63b2809c92371d9c04e41198232148478d8d2d0e5625b40ca88bf11962c1c3c081970746120c13a886480c302745f8809d00c2321a3b6c56518a9018664e809d190e027c04d80610b8e15947d2891b11ba2682030c09d17e2017c4c0852112da142c4c2872b117e2a0c5388b0700c2266436786cd125a023c1bd8c110eda29925cbc8a30f15018602f89810d8a018243cc57717dd018603f806109aa136426b846f156621e23b6c92d11de039475a830b05b20b6c3b7409d813e026c2e5809d0b16268402f89811d0a147c622899c813b017c4c08e850a16261403d807f013e026c2e585b10a3e267428e897d0a4225b42b2809d1e661c9a04ec09f013a1db24cac74d132305c427f405f8ac2157c4ca88cb0f02017c7e88515130a32944d088bf16b62c1c7c680f70b6624b404788ef1fba26443ba87710f2e1f0c7eb819b17861d2a4cacfaf18c526461ac892d011e230445f8b49160e2d6c3a187970d621ab41be899113321d2c5cb86d313293f7602f8faf133a3e3407b85b3011e23bc3de878b1fb7066c1ac872b1a5a232c13a878107553f4665289a1013e026c2e38565175e3ebc57a899c9f1b32944d0837f1f5e26747c68b5c9f5f017c29687671d093e3665289a100be01f403d807f0b0215f44c289890a2a3efa652c7651949246e04f809b130a16442e3405f80be268448d8ca5813e026c7d785ca92e3194c39c405f92363a147e8896d013e027404d85cb0aca017c3a486c50e3a25c47998c6292e33f444b685290cca19cc32c897d132225c44ca891712eb0ffc7c6882880bf3f4427b874500fe01ec04f809b1236172c2d885651d0a139c47188e116ce2da45a48c630a5225f45f78995194a1d0c02f834106ae0d1c4ba897909c613842a180d510f20cf40e082fc9237246c6434aef817a0d5c1678a851f89246e2af854f0ac23f444b685b3125a023c477872b118222fc46488cb160e29c454187b10f02039461b85011b963f6c1ac805d0f161e3c4378ecd0e423de4200891b00ea0ddc2c28aef061d246e047892d11de1e2c76682d90f261f343b88ebb14ca0c3c0c7891b040d3f6e39588bf150603946e58c370b6634b439588cb0f0222fc583808f11de3f6c13a805d0ee221bc7ee8585031e0de478d4fdd925a023c1bd8f7f07493f6e496808f07460ddc1bd83791fb31ddc437858481c7038c2c084fe9c3b129470e4b5b95062c1c5ad4fd7925a023c1be837f14c93f560f382fc9fa70df4369874a9fa3261403e807b00fe153c26d89889f9f0d046964fcd868219f27e5c3470e853f261ac83a29f8f071c55f4fc586f62a2a7e1c2cf16a53f063de819a9f7f027c04d85c70b0e04644c24fbd85ae30727ddc27507453ee60c783a49f6f04ec19e4fb58d4a17da7d9cb7706bf0d7c0a782ee9f6315946424faf80fa01ec03f85570a9e26342c589889f5b153c4c44fab85ae38827d4c85b0fe62a2a7d3cd7d032d3e9608c89a10eca3a127d1c6a300553e7e6088a6482333e7c46e40ad8232046c05680f49f432a0c5f74f9f8ada263404d8565013e171a7cec5f90e420baa76ec44b1dba11325f3c64903aa2f9c4a84e5993fa328c4fc493d86de0b5c49e8e5906493e6e12e869e9f270bec17b815d1f253e6617b8f9786c20d8c0364f9585f60bdc304860b02ba123c7c9c28f00d93e461c786f10ebd3e3e3308b129f1b2a0c27d4f8b862a0c5c0264f8982a604fa6bac53f02da051c6ba4f8790fe1fa476485f89f0b133c28e85c49f071974106862c879f1abc1e74f818b6a3c6a7bfc74b16c200bc14d8a649efb19741084f7b804e00942fe4f7998ba0b643b948a180ba22843594f778bd63b227bac0cb01a604fa7b9c4d909ae22da7b8c96d0026005400888b69e770b3c79d4eed859e0c2206bc44d1dda1122058c0b101ad3dbe7b683090616080407289b49edb289c6d889ee9d570bec0588cd68017002c75546bb80161aea6f5c00b1bd5354e0058d529a9b002c6a64d5f8016357a041c00b0105352e0058d4a8103002c040403d801600f2042c00b010900fe005803e8083002c0204959801625625ccc00b1731337e0058cde9a37002c68d4cd78016335a553c00b154d2ade0058ab680db002c0364a8180162a027b5c48f07d93da62bb87489ecf14940894f65890e11ba7b1c5d910313d6e13f825e9eb30b3c54e4f4f801600fc02086370c723d3a7a9c1a30b953d3e45a8f458db218ba3cecadf080211743ce42278ba23c144768f43044d3bbe267865b088d372e28084a109fd23b655f88ed1ddd089e6e58a65044e09d43b84f4383fe381430f4f3981c613fc0b480fe9e4306342e54f0583a63bbe0e58a769d4b13ac0ea8ea507960bac177872105aa05442fb877304f61e3a752c1cf05a60baa735c0e501fd2f065e084ea91ef02f447b4e298ce61cfa6f2c6ed1e4d36663758758984315dc6b84b358086379425f842896371ac458cc3590e852b9637e85ca91ef19241e88b1b11ed24ae1ff856709f5249e071857909fd246e081821f0751245e31e83ff07a2397a487c34305a2237a485cef51a5923fe2be874c91f715fc5cf48f783aa2c643908ac091e3) (q (ReplayFast.packedGroup 6 0x4fa78ec25d0d323e6c377846e9a071f0c0cd492d8caa1f52431c4510f190c062698d03145a135451088630e5622fc58388c7111a230444b8b491306252c48684d9125a0d0419e833703020db409f8f890e962d843a6806902821b142b28e6f0afa0c0451485d30d4a1b3c2a8853b0f2e1a2c136878a8603134c26c84d7003a13545598699207e11bc38584c90a3a172c50087070c8a18ac1808a26925b260c4a5890d18361d0c51486a30d621abc2a986990f161b1436c874b0e92289c0ba857b0c7224b2681c8630e5623045a484d309b2135c00e84d51e3a1b9c3748ff500261d0c1c88d029e3b288478e8a290d321adc559846f096215343ab876514453c7660d83410a9a0cf419b8a2303020e3c3b28f1d0025218e39588c1112e134c26c84d7003a1354510824704ae097451485d310c628b4352854d0d0e288c36287650eb21d5c1c885950025316e17b8c5b05f9218e39588bf160e230444b8b4910fa419436284d309b2135c00e81c304ba28a43638a270c6a18b432d84170112280432e89c50c6e1b3426a81c11306252c48684e71f6a306c43181d506821d344ed836d06723dd417e506589a6136426b801d04ba28a42e982470d4a1a1a44ac5d318361a9444a4b6f89a63eec513863709b2135c00e81bf04162714323864b144a2dbc5004fbb8c6e134c26c84d7003a18fc32086391402271451281e116dd0c0626984d909ae007412e84ef1f76174439388c1118e22fc42d888d160e027c180874a9f77174436286990d461c9c61888c1038e2d2442d874306820b8c17e89da97d31d2c5b08be884f709ec7dd427184ee09c2831c2d903f23c92830c6970d3e0ad436e8e469f173e2c4e5864114893e2e31c86471399017e02f8f8a9f27017c7c94f9980be3e627cac05f1f291aee02f86ba9aa7017c6a94d4d80be35326afc05f1abd352e02f8d4a8027017c009401180be004200ac05f00292e6602f8b9899bf017c66f4d1b80be346a553c05f154d2ade02f8ab6809b017c026404f80be013a555c05f155501b602f806c9503017c5404a758c82080453a872898ff196c63f505f881a18ba82ec05f1bd6004400a8013008218ba82dc5d10c7217d234dc95f12ae1ad434d505989ae136417d81df00793be60ad8ef89f6b174c7da50578eca345a722c05f002a391265fc05f0b3e168465f505580be07b4768860b091e3e4a829cac314e24104390830ca0a3080451e504f8ece330a826caf5032d3e5e02f8f96803f007c7e54ae58df62b92723c05f002a391a825c4d309be035268ec1891a3925a64b48500a0931a7c34b82b504bd411e02f801300220054454504586de31e2821c2b304bd410610086430c4140fe25783bd08dd40f600d846904c12b663318ad8a0771bd43af470b8b921c2c2e350398ba22fd281bc159034540d632283d10845218e2e98c1b0d4a1b3c2fb83cf02a209dc3ba877110c629942b9857d0ac540ce32a862ca06304cc19e502f8c72278a816c67508951f2e36389e48f8b1f2c3e2502b8402080c0ec502991961e0479750278b2a2a82812c5d314c1408e35184bd0e2908ee02f823b009940862538ddc81db03b4040501f8e2e407613e82cca03729b480cc7e71f95405e1058240a00f0f44803501585160cda809c1bb049940462c0874d02e21412807cfcb0fce3062806c6c700f9402e2368416a0130f441ff90078c7632ca802c2d713a9400e4fa81d5137d002e02f80110015400650c8fff8aae28f271dce431c7628527fecc410e46100c20087fb18f13fee2d186ef0ead3fe616780e5017a066454587f101fd2a165428a8a88931124225848b07e13fde15c8deb80be37aa7fac6a50db628a2429c2cf10a538363298e0c982b19ec60a4ff380be05540364f798e423de2782c0251e093bae01c8eea9fe318fc64c4e0d9a1e38326e9c91d1ba53a8e35f8ea2985f17646174e4f8c7a393a7c1c6e51f053ae601c8eb89d8b1bac31a426f87623b120dec26f0379382e1588e0a9eb707047ad40f1816603c27f7c05f0026004400a88b48fab1f544ac4fed881a351a4acc05f00220054009895896fb017c5be4deb802637aa426c7b310993fae16b88b29fd3005c0f38cd69fcf0d5c62f4c0d86823d620c9c19318193f9635686ab0f1908b6021822c9fc721242994fe1837e18c27efc3c108dd3e863978fa1117d1fae02187eb18a13f763328cac9d9f19b47674fd786ae3f461bd8abb175d3efe2b88b9e9f5f03447d2c31305f53e361a687429e670d1c6964ecf8a4e3a1618c873c9ae72d245354d1f86f63bb2652c8c1190f2d247e54c678ca218b2631c8e316ce30da62ac1bf04212cb60fb8b2c988b194c39e4bff9cde2eba5f8c1c103e52f0e12e86989647347c39349a186ae3b3c770499d89b2134c07a49998aca2d7a4c6c36f196126161d283ab05320b124c0c2cf061925f6070810292f3175c0d685f692db1b84591492d8f2e1f3e369874b0546027a114c30d0f9e08a248dc5271cf923be13a827b075509ce13982c48233174c618409f8ba2187a04ec6a50ba6306c2fb809b8682071c17b407f837e07ca03ec37b0ba218f4100888b0c3d01ee4718b6709fd017e02f898d00f601f403f854d1312155c5ff408f83aa0b3c1ab8c6714d501862b48bae80bf0274643805f130201844be851d0136027c2e3892d00fe) (ReplayFast.packedGroup 6 0x305c524462789aa189a5caca531492293c4788b951829433e54f8d40a19742ec86590cd160238de71b8a52a19b291c3638a44a15f1d942e24627a15e430c333859f0dce136c31350c9a19227a2857c01b06ce42bc86150cb8e96238c43f8b690bf21c9c52450af8b3e1b9c85750c994ae274c52590c783aa2c02862c2cd0ed21c6a861c08b218302241cc4fbb862a3eea85fc31505ed42d685a8a24a17b28f42b68a26a17732ec52385d9148942e67158a42a16f28ac2b68a40a16b15b451d50b38aae28ea858c2cf14e9189e301801b07d6121c245854909760cd420d8627038942be26a83f107de122c21984ba887710ec856c48b07d511fe23f886482bb04cc0ae833ca15701a4854c06d08ce352a853c6990d6e346c818cf97206105fe0c2817f067d429615b8398816705fc05980f4a1470ffc21188311035221e31c8887013d42861c0838314c9427e0ff909d8d96187a83fc01320fd426e4288c36a1331c6c38a82a904fa19a4166501783be405a417c4cf105d425e3349054a12b0b7c40950938dd61d7a848c657211f078455a508d8cae18b26cec11f1b39200e4018326a1171f8c4c25089839e1daa82fc6630de6417a5e6c6e11799421e2368696a10b02f45c65081a0fa4202841c2ad0e3542060c484b9057641fe0088015118941f625c81890576004a144c71d0e2a0a24166507b8f8e1e3a83cc46d209141de20984150022010283ac15b034541ce00a80110026007225fc429097e10b25b9c0430e5e2dcc0804b3380862cca838c4a9082d41be0f382fa8b87014408b81110b8614c27f8c2c90e313d1e3678f469d0f11fc7434d058d8e17647f84c3f987e1c9a388c7110e0e0a423e2c357001a0e8c1738d050432081c3e281da920f0dec30b85db120d39561ab880b11ae238c0e683a514d609d47bf814b1ca941b635089311c1541ae27084e311692dee1d18b7b05cd3b1e2e78ec70b89419e29186711959241e1ab82cf0e96238c47088e70fd21fd45a4878106120c2c5358d0505d2003c0a78483120d323e0f0860a82470dd409144ed8d8e323c613412389a613548338c0d02461d342b284ed09a60a0451587670e6e1c242e244ed89a613540918347181a419c1408a2b05ae1d2c3628767167a1cdc513866511e2289451485d10d32206412384eca0332594192412389aa134c1a382811456136426b801d0356406435182d71442154c2a888e10ffe2d2447189831296243419283271032394c12381230d021e3c51487730d3e1a642ea85db096628945138f6520d3194c303506789a60a0451584d51442147c62c4fbb83be0bda5a7c9510ba22d3a6d4c62d1b5218c25b7c1e70c190a0639588cb0f0222fc58388c11692134c5b78a2d050227bc26a8a211306252c4868d5b868e0dd47e583a5074615442a9827b0ee23dfa5b7cb6f0eca134c26a8c0c96df134c26a8a2116de3162606cc5914412f2e1b7832496df134c14089ef068e3034351874311ae2da439484d30c6e3eec5b78bcb144d3036269828113de136426b801d181a28a46ad87570dc241965138f1d8e563fac4604d5b8b2a165c00986e90eb20ab438d8717099e18dc16b84170e52353c46088b3144d303636d87570d3216542cb8a7d84b2004a276c80106490cbe31a862d0caa105a180c6f50eb10a0626984d51442260c4a5890d0e56230445f8b4916ee2c1c1808a25050228b4606834109da0db4197874b16c21d34362857d0e861a8c24185530d3228a435686cf0f1913b639588c116ee22fc58384d3060228941408a2d181a0d04463888d1692136426b801d13062434276814102ae0cfc3a1825d03821a8c2418a290c12378c35686370cd2289c3b889c50d8e309c61788f10e9207fc75c44ed8e5623045bb88bf160e134c1808a25050230341a084d51442136426b801d1e3a0cfc09f8d5b02ee153451184ed038e079c62f89da89db2e6455b860d14fa13b4679c70f0b9130362698a2d09b2135c00e84d5181a33cc19b8f1d838209446a94cf386da1d2c3628f1d067a060409f4c0d89a628b426c84d7003a30341b6874b0e9a1b142b28e6f1e3a0cf40c0815319e6071415b906500253c7612e81c3145223c478e4c0d89a6135451084d909ae007419b833919fa095c12e81c10256054c51480130a9a288c83284b9181941962648a7c981b159425a87490c6a1b1c5134a7d8b8e172c276860d0e0e182a140c4d30602289426c84d7003a13545108c0d0502419c0368a7d066e0ce412b812b00261b9c3af859518b129f62698301144a303426a84d909ae0074140906700da1cac4608b77117e0db41c8838f00261b9c53e8cf3838e079c7f389da94fb29c426984d909ae007453e825d038628a467989db059e204c2ec8f1d98ce289a679c0d305f929f619e81c502aa07dc834428189a60c045128c0d0e5622fc53888c116ee136426b801d06823e5c4ed828106da0cbc62f8a7d1dd90a061a084d306022894606872b118e22344608b4909b2135c00e84d514420a040ab815b067e1d0c0e086a30a9a18343048a2309da1d943ac87030b9d0a0600e8b9900da3c740f28281145218246f181c5067e18dc51381f71ab61764679861e981b134c26c84d7003a1354034806b1d46354c51381c70382079c7dd9065181a276a834c2fd1dda276a833c06704a2419619b833d0722))) (q (ReplayFast.packedGroup 6 0xb5c8b0518994fa07128c3c9f30ada27ba195d047183241fa0b6c32b064a05b40935185947a2de45024695944e30dc4da41a5a3020692126c32b064e0a7c126412d8d2a094c2a4812d00d9460e71e89d8a30316842a0802c834b13540d2517f95d223f28bec8c722f722348204111863a04426aec7ff05ae35728b8c3ff208144164f7836f1ed906962a081a5087b162c016413d827a01a40a983eb087e10f42e341a5a18a15040d2806522e12a8e0099104834b136c271802d078618dc33386510cd20fac03480510a6215940d280f5154627ec5298a0d149e28ac1ff85d905ae3102551c727117e2a0c8bc8bc1016a45d42ab8113154545e650c8a1117de27fa8bbcd93131545d651191738aae28428b8c6670db6457c886507ba0f607628b7c14f178145b618f8948a2d71a5c15a869ea2d329b44fa5167983227da8b2c2090389456e17489e0a2a707740e250c5a18a0f0c31b84d507e20fbc1b3806b0cb619d434b869f0132412436d86dd038229f48ad858d22a5456e362915b2172458e1b482fd016a458c4fd8bc113d9458e53683751b62238a8b0c38514e9457e53e8698a2b304b409b915900d9457605289fb192627f28adc0a513f627d44df900313ee1ca454f85e2a2b337cc0405157948245562ab8a1ca1970dbc53a5005859e4012862c3c30c6e432c26a84e307e20fbc1f98367087e196c33a90c4a1f327dc85e8d70a1a328a451f914d1709431685d806b00d243142b290d113f6292452986a50c4d434686890f8a18b152409e8089010e05dc37b85c7218943e685d8a4b13fa350c31350d1a1a21ca4460887d182d3ace87c8a56982f0e1460b494d823625347598116a2a710fc21e85c4982f27d460b89f8a2a30dd44fa514f86ea27da8a6c37513f1432e2a083c30c6e135401683ef0b16196c8654c958b3e168464a50af8b1642ba865d14b2196436a8a5ca1b21eb155c51f50cb8d4a305454688c7219643d28a4c5890975451e15982ad052145161c7859f00290fb6334867507d944fe514856d147d43b64f482cf21d934be2cf86ef1a5d445661689eea20f286c50f88f11431420e4f780e5134d36c63fa8b690e5227ec4e88db1149d32fe15d908282331a9408c4c95997e00540098011117a22c43528aff1a7d189e16b8cb88a83135489f8667222a0624883913f21e61504313836d0c6e44c434b84b9002a32522a0d107222a1d542a08696a22b4454883913f21ba44f28a1cf9705f944fe26a913ea283231c395513fa22a441c313836d06ce43a4271913d227e1a5c3aa84b9002a159431b83ef0ce2447289fc2bb14be020a89ec549066a1a7a64ac6650022325289dc4e30101443689883eb00d64122883c4d5220d32564628565192a2332883d10d0cca441a89bcc4b11e1441e313910d222a440c883511d919a325446251078c6e17943019107223a0e62682c8c5003a22f445d8d051169441e88e838f226e167c8835139802a00448825137871e44741b683c309c6444c8848549002a391419888d5117a1c9c46088bf11962f045bb8a710f0202d417e8b53059e0d5c77688b3226b003c3e24e5f9416273c5268a291cbe26da899c67f064939664fb8e59137d44c624383b907d5437624383b921b93db67b689c49cbf0ffc72f512f94ae294c5068a2b149e44b647883ff189630ba895c7ad11e944a64f789eb13ee26fc893cef1134d44964f78c37134d448e270912189c6447e46a8557119d44760448cb721d1446e4fd8a53149e279c16891198bb235f447851178bb23632575caeb12011a6e01c869b185e256a88ac62709c2138c88180810725443626a910ca1ff43fc4715113996e0ee40425003a00627523e5c7cb13c532ce1ff8cb2a1cf439c60c5111876e105a887c31305f14436313910d0ce213841f7510d878618dc27184e107de233445e88b10cb61c9c885ca9f182943be3fa8c04a1a343bc6a0874d11c62da4868510989c2138c0425107802a00442c5910591aa155c761510389c2138c04143f3887a122c1f9436980d201ac1b4443388660edc1f7510186ae278246fca4b13d2274c5288d43059e0d5c46f462789aa189a87fc87f0bf1439e6da8e4ca19723647e546278c4e006c87390cb0c0643f400981390312152465b846721b943f615b90fb84ae0712878c38f0722004a865d0e70c4e006c1e1836707de10cc865865b0ce20624009838f0cea18dc1b68f9b21e2159464a90f99496433c87550cb9f360db42a48139066a004c5be82bb071e07146a781c70ce2432a87bc9cb148a291c4788c4b194543ae75689d2a1cf189c875866721cd43d639789faa1e70aec1598698a1db274c5288a7514ad439e31390eb087a10cc00d83c307e20d9c874806921ce004c15d869721da353c33881c706da432e31b90bb21e22c0486550f1972a295a865d0cb149543be43d8a8d160e231c3a6872914ad43b600b813d0a92004c15682bb0ea61c6a875c01b07de0fac301848721cf439c874c18903021522873c01316fa0acc0e250e580ce098a614ca2d14a230a450746278c4e438e045808907252e861688ba097832f0439350e18bb2187a86fca1b0bb22862828d0511391437633383eaa1b742cc50b50d98b3e152286bc87f18924354869d0bb21a543565238a25148a281c1ff8c2ea1a717e460a89e503aa273a868c72714a6) (q (ReplayFast.packedGroup 6 0x29444e98a0f145a3bc44dd403d89aa00f41f7843f06ce0fcc27181370a8218dc24584331f361a5c04c88cd223e231436291a90b8910ce2a08137007a10f426a83f100d616f41f7867503ea10fc034843306ce0fcc1e186372176125c72f90bb21b646ec869887b1026452c8c182e32365125e26a83ef0cea138c1e18637119a22e445890c7115d122e26a83ef087e0fc4035806907e6138c1e18637215e00b48d1911f0a862a9464a443d89aa00f432d83ee807b194426a803d087e44c426d84e30b7a0f0c31b843d119a22e445d880510da41ac00e83ff0e5a230446388bf059e2f4c4468a831166108c5f78c75117a125c34b86c51e6110f609b85bd0c0600f421f84d5087644c426d841b07d601ac03485411f3619a431b84db09aa14c421e91ad06d633f487d91490d8a3ec48d780d996521c9a01ec6510c06138c26d84d50b7a0f0c31b866707d644c403480d91a0a122c466803b11aa22e445d803d20d600741ff872d059e230446388bf162a22cc4468a8317fa22f463a88b70d2e044c362818d0c460d5c1838f1a891704dc26a913107d6122c035806909b6106c2de85411cbf0dac8d6833919fa150c87d85c50e0245226a8c8970d0d341627184d5223e136c26a8667226204dc31b8f9b232a13548d34b0384ba0cfa2dec4d50b7925d68db91b3141629344ba8e5e8e6b0dec87b469b83be3e922decd05087e0fbc3288d05087e0fbc26d85bd0cca14c22decd05087e0fbc30184e30b7a1cd42968cd68b7b150409b8ff309b6138c682843f07de0fac034860308ea01ac2f2843b078618dc3349061087a16f446688bb116a007445e8b03118916f626d8537185246b42de869a98530bf408782f696071c9c2ec8b028b7b16242de8d508d370d0426d91ad0a920ccc0e2869b0116085234dc1c503ee30a40098ff7052646bc39388c1118e22fc5a48bd3111a2c1c5388a830e863a8434d91132362309c3568023029e282451387711ec23e7a889ca0b149a273c5148f2507fe1c848205061a35a138c7cd91a30d3e233446a8085222615945e08549016a0ccc17e4d059a0a0fbc3388d0507de196c8305181838e17f2830cd05026e0fbc2a08ff30c6e418433a918109b646928d9cc1514c6306a8d2c4e307e211d488f8f9b078646cc86d4d51802643ec6a882ab0e3546062a0813709c641848c091a4a377436c5809156a2d7155c52050619a0a0fc423a813707e60fbc2a08ff309c60f0c31b84db235a19d4857906122d646ce75990bb236646d48db87271182231c45f8b0122de21f44468b0715062d6c0128c150bea3a0c4cb8a4d0d6230448dcc7cf0f1946de51389c5201a28a28daca191386403450d51b386f62e528b5d0bb1232263c5248a451396292c4588a25148e45ac86681ab0e4e231c6498d8d111a1604053909f1dd630ba830c5390cf63e6c83088cd11aa22d44588031100a21b400e85d10e4e2c042b088c1118e22fc46481d30f1e017442d888d150620ec3ce8f78a35b04e48d5c58d0a9145ae5248bc1142d341633286031bc6341287dd0fb0025444e34b916b0d8a3914649907e9a0b04dc2a08ff30c6e199c8d38d052226136c8cad0b9232a42dc85e8727117e2c1c600914aa2273e6c8914d05826e15047f984e30c06199c1f58069234e122c03586690786136c8d591130aca16242c68d050026095c2a1833e9a0b3414466511389b618dc2e3818d235a02d48898fb1235e46c63938bc1118e28644e1888d194546b617e83411f6246b48d7c37b225d46b61bd8f1aa357138c31b90a9013245ac7cd86c50dba17148c58e45118a46a62b28c92a34f199c1f5848b215e460409b84e30a824696891802d0b3e150c5528aa2a3471b6c854511394a62f0450d4ff3890e0d9c7cb8603066e0ce48a1813b1fe609541289112a343238c6248e58826f135409b519f87f62d5a8ceca45139a25444f1519994c617d209bc1372332466e33883eea333199409b518d85fa0bdc18b80d49e5b1d8c796517da21a270a8b0c7f5221b080466850f9868e0d5c4ea413789aa04da862c0e51b593ec652b8a5514a2274c5078a2d0bb206961ff81a4826f136c09b45b793f245844e741a5a2fa1cb209bd0c50cce06943288669221a0f0c31b85b70c6e443486286510cd206943338263026e04f64fd8a5313a2293c16b8ca30bb2388209bc637034a443486286670ca219a41318137226218dc7d8854909c604f2131c9fd14aa29444e982d70402176413188148b6f16dc8c68a568b6f16dc39388bf160e434488a86c721f116de4fe8a5113a6283c5168a4318520ffc3938347118e232c5e98781084610a42db821f07552c0e3638b0316f1465e0a583aaa32b46546e0872714a6283451586c70bb232628cac8bf160e1d248a586c72001464e3a6914d0d8e453a09bd0c50cd219440d2910d0cce18dc30184d5026d30a652b8a5514a21c9c2ec88c704c722346144137811232dc26d808707d601ac1318215038a020409b85490aca163485c918d0e4e231c45f888d160e306472c519193e6463e2ab89eca16f42dc52b518d93f60e14897510d89aa44328b1d0990d314456536911513e5457638087030b95443686286690ca2199c0d28603078618dc89883eb221a1a5c34f809909161b1436e8a7d2316136c85c9163014a461c8ae518b8b1a15240bb85caa2c3) (ReplayFast.packedGroup 6 0x23045a48b69069a3e341c5c6a30a3104f61ff8c7b18e9044608885ff027a1ad41c58a9d0c1a07bc0f3904908da138c4624a9d94ae1ad42ff863713d227f41a682d10c1a071c54e438b827a1ad408885ff071618340f781e7209211b46d88e5789c623326d8c5ff071604f435a860d03de04440f38669209211b46d8906b1cae138c4574e57870a18dc72b4db189c622a21c5c111027a1ad43348637071636c223ec777108211f26d8c9e713f60b441a683751b62146640088e3064a1d2c12385188717044409e86b50cd217fc31b838a9b9f0d3416883249b831e6c4aac5dd1df905160ff814487171cbc45f8b0712aa0e2c4fb495592aa29b21c5d0050e5e23045bb917f117e29c4463888d127e25dc4df89d5040229d4186838b1b82255636289550d313706649861f03f6188c75c85db0ede028c54882ea88fb10a4215847d098504f60888669027a37044fe4195832a1e326e0ca5113a6295c2dbc2d7219504f608886690c6e04f439388c1118e22fc5b48b49111a2c1c72c8dc10b6e293416b8385068e3a4c3a145b7994616da2ffc5ff007937064e68dcf139d35ce27184e1067a0ce412e836d22391a4e2a486930679180644b86848223044430086b50cd2199c35f8b990c6e37046b991431f323abe066831e9ae715943518eaf1fca1ca464288c11ae627a27f2c37b14ad370609987090e0e18dc26a8dc11f2e450c19c815906da172c26d912f0e4e22fc58386331c46441a757d0ed1fca47126e0c6a30c6e45ec52b802b13d12cce1c8838f002237022e1c727200222fc54185c30fd713ec8ba45c3a2ea0ffc253c9ff0aae2812231c8b9117a22d446681a5859e445a0aec6670cd2044401e86370c1a05740f38463071e0e4427191090349118e01e860d02ba079c0f785c31f2e044423184a7067d118e09d81390666442433386690c6e084c0d286e901060af423187131d5d069600a8fef1c8a391c45e88bb0bb2136c0d245c3866e129e881826082bb00f430681c70cce19a40888637124644fc0f880172152129c3b291c30266057419f839109aa0c7426d80f50b861fac599872722ea2304463888d2002176445990d9859e275c8b889bc894f07c400b8923238e0e3c1988dc1059a436437384a70e35471e19f91bf8266470a854c03d21520cf4387813300da151c248513f8cd2248c088828b03ca3edc88483371b830db41c783911fde39146e08e46a163167c5504b3396662932854c33d066e04cc1c790f100da0b3437384c50e3537068588b528c672c1c5ac90bd11e244fa220d0f3031240420bfc5cb08821722088c03d0cd2370408891c91e4e41fc0bf91c91e4e41fc09c90a9160618ca854c36d21d918ce3068923237e07c2088cdc11e4e47243338669007a18dc3199011022205fe30681e71d0d04468e48f272022183409c81c712461a7c854846703e201b4581815d09aa05fc0bd81110fd542a6145833ca023004472246339b82199c334803d0c6e471c30681ef03ce136c3198e8789c244ea319cf2723923fbc00a801120e621b445788bb00620ffc39388c7117e2f4c5838a8311f613545f79011239a23542b686c50da63a1c761869721521ddc2a38363108218cc21580431ee20684066815ea38f471c6e04b0b86da1b1458551cf8d8a37ca8e6c8c7111a472e10086229e4f1b7c79351c78c6e19a401e91c6a02b40540f851c78e4e22fc58391c6a39311ac36e8696a38f18344918ca70d3147063568b189ceb0d7473a51a98d5a29da6e0c4d51b81467e4e48ca3147d45ee8e48a4f13a2294c4f386c7233d3f9639788bf16d22c1c8e34fb186720cf415982608fd7293c50e89d1141a279c4dc82cf04021faa599c9cf04022cca6e0c4e30cce19a431b84db1fca3ec401e8dc10c1a13840f388cc9b8318dc334866706f645ec5268a19144e37042b088bf119632145838b5b0f0216042af874b0d9e374c1ac827b1a5945ee8d48a0b1452273c1ff8c3d14ea231c390917a9fcb18dc8e691cb124a258c4cd8a4f143a283452989e7225e28ac1bf837d23820ffc46b8e1b0ac23f9453551cd8c6e3ec28e5c63723931cbc45f8b0716d20dec8e3c74b0f96471c478899312b6247472a51c7932e257c4908e54a38b293c4e88a5313ce0fec47851c385160daa8e0cb6923821cbc52783ff141947066248b690e5e46f452b51bf85160cea8deca4f185e294a8ddc35713cd46c62b68a10a35f0dd476b411180a204428d4c7270d8e2c2a8d3c9c5144e28a410090e0a34b3e5c8c6519b8402270a552d14304fe2a928cac9cd14a20dec7b751938ba22de252fc6db14bd462e2ec8620a2930d1c4fe50618ec24182889c9eb13824434504510b917e29c488641a5834a0072863c7672315167685d90c68b3316642ce8014a1ef16242c68014a18f21fc62485f521a941862cf85a10eb21ba400a4ff38b3e150c00a4f9f938a328c513403d89c200f2599ca0b139e2ccc4db4cf399e6171a7acc4830e853cc61b789f49cbf464c3a44d0593b207544e145bd8b7a282a64ac357188d2ca6393910b0c052a967cb83368c07282c5de85bd949a2fbc51445438ec2331a2a0ca2910a626da24bc7610db61d62245c139067d10fe5298a4713ca273c0ea8f58887b010c0728228886712d425c863487e7083c009436784a2071201ec4d5007a466c332803c826f))))) (q (q (q (ReplayFast.packedGroup 6 0x174411b81dd00da1384271813309b61c9c46088c7117e21f45a4888d160e2bec8bf8887117221b446a801d1d7e47643e78b5b23a5221e12e8b0316161a620eec5b3042e14e412a8a7b09c605a40ee8df3038a1b140fb8886846f00f411b823d899a3ae211bcd73046e08f47cc444186c20b2c220416980622014436816911a935ce4348f97088201b409984e1067a09741598a79a2760e62220c25503d20a4202dc05b210e016c53c89fb022211043518a49149e346c807814113a2135450e89fb1f9623442af8b07227929e602d908700b611043838d1b0d6e13540888679149e29244e891bd026618dc6b989e703aa404c8dd8a789ae73e5c6b951bd8aca135450e916b026605fc0ad86928883016c22090868937293c52986c71336249424d8749189646f2843d08713a1298e5318a6aa10f293c0888a49201a294a722cd5f210e2332220c4410222016c7224a79943a266c4b189250abe174453c88e3173e47ba53cc7e91f0e3b0440c82ef07960b5453c4e4593a229244f381d5237639128f7ce5523db0df48e64e459336258c4928fe518be36c63f48e5488831354220419180ba1dc4420819089831b44201861c8323299426081908883016c0888a49149e19e450e89d11b6211046d989fa888345ac2678d8510d239142c484409b6300f48e88a1d0aca39144fd85610abe36c489ec34706ea19ec4cd8963124a2d843a586d306521fcc88650139c9e298c58d432990fa1ffc72787930ee21f74532816f0652404c1934e459f2e21a427184e1227a2334235825d1e4e0cf409c8e4490d33e5c43451eb87c612428f4c8c1118e22fc5a491d9111a2c1c58d87cf23b5479e0498095075147967cb836d10d1016e26a805b190b18dc64251e38022391a8e8c4670996124289fcb9f1b421d32783c55d1b4121a619c83370266472a40fd1d92399016e02d8111227e19e431b881f139a286439388691ffd361635b803d1d7121a645f8a71160e23045a4887d0b66286448e895b132619ec20f86370a72158458d8d8509ee0dec3a58b6123a201d468a85830e423c1c43451d1917e29c458388c110fa1e8436a838d114a1c847834d8591822d2458d8a190ac2232c3c088bf160e231c5a8891d12b6264c513857f0b0247443b891d30f7e2094160837d07521d2c0cd82a5045603f407d8bc11b0a30fa8e8c55f1431207e02d881f138647448f0c557139147464e185b312de24dc47c86370a7205a639488bf160e231c44687cf11961e0446091d91692158458d86170f261dc45b087e314ca0b140b483a8903f18dc393881f00b647448efc97f0aae262a8e8c8c110fa393c8ec8637118e223489785d122fe2bec45f8a71160e14e48ed8a150c2e47428edc5710ae629942ae8770903f18dc39381110cf2016c4638b5123b6207a897c1ff0da6027a40fc637225e207a8edc095012218dc8eac201045544be46088bf160e18dc463888d0f9e21f472785b30a72185c5b088c110fa393c31b85d1118e22348bf8afb117e29c429c912ea39709540364eb98d6e477240fc8c123b222fc58388c7111a1f3c43e8e4f15f616cc2e8841f0a72207c45f8b0716c225fc463888d22fe3ae4508858114ca40a43b84eb98aca475240fc97f0ba2231c446917f0e8e05d404f861d09423ae43d0881f0802472a8ecc87d0d5e120482d51cb92fe230443e8e4f15f6232c3c08ebb07aa0d6c2f18219232d45fe01c80370c41185e2e888c110fa0f4c45f8b07118e22343e78afb0e8e05d404f861d006e12848e987a080b7044433c8a4500b6272a188d10d13e9016e31b8727117e2c1c31b88c7117e2234538917f21b63f4c2ee85db0a720c4430b805a9fb70df43a54617894a472a188c72102ea05cc3a586170621016e2d98a1712ae263c48c841f0f421e6c3c891d910421dcc3e1805900b60f5c5e080b91fb545fe86d85390c6e107c48c898f12ae285c2d9917f0e961b4c5b088cb0f02476c7e491d8a3bb119c2484fc985863f228edc565144a475628891d4a3b3285c4ab898f1232157c8e9517f918e2234460874702ea07ec30f861d03fe128475c87a1103e3bac200885b014e45fc5e051cb8942472a89fc637227e3212629c6370786314c01e51d784fe2fc28e6c561044544fe89f8a4d0222291c85d86370e4e230445f8b07139e18dc26a91cca3ab22fc53888c7111a0804310830f07ea036c28451d38b0229942b08770a39b21f450d88c7111a1f3c45f8a711c9e24844af89970a7215848e691d196c244be1008621061e13e40b9912ea39b286c49089970e8e18742af8ebaa27f044489f89cd148a47341bd874d11c62da475651cd948a42ec31b85390e4e2304352891d132621f45a488971f6a305460d8277039612040a8879300ba1f7441d8dbd155a1a2c3678347049536f624e8f3689371d2447088971692238c43f8fb5182a306c556848104ee054424d8dbd1e6d471e46088c7117e21f45a4888d160e3ed460a8c1b185e1f3c47882770902054475d51c590fa2d2404e517f8abe0f5a8bdc17722c3054c0d1513f8c6e1cbc45f8b0718010b8e60d82e310b544be70187a0a23b07547da5117989e272a876c9e318062912865c9f70d8e27e2854ca6d13d941ae044858d1979396644d88e49b6345844714c7b819a0bfa54ec5db0c392a465bb8b491f1a2b143518a908bff) (q (ReplayFast.packedGroup 6 0x44431b8d8517ae1c9c45f8b0722cd361631b8d719ae227d25ebcb95013e18dc2e88d8519362f5c39388c1118e22fc464887d169247644468b0710ea2bec3e7917f0e9a45dc7008a1513da3a2e30b8f069c031d346b9c87d0ba235cc5fa4bd79b0a2e5404f805b0cea18dc6298e8b00da05045eb85d119361d243a686d31c0230644f64e018ba20f4461a8727004a2304463887d23b22f4c4468bf51d4245fc3588da11c013a2e5eb82670ba2326c3a4874d0da630647004e578ac23682700c9ed120224fc4bb8727103e23026c2cb95013e016c33a86371ae227aa629c4cd1b092e5604f81110c6e314c5ca8a190e4e22fc583874d06da21a435b803d047a3ffa629c637142e1c9c45f8b070e9a0db443486b7007a08f48594b95813e18dc2e88b951936314c39388c1118e22fc464887d1692476458388750e9a22343a482a722ee2bec8bf8e01142a157458d822298a718dc39388c1117e21f45838c530e9a08f48f24e018c6e174464d8c350e4e009446088c7117e21f44468b0717ea1f3c8bf874d1ae71ac440f4b9580b6027c33a86370e4e174446088bf10fa2c1c629874d06da21a411e84a6813f044402d86750c6e14e404f8a0d1ae62e5426a8a1c972b293c52986c714921a944cd896307a2155c8038b95182a32cc250817510f61e8456182a3184d35ce26a809f0222292452785d100b619d45068637143a0f4472b903113ce35cc75f86b1233135ce4fd82d107a217442af8d731d1617e26b9c99b0ac224943c587d70f6a0b441a683d10cf617444b185391ae6073c4218819100209340b78e01024d40c604f8a1d00b619d42b285571482094c04f805b143a395c2ab8a410aca40c4653cfa5007a329a818c09f1cae099c17089fb00b619d450681111492287452785d11336249410b8637119a235c43f83cf158220642b082dd20f5233613382e113f619d45068a1d07a2266c49282170c6e13842718fcb0ac223343578793035637cc3e486c503b243fc5364e57813e287402d86750aca155c5208e5704a71c1c38482531a35395e72b8eb989c200f411e806d09c604cc4668b0304ba05a40bd915d0d31395e270855709c629044668df302d21c0438181390b9605ec76944418d721102653c23d00da329c72b4d7387a217442b081cf0f1620d440982d50ed60fe43ca849d08b9027e26a809e8c2f1ac41a78742813f027c088805b0cea18dc29c8617131e255c52290cd140e291c50b8727118e22fc4468b07184e30bc63088f1054612840ba85570f41185e04f81112176016c33a863718d235cc30b8557147a28fc48a898b238d185e460887d0c2e1a947bd8bf512f6471c5044617918221f41e985b3117e2c1c463888d0a72265c4af8921149a282c3e78c3517ea09e430b8b6123a6136c5144d739432286c4bf8909238d17fe4bf886483bb1a9435789971242282c50d83d10ac22ff43b88787107e011425f409f8aca016c33a8111013e1c1c3848d1b03ba135450b82532165077604f8d1b0e121c1c35181dd00b619d431b84d5028215941298727118221f47bd88bf160e231c4468b491d721d0c1a784a70bfe28f481c8a148bff15c42b985570ab628644a3897f2371094e2e285cb0342136c29b409f89aa0774088825313ea18dc393809f13c20b441c285fe813f094c0ee809f0aca016c0888fa521b600f411e806d194e138c4584ca78cea077c0b4819d19e6136c6b9425389aa18dc39381dd013e3e9402d8675042e18dc65382532322138c45f8b07118e22344608b49223e05a40b090310ae215742ab855b1432251c4bf890913b21f3c3cb8ebf0f1540c64608b490a7228f450a898b20620b4475f86170bfd094e7d2803d047a01b427181410b6622fc58388c7111a230431b907909b6094c16888130bfe17448a7425390fa278c4eb89d912e623f449d825313b541e645f8b07118e22344608b490a7227b44ea8901127e25dc4fb88a91d7e47643e781690f16185c0b08b610f2d329e04f81dd00b6329c27186370cea0b844608fa5042e40c42ab8a19128e25fc48491e882d347240b48012a06321f451e8a05122a28544c588cf0ba247641e881ab17ea2b0435881d90f9245bc3c94fa5803641e275cc9f3120224fc4bb91e913ed329e271856509c200f411e806d0cea18dc26d8ca71d721c0438185c50b96068429b4eb9a392077c33a915f033a33cc6b9c537019a3e92653c8bf160e231c44688c110fa235445a8031117621b4402801d04a70f442e891d90f9e15fc580905b04f2474a0b4c6df22bd027e0ee8111013e18dc39388bf160e27d427084e314da473c458409f89aa077404f86370e4e22fc58384e109c6464488f8df30d8a29b204fc1dd00b618dc39388bf160e231c44684e10b6618dc29c84e302d2094c6f991530d8a07dc3a5809f229d05a610b8169116907762b2863703ba346c099872711822d24585c6a30e860d04349488782661a4c0ad85ca83bb135408881dd007a18dc393888721b522e62338f9a910f22fc58384e1047a22e403684e30266221c45848b984aa22e20eec4d50c6e077439388bf160e138427188b904ba447a45cc6990d3e1b142a3874b06da0cfa11bd03100d9077601e8637047a0774393823700da13842718133110e22d211bc727117e2c1c12a8a7b09c622d46538df283bb00f411e805b0c6e) (ReplayFast.packedGroup 6 0x1a8211cc3130472045a72bc0c909c2447a11cc23905fd394633a86db026621a411b835504ba39161c88a7b0eae42c42b29145002241cc7f78bef11751a6e31b8de104be1a8c34d872711822d245f8cfcb232129ee2cd87568d371adc35c8d1b06c608dc5f88f931d5e0bf212fcde100b61b6c31b853914f6391434c8e570cea1c9c46587810d36136c12f81690b4200b41b68e51142a27b465889aa9ca31c9c46088cb0f022c5443e8ea51ffe13a486d905b04f63942752c4eb094e0f4486d469b819a1a6c12f4e579c8a016c36d869914f6378431b853904be05a42d084db005a1ca41b688bf14e2395c750c72911822d248ba8bbf117e2a0c463888d0ffe23248c8879d05ae394a12fc0672206097a72bca1922fa27b2694c05b1bc234a2728c72711921ec489588bf1506231c44688c10f3a45d2722cde100b6468c694c6db1be634a434b479d9d06436c7ff85572322262c3ce4a7b9bc2016c36d8a7b00d2019c11b869704ba34a6271846d223d29ee02d91a3088200f433c91d100da016c6f086db1be609541b08d2914f6447a700c39121e2005400888d49bc3016c36d858b1e9137760b2819a9b0b20444784d7386f231e2694c2551f6d314e1ba834305a214625f9c52b062603340d08d2895372d243a1856110b60d643c781b10f8e0762111c25d038904460ac815b05f1016e02d81111bc105b638d8ddd0d390446088805b02da19d45078a510b0e28b452b85650c6e3e82088c05b153627f4088816d1496295c31b822321d60d1c46b88c1118e22fc4648743111a2a0c3588de10b0e135451689fd14a2259c494899f0a721e7450f4a9b8222016c0b68a511bc2295c52590eb117e2a0c46084d50b12163483f8587145a274c2b28a4b0ba218dc50f84ff09f610045f98c531ae63e5c54d4d73949621f41e98b77162a274c4b38929133e27a486484e91d492fce52585d110fa0f4c4b38929133e350c2b0885b015623b254dcc5304b60cf411b854502662a6a3cec5d110b60b7416f887d07a615843c5883517e61dac60a879c9ae342543b548b98d6e22e25f9c3cb10b60b7c16e876a913344344e9471184a2078c388416d80b60444525822311ae22640b684d50682306c52a8a1f17e61c1c3848d1b110e388a5f9c3411836295427084e3118a09740b4869902721c04381833f02f6172c85c4899913205b626a811100b6292c11188d713fa3f2c35886af068e200452885d114ae24a44cf86370a72287c2b0878b0f1e1ed43e38bf30cf2283c10b83d1186a1c9c46088bf162a05b46c281d882db000c16e81af02d92fce33a89d3221643aa44cc05b1ae2044402d822311ae350c3a1815106b2226452884d50642292c2e88929133e18dc29c8a1f0abe1e2c3eb883517e6295452585d114ae274c8758d73118e223484f4bf3943e350c5258a570c6e19d45f98a0e9ae7157c52a8d431496174452b90eb1d6623041e588b3186206c412586870d161b2422c4d7189c61384462825d19d60cf40c081331a3605a2111c05b0446295a6b4c2a90e352c462fc8b1118bd352e1598338994f0b444094c85851a3e4a5ebc7fb061d2e563f98308961700547614a9b9a361b7c6b448cd802e035240fc7d705391f66266871a89370b945e042ed93e60b444ef409f940215b4502405b822218dc29c809f00b60bb424d8a488b3309dc3a1405b89aa016a24ccb6718922e243dc8a9b0a050bb604f8c8484a7025c048898307fe10aa111c63717a9016e33d809f0222016c33a86370a72088c49289631336293c5248a0d143a174464d82ed13ce126442888e10e921d343628253183227ea129ca1d22d60db45068bef1456138c2c382531c8912661e885d110fa2d2456083d31d7e15840e7878b0f1e20d422e885b05aa1dcc1fc879e85db287417689fb1afe28742e889fb0c6e19d450683d110fa2d242fa86a31832238c5b38bef145645ac2c388cd194d0bb617688e10e921d34362836d10d21adc2718e4485db110431b8675141a174464d83d110fa2b041e985f504f21a8c17688e316ce2fbc515916b0b0e3ae2176c99b12c624943a4874d0da64732111c67b013e044402d86750c6e2e5424c82231ae219ec24c85d10cf6166464d881f128e25fc48489ed13b21c9c168834d118222fc5a48b770ffe476458386170e9a39446d087d9029e051c17681cf0499207e2e88c9b07a230d439380251182231c45f887d162a47645e9888d160e2fd4750917f0e9a1ac46c28e5713a91666482894312f627ac4ff8727118222fc5a491d9160e185c2b0913e8933264c48e8a09148a28644f187271182231c45f8b4917a62c1c75f85610e921d34153855f0f16228c36a84a3093240d2111c6750c6e088c5038727118222fc5a48b0715061d243a686c506da357c5f78a2509c622c42368d4b0d2e1a84099825b0b322c2a111c5d10cea18dc40f87271182231c45f88c910fa2d248ec888d160e21d457d87cf22fe2e7c3a69177094e2f5c50a89d90aba3afc1114bd7960e1d345cf8d72903f174433a82170c6e14e42d987271182231c45f88cb10fa2d248ec8bd3111a2c1c3c087cf173e1d345eb8afb22fe207c4bf89d91d7e0d5c1bf886500f2052c845481f90fa2bec2e883d1186a2fd47508279103d361640982e509d52f5e4ff89d712f6250c4828b491d7e207a5cacb95013e))) (q (ReplayFast.packedGroup 6 0x1ffc7e583250d462592085c8c1013b0b5c42d403d82da42ec02d8637007a136c085809d0e4e231c45f888d02fe372204ec05b021600f40b6809d02fe19e204ec1dd021616cc04e82e109b605b485d86370a72085c33a87271182231c5e98445169221f460d86a51f6a30547bd843e888b264c129897a887f120413b8151153621920eec05b021600f426a84db02da42ec3a28637148e29344cb8921143628a439388c1118e22fc43e888d15060f4c56f81dd02fe282a0eec3ff23260f445fa8621054a1b5c8b786b1172d042e02d810b09aa05b485d86370e4e2304464887d1692225c43a81dd087e436c2b291770b42167c29c8463228a43c4890443f89aa00f4085805b09c61384858802d21e2447a0eec4d502da452a087c0e91dd5027602d816d0c6e135404e858b088a043a0c9c013002a22c2087c63700b6135404e858b0aca136c0b6810e813b016c01e816d013a05fc04e867509aa05b431b843e813b135426d816d217618dc29c8679042e02742d981930e4e077446388bf111a37220eec72711822d240ee8c0313ad077639388c1169221f41e790ed182a306c7da8afb07a2054413b85fe832742ec52389e51436282c3938c351182231c0eb887d162a2f4c0ee8bf4813b18dc26a872700b600f426d816d013a129c8ba88c7111a23045a484d5007a016c31b90db21da464c3628756813b1c9c4658781117e29c4463888d11822d2443e8a47149a279451f8a0b1452464c3628ebf0eba0db404e856b032500f6085816d2176016c31b85390eca00f42b2875309aa1c9c46088c910fa2d2444b887522ee452c86d8463982a306c3528fb5004e12041a0815104ee0cdc3c58247106a1a1c24f868a888b19d421fd14b0e4e23045a4887d1be6436a087c727117e2a0c4608b490c06129c6978b290d4a0f4453589d8813b22fc54185bc807b016c3b2810b02da118c21f84d518d2452c86d88c1169221f433a805b0e0e00f438787650c6e306c7da8341038e138c270809d05fa00b488f831f021a043c38890f1019a111403684af092110fe02d876509aa436c02d816d08c619d431b84d5087e1cbc4608b4910fa1d946f9c6a51f6a29ac71e8d04887f27941ab843e88c7016c3b2816d217618dc23182e109aa31a446088c7117e21f45a4888d09b6452c6e484a722ea305460d8fb5079e009c1e8815104ee28644bf878f07fe1f1c81586209b932a0c5228a07144a0ffc6aecc7509771884182881288c7016c0858765064205b485d863709aa452c26d8463089e357486d446380b6138c380870f09c200b420d84bb21e2118a6aec729118e22344608897169221f46ae89e313ae25cc47e89df13b60f3c60d86a50aba0ffc1ac868b0f16207c3104d5d8e5223045a48c02832742ec5238a4d13ca265c4af8921147e282c7ae83cf1dda08140c94d2f948a2fbc5124d29994e275a599c9f713de2fbc4f545bf8112022c37383930eb9042e694816d00b62ccc085817f899e162c0bf90af0a5642c42df806902a632f2085c63709aa016c6948b3309b61c9c33c858b02da42ec6978d5d0a9213843ab90b108e21c0c1b490af0b9614dc085910e9abb05b426a86370e4e230408e90bb10fa37241a38d5c9bc30b5c1934dc993ea27e44f589ed0d4a2fd2697c8bf200a204a599c16d0c6e2cca188c311139534a60b6805b0c6e1d94599c4d50e4e2c364608b49034d29ee88689ca8efb066473541a7a322436c7e586a5229505b60b68d1b0e121c1c02d81a70efa162c443477d80b605b438381a71a3604cc1aa86db09aa1d5c2cf85a109c6005455141a782da1a8c0d386370e4e15164608b491f9623045a48a6b13a905b626a816c84bf1e742cf84d0849f01a403591a282db016c36d854504be19d43be879d0b3e16840b484e1223e0044164871b02da1344127806923451e7636d87568efb016c36d869b0a8b151412f8675034e016c31b85390eca1c9c46088c7117e23245a48b77111a2a0c43a84a714f600b42b285a10b3645dc0b491750f7213fc01a877d09c2447c050919121b60d1c3a186b10f3a276450a8ac5211239ea53dc637034e097c33a805b0eca1c9c4608b77162a15141b2870f007a1b6c8ee84e114f605a46f9915902f6468c0af9005016a3a944ec8dc913d929ee02d87652245151612f867500b61b6c31b85450e4e22fc54187590db60e3c1c881691c89250636d869b8b161d5a2a2c6db0eca1a6c6af869904b600b42cf85a109c6151234dc765072205a48914531a336286212fc1a70c6e1cbc4608b7704be22fc538805b0db614e42988a7b0eae1d642c5836d232246746b58ea1233514c631b805b034e097c39788c11a523e943ff86db0eca138c88f81690b421a64016824706da4014586919084bf069c31b872f11822ddc694805b0db6468c0998b3304be167c298805b1666097c27185a10b3e1b6c34d83410d32096c00a8b531c8e22c41678940966705a41c88b028d37016c3b2825f0b3e16842718753066e096c2a2c015223d14c6599875884bf016c01691091665069e26a81a6847322fc538830e834f18dc02d8de10db6097c3838a7b0e4e22fc54188c116921adc35c8d1b0e121a8c34d86750a6239443a18341034e006c0ef841b1a5e1d643ab85a116fa46220d3ce5714f645d43ac8757208615942d084ff01b608e40d3815f0a8a) (q (ReplayFast.packedGroup 6 0x290c51e8a3b0ba2036c77e8ba70e793bf651189f31d8726c464cc2d710b61fcc7e24ba79c6228ec50a8a3d148614bc502863b174e28f42e88a150a5e281431d83d113e60dd41a382d719313ae660c8d8911c13ace71589ed142e28444ec82d106ea17446be8b849c63136c7184eaf9b3e3062718c0db2322155c39e8a1f22ea15b460c88e316ce45e42978e309d43174440a8a8d07a218ec8c990a30bea1b148114e7b815e055406a4e578c7a3ed2726ca1f06de26ac3018b6b1c99394651d8a431392403451f4e4785ae3bfa718ca1f142225344d54df593da285c50885d1126137ce32189ca996728ec4f98a050ba232ca6f7c9f513c2292c50b8a3b1bea26ca6d8ce2116f1243e4f689d9121e270a6c5c011116134a68b48a4a988f0f445074263850a0a1c17e41938022064a06dc4d501b600b41318b5f188e00b43328a510ce634164f1899312b624744fb914f1b624672623c02d0cca036c5228671141228641e8826316be294433989cd13ee18dc623876709b60e1421e8bf6993332e440c838a97ef27dc16b8a27136a03945fb8f6e988f400406dc02d0cca098c5af80db13fa19c4507867309b628b41ff8a4b0ba2097c4e940db89aa036a5ebcb6b221925362b690e69053034418b852712990ca6626830e81b700b464c84db0cca19cc06d891912ae263c50b89f513960ca44f082d1069a454472a87e91032157c1748def0bb638c2194c665144a19c450383ff0ce6272c3b3838504020ca421e89b2865330240728bd710b1036e016867104c6326426d86650ce618dc06d8329120225dc4f789bf13da24fc4f589d520060ffc1e8901306ae386c7c3855f23dd0ca62e886730ce20ca44e08d291b16275a194c67310520d1c2e887670cf618dc1e88917200a0ca4851852d097a171248bc9c513b60b446234829921225fc4a389c313b225441ba8db081b700b464c85d10ce2136c33980510c6e20a44f789bf13da27ac1008ef107fe0f447798621134e036c44483170a5a045c58a8e8c905300b43398c990ce2136c2e886371052444c04e87f29053174441489c51306252c50883d105ae097c8868cb907f21fcc357887d18ba2b042b08f04905317443b383ff087a20a44d1884385ae3c32414c3ff0ba2097a21ec52d11010ca62e886730c6e0ffc21e83d11c3637cc409832910862ff44de443d9386466c682843d13550ca61e885d10c6e245c415882910fa36245618a83174a0f3c2fa893b12e6464c8978bef0ac21d043a383289be726944d182d103aa204c43d8ac09b930f445674b9387a20be417b80b5038e2e4a697c1bf007d326601686711932136c8c885d10ce6129c659837522e62eae1ff8baa996727242988a22993300b433290da986b43443639114959f010c1c28ace974f42ec5d38a4b144a2b1c85a8c98974f0f4485c914b0d4a1b1c659917484c7135401686650ce218dc13186268cf327b450d8a17143e2a6c5d34263805a199433c86730ce218dc26d8262974f1a9480d426384c62e9a60bc3d121a52e9e5008a291422289460183d1234e2e9c60a4263a17637241318c351be62de4444888d10fa305c72283d11a5e2052722c38513d9372627b90bb04c630d46e48df39382282c4f58fab194537264458b789a5f0b5c4fa4c359652432c36383ff04be273a601ca2d0d8e28a2472d0bb16f22224446887d11ca1d2c88383d11a812e5e3e589e89653282c3638a0e958f43345254a9b94361b1c50f467989aa19e401687610eae136c33986650ce218dc36291750c4e42ec54d82d7232119e601687610eae1d6c3b086788c4f42ec4fb862714992a6e40a8723111a1fec5bc9112926327fc29889c290070ffc35290068c4f291450c8a090d4a0f44313479d85ae0d1c7e5836f10051c46526910d139d1be65148a8b136d0a561d183a5052a058c56345c389023c0a0bfc9e10ba2278a0aec7bf0335016e2358930807b0b5c822402d80b600b40bf805b007a1be401685c30e22057436d86b50f391c4601e802d00b61be485885c380b61c1c38087110b861e767c884e10d32404412e913a8e231c1c8e485c28e1f176429846f9805a27ec01e8667141a19a44e88a4f00b6136c51583ff05ae293c12f85ff06de17643f98a530db605b22ffd10d149d14c61ff825fa21a2a54820402d807a199c02d8637005a15942cd858b0a6100b601e802d00b6199c334863704be170c0aec15d0df21d5a2e1c70702b9097e36d86b51f22138434c91c904ba136c89d907300223fbc393886d006222ec457880507fe080446388bf187e22345388a8317de05cc82086230e42177477e8d15094a1e6a127c6db0d6a093c12f9162805b016c016858b007a199c2cd85650c6e14c626a85c2805b016c016805b0bfe14c43ab86798e061ba42e5817b072514c626a85310079180e4f6919b1ad514c631b8727117e29c41b686690a6117fe31b805b007a19a43b284d50e4e22fc538836d0a63464416b830920a2155c29841dda1e61a647ad860c807b00f402d81dd02ff162c0bf43559e4e346c099835483bb016c0ee802c8b7b02d43be446390fa2d2444b846283bb00f402d81dd071e0e4480890b100b600f43b2817e893f0b5c7fe41dd807a27ec5278a490ba2016c0ee858b0eca0d1c16b881911ae306c3ce8a5283bb00f40bfca4109aa45520b6c3471692) (ReplayFast.packedGroup 6 0x3dec4764907806e241a7bfc0951efd432639090d89c37100c70d48e99ef623a25b9c64b16e5414e1009052a16b18e43e7509f8c7a44ba552c06b1549424600d9090a12b176484f508189ee0a026dec321235d11de23b8dbca07b022c81e4f3788ee3cda7c4c75521013d960bb8f8887730ee47b2508b812602541d546cb8d96081487050898ada33b2843c6b5239141e685d885aa093138455a50459422189c4d55043945a27f44dd903985ae3b6c3134d338e3e34cc2684fe385d2329c3f247b58f6a049a67bccf7142102c626d80b09f2b44344e44c9593f227f44fb9035137e0dec32191a111e12e9e24486069667079c7ca4a85817a2a12421cfe3174d0e2e2968ff4816302c41c58b33192a036c3b38843204640c481a91290e1f40d409b8ed90fea441438782d7232940d60f683151f291c3e3878ed90fea189a76cc375068e202c46b88e307463f2c3a582bf0d463b62387c9b713521c3c4d150318a5a0c5c39f4c959e5a1d8c3ab82bb192a0e4a707c0bd108e1fa45fe8e0f05dd3db60e38c5e9ccb172c8b08548966702c4599838a974f1ad4303860922623992599c0db1666210c3b390051eda2e9c4fb891d12b6264c50c89e314a20d1c1b78e6d136a401e29687369edb401450889ef121a260c4a589db145a0d1c1b78e6d1caa26b43fa852d1eda3fd618c873e9ec71b043034acf86ea2b3a5d3c7670e721cdc296831b1fc640145d38c9993da27f44ea8aef134d2e9e1a38ba706de30d431387f316ee22cc5f589e4986b26944dd88f5126625ac4db8f631ca92e9e484897f128e287c4ec836f135603945d34b338ece036c7968aa9195a1ce437485290a5a0e4c18d84e309c2423c04040b1a0023fd40588c990716036c811900713e627bc4fe856d186a2b74599500781b60e2c64c8ff50162408c7d5855705ae401a811c6b50c0e182489881ef03ce41227facc9901620e2c06d8ff4a00f290c61a8a3f116623827facff513e627bc4fe89eb1ffb0dec5d54ff5814a3eac77e8fe38d6a181c304913103d607848244fab942a284450f89ff06de2eaa7c9ccad0ec23f8a058cc99071602c406d8b5f15521d8437486e70eb61ce41c983190302138c2708dc301022ad40f282cd0e3e1afc65e4f0b8fea20642ec87109963079c55a4c99a322036c7858f9301b60e2c6588f0b1f5639842ab8a2314860d1c1b78c990c4e0b5c2ec87f5147e1ad428c4fab9e1a3e4e2978f87862e1cf2786cc1f13d93c2e8c88cb101b60294750852f1d093bf680283471dfa1d0c2ab914b14860dbc2ec88191d253bf646b88d1160e30d47b18a549d4338fc730855705da0d1c48a89531316277c7868a429cc3155c4d84e3f942a284450f89d913560dd47308db51709388618b8e3e9c1f071c7074d05a1c61d7a60fc36f183d32c606d8cad0a5e02c63b0875b0716036c39c8aa90dd20e4c0bd8181016232563b080db15521ba45af8ccd042a138c270808103ce2adc87281c481630d9418d84e309c202c404081e102be2ada60fca15142226ac6588c1d96d6189a5fbc5d11c412f3e1e891b2974f0b5c60e484b85ae0d344254acf868e0b44736462785ae307a1c5cba70ece036c1c585130e6d0e2e5d38f871dfa0e2c4fb89f50ba2189c296831706322f3c4ea9005137e32544f5462793de27dc4d3862713d6210e2948bce8c4f0f441ff8ef1181226fc4288315162a2ff44ea438b974e3e1c77e876710862914513834706de0b5c567838b151626d418b8319179e341452d8a5116be189a1c5c3470fe61fd45a4885b19762d7c528838b0e852b3e294852d141226d41e8884b13c60c5452d8bf71399210e5d38f87108624644ab898f144a0dbc16b8917159e0c5c18c8bcf13c2272c503910d07fe1fd412f8e5521762d7c5254acf944a245c4d980e515161fe442b850107fe2f3c50349178a5214b450389b307fe3c2c5454843974e3e1c77e85d110863a841a38acf062e0c645e7891714012b3e16b836f068e252c4c1890d0ece26b45e78a0107a218ec7fa8a2d1cda2b3c4ed831513893a862e88efd0ece036c7c983170632401442d87f311122f3c75091129f2717443b380db195a2f3c8038f92979f1d9c7fe48438ba22e9c7c38efd0ece16cc06d85290a5a3e4c811890d1306252c5e783470c760b5c1b78ff510863eac736831513b53fd616b863b07a217445548ff51971408e3b385290a5a3e4c2e89023200f210c1ba9006a0473cb41b6900785ae400e2e88fa89dfb27b43b380db1dfa1cda7fec4cf0b893bf62d985290a2614b429c8efc9f572f3c6e489c49f270b5c7c84843941e28b44dd83ff10853e462e889a9135a38867108ea0872f0dbc07282d707fe0e5a7c3cba701b63c0a7a4cc9913b53c361ba8e6c9e071d9c39c4efd943224244bf8a1713560dbc4ff8a110ba20d1c16b863b15161fcc43e8b490ffe0f3c74cce531d320c9a5d3cba70ec22aa406d87390d8a2d7c77e83151e053c1e16b8edb22193c0e80090bb034e235c4688c4910260b5c4df8c4f0c7a27d277ecba716be42ec0d38eb3a00a3bfa726ca17155a286a5d3c4db174e4004726891512a6262c51d89f31486288c2e883751d66277c1768ec390323952759c3171d85393672685571d65393618a83172322155c7264ba789b62e9a60ece550fea3072736c0bd1c6339b472a4ba79c62)))) (q (q (ReplayFast.packedGroup 6 0x1e7c2c4866500be27ac8118c948f3f02c42c589ed0b1215944fb89f50ba227f44bb890113de24fc02f89eb17de18ec4288b670abe326c5a488e3163619e68f6874c80bf19c402f41698f3e19e40b4470f8cda3b4233cc0b10b1616243b386652062017c811870e80bf1d9c29484cf0e7e017c76e45198a5224d20b4c67914322914058858b14a216342c48fef132624744ad8565201e157c2b086a30d4a1ac43c58a4d02d2138404180a11e2a146233cc79f0162162c33c856511321c842e885d91496263c48c900f06ea30642af856111c22d243ff8e5311412266058858b0aca3abc3b3904305ae40c442d86730fe6226233cc0b10b1a16246be858b143e159433c900f0ece1b7c351854117be37d23cfc0b10b1616242c6856513c62d4c48785d10bb205fc3cf89e4921f02c42c589e90aca3aba3f8c1990c4e1fc4735432b8656455a28cc9f71b3e459a24fc88920810cae8009191065607740588565093e460c28c85d1216619942ec890f1da2155c5218db31391243e35186b5201e295224fc5d9016215942cf85a1093e1d8466685d9121e24c4514912920e524c63b08665109224c48948c3b136d24c661d8f70921f174439090bb13963cc436d910d02da1fca24fc17f13ca44a45a9432ba00246440ee849f0655210e61d89b2893f02c424f85651d5e388a24fc7610162168471e8ccd1086127c3b08ccd1f26199451289cb0a62281a24fc0b10ce2167c2d087610e8a1594487910b20c20044009836f10da00c4402849f20e5243e7c4890e9087210c2f285571965210e3b0867110861b6c3ac890f87260ab438b86a31c8e3f2a421c5e5034e235c16b8f0a865707744ec832b0a3302c450f85651832238c3fa8c1f221a270c8728faa865728443b08ccd183e2a1c49841dd849e0774195858b13f6287452785650a32176c2ee8a5706ea0d0c1688963133624948078c190906158447188e10fd22d243ff8e5321d9146675c8a568657455c127c1dd0aca093c2c685890b160cac28c89f7208e17442ec89f513f20b843cfc79f10851466390858b0b1216342d985650a721464487891d13263fbc5288293229e403c3a6855f0ac223845a487ff1ca6373c3c987dd0379243e2b2858b05c217442ec890f1087310474c8665108645345148c5314153a668a88a25140e314e3a68add17dd31065258a550cca210a487c5650b1616242c685d90ba20b843b38671121e310462986a3201d314e29487670ce21cfc2678bdf0e3e18240098285046a07c2620c5d10e42263c48c8ed90fea241e4838f24921f41fc5258a550f3f1ad45ef432b83ba093c2c58565065627dc75c8a5086570774127858b0b1216342b2832b13de411c4fe89ed0a720a4c4bb8901127e243c4f583ff17de310470d885116ce0b4c16a88e30abe1d34676837f0eee299441d876f08ba0f143cf490f85c22f7c3518eb314d5206e18d873e86570774127858b0b1216342b282d10656243c516432b85a2206c409885b10ae23444708bef1f960cac3518c5317bf1d9c33884cf17bd314e60c8a0e8a830b24629451985a225fc4848a1f06860dd48078c19090623845a487ff1d31093e0ee85192002464412785d90ba20b842a080a50ce63a8487290db108643d2750c2e11d4115064f68a11142a287c0528e3f06ea43945d589fe849f44bc2d0859f0aca46443b085d90ba2150412786e922160ab485986651bf6334e38e8cd30e2d093e3b08011002a004c45e824f1161150689e83470a8244a4859513d8aae2c2a897c5a10b3e174486f8a171afa44a6680910a8a331464800512387fe3e9288dcc37137535f600880151af9442e3b086e90eb14396297804b0cee35942d7818702fa33e27d2c011002a004c45d4efd8632339a6bec01311a9146628c81dc9a031ad48794a878ce214bc6564519a32215941688519150e20642ab88e31832290a543c2d10aca287c487cd7d1831146628c859f0b420b8448787610db61d64543824f05a2204c2ab88d10fca2c2c51d8a6b12a20ab435189c918a719cc38b4a87868e0b4440985570fca314a487c7610db61d6460f8393055a243c127cdfb049d243e50b890f0ce619c46fa490f8e2e1c743518cd31a02243a28cc2e10a323bf4168914b0aca36ac50f45198aca1d8428c8665195a3e948ba834705a2204c2ab8c410fca0ffc5f58a869f4b199439c8a11183e37ec18c89309a6310046204c5397d626c228cc2d11dfe069a0eec0b1149e14642ec8a530ba229242ee85db13f60d0c87282d1143a258c4cd892501b61ad40ee8d3114ae314c3f4855f0ac243b2698c6b5016227ec06d90e503ba295c62987e9143a266c4928963159e26e484382d105c2099c1a98fa513a21074421852b099e34c2876c78b0ed602ec17441dd8d6a1d9436d875d0e2a1a5c0ee84cf2261146605889fb0686287451582d1102623443a186a31032439452782e121da295c1ba8519223543b61a182d1102623443a184830ac21f945f589b910b6214440385b3133624948578a0d07fe2fbc280817321da43fe13c8c5ea1db1dc43df819b17f542be267852b215d439605891569cdb0d5c73648ed8c7a23b209ec63f0279436635a9162950b0b3c54250d38c76464a6c9c6eb0ec61d5c2c585950eb206245be863512b20acc35090f3091240fa113c63d044d06466c9819091db) (q (ReplayFast.packedGroup 6 0xcdc8df823e825b09bc3b38ccd04de1d9c339838b025a0e6489b823d8992068a096c26f0ece04e45c7817b025a172c11ac4cd20d504b61378b8f02f60db409c87670ce60e2c21d812d1a36221c2e48693097a25a2096c26f171e138413787670ce60e2c21d87370e7204b411a823109c646b489d8899038904b613784e107de08f41b681390ece1c5c38f84bd227604b419e89698682245c50f8a2d224227a248bc917143224244bf8947142e31044ec4917922e24344c1894b13b63db44d64917922e0b3c4d289d713c6278407283ff07a218ec4b44917922e24744ad899313c639b44da49178ece245c8018f90971f04e404487670ce60e2c2718d9f01e61bdc0c587370b82431c83584890e2910ee13787670cca3d4c2c4858d087630d48ac914517ba1f0415682b3171e1c5c360823697bb32040998e7b17322a9403684cd17ba2e3a640c339067e3e5c1548b8e986b44f413748538036371a21dc26f1ea616342c486650ece0e2c0278e01226e0b245c79139026610ec1a08d4a887709bc7a985650ece19941c58e010b1a162489b906110a63d443518c35059e26944f189db08762792429ca1f145a27a442989ba986b3e2461a89db210a26b261ac37b190230d44da4f5185921d9c332838b0e3e16ec7a850618d6a3c9a7a9c26f0ece43947a9808b09920e6489e81a38b9645ec0d1815b06713d4e13790e5225e44f48a991590ece138c7a9906103ce45728b0c4e304ae457627080829ea73e5c1b184cd1ea545668398fa51fde3dc48aacef123c5454e89e91458cca1d9c89fc31b0e7144f633290078ece401a897c26f225e19943b3838b009e380489b82c9171e44e40998cbca2730b243328b9900da15040f58ff7047d44de8398d7d20fe3dc45778b52a25f1d9c723913109c20fac26685c50a5a3992872c66504de43947238d9f226243a2894cb67149a2fbc5055121950a26ea62fc7e518bd43fe01783a4a1cb04e48d6906b22622e9a86cca9b143142ce490895f132e1e32853c91912ae263c3c64f959f2a27ca785c6731e1541868c681331a95410e8da8a169a97352c19e50358e3e1c5415782cc96532ca45035023947a2724321919e96532824594807d13813ff63a58c4b184d3e265d7837b1f113fce35289e49f771d0c7d5d14b0d4a436a7c9c2c904853e264d589d915770d5c55d4f6d859e39b2785c3191cd13b0e18b8e689d430dec185426f89b609ba726d137185d2e4e05e8f4c916b0a3c1b5447b8ba218ec5c9443b81ca01ee03d8cec84df45d4392832b087622d4137847b142e37d48da8a1e88f71c941958ea104de10ec45a90010aae3942137c43b08f622d485d8ed91d862864484897f142a285c50f8a9b143630b435288e311c2156c2ae887f18922d2444b90d30e862c6c72683410f1e42fc41081c704de17ea76cc76119993b0e800847b116a10ec2ab891512a6262c51d8a43147e0dec36386a50e96446447082db05b22d243a185611636157c1a0878f09c63eec3b983ad223d39ae16d8772916b1c94195847b116a22e612e8bdf214e1b740098139067a22e47cb48b589c61c9445a832a97bf1b7c12d90a6916b13845ef80830102243a21dc725065611ec45a86650a861d847c990b1087629e42708ce1119e01b42388013026616842a44ce18d7e338221dc7610cca32b42708e470db610ec86c48bb83ce088a45ac725065611ec45a866514f222ec00d81e7156e01a41b18133046e0ce412b8399011211c487448bb94f222ec4674a7980ce07bc55b48cf9f2e01b40998fb091771afc30383df224122d6392832b08f6199472386b51e4e18240f388b510d2138453c48b587ca0f7c27188cf118a22ec7fe88b49c0319b481a479f8a861d84858889120e511ee8ba847b1ffe1e7c392832b1c021b147358ec31486150c3b08aa9216216845854ec38d8a1b1c51f86b5210e3c9c34b869916163ae627188989d330db43b087589c0338044718e6b0e4a0cac5ab8e9914853ace7698260953b100454e4e0188f638f4700847b0e4a0cac750c5571d33150c3b090b111222c2a743ca0b0c86273a735c55708f5391e3328e669c470ddc7754e018fea11ec2ab891512a6262c5218907859e241c49a48918b42193e1c8875a88f71e7c392832b08f62862260d19b1a3d11ee4ec8a151bea287c61c8df506ae19943f4847b15361ad47b6860888f728546fa8a1f185a11ec1fd89c288f737d450f8c2d11c22d242ad855d14d61fa42f2847b09820d5c87f44c1842e2d9c2b6897f12121c943b8889117de193a23dcdf5143e30b44708b490ab61574535889718921fa42b6835712fe24242f283210a7243fc3c9805d0fba227c41d86b30bb213b461784c1053a100423d4df58a861d848588c951afa16843ad4db3807200d401b8ef29b3f04e45818e869b170e3c8788391002a362a67ac52f196719dc7424c95871e3802620c5d112692f7e23586dd09c22acc042479fa3061e7c85c8bdf183f286450b85d1128e25fc484893497bf436c80085d10aae24544a9898b12692a8e3a6874906da1b146af4935859e0dec76149318ce233d23cfc7250656150c3b090b10f3e16847f98011154523965088a19142e2a6c4ff837b0c762392487d13d1af92266236825d01011e7e3b085430eb643c41c8913882d303a40738a6680bf05a44ea80b10b16) (ReplayFast.packedGroup 6 0xdec4f28ff9136d16766ff8a0a8a830b3c4f044c1943e283c4f489d3137623dc525448b8c5a083c0e1848b20b911ee512847b149512b65088a15143e11ee2b68ba9185910ee3188ff70c5504b625984af0c5502c62a48cbd090e2e9a02fc05f04de1d8c5b8826f00be162c05887630eae1b147968391071e136c0968df521622d7c3cf8fa521e200540c980111fde200c45e412d84de017c2c580b11e5a1d8c26d843b21621994096852d195910ee02f826f0b1602c47968391071e1d8c3ab84db07de38048ac84b3095a39921f7c317157904b61c8838f06da2d4c64a9073025a3dc2141c3ff1e75093e3b386730715017e26d805e847b05ec2e6405f84de017c11bc5290ce22b2a104c5d90d0d04b61ab8a8480bf09bc392812d049e017a0d1ca5b0a82281a09bc247057904b61378767087604b41048087050608dc36f82b505760cdc1a08f97099a068c2b281370c6e16ea09bc7672062130409b423784de1d9c21d812d05060824149823d06da0ab415983ef0c6e2f7c2ce84cd0e123e5c11b8267228e071c23d90bb0e6a2ca44728ac110f6220c5838a83163a20c43a691b716c216042b08e8316aa11142af878c8b3b09bc1048283087604b43b3823d05660ab41f78bdf0c6e32fc35186930aca16ec2ce834108f7294450f8a0f149604dc18b847a8b3b1cd459488e507a2167464846938662352c2e285cb0cf314b48bd43319f2e0cc4244854887df342c38b8f97046e3edc0338aa6847b09bc1f783411f2e133433c8565047a18dc38985bb8b76287c5078a4b179e29522ddc735165223941e891b7175e46cc89488e2847b09bc1f78f97099a1d9c818823c87df0ce419b81330276475c8c6423d826e09bc3b3823d0e3a1c542b282a907de0cdc1a084c1965223942608a5b0a8337cc52244c18e6a0f444ba4283841204b421d82830d8a1b7c85d86f7165223942608a5b110d13064b488e316ad0a0e104812d08760a0c2b285bb06da0ab415b82b30dee150431b874d11c6238443f87f516921a4c260869912d22ca2260ca1909822762349c6370dee1a8c3a1834122023edc3498b29182e23922a0c26f0ece15023f3c74d0b831f9c3a145bb85061594104812d04de10ec3b385c10b76226439b45c185061594104812d04de10ec3b385c1113318dc38986f7165223945d7896911c51c4e12d83ef0d31170638e871505520fbc77b88b5066d0fbe68d8133067d0a0e104812d04de10ec3b383ef0c6e0a0c1b686f70b821c243898b2911ca1cd44b489171016238c35886a50d5e479c5b0892112be47bc4f247138116021c8af91028b831bdc1b68cbf0d46170459488e512d22262141c3ef0c6e0824096826f0876138c33c871305061bdc59488e50e6a25a460b88d710f646dc56190bb22c20af41098cfd0682204c60d90c9149925a643f8c49182e435233cc0870cf10fbe104812d04de10ec3b386f707de0db415682b70e2e1a8c4b48b29122e23924b4c4e30d25245e85d888714b60f4486b889991c6235c5358b970e951a4e043808b09c21ae404181f521f50fbe137823d099a1d9c8b08969026601b41638717057a22d467e82128507357c8ae423d810e1d9c38e82ad03450826096843b04de1d9c141823d07de1c0c5888703122e08221f7c26f087604b41f78283047a18dc44c84cd09921c2434983990022005400990731f4a3fbc83f886906f644b445e48998ece2264588c39903452a9e14691a491331d9c48b813904860ce419f871b06c62a9c8d643ef84de10ec0968283047a0fbc44c87030732245e0bd8f0e91330fbc137843b025a0a0c11e839902f63c3c096843b04de0a0c11e83ef073213343848692910f24644ab898f126a2782349c13909c646b483588990d310fbe137843b025a0a0c11e876707de1c0c10481a287df09bc21d812d050608f431b8693025a04e41f782cd050e09f419d46f794a2287c5078a4b13d2274c1ab82cf1c3d1a4e1378693097a13240c990731f4a35f47f78b530ba20f4416790a28d2709bc14186798ece068e0d1852d0b8917064438d1a87df04b421d826f0506138c11e87670272367c1f7831b01e6062c39d85c1218e1c6c244906a87df09bc296819f19e50a0e2b285890b1a43dc00891e30026064c8398fa51afa3fbc83f90130c7a2014018886d0ba22fbc64d855f16ce238c33c423d825a10ec137876707de08f41cc808902720a0c37b84e1117244ea141c289099a3e5c19e901f05061a4c361423d84de1d9c1f79031025a10ec2718243122e082411e9158922f342c38b8f9710d21b0c77b828d23190fbe096826f0ece44fc803826e84870b3413e8287066d08260448d9f0ded04b613787670ce60e2c027812d0aca16242c6820905920fbc18a873f048616ec15c871c87df09bc3b38673071604b42b285890b1a0824164804f07de1f042a0c71d0b761cda1f7c2c90ce61d9c39b85bb07de1c72104d0731f4a3fbc83f837b18a504b613787670ce60e2c027812d0592150418a82430412440a2a0c12d0592021c13787670ce60e2c027843b171e0db43e090a50a821c74685823f097a071c146806d0d8604cc34983410e6e245c5288a1f141e292c4f483d10c7617445884b8f825a25a40998b8f116a458419b4b8f859209bc3b386730716013c1f7854092d3458419f43ef810e022c15a8ff7067e))) (q (ReplayFast.packedGroup 6 0xf41c786e90ebd0d5639588bf1506231c44688c112fe242442d82d905b60d147758f3d060a18821a2c56f1e690cbe26a84f7011600f481d86790dea0adc270832f068a2c343959156868b40ec15b8087011637cc4b68bdc86470d141d1826906450916329843a807b16842cf803d00262b8c00884d5223d00f6122803d2216135402f86f10b42167c2cd82b705661e7c76286a10cbe402a01ec4d50b361a4c2b2824506aa0cac29c803c8fd71dcc453403d8cf637fc8ba919120021fac01c840308021cac46088bf11922c54538887516aa45dc01e4dff942227b41a3836f0e560b5c81488c1117e232c5a487ff14e22a0c3c08e53064a0c9c6b581b51c5a0a52349c4d522ae091434983f50b36159426a87eb8fd61caa349c6f10b42167c2cd8cab1a8e2f72231c1f719a109162cf84d50dd2091402f910b0ec2196415b82ad167a18bc6698437176d09162cd84d522ea1a4c2cd84d5048a0cac2b284630e56230445f88c90fd62a0c43a900109fe45dc87a8401162a2d5401c8b490bb2216c055855713e63f2c16e85610abe46a2231c90912fe251c50a8a1b21be28644f6872b04af230445f8b49150615747e586ad0d561e2c42d84fb05be0b746ff424589aa455c26a859b22ea13541228693005a159429c8ea504ae1cac1c788cf2176230446488751ffe452c8bb846321b5233e4bf8a1b21be286450b8c2b08c6230212bc5a10b3e338453c8257119d118e31c84629d4b1cac26a85650d263a2446088bf11922c54541887516aa13ec74191770aae2d2451e8a3f13be100453588b30ac21ab435582d505a629da744c90912fe251c50a8a1b21be28644ec83570e5634b445f86ad0d562a0c2ae878b102613ec16a82d31bff10043b54245848a45ac122859b0d26159439588bf1506155c6ff4e71985a2824736c6451489091626a859b0d26159450e8a11143209144ff4d2b97da069a3f5c8bf15061faa37fca1d143634ac50b46938dfe34bc5f184e30d251bfe2cd85a10b3e1bfc8814e6599a227ca09bc2bf026d39661fa862e9c3f0f2c7824dff947a28145f78a229beb1d947c24df3810e022c3cf90929b3f1c3415486989a9f3e2c3944d318a4a3ac2697c65b00592b065608c1a975315045d44d0b92e63a244b74d0580963b7267cc1c72285323e3378c8e99af19547b142579f2e095a65ec21718b532be304871905523d6a640ca2321a628ea629c5db1a6130d6616863f0c821ad476889c0848b18fc7d041e9859607a412241e583ca1822616c639183b18fc50345458a8a1caa54fcc2b153e416a60bca4d1452282c8b889ce84af004c12b90f1066d2f7e189905497bb1bac5ee846d082e3b145be82b11b321c1c34c4bdd913202641598d98979f294c3528a48975344048ad4ba78c8a191c4e04b8f841a42325b5c40b08852d963798d04963b1d846cd4b118dc22aa2571c59f0b42005256bc36f208d2b065a4909a957b288c4f989b10c4e2aae1a388d30fe52a9e2918b6494b730744c64969859e25a24bac5271e2525a61858b6b1eb9245e8ce89f68cef148c33b873691ef19ac57148318cb220c2472c417087522e655a8dc703e201ac1f548998dda1a82441c48b11061d8444848838916017c32c87610a8642c4418c6e120b91bfe00d8013082e1bd46a746f7862e2512349c6f50106102c3154679871e40ea314c6f3082218aa2e6ce590d1916ee5f18012891706142b2805f0cb216742e68be30026163409c81891a3a0cfc581848b0682070436290b90e9223845a48fbb0e861a8c6f1459d896a12e431544ad9d660cfa11ac2af055618b20c2c18500be08d432c8767099204b42e585c50cf2152223dc9e1144a32bc4d94331945a27a465789ba85cb21fc2fd82e5103108d60c2805f0cb21d9c19885cd00362f8c009813909b61cdc2948235082e18c40e1833f02f6172a198c7670cb232ac27084db066110d612a86b90d310cc639b8529082d06a67da859c830b017c32c81a90b9a2f8c860888300be19642e68be3003606a41b6879f0272136c0c2847b082e12b405885bb1f2e0d8419884cb059a10d43148718886b0d0431686c5086916ee00b833d03821bdc8c644ad802e0c540ef869288f7196431586310d8a06fc0e1833d06820d8c55b8435a1721d2c4708b491f7506162e681a900be19643cf84db02f6061409c888300360db444c833d048e07040e186310c5a0fd420b86c5086a42e44188557095910d632c862d0d8a18c41fa8cf9086a42e423d874b0b76238435285d31aa110d632c862d0c6233843058e71086a1bfc11f4899997a221e0348ad69107173402f865903520db445c86d904ba35343168699026607dc351833d0682136c85c91750e861f9c46b87f50ada3bb44ef48319392277c1fd874a88f711ec51d480389c2138c01f479f88762df4555862c8e271a1472c874a8353136c271805f0cb206a4044808b0dc63c7c3ea862b082202146978d5f0416070c67e833f02660d041fa86590486336c5cc88b521723eec46b88d1108e2d9c58387131d4a02d417d83170aae288c60489b08e2728445d98a148353138c02f86590b9a006c5f1848b00261b6409c8ed306720cfc0e081c30c62105c0d486f780d232f20d4c36b0d260c5c07981a903151a4e4988cd68b9b138c02f865909c200fe01f80410c6116ee50d8a3f1452) (q (ReplayFast.packedGroup 6 0x25061ab8e3088e304b4238419587460e941608194925b2304470874f0e56295a223c40b07ba111a2d7c5d1186116a62d4802d0b5d231616a80b705d50b8e43e8fb51692174c171414d814e053453b453d8a7a389c0f388a68a7b034c496853d05fa079c46248a789ae229a462c4f507c2229e26c88c48a7b229c4dd806906823e5c4fe8ed709a6135416b8a2d14722a2c3f98c3b0ffe14f4193492d89aa147c6ac490f94b627f2453cecf00a2046e06983170a4e3be408d4891859a0aa41568336905f1bd442f805e8deb1af42458ed7062a27a450f8319137627f41a18a8509b628b235eca1f0d4f153c51c469b85f23e64069828d00d916fe1bd8fc50b171fd472a416582ce0594185440384961a2a1a2ca1f188e292a01ec8a7143900b626a802d0b160d1401e84030b7d189635c89610e2d16fe4a0802c865f07bc30441dd8cae3b4201ec403216200f20a1c8b3172902c60b1814315d900f626d803d0d4e4044201889113f60b5c26a8a1d1456294c37a8a4f11661fcc0ee89e7005a162c06d910d0c4e27444dc819f105e28345fb8a4903da412201ec92d005a162c20185bf09b624b420180b1145227e416b84d51436265c4af8921005a162c1b7872b2052230445f8b490ffe29c45418e530eae157c01e86e1149902c649684030d4e1bd4058906513dd02c6016858b0eb6135429c832f0d361b141b686bd0e56230446388bf11962c544468a7115061e045aa8e8323ce243c05885d90c4a22ca058c02d0b16036c4fb82d7016241e234dc69b00591bd620186f4925b136c49684030d4e224485888bc925b1a9c20186f5112242c401684d51fde41cc6be80150022004c2ec886d100a00c43958d8d1182231c446890f1ef2100479e80e5060a3dc4310863f215e3e92487c561119e34b41ac855f0f1d233e35586ad0f1d18967bc862508020c1479e48bd802a004400988bc8f6f066c1d446f5805a162c59246c1973a0c22353c02d0b16100c37487568d27345c15d87568c530d1c33e87168b3f1bd43ab44038eca00b201ecd8d0bb617741aa80771ae500b601e802d09aa0d16588805e865719846194323877a105a12bca23147e26c451d82d70c4e174c76d4063942227b467b8063208905ae3608718805b136c016406584162f3202dcf95147900b601e84d5005a167c032832b0dd61d5c02d802d0b3e00f426a80650656424c270836d0dd61d5c4fd825705ae05b431487f31791016e2358aaf00b60264705862c80cb05ac016859f21c601920b5c02d09aa167c33d853922ea1a4c353900106460d1429c816a86471b6c19143458aae27ca0b5c72b118222fc4658b150ffe29c4541878116aa37cc201834505ae0dbc66791e71e5e0c2c1028a650f6e05ac7014693942a37fc34989ec8d4f13542cf802d04ae00f484986eb0eae0db427086290c5a07dc8c88a730e5518a6375865b0cba1c1c20b86991d8a16f60e182108b3f00b42cf86ef08d62acc884459f8b3e0e4426a8257121d167e01e802d09271b6c3af443f8ba638b21aac78f0f161dcc5ee80e71d6d00b626a915709aa14e4314802d22960cbc2ab8b20865f27b41b7832e805b13548ba8629005a0d5421f85570e56230458a84d5147e3a9424984e12212079c55a860b19c20f0c74691428927095c01e86a7161510fe7ff84d50a721cac45f8a831be6167c39588c1162a2d542ab843f147d0d5601684d5007a285450c872b11921ec424983550c8218fc4e189ff119e24b41b6910903c229a44ec8bdf19c226ac2de914294d3285417083571f023a22496c6e70ebd233e12b803d09aa35f4353c13901610d5626a8a1921be135450d872b118e223436583551429124e26a872b117e2a0c460889710fa286429c8a17119e1bfc31c8c9502a2124a314c4d504ae00f43148b650dc21d7c35e872b161a1944058462989aa45d401e86e10ebe0e4412b8eb30d4e18dc82e862914d224b46338e1f03ee1cac45f8a7106da3a52534c6e104ae00f43af83910c6e41742ab86371476191c4e48a6922111a9e26a8ae322961c9c45f8a711d6600f4370875f07220db412b86a70ca224b4633905d0c5207dc70f8e959dda38f270fc4d51d291a9e39388c1162a2d5429c8557087f2d2443e898b147615843528c1b1f6a174c3538d3f14d610fc62e8e1e9d6700f4370875f07220db426a8257142a32543959029118222fc43e889714e22a0c7598a170926191c32289c313fe4424105905e9d671b8426a8651125a319c31481f71dda276474acab503ce200a249c49309aa286c4a3897f121214e450b86ff0d4a174c69f83590ab61dc402e883b1e6e0d145568e950d153ac613f8260964328f478e89f28c4b189418484011ef1100e2018b209d4b28f40d289de9c5b0b3c6c64df3807200d4280894a97bb1e5c3b580e71b952c862b584fa95c700e401a8c3f129529a61058f1e8efb1df44d548a7941a0f44524459b942a29a451d4257807a135412b805f0dea2aa212bc4d504ae136c8ba432f921225fc4f68a1b068e1cac16b88c1117e40a469687ff14e21aac3568b21064d095e26a9157065e135429c859b04ae1ba48008557064727cc16b872b06de2304459816d147d05ae0b5832284af13dc484897f128e285450c89ed06de1cac1a38f811bfe176412b4693868e0dbc7c045a19ffe167e31c90da8b37) (ReplayFast.packedGroup 6 0x18ba5acc015002600447a74b2d8a4e32ca589c511081e1422216ccd3085a0a2200fc01f1ac52b0678b8da6957b01342264a7793de062c3fa88e3170929be76e8d650b8925963c58ecd06ee0b3c16c830f03fa41ea4a6c4550d921a1208cc6470231243e4c3802d133d22de7658ee08b37369c2098d0f0ca638340df822f117110b6268806b05990876124832482db26c431389f2803b0074511404f81aa19640b68b13009e143c091c4db1c75013e0b686591626035402786f70a4e38ec01fc4e109c600fc1058da8809f19641d880d502da3b6410e812309ca0c54553804f202e0074216854d135e138427188b6803b153451084e109c60072216c28b114d048e32c83b101aa05b476c8315043a30145538123009e405a091ced9024628b448789ba82473dcc09189ef051715b46318bb282472534091421d948626c4511821d1362288c0728a430fde28bc1bd8a3b085a1fcc3fa87ff11c61d2c5d786c505162af44f986a30e821a9416b832512ca28fa216c0e514861fbc5178627186e27cc145ce6f11050876072837b10b22d9c3fd88e3061e2cb43a5416d81aa19640b6821d163a1d8465686e1062e375414589b1144610b442c87fb0c4e27cc2a18b4d15520a241c884ab0b5110b661b856516210a2e01687250a9a32d44d789c71442010c0cc80e502061eac5418aa90aca30da10fc21f061d08760b6828b043a39f418b80d50a9a10b42cd8d6d147228844d7837b18c61d322cdc4d502d910b6269816c843b19641d884d304390a2e0b6828b085a13bc17e442d82da143c29186590762135c6d4807f037e0a141468cdb1e310a2e0b685230a1e0ec432c842d0e66166c17a828b129201fc2e0c01b1b51166e0b6842d0e6613bc17d44bf8a9a325451c4495992a290a216c3410cb205b4291850f0a4e03541d884d509ae39bc0c28cab085a28ec51f89b11582288a216c50f0a4e1c942a68a3906f632d451c8a21135e271c665804316b20664674416d81aa05b412bc02d1c7505b606a8e3b0cb2220c3be842d01aa0ec412b8ec32322125416b8809068e2d247dd86d902d912562ab898d135510b632c80d50762095c761891512a6262c52189c9136228541bd85c1110627cc16b83470abe10b4400880b11c60c9c7e48baf16c205bc0ca442d93e60b5c4d88a3b1316254c3fa882d1cca3cfc0fb81fd159228142cd80430c9210a421684bf092a29ba2e0c0d51c75095e06a825709cb220c71d425781aa139437b8f0d0aae19641d880d509ca1bdc4e489f304ae1b645ce44e581aa0ec432c84e501ee42e48ba877d0b82254c4c589c9140a285451d859b13e60d1c16b8a771002202c4718325064e0e9488a8b61054202c253bc9f305ae262c4a98915108e1fd45b3881909d639948318dad1ec2175405181fd0ee603a43cd45c18efa15b45c288e311c22d9c5a484fb07ea32ac0d344e581aa0ec432c8533180a087206ac6590ece30cc06a801b077e3c6206ac6590ece1cdc2948c33161e061406a8fe10cb21d9c6198b0f0e6e14a40c28f1886d30cf419b81810f81061620b90710116345a06ac6590ece30cc06a8f1881e7284450f8cf714261fbc56e874a81ab196465587670e6e147c58790310762005c079862b0c621b843718ff703ee13942c68185072a035417e834106d211c48d5811d0b821df61bd8ed68b83062c3f98b490ffe37844fa8c1b13f1062e6b59083061d035673d80d502b2062a272c6590ece1cdc28f8017161e139229eca310d4a28d2279cccb144110c667b830e8763196453b801b03ce378c2188da50df61cdc1d885290a3e2ad21d8c4311b4a1b8432c8a771666006c0f38de30df614f439b86b50d8a1afc2388ab70d460c5c30583b109e642e42e080b51cf61df42b285491add1df63a488e30f5e155c3be8a108b83450c602453d9baa330c55a44f389e614f417e8b5706821702218c4310ece311a218c65914ee079c3058e0117c6006c39b8431156a375483884171a2f1b8c1444c4794ee079c6f186a30cb22ccc18b8ab70ec21bec62384d31c19311e62380d30a7a0bf47378341192b17045d74c479c02311c5ce89c8988f30142458e3a980b155c7864a77980a1d9c53b8c4709c238ea623c4d714ed301653b865918660efc6024bff8a9e287a5fbcdbd1ad529de32c8e0114ee2fdc39b8c05188e148c2948bfe988f41c420b8c4704223c7a5ffc65917fe00fa623c235176d301678b8da497ff138c71d4bf78cb200fc26c84e317bb1d9c71d4bc981160b325cacda50dc6091253bc65909be00fa1d8ca231b4a1b845218659076218c40fb86e50d8a0dec1088b33062e26c407283290e950ec666686fb1da1087639b87670e7a0c5c4d88a2301ca32b4521837b162627244c58953122a28ec5ca86c50db208743a58a3f11c6238435285d30fea2d24389906315162c6c60d815109020ec416d8a76972b1cdc3b3873d162627246568317172a2e764d88a2301ca290c1bd898b12a6245450a8d391016238c7e48baf16c230446b6888313e60d1c2af8194972b26c451180e514860dec31681f7061e1fd44718bfe843b1b1436c874b147e238c35285d310fe1fd469f85fb043a0c3a5c6c5910b892d961ab8b8c96432ebc1bd90ef11c52c364ef837b18092bb6322872895c7147c5654a73837e36a2534c3f907fa299a4b0c5e110b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216c43e87450162478c402803116a222340858e570bc617443208201189e0b6c16c8f431712128c1d787eb0dad042e00a8013002205a4808803b11621744016898910b60b3c5a980b123c62d2432081c70a9e235416b8c4f11521b140a28c5b06820d847cb8743059a1a8c3ec895c8077004c00a80110076227446a403b821600ec0a2c02d002a004c008876512b9042e00a8011002622a40b490110e5600b44c480b123c621b4402803110d222fc53882011ad60e041c182d715062b4c6e0810a807708fc01d413d917e29c410088c7111a190430f8721061a0c240b885db0c4607ec5418b51027a03940738eeb0ed639fc0a2423f805a005435a86db0d321a5c2378485213100ee05891e3040205a4808872b118e22340168641117a176436590e10c42128c11f8341016205a480880150026004401d800b06ae2d4c62d81ef1f623d947ba82f9063e42047b3912320e508fe0b490110e5622fc54188c1169200b44c4801500260044436880500621d0c2a885530d5a134c3b8907314ca064e2bc8f348163004c00a8011008237ac41881930cae3fbc0b490110e5602c4009801500222b2443488d4816322fc538823f0a163bb41028a8311822ddc5a480b120fe00540098011005a26244368031079a2b4c3cb845a847f37ac00980150022010441881930cae3fbc0b490110e5619a44658781117e29c4418819316a607b4009801500222b2446a850b10da00ec4028deb048208fc18982bf1ee20ea40c784d320e6039464a8205061d195e32b863090632d3c058907f106217447f74b4f816241fc016898900260054008816920221cac4608b590a9a2c2c4028d2d06b2142c814886d0aa21e3c3e38b4f10fa085c020803b10b60b6447481d90c7219142fd8fef1f4a0f0c7774b598a1605a4808872b016241fc8148011002600544658781118e223410b804110da20146f586af04f61a943b888bd0fc23b145ac8fef0ba21d041d182c5001a0a6c30f4b4f91822ddc5a482cf06ae29ac56bcf7710b52b26058907f113b00b47d6450b816241fc0168989002a004c0088c630a1621a626990728a172b5c0b490110e562304058907f005a0db400a801300220ddc1bc850b117a21a4167895d11661d945a68fee90d3004c0088b53095a04fc033836319f5142e0b49011016241fc39588bf150600b44c48013002a0044020886d100a00c46f58ec51fde2b4c3cb850b06b20d6c2a8878a8a170044009801502d24044058907f005a262439588c116922ddc22d8b5310da201469685530aa21a8c3c586b11746064a22dc86d100a0b3c1ab8a6b0aa6154417382790f1502c61bd80b0888315dc6ba84fb0766116a058c74507322b246458fef0da62e5445f8b0716c21d34465878114e223043ff8b49169e0054009801110da2014018844111520b5c1a38d5b071a0e9419387a1192a02c2220cb9516d20054009801110da20140188e5516a62b2445f8b070d8a328445e84410a16065c44e90ab10d132565418a711516039416d82d91dd61402285cb95117e2c1c3a68565169e2c2c00980150022010400590730a12142c26d8c9499432e5445f8b0706f623c47f78c8b972a22fc5838013002a00440208deb0cba322c3174b9582d21cac8084b4f82d240443958015002600443c1856d0ad237b48394ac982d22bdc80848af899e40b2418c013002a00440208deb1d8a18c445e86570ba622c2414c65d1e8916b61688b4e88930c3418782db05b2388a0b4c16909a616b20b4c013002a00442248cc3002a004c00881691f4a00ec0208be10a9a2c2a224d073002600540088041007605a47d28be116162354224852f1ee20a2c83f802d10511126009801500222354020803b02d23e945f08b0b0ce211245ca805f1053152c4c445ad82d23e943388013002a0044020803b17c2002c6f58ac90a2e017c2848cad0b5905a600a8013002232cc414819319423dc40b48ecf115d05a66598011002600542699073008220a40c98b951fde0ffc332883120fe05a4820888f10ae21e4661c4d5113905a6100864307fe0054009801110da201401887210bba17642ed8f25117a1fdc3fc86b516a2223442b86090c4614047b081c71c0a05a2650c013002a0044020882903262e547f78cb309a641cc66191549053004400980151966134c83988291ee2330c8f18ef11fde19640728831008232ac45e907f009e1a946508b52998719cc418907f19660054009801110da2014018828b16161d9c28f873f062a2d4c54ac2cf0b7d20a62f2883120fe32cc29384d320e62a543b38b0b176620a43398e849053004400980151966134c418907f0076478c41483fb16a52a566598527167a3fbc2e88cb30a4e134c8398b3d1fde0ffc418907f06f625d444091e316a608048208a951dd920c6016801100260054659883103261994656851f12b920c64188fef0022004c00a8cb309a641cc1ff87610bca174466188af12ea3b647b88b5318120b3c7724cc390623fbc0088013002a32cc269907307fe00ec10b8ef120823dc444488291f86216a659c013002a004446a8cc30cb232ca661c013002a004446a8fad0026005400880411bd618c402f4cb380be3eb264ac98918c7153c46a4c438402039463b8c4313012f862948be0988f0dec167894097c319c45f04c05819e06840894b9d8caa) (q (ReplayFast.packedGroup 6 0x712378c7630eb61d64378859496d7153450a44d989b2135c0404131826202025a9cb3301920be24cec3dd16d525563239024827b231c45f813d111a29c45419053208203a439089551c3a34543cd449f8bb222cc24f417980a22d4c18b852718ca05e44ce458b8b163bb2087c5d1032e3e9c47182d905b61fd4624830f021e2e22620c2cf188101de03a80770da931060ea865e972b0b3c0ea881318bd10465738efd0ca637ec2938849082236dc36f4b7f8a4e1cea32fce5506ae3492285c65f081e2dfc31886c50a151e7e0c4879e96cb0344784494589aa017a47ac5231769237e51e8e131485212e14589b6905f0dec4f445bf934a276c14589de8917350c53542ed89aa00fa172c4c7089500fe02f82e50632251402f84db0cc200fa172c4db11be00b424582ed200a0b94484897f128e287c50889ab0b7e2762172c2e513d227544d28ce11e910b963be82e513fa26ec1a2884a85cb4014172890912fe251c50885bf13550b96802882f126625ac47a89b7135226cc72a89410ba61a941e882e4905f0d5c05e8beb15de2d943f48a291d2627ba176c8df105e017c016848b05da2b6e2948dbe956318b4118871c85db37bc0d388d711a22c1c86885d305da38fc4f642ed9032155c1764a599cc226aa417c02d105e14a485c48df809e017a2dcc31514b1104e209862a8b3f1d6c5c0859f0b1f0e4400a44dd8b7231ac61b4419856e0852083cdc91e162ac426984db1c7618446e4851b161e1d9c332873b1b5e041c4e988f9126e26f44b78c411395041e10084db0c2236bc26e84df020e27a44f0817f06f601f457286c50f9627546a68d5f156601a4861846e820f18446d782cf11be041c3478703033e2b6a083c6111b5e0b3c46f84dd020e10645ca80ef0b261422083c58f020d237e10086112176216c3f98f2511bd041e30884dd020e36f42844107820e33ca6d7c4dd12b2164401d8419002a03bc2844ab19b5e372426984db100a35da42fc5910ead141e26f8ab10a0e217a6e4cdaf0a26372418d8b3e9b9319cc5874dc18cb22c3a6dec419095217126d7c4db1afb134c71d4d77946635ce2a78a189adf168c5504b9589be29f45ca4ad98dde1bc400a486384162b6240dc6590ece144c06a881a88ab11544314c9787fe325c5f748a99152284a6adce45143d16b651289ef13b627142d68a269a73281c4eb89eb138216b45044d17834628e45188a03138e26bc4f88a131b9228ca67dc37513e133a60cb89da850727544f789f513ee27cc4f889eb0ace0a0a670ce1913c1333e00a85a90dd22aa2665ca270aee28ca48bce9d146103ae80287e901d6245a155c2b905561c5a661c66719c132ce4e786a5139506de2ee885b036e1882658c577183131ee1898c7a9943276c6bb856d005a27a264ac01b1961323e0c485a897cb19b46194ac1859a1c62064c0c9010122e65f290348b2f10bc85645958b2a165a208cdc70e720c6c6fc8ac11172104488844b9897216a2645c7630e6d318e35a8dae8b2f165c00a4c518632246a429c4b5030e0052062c103020a028c06246df9e3e18c46d4911110a51a4638187010b9e05f42e2468f8dba1b7c00a44bf8a9e27621e4c76f07921dc224ac6db0d1e1b7c36e8015092a1a4425f4ae585ae3b6c6b544bf83020cf41ca449582f6062435190e915ca0d0471d84d31ada12fc24a4bdf8d3212cc34f40f181e2022c12d833705762e5626e84db09131a64350848908dd03c607882f705f2475c5ca833c81e303c412e84de81e30cdc19e8b4f030203c400a85a30dde3fec3998509095e1a825cac1552095137e26f84dd01012d663ab8759198e062400a4b538a4e0c5c0688116969f0cf419b818107312c2e1c8838f002916962d2801495930b3c628498984ba0cf24c0d0870d6a418434b86991d7200521c3c6d3070e1d2a4aec5db10b525663b2902691ab136426b80810ddb0f9c64743db88160f6c22142bd802a083c53e86ed057922f6304860703de0fa403648b1802a084421948af851a07ca44ec489207e2272454c5691429229e7bd891889c7153c510408389c61384040c081010502165418b07032e332c2804083810a020c00a489d8d1e18aa436c2d7165e333a434c6d90d6e1c64242869690071974753820b1006229c35e484395562fda418c6b7099a1c52402c52d1b7d1f6637287d88fd7172c2e484cf0a6d1f6637180148f5329943bb8771115a476436a46938ba617444db8d93136919be4fb86271369156616b89ee8a1707dc609445b8a56012c45743f983ee319a1dfc19715ba1fba1c1c19f0b8d0e063378bde862316942d1800a858700d401b8980847f1d24153874c82e3271c4a88a3081d71fd440c85d1062102c6512884313e901066d483bf0c6100ee2c88692802b005483f800b1fde1b844ac403181562dca00ac16920221cac45f8b0700163fbc5ab86c512b1004e323911c8023010c23e400b82d2404405891e30c8200ec83f872f11961e0445f8a71160e231c4468013002a0044020886d100a00c4005820106f6418c1878f250e420b6c5d7810b0e9618842b284f902e61b4c8398a650f2214243b787a907f203ac7d2850d0a2223545858e73058615620a2c2011b75042e5cf86d10942188a01dc169202202c48f186410e5a23040b4901122820054009801102d2404401d88b10ba2) (ReplayFast.packedGroup 6 0x35bc0b44e939d26377429e4e9d899a3b1a749ce6109b637ea730ce610a7a1b044a24e6196fe0ffc36090bb0a9a37fc3b38e61196641047788889173e216c167843d1b2939862a68dff16fe0ffc36090bb049e2e7c604885116ce238c7188d431db2363c6ca4e3186f6065a2d2c5a30b49388e3568ced11e23aec6174b7f9c621b063608bcf16fe1d9c6ff8e230d822f3c32c8e9316fe1d9c6ff8e611a863a745cf828b1bf6143c39e82ed009e0c6a74ec6c1179e3a4c5bf87671cc2350c1bd865918a237e465983171b2a0fec74cce6f0e993a4e3608bcf16fe1d9c7d54b7f8d822f3c5bf8e931d2a384c71d4e958a4e2cf2749c6c1179e3a4c6ff86c1179e0b842a6853d05da387e18d8d9a96ff1b045e78e1f050630e46e4888316fd387e3608bcf1cc2350c1c28e1f1bfe3a544028b9e9d2b1b045e780d51b2a0d3461c8dc90cb22a145878dfa9c3f1b045e78e1f1d27013c6ca4e61805a14f47308e7f8a9a37fa2cfc7610b3e12ac5ac4e618d822f3c016853d187237762a78dc88d8339946ff829b1a861b847468e6106de39946ff829b1a861b847468e6105ae377440587f516d21cb431b86c09bbb37fc016853d0aa63a347308bc51cae479c13d87710f7e39fc31b8729117e29c43a0854f1f7a0e946e48ddd01ca134c6fd4e8d8eca3a266638e858b2a1d5a73fc7650d461c5c38a82bf0992358c5ac8e6085370dec14d90290e550a6e57a829a9ce70b141d4429b86f61d2c39588cb0f0239cc14d8741074539ce5d7837b16c2395c7068c110afa39b46fd4e659cca37ec2a68e6d89b614f2732c72b117e2c1c5d98e271a8539864fc86a513e9395e35786ab148d2c263958b091ed139163ec8b7d0c5d38fe6168e6c9c3f388c70f82e10b6600b40524e31948a1a945264e27805a388e2a6853c9c3f1534176853c9c3b32b4052491b8e4a387412783191236436a70eccb3179e291470e8201062e387c6ca8e23150e350a711c98f1232255c1bd858a9c3f2f3c5228a471c3e387418b85411165387e5e78e1d11121fcc52290bb06320c5c0d191171b2a1b145638e991dd938662738e189c3b2f3c48d8dc91c33017c5bfc54f0a79246e48d8b7f1bf21d8431b86730e6a350a709c02d00be013c441803f014a0a0a4b0c2d912c1297652e84de9bff37fc51d4e0d9c06291c35890b29c071ab435290a69bff1a9451f49958b0226526fdca290d4a28926e4ca1b0d4a285a6d7ca0b0d4a281a6cacff313c12e7e4db86a513651d762ca875c8557319c1558c5495c32e7c3688ae099cf1b4457e4c9b86f6395264ccb09032d323e2be837f0e99310e2f68f22975712c46474a778dee05e2141c28314ee27b45d58c398a3e36fa5d5c9f30a9a27c453b84d513d92cb62918d9483e306fc0f84a7789ce463c14189f301aa29da565c0df01722136275884d020129de141865913e629dc4f7854f09b627c253bcacb0a5a139c2a789f1005a3262481ca890e42313a141c2831bf523ce28983288933147c194c66515950a0e19489bf050627dc33284990ec2419c6568dd511e627ac29389ef13aa310c4d34499865226fc24c89d511e61d9c4f9877d13fa0a0c4fb820114ee24e418b890294ef0ca44df849913aa23cc3b389f30efa27f44fb820102f2240e2698a7691e70a0c33289f7065226fc6ea88f713de27ac0bc9126893327dc19489bf040227f44808977127e1df42c543298652134c4f7432986520c544ea8319050619b44d3890112ee24fc54a89fd15c600b44814329850619b44fb893913d60ca45a289ef0ec21d9c4fe877d175627ca194cce705071264194802d1bf61d8476c90670ce636bc6ea8282893312644d38329137e37ec4fb84d313de419c77889ea89330ca424c89f313ee27d44df85d107de275487c8b9489330ca401688f2865337fc4f789fd1bf624044bb893f065227cc28f8767093219cc127873f134e0c5454a89d489330ca44f987671bf6147c6ff89f713fa26fc1008b2d0ce2126439f877d11c60fec3fa89d5062e062a596c9f713ea37ec6ff89ef13fa17444f583ff2082223c42b887909aa27c224cc32913e61d9c6fd89fd1b922eba194cdff13ea27f46fd849913d62cb44df8c3913ee080431e89ef13fa15b448089770fea312484f832920c603a40738eeb17112cb64f78b2d0516269a24ccdff13de27f42b689f713ea174448089770c760ffc64d8499187327f46ff8c3913dd37fe2698dfa865327dc10089fd0efa0ca45d74dfb80be1f344f84df98a4e1cf230cc7210c320c326f7c4cf1bdb19d46624deb894a0a6c3cb4b138b2603bc5894de18ac2157c3c591ed1e8e1d2a6e4c5651f0936f68ec90b50f1936de2ca875a9b5f00b44f88cad0a3e1f362a789ec840f1f341034d9f8d7622f210ec2d70ee61dbc3cd90a104392ca63a28b288d2b13dc34a414d804605326abc28b1aad253600d908e8fab17644a642af8dd61f5209fc2af1b3d032e37586968103032c040412f825e0202094c129010104d609a8080818f031c040413b82760202057c0af0101028605080808033006409f4017802e04fa07ac01701e934962a789ae8b971d942e54bdf8d6a2f7a679c18d0b8d193e06783e709e90c460ad8153131105a6188864f02d131ae0958b0298cb033c29381128d2b1a5427f8bef01ca26a262fc9f3136230ec51141c583ce))) (q (ReplayFast.packedGroup 6 0x18bc75a8d2f13ad073e18d81cf047a276c58e824513ba0c6c73e881b0a1e0aee05288830505091618d81cf047a276c29c8e7d1036143c71d423d934a08f44ec8b1d134a27a41458c3913bd08f607284e7163a27a441783bf13ba220c1418fbd0ff21fd442b88e30a021d2c1fa86c51b21073e18d81cf13b2017c4ee823d048a275c28c82ba848b08f44f189a5137a3bc44ed824511e6277a122c1cf13b2017c2a589dc847b073c02f89dd13b226f44f1831b134a08f44eb8ef113b6091428982bb8a96277a122c05f17ba1cea11ec31b047a276c28b8bb4847b278c4de89e10c7a05fc0e789d9040201344d280e51de60fd45f08e3c839f0c6c47a89bd13c626944eb8ef11c9505c63a2882f15ed02e67cb80f080c7018c19480b882873bc44db40b98172018c3b18c8b02861d6c15d86e70e0608f400a4143817203ae374859481731d8c42f80eb0ec6018c39d831507de3a2405c814301aa0a0c16b8a27136a189c3f98c3b133241e20a1c28305ae17441b7814313463ea44e241438ba23c1a075c063191619cc0a181710ec63a2414189e306860dbc05c80630e76322c18d89cd01d62e5440090bb1b9e091c34c87091dbe346a0b8c0b90ba21d8c0318c8b1d120a0c0b886731e0e26f20b8c063191619cc05c83530ec6018c645824502863a2401681070ba218dc14185ad1032205442d88131a7220045468b51111a1fcc3f283ff1b622e941e78d0b22fe05c45628ea5039e075c1b783cd1742047c6ce8771078e360c1da435380c619c464542458ec63a24802414380c636fa05cc0b90d823a343738d8a81733cc414180b913c215040168a311232255c4c78063191636fc3398a45139629ec3f98b770ffe25747f383531b9e2e840d785511b3902e605c836d0ec6018c39d831513960fbc4d98dbf16e2291450382011de228940b4859105062d7c16b8143148d02e63b1875b22161652031c0b901aa018a10ec54f1355018e10e80b90c3e0a0c122836d0a5a1b8432c862d03ee018c4d9869315c9018e12280b90cb21b8431583f5043a187c8028d9305060db4289851f0a5a018c1cb8343150a18721cbc9db19c20394378421d8172187c12285130a5214b43b1897121c60c6c32986e1179a369c11791110c1502e628984e30c3e0a0c289851f0a5a00b405c87f30f2902e63ff83970c3e0a0c122836d0a3e14a4296876305ae11f45048a19136a216c2228a4d1b9a178405c89cd17ca278c1a18a84817303940168a33132624744ad82d700862a2c3fc87b110ae04044938dcb01720d1c10e4445872e1114122447d872e187c14182450a5214b422282d710b61764391877f136d111635a90f30b2a2d7a1cbc61f050614a42968445140e29141cb89b2888b16cc289851f0a5a14a430f8283123611142e882d715422dfc83c44458fe620ac42888890d2a15945af8723088a189c4d444459d061a542e883ff0c761404752844515be05cc3cd847d0f120ffc16b849f181201125bfcb5f0aca1a52550c8510c3e0274141461f848a1d8c1c783910b2a2a8400a42458d82187a107c6df132e022c043820f11ca0914537c3b71b8d265e6dc86de8e47282c63b89b68de31c8c77387fb07ea33c230fc6f10a3e00b430f8a350e3f153c50d461f8e3e187c28f891b805a35da38fc61d0a26147c296871e902326bc05e8a128e3f1764016871f0e461fec1418795a08a189c692471f85ae0a0a360c7630a8636da30fc76306030c046db461d8a26138e28f8a11005a138a2c7c6e70a5f163c3ad445d88ba00ee5e7861f1a861b0430e8b9f12361a944cb895f007636bc5e2837b0a5e36546208cf5196514be22e8bcf0c3a2e7c01d8daf0a5e19c47c3461f88ba2f3c01d8daf0c3a2a1c5cf461d88ba2f3c01d8daf0c3a37248338d430c3e1d9c6ff81990e3e1e542b48e6c8f2b00ec6d7845d179e419c6a1874106f620445d7471f88ba2f3c30e8dc90c3e1d9c6ff803b1b5e419c6a1828b1bf5187e22e8bcf007636bc8338d4301ee19c436086a31baa187c6fd828b1bfd187e33884cf0a521c7c39f823b847629ba30ec45d179e1b0470c445d8536350c016853d1bba187c360861d1a9e22fc541845d0536350c016853d007636bc5bf8e571cca37fc26787650a3a17145c685951bf60a4c56989271c19187e14d8d43005a14f401d8daf173e153c6e485250536350c7328dff0eca00ec6d784cf0d4617142ca86e9197e1d6230ec29b1a8600b429e8e7f007636bc33a829b1a8600b429e84cf0eca33142ca8f851bb9117614d8d43005a154c29e4253805e39ca01dc03b1a86107c3608e61179e38fc39388bf11962c1c3c0825306fe00bc3a083a484a72dfc7308bcf0076350c45f8b071fa6107c3608e3f2176231c4468ce722fe094c27b8e571c1a014c2a9855d0f422eba129c03b1a86107c3608e61179e38fc5bf90bb178a395c6fd872707fe36cc46088c7117e298470d8bd3111a2c1c5418253036e3a9486a8c2f182231d46868a65015620dc3b7845d078e1e5201dc41f0d8239845e78e3f16fe42ec01d8dfb07fb1c9c1ff88c7117e22345418d5c8077389c6ff8765083e1b047308bcf1c7e2dfc85d8e570b221cbc463888d20ae1d5c01d8d6f06da1b1400a90290c3a187c0b083fd040a3832752c621054a1872749c37f21fd39867308dfb09a63a4a0b4c7610a86) (q (ReplayFast.packedGroup 6 0xfb61f6890e8a3304144bd864b0026071c2d64105820a085c00986550c62351c3728c54820b04144cd8adb13160c1c2ab897e860f195459685190df638ca082c40f13060fd400981c7012a024439588c7117e2d445838a83044a14040fb8c6712da1b144cf83070e95004e02a807300ae01c4029806f03ea42cc08289730f3e266c00987db131d004e0ea864700262e0c70347db8f3e266c08289731f46378a3e5c6471c0e2d444638eac8f3f07d4082897300aa01cc02b807100a601bc859879f00511ea6441898680530d5c014908a8f3f01cc038806f00ae014c3518e030ca61822082c105009e266a082c05500ae01bc038807300a61f2c85387a91d5a232446587b10f0202d40488093020a25ac8f380d112fe153c3cf47cb8f5202d404880930ca21cac46487b1156e0414066896a8f531cac46587811dea422a3cfc37b121d1bd65a587268457262c4cf91770ada048c4c141f583ea266c115898f0d6a378c0e385ad0c9625ec641897f0e56153c465890f0f020dec8f345ad8dea1ca2115c09503ea266c04886470b5a3ab44638b51045618160fb8ea683eb013c0fa86051bce263a302c9730b5a3a9c0fb860506ae2d44406908a8c0b075404a8091044907d610b89230c0a07d414684488e131ad42244605842e248c2d68e670c0a112237acaf91c0d0aa634c87170c4a0aa416645ad8b5a19644cd45ad8c6e02540488c69118e2d445e9822b03ee18dc04880970db2196c31a8e4912f50e2e4a78f6912950d2e2a985510f2505e60bc879f1c4a14a438441799c4a1d9c3d4879f143e05e44b885ac82f31ea40bc8e250cda0e2c4dd879f0dea144c51680e5143e283c18a89e9059e0d2a3d4c1790f3e0d1450f8e250ece093c66689bb13d20b3c78846f58dea05e2384ce2502f21d9c384479f9c4a147c0bc87958ece19cc39b477f90f623442fb8743038e0d0485f442187fe2a0c604434b86ae1082093cb49069a3e3424181270ffe2ddc168885b15d20d2c1f78f7711421a045e54763942e153c51847238ba22892360c963124a299a0dec02d169206f469b8f8d09061a8c0938b7705a21b042a68553122a2b140e382791142378c4598a3c8d8300b40de8b49145e15744888f8d0906049c5bb8ac504f20b440e38d370d46378c45088b3146519e636086bd0cf21ffc5a48f8d0d46117434ec0630ec22d7c36d875906da06246e782470d3a12c42698cce8d831af4360814702f23564381c67315c51af636081470e061af2384c6730deb1bd439f47038d821bc60318e3a8d8319e40a3802d02f2251433082ed1d4e082c04146a794b626ba2cec59d0f3d19e65bb8b490cca3e346368ac4828f051c0decb4914d60b445bb834d15ad051e5a48a6b05a21ffc1ba8e530906049c5d0814716ee2ba43c9889f0d66373c3408d88824f06f44cd8127133e17ae487806307db15344c54127824e25fc04a8093069a0dd41d38807160e134c4c1819707d906f65a48b7700ae014c038807300aa01bc0de90a705a22b1442d85eb1f190fb626a8986837b2d247c686a3024e25fc641897b012201cc038806f00ae014c02a8b77158a2a440e383c307d20f843048de309a60fb431b8dd3130625bc39483ff118e2f4c33c41279692153c4878f8d00e201bc02987ff16ee0d34168837505d2373c5d080bb024e216c3dd87db03791a4e016894e8cf3192c214461f87ba352216ec5d705ba204a30ec01b0965178e3558e228bc3427c369837d111516ae6918a1089c73d6c04583b8898319ac59d417982f2384485c817993a608dc50784c11872294432185ab02f226ec26984e28b5708dc50789d3098230e4528864313d22b8c3328a4b03aa178451683ff0b5622245bb8fe68bc3134c260c76709822cf450f85ad80be1a9a260c237141e274c289852d13761304528864309c513064e98237141e14b44dd80430a2628b450f8659009e27a426080bd0dbe37141e180e51099138e51680e507fe08046048ef310b21c843fd84e28b53136412e8a81131112ce34c869f096611ba2cdc33706d22d3c15b862c8a33146481945418116021c2d486788a330f9c26c81bf0c15138e6038a2c882b166c31643f389be18ac316841507e5038e6088add01c5127e1bf818f1eb911f607283be82370c5c293811b16c911564ad8993123a0dec62041238a1e144c09144498db21a62222c5e51aaa18e44018a5087df0d7473b8ec8848b323c3cb8f471d3d08f626a888283fb071c2f141cf9b8e182c30381bf0df632220b8c6c507f1042e4de81cf13ce07f44f18641040226944b988fd12761cb446088c7117e232c4468b0714e21e0488689d5047a277401689e9105e05c4651810b1fa61f2c8148fc9061e1b1407087a91302278211ec8bf150629c44f3820112e623f41cb89db01ca3cf4493844883fb26940e789e7047a26f4122872b03fa276c1cbc4d3097d0a5e2a689de83fb22fc54180e51e7a30dc63789271b961fbc1fa856513be27a40fe836d052d07f631380e511961e04460889712e623f449d8a8b061e40a47e4872103ee07f4762807914ca27943ee877108aa0a74355868a86a716542974245839e2cbc4f3423d839e279c4de89dd1d022cbc4d280e513ce00b44f481710d8a20bc4b988fd12763f14831830f05b607dc152872b117e2c1c5418b5b1822140453283f50ede) (ReplayFast.packedGroup 6 0x216c66e832d04da1a0a019c0350066258c01b9081129500de0198424806b08a401c8967006e00d445f8a71181d08a60198e40811b198c2078a5c80730c0c4a34033845200cc5418df280671eac16189430452252c11d895b006e00d41f68953006624cc37b893b059e0c343fc8857006a00e4281808d0ada0e2a019c033006a2fe21f6c23b12b608a4031896707da035449d43ed806e347c3fc88571be50b0e1618229129608ec4ad8033006a00e461c895307da259c0168761129e3a5426e893309fa21643d98bf887db08a44a582c30476256c61c8953006a00e42b6877b0a050b0e114894b006600e44a382c312660fb44ab83d1082a254c741885517a610a4324824f126d0fb61618933128e08a411d895b08221d9c2ab895287171a4c4b342c38452252c4a3823b12b60b0c4ab850f006600d405e81010f562a0c74142c3928e08ec4ad8033006a0f4442680bd009e24ea114c23b12b600cc01a80390586255c1c58dfd128608a449983ed126e1924213894707a210a441987b317f237044a944278476256c1c58dd687db08a4499823b12b60e2c01b8033006a0cac330893b1baa0fb44a342298476256c1c58dfd12860b0c4ab8037006600d428d8c5712760b3c2138229126d109e3308ff4845319240ea8228882b155c4a3438b8ec2259c11d895b009e24ec1c5876712a600d42b48b20858716b44a7823b12b6194c28c893b082a259c16187f90fea1ec447184270e6e1d9c0308952882b14642a5823b12b6194c3b086e11baa10522d6c23b12b60ec449d82c30fe619e414184d31105109e01980350a26146c21389528a9708ec4ad850f0476256c3298b450a96253c441893f1cd224cc4a380bd05a200dc01980351e99152e11d895b188a144c4a98653168a152c4a3451984760ec44ad450f876224ea1f6c2cf17250d4e3ac875721e6169211dc23b128e0d4c4b18037006a0c0c4b3837b165e0c3a181c02d060508ee1a9896304760a021c5c4db129d0d4e11d894b0c22134c4a3805f0607153c4a7423b8476259c212876107da253c01a8039084a137428288590ff61ecc11d896700c6254c181835300660e2c49b864312862a1c213cbf912650e2e61982c3127508ee1f6894f006a00e42bb850510ae232472083ed129e08ec2a68952847700e41f6894f006a15dc2828b6711c613dc1c58039006e0fb44a780350aee141442a888d16da257c181835309ee18443628767084e255c31d863d128624dc29484cf049e1cfc11d871c884f1d9c35a8e470e2a13241dc869686070fb44a78353006e00cc01a80390606258c26e850510aa2f4c4468b890c42188c4ab85d90d8a257c35a8607078615344a987670e2a12f42678427128513762bb856702f2018c4a943ed87da10964b1803500723cf21f6c61112890d4e01b80390c6e0d4c4ab8b89111e215c741435386a619944b143538c6e0c0e5de8e8284570b6473542258cb62edc1568b4c83eb004c54184ff01ce2c1c5ad874d047e0c0c70a40979942277a04ac25d04aa04d4095846500d9024e0438b4e80e7182c1db8ab480df1d6c3ab83910dce333a024c0e5061e05d461b4021802600845a3804880ab004c01080330f19004e009898700de266c03989448027004c04a89830126025c0fa898b00aa13720fac013012a260c037899b00c6267c097c0e506f60efa009c96b002625fc037899b00e6017c2a78986802701bc4cd801312de041618c86731bf10256009896f00de266c04a831512e60b3c18c896b06ae07d440587e917d6134c4bf409580de266c009896f012a19cc5a24095a3be0254037876713350256037899b00e6004c4b78b4312fe017c4c3854b1316144c714407380de266c039804f12e501ce0398095130601bc4cd801312de024c1bd8f5d12d2202440380e5028e2c1c4b58977032e31443d4409580de266c082898b012a30e44bf40958a9e0252082c54d012b136c4c34073933e01bc2f5899a80df01cc1f6837b00dd01ce461807281231d947468cc70dce0d4a039c09501260ea46b1836d06f625dc4cf8765198e36da038c127163d01be46191e680af04bc03640558ace15b448740539f5e077c26c401380de01c402a807300a6015c0098dd3020a266c3208ad100de01c402a807300a6015c0098dd3012a0244082899b0c8247520fac35721150416037807100aa01cc02980570026374c082908b23ce0d041a3836d12ee0dec4cf816900c61d843ad87591a3a12e2082c06f00e20154039805300ae004c6e980950122202c403880f0fa62c1c43a81050c6e190c31e897b131e08dc0fa8cad133e08ac0e38201044908ae037807100aa01cc02980570026374c6318c01216507d6115852304ad04163e9806f00e20154039805300ae004c6e9809501224752014c05f1c75004e08280291336004c0e3805500ae01bc038807300a61f2c853402983ea015402b806f00e201cc02981052166380c027802912e5041628c899b0ca60ec44b98105100a30e44b5897f06ae383c405908a820b14644cd8013038e16b41d88973020a1b942d683b112e6194c4bd8217012a0244049822503ee322436f863107ea1094115850f0a3621cc4bf896b0f5e2b52212c3b112e6194c04880970e6e1bec30383570786422c405882d08491b964c5899f0fa2051c4bb823d0a9a261a2d6c7450bd5)))) (q (q (ReplayFast.packedGroup 6 0xcae0bc832b13ba10460918a310206271c488837b10b10cae0bc819914260cac47a831709a626bc1458a20865705e40278a3307620cac51a43b18206271c091900d14610cae0bc804f0332284c2d984d31cde13645108aa315ba246a0ccc5b309ce38ea081c1031c76018c0bc8a13122219cc3b3824f186626bc4ee8171817a20aa081c103020a26ba081c3b1199a27741958a33024628c41d88677140605c407b86731baa156c2ae8a2109e60664210896911a221c43d5837706f22c6c71a805502050cae1d8817101ee0cac33089dd1baa28842798199051605e47178968876310441d889dd02e23b642d989328763134c51089110ec220540bc41718e0628ba091c12302e21d840bc4171922213044e3837b0d4e0ec44ee83fb0b1605c43a546a794661a9c37484c1138e25fc40846e982461d9c71d86e9135d204640889dc90af248c80a481192220dec100858a8dd31d14499841089831304353ca130246155c3b38a2e89833b3c2608e0113b913064d78911102a10462698a2082471a9c5198411135e13040bc86650e721ba44ee8315138e048c51089331de208dc50141238cca048c39b46e9935e244440a882b1442375440846a7882226bc260817915ce1a9c510828b145e147c509804f10ad1a9e5738513145e194c6ea8d3c88231a9c2088a328d4f3bf44e384c102f20dec48882010b16277433288488983018c33284c11442375471d44c18982163c0318a2f0dd21a9a2c7c2830a86163c3ab46e980c6199465685271c751046573851b0821130626086530b3a2d32260ca330aca018c33288f7098216942d186e922160ab466948f780c6263c51a85d9144223dc50183ff1332271c76c8efd13ba13cc1678ee6933328841008643192d264e65a8a12931f1ad44c786db06a5263e5af86b500c61b6c4c748f7945e23dc69e498f8eb22eac34b493b95862a0c49d4113833e03b4089498b94e618224c3c87309f9260e02e882281af0f9c06b442d8ec22aa421684ab0511125e1008a891e4a0db424b817892ff0c5c4bf49319262014408d4939906a13f2086c3e7127219ac06b84f511aa0432373c08b0dce2b024c0cb990c1925fe068906f09b12396045808711c925ee49a89b2894b12944ed49779362288c0728b0c92e7034418985250096416408b496f81a20c4c5ed44d1a06a34cc5e484d092d7170426c460f87d2183a4b3c54d005a27724b2c54d1465258e5008643144d0436086804c80c301846268f248b83082c2e0416b80ce05ac1428ab692bf2dbc26c495b819e057a4abc52509e9183e35f860e92a712044a7c1510edd252e1368812928f1ab435584fc9287290451590b70ace00b451b4941802a2df415981c4927f22fc54188c7111a24ee25d8500926f15344d84935851628ea499cd57145d246e5198bef1405243e0b68a228cdf19bc5134907884e2802476cd0714311c8e3918a26919f2b0c538890291871e4c3fa87d2917b1b9427e488f99ee0efa42bc37b01ca2bbc1df89dc8c2b24244d5881513b114162af83ed8cc613f21a5c3ed148908ae2e8820107fe4104444888f10fa215c57d8c09135e0dec2f0810e82ff08ac0bf8577122220ac4ee422b921a20ac4ed417f86f608ac3a68b2111c623844ee89e311fa05fc4f0887f0fea2d9c5a48b1b0a0a004c3e4830f0c2a40ac2fc422b81ca1c943bc837b0e9a238c624882b13ba278c0bf89a51f4e093c11b90c8806700cc11541f5806607d2009c01306951b0600986c09143004c450489f8066004c64d447f802611fa2f1c0130bc5222e01980131ead09160198013048921ce00980331bd5219600980331b79216600980331881162e01980130b15197e00980330cbd04f601980130279043e009810e90ab00cc0098de08793004c01983c88f0b004c0198784909b00cc0098a68829b00cc009814c8883004c0198440906700cc0098964905b00cc0098f00905700cc0098c46903700cc0098940832b00cc0098194802300cc0098010902b004c0198a94901f004c83d43558066004c1aa480d8066004c7ec47fb8026233a3fcc033002643b2004c03300111f6e009803312691f4e0198013120d1f460198013159d1f2e0198d708f67004c0198e8a8f5f00cc0098c788f5300cc00991ee832300cc0c847a1802600cc3d0479f8066004c8f6479b802600cc8ed4799802600cc5f447978066004c6ce4793802600cc72a479180663c523c7c03300263d1a3c6c033002635d23c5c0331efd1dee01980131e09089e0098033044d1dde009803311d91dd60098eea8ee7004c75d4771802600cc6d0476f802621923b5c033002636023a7c03300261e6239fc0330edd1bde01987728dcb00cc3b546938066004c53246838066004c3cd4663802600cc3cb45eb8066004c3bb45ad8066004c3c840798066004c03c454b80261dd228cc0130f250176009805c8a1f004c3c7450380261dc227ec0130f1513760098a92894b0a2c4d244298d8a1d3a213c28b135110963328b99117910563218b7887db278c22a89cc87172e9c6e889ca865b292452785d105870b0c5274303802600cc1ff813d0e590b0e4fd8f0713a109b616b89fa8477459c52842298cea110a01cca5713f6293c52485d11d5d00de35084b1091100d600980330ffe0b5c5368c19070a36b4795838d094a360403c80a90fba) (q (ReplayFast.packedGroup 6 0x9c011817e895b2b7468644ab89320c8a24bc35711ae238c3a182b90aa6251a20cc37b11850c8e03181790052242450c83230832466c224c37b0b151066336806302f20b84014824f161e1854508432380c605e40148c1e8573323c754866283471bdc41c40d5825a0c8a051c0a3061500fe35a8496805300fc273802901aa068a117c699203a1c6a107c3d10c9234fa01fc2b909ce00a401f8767041e3d54289854f0206017c32c8d9b0db232ac18d8ab109c241c2107c02909ce20140d1c05f089100fe107802900c605e401f852d034627843b388051e26278c5cb807d1379068e014803f0a5a083c22e82b909ce018c0bc8767100a3c4c02f90bb1652068c3b182cf198100fe10784e70052153c081805f007e0c6c32c8f02841f112401482b909ce017c1178653161e194c107422f8052139c441828300be194c15c806302f21d9c4028b0f1b3608bc362841914d908be329908d1b4e08bc039441991c623843fa86bd13b6189c4d242b9846e00a210ac1d51591084e109821508320ae46af449789be097445d86990572085221bc44f1f350fee3b083d7998e35bc2d2852e820f260c1eb40298aae139c01483fb13bd00a608386710052145c656817906f62454170882b059e162c54c8cf50a164142014c4e70052139c71d84e7012e00b44418179009e0a0c24b89de820f139c12b8179095610dc08344ab886e277c27380970892220c14184978d7a35fa224c54f020510de27383fb809e00a209ac13506710d26647823f0d250cbe0cd85ad0f850436291810c86330ac42de423d810e0e442564097812e027c3b08d6c817702ec05f88bc812f00b40bc823d05060c643398945009e025c33c87f311c2347c53681f70d8a3a9c84682ec863308f4141802d014a013c4a2426f8d720cba04fc565013e13045af8d6d04de08f4141426f813e13042b28b5f1ada09bc36c894484df159404f84c116be05e41ba8d6d092e1c9416b826f0996333404b867906321fcc40488e100be42f46d68cd1071a2d844ba8779040a1a0c4bb882b0f4e12ac4c6834884df159404f84c116be0d1c0bc8497063242f4489910d057e1fcc137871686330c84753862503ee382c6dd84490fe609be3518c86813f159404f8d6d00de0a0c13784cb162214c415dc5d91e0d027e13784cb092e00b40bc837b0576025c39b804f217a23c44718c4900be328c2918643013d0aee016817906f609bc265849705c20fec15d88f1217a1ce474a831a857700b415d426f863200b40bc858f05060dd4666867b092e19dc1378e1315ce25c477e856d0a661d2c3628da5086e2ac233bc319005a05e42c7828306ea333433d84970cee25d439c856d0e9623c436282ed217a3a8c6d28da31561163e11e83188adb0dec47187f512ee12ac6508abb13590c662b28d6d063201bc14143198206333424b83210e720c642a68a2313be05b433c87f28acf3bfc7e54531947a12ac51344cb939212ac4e244c1947e28a4255c56d0ace05e40168102892f125c6b686591289125e24b802d0a9a040a24bc565092e01bc11e8d6c892f159424b8d6d0cb2036a24bc2830cb228f424b8a3d0aca17645af8a3e892f288c3388673140a14c44e444218d961dd2208c8c1117e257453887ae881b28146408a3c876319d4265844c865719d469842e58a321f8a115c40d05c908861ab82ef1d9202d42fc83c309e908661158a39020628dc39588cb0f0222fc5388b0706fe00bc3a6874b07520e943a081730d8a0c3c18581f70442080410c8721146630c46338a308457040c51b872b0ac216cc51c88cb0f02244411585830f4221bc1be8fc90abe0172115c103146e1cac3c18a38833321cc1d4415586b223bc69641238cb61b8411282888207066408189c7024628c411589dd02aa14f44d041558206271c11589dd024628c40ea81550ec206640318a2f0db62d7c1958283198e2d642558289059e3f9c32c87e5146629c424b432b92a226843f28e430d461ff434e422b87620a0c19586711406048c518804f146617440aa876100c628bc08189c70456097c4d783ff18ae28821d8c32b0ce2280c0918a31009e28cc2e881550ec2040c4e38321198e163c2b285a513310cae0918a31009e28cc2e881550ec2018c5178103138e1c944248737135e08ac141858f02d215944cc8557132508ae5eb898c8333048c0818155138e28c43248a0320ce1bc20aac155050605e408189c7024628c44888cfb033227740ea82d10cbd06660cc8a2f0ece10f41958a1309a608aa195c199145e03543b3843d020608dc0aa812309ce345a0aac15513ba10440bc41558762048c0818155062e0cac078822a865705540cc8a2f062e0d8c7cb8767045613342898ec6845728840bc8199145e040c4e381231462035411b832b146608ac5014155833228bc0aa851f167d05560918103033228bc0aa8949168231f20aac1230206055417a8eab033228bc1f6c7670879055617c82f723ae0cf40498e7b02aa005c00c80c687630fb44ee8a35033228bc0bc83b101aa28ca1f6c1230a7a28d40cc8a2f0206271c518832b14c64472195c103138e048c51886490c7a280c56d8a32833316cc081832b050602940cc8a130b66040c1f689af062e24c21f6c179024628c40278a3306560a0c08189c71222439c80985e10ae215cc2ad855d07d9) (ReplayFast.packedGroup 6 0x29c446087ff1692244451c8561055a280c12a84bd008a288430a855f13e20d1c1b782d71f7a394c193816509fa02a43da40458eca040c51b80670e5603ac4888045164a28ca022c8bf1506231c4468bd311820ffc63a863f027a06dc60484230856039c1e280450e7e1e1a12aca390eca040c51b872b11961e040758254855b28e43b28103146e1cac465878101d6133c12ac2ad068e0dbc79083a480cf040c51b872b00ce28e415685b312220d1c1b7825487333e5c1f4895e86d3079c26c429b8c7e0f62042c84d0c41019e1bd891100ce0f9c46088c7117e2da4814887d17a62c1c53887930e962ebc4ee86c5010a0a6a188cfd509b102161ac83411426021450185b312221d044a7847f08ea120403680d309a60bf451081c7062217f42118a3107ea0ffc27c8a33061e19445dc4311820628dc322866b146207b44e3429b86f616cc48882559182232c12a8b490f0209ec3a1406785360d1c03389f08537099c0818a3706f616cc488872b04ab23048148b491eb21dba033c103146e1d140428a0314260d041ab89dd00ce28c4322829b0d7209541b4869880cf019c5cc81ef1746316a042ca13010a28cc1cc8a3906f60f9c45f88cb160e1e04600874b146a1b1407584cf0a3a13642e3818d074a0d1c4f883111a990e660758df48537040c51b8a310b661ca4460887d16922c6c0818a371462244451a829b1836254c69f40858cb60e6450980eb096602146fa8a388967284c0678a3102460e5425986a30ada11721ccc103146e284c0678a3109a6288430885b312220e644e3866b1d5a230446388bf1196133c5a48b51160e29c43c0812314720dec608874b163640a45b086c509661a8c35786a50e32152c3cc82bf0f86381473c83a9033603ec41944b3820628dc4e38ead16d2244451c889f13ba23045a48b1b10fa284c33585b30e86253c1a084812302316a091c4cf0eca048a1ccc4cf010a28e43b286e1198a1d72042c4d3144224441bd83e7117e2da45838a71113e1d2c4ee86c500a613cc18781f71cb202121c7c103146e28844888561036503ae0758a390aca040c46e8a36856f1904396425f826e1caa075c103146e165412f80eb0e5604dc156c09113e104de4658781117e29c446087ff06de0b5c1a38cd11ac60c940fb813684bf0e641b68103146e12cc3a9838f13e20b5c12f8a03099e37b411289c714ea28ca12fc103146e03ac1cc84b30ea61644510825f14620e3c4f882ad05260db42b28911083e191439688c1117e21f45388a831f7a1ee407480e7056e18a44e3865d123518a60818a3713e222fc5388fbd01ce03a43138cd10b6624440fc86e50f7a0d1c814819b1e350ade3dc87170d4616f437b8f5f0d05097e0818a37071e27c415b82ad18ce34045198a350bb219cc50183ff04be271c33486288ce7133c333871c8967040c51b8a390aca0db45ae4399831216541cc40eb896603aa336c3570b160b3c89a44b3820628dc362876c88c3472c25940eb81d628e206ecdad1e7e037426e429f82ea0a8c3d04095853e177a02bc25b04aa025400a8461207a015a2efc6870d12177c23c849d12721162335c103146e192c3208647140628cc0678a308c4b1abc281461d8ba22b84432461594721d941eb45bd92f20b64184450586420f9c4f8812711810f9e0818d86861b0f2c2f6803310250c1e528802d1465086e275916f018106ce39588bf16b61412080c2cf0e5622fc5388b071e5623045bb8b4910b60fbc2b0830d061604044d6855f1e7a1dcc57941018e5623243d888c116ee0b3c05e8ac90202086c0d941f191ae23443fa8b0703231d34198412b8fb2319a067c0cf11aa0f9c66b86550c1616f40f890330d8a34ec49184d309b2071c5c886a3083e1b645cc830712da16ec27a851d0a4a39bc052819102560cf419f834106da234c496419193f627f44ea89f913de269c4f989010321033e46a83e719ae195430585bd03e240cc5c884ef07ce2e6437e80cf157916f61f384d903ce182a2c7c6d90e3115b636c869904ba1362298c6a30d7634b40698ef48557153426a810281af0134335852309a6035a083c6511bc61b841554001800a000408343ab875615442a789090a050eae4888a130abe140a0b2c8cb0f0222fc538837902ca0e920b3c3a302ce0eaa0d9c5610abe2ddc58a84eb05d60ba462181b306ba3094287429985320eaa28bc8cb0f0222fc583879f09fa140c3a588730f7e1eda11cc641040208e4394450d86b6465a0aec50302b911561bd83c995ea3e045d740c38186115452740c3842e3e2c2988a4509063ab44658781117e2a0c4608b7710fa075448e83570d620b9c76482ef05a60b542fc80b5029e20b41e183c90a1e286427a87a50dee030c1e383af1412145c2868a3d144e34d449784fb05821d3a22aca4502fe28f42a68103005a1154528453396ee35e2298c9a11489145e28e8517148a075439488c110fa2ddc11045178cce145c5c8452f899628ca28bc3e71732145c06789568a2f1384285c4cb09aa28ca270c66707ce147426788d51579132e2a68a3c83231cac46088c91a5a349c7d9887506ba1b3c366855b032109c631c827b04e216ba260c05f135622a47e844ab84ba33ac1a5c8870c3905fe191851f00c605e417084ab02fe1e541a5417f8646134c19184d50956018c0bc82e10832))) (q (ReplayFast.packedGroup 6 0x44f4218410f8016005c014834e81e301fc35a80170052002c387834e80ff005c014800b00fe03c41918767199a2762078c01700c605e4014800b00fe0dec484866101e22764302858a81e3005c014800b00c605e41bd8883008a0c547c78507017314b44478a1080ff005c014800b110602e450c86d90ece1964418862b00fe18b205cc0170052002c4e18a171212018c0bc8883008a18448cd863d0ece0c8c4ec837b0bc210f40878a1101e2144c05c83631d3901fe18c903f0d4100de12d8de5113a226200bc4e5001700dc26c84d5071e05dc269809709aa002c01b84d9160633ac0ab811d025a060436280170eb605e43a488e1102e346c21b853e802f00dc26c8ceb1606055c68d803709b233ac1b0817709a6025c26a800b1606055c00b8089023a135c7cd8399089e14fc42e8b6705e6148c29384ef0e661cc420b85b905f601fc318869518190bce01b84d9160613547cd8ceb02ae005c04483b9030213d4179834a82ef00dc26c8b0309aa33ac0ab801702ee04b428f85c7071e3e5c24684851f350e3e5818ceb02ae0e3a1a5c7010e79060601b8d5f09b100de1a5833509aa135c0c083ab091200dc5af90c2869713541e284d904ba26241a584d913121a8c1a084d304ba006c26a836d07ce103487886ef006e2d7a206c0970fce05e21f3c4d909aa097400d80632186125424443c589aa011426b836d09b2134c4c48f9706c616a4362907d075602240bd839102f21d2c4718c491a363e6c1cc8487090a0f142a6804f083a1034291867108850f1628f85c687572b643e0438f916a12aa1b8ca3f147a288c2ec918486d73e5c34d43518a9a1d0c1ab89de869f05fc4ec430b895a065a156c023004a0bba14cc28313f50a460bc8a5684e3115c22888bc84b30b2c14840579abe337c35a83990d2e015c19c40a3a2621a5a01ac0a70145000e5b082d7006a000c3b54255868e0f2211ec5ed17810866287882d0f4a086a022c00b0089068e068910e8017002c26c414583461162081c6190a01026616a86f6808b011471d40958d5a0d3c696400b801628d40d58045145e040c51b891105021cac46088bf16922a0c2ae855b012a13fc27d80990e8629ac1ac84fd0a1e1f1c10c81451461086643e89110ba6216c05586e5075e34fc2fd866b03b105160818a370e5623045a4809914d627743a183411faa079c27880d3130102664888103146e011451781ab001628d414084d3012a1cac45f8a8300361a8c29e8c83123619444c540958e5623045a4856b0ade026439588cb0f02230444b855d0ab616d40aa84fd0fae198c0a28741012a0ea44398ab90bbd02561538094828b0a647c040998aba0d1c7e58f810ab61ab41b885030e9d002e0818a370e56040c51b80991466002c51886390ba2086453082d713e1002e0a2800b04aa08f44f8425584ba2f7c878423d917e29c44608103146e002c1b680991466049c16b89dd14ea0c2c0f389c709a63ebc2794219820628dc04c8a330c72232c3c088c116920514005836d03560114517891104ba43c43778699205209c435187430b5e29ac2ad8341038e203c65e89dc828b002c1b68099146601145178103146e244451c814504ba0f9c46088c7117e2d244468b070e962a8c5b086c50ae6353434c81410d461ad43a18a310c72219413b85ae828b0e54005c00b0926040c51b81451462026451986390e5222fc58388c1169201145178911147247647df82811cde2e1455187b313e1051604c8a33020628dc0a289f10a0a27740f385310e5622fc5d18a71221a271a0a2c1450db6357a0a2c01b028a27c46758b0302ae1aec230806b07320daa0a2ca39020628dc58f8103146e0264519812713ba086439488bf14e21ad45d18145138d086604c8a33020628dc31b866b0c7230d44e386ed146104b66758b030306055c00b400b8016011436d812c8017357c00584b10d2e1a8c4f881031e6628da005c045001604b626985a68017357c4f8801b006e096404c8a3300160b5c0b081c10aca1694510812d0d2e0ee404c8a33020628dc39588c10c1a35ec518412d93e20b5c04c8a33035601145178103146e2444351872b1a5a314c45f8351069e29c4541855b06a9026600d82550dd604b48498d99006e070c12c8ec50c5a169410c8098825b0954375801b047a0db412a86eb1952134c0968219156641b404c862c84330954375801b095e122420b83b9038618b410c843909e904b612a86eb020628dc762862b03ee18dc39788bf14e235ac09689f084ab01140818a37147209541b6872b117e2c1c74c42559472040c12a89f1146e1cac45f8103146e01145178b07178e0a0212ac6d91abd094e7958798847b00dc0c481c3086629f210cc12d13e202d40228a2f020628dc28289dd01a226bc3f88280825b1bac00d8d5f1566097487880370d322e04383812c81ff060c11e40e1831e038407f40eba3822152054c45d1f95019e26785110b890116022837b020628dc033872b11961e0445f8a71160e23045a484e70b6624442b0874b175e2d84054835901d613dc608855f071e145c0dbc2a5123d03ae0818a3700ce139c39588c1169222fc58388cb0f0201141bd856101520d645b08baf0e8a16cc48882190abe13f428188670fc2160c03a825281530e943a183a304f60eac3c54045820628dc033872b117e) (q (ReplayFast.packedGroup 6 0x30e40bf837513c61d9c5b889d709aa134c02289db013f0ffc185406f89060652030c1270fe500fe016806e802f0704758400b807e002c44180451c7602e43ca400b807e018400b800b013e05e401491b4813f00fc03184e480df1534022403f80c200fc00b800b0e4a027c051806f236e035c148406f814600fc392806f140203fc833829080df028c01f8105013e025c00580610bca11740378017197618ec079817906f603c4319877e8147027c00580610bca117403780171976028c082810f0c760ffc097817906f639344258a3e825f00b40228ed906a224ec468410f8146041401f809f012e002c03085e508ba005c39280ff052200b402290671db20d44684869481ff041401f809f012e002c03085e508ba0dec09787e7154e0d5c2df40a3813e002c03085e500de028c07f811d1ca103fe016804520ce153450240a3813e002c030806f002e18ec1ff80a3005a011407f810f10a2222449590511711043e31d85e508ba32ec43e854d116630541e789c905b60f1c2a9877681ff153451f40a380de0ffc030863b083e027c00580171976179401f81791ca20dec5d98e4d11c6312460b409f80de01842f2803f002e002c031851f02fe1d9c3ca823702f22114594837b236e0ffc72689e5139e22040a1406f807e005c513806f00c6147c0bf876702f2278c1bd8881136a03941df812c80df005c2854061802e1c940308291005a018c297872500c20a44031802d008a01bc03fc54d147501be01f872500c20a440318761013e028c833802d008a005c0058fdd0a4e03cc34a885100de38046a2854d11660b3c4ef406f9fba149c3b086650e72150c01f806300de419c005842d063612e43aa807f01fe347455281e7021b0d8c6a940f3807e018c06bc02d1819028e3928061052200b4378406186f6043c47188e70fd21fd45b38c490f02018407980a301ae0b3c57487d30cd9035e005845d0d460dec01f801713c6276c24c89df094a3b3c64189bd21922a22051c37b021e238c3fa8b6700c203cc005845d002e25fc0518aa701ad028e005806108ba0dec08788e30fea2d9c079897f1c0200fc24c812f09aa0dec08788e31892005c3fa8b6700c203cc005845d0932408c02289651892005c24c800b204625fc5b38745007e028c4958c03021904be4838a04814731245b386430146408a079c00b08ba00a41bd8745007e005c4418909143216ac3e989d922f2002c00b90d9110600fc71080f280c30dec08788e11692238c6248029002e00fc0058061025e054c4418a131212286c50c8a1121be1d0c7d38cef0e26154c1ac82db04e1054e005837b021e23845a48a6b00c2238c624803f002e054c39a89e1154e43520a9c49906f6043c4708b4914d604bc03088e31892043462487f506f600fc00b89e313be240c2528ecf1379043600b803f001625fc70080d7234e0dc41458427021a31844da412f80521d1400b800b21b22b1c24c88df023b1534096410f80521d1400b803f00161d2c8838baf158e126404b410d948e25fc4db406191c22d24014837b0e8a005c01f800b0e8605441ac80611106436450989091436284486f87130aa2115c7d380f58066143a030c8e116921d0c1ac8151068229ac44b88e318920dec01f80f51df6018428f8523012e043417c807f12f62892086c03f002e0c540868963138904365b3869480c318dc030873681eb1d1400b803f00160c845cb89e313ca27844ed88fd0bb20824086871313ae11e41ff84fd011f207c5b640619df6018426c8fd500ff034c2124061807e28944d98767126900fe269800b007e00a400b83fb02f2410c26980170052139428983231672276201fc8f300c2023c01f406180fe134c00b87251c0200a450c89d906460d5c2608060811f134c441904f1c7501fe26984e50a360ca2030c169052100fe01484d3002e28648cd89c313fe005c0148a190c86002c50d888302d205e445484ec802f0184027803f0d4601fc00b8653019e41a41f084d313161b7c472821080ff00fc005845c807f00fc26a8016807f005c2698017011e194c030804f023a073c1f08045007e033c028810f0dbe23940fb8319042231544c58ab70df6369c20b8089218603d403f8c6502a6056c19d407f812e01fc1a8408f802e023c096c4d50089047674a8e1e811f14e40878d37009e15344ef8061011e2722087cc39002d028e4d18c6f13890186027806109a6005a030c00b021e0bb400b866100c21cdc28f80a2821f005c628866100c21cdc28f8097007e05e407885bf007e05e404b8017059e32443fa8b671e4a07dc32b83f509aa343402240f193b63f5c4d64061802e30e400b84d500c2028e00b8c510016011422e8351014607dc4688b07012e1984392862d0d8a1d2401f82908147002c022845d06a2025c01f807f91ae1fd40bc81f11e4a0b3c4174061808a005c62886610ec205e403f81f700c2288c09789b080c31294167806080ff033c26b8da8802f00a400b803f8cb21b8458887610a862d642cf8289163a1c7425a82310c5d005e4418e3b02f20dec0058883008a02e402786590652276422e8357161e16ac3f3400b8016005c03f80a3007d02e6031817906f600a428980b881471b6435a87671c8e2dc4051403f80fe005c03181790052002c4418a1901e2466c087803f0b560dec5d788e30fea) (ReplayFast.packedGroup 6 0x54a01bc09f0db600b40ab8bc31bca017c5479077026a00da02fc09f0db6055c5e18de50196017c06a8e91026b19741088ec480bf002c04f81571bca1b6c5e180cb016200b47f6896d0cb6351c157840b16160ee481f81350ebe21a4443848500be214c0be8233046213641d88535018e33fa06ac0d50c55055e04f80cb0db61a6401681571c160ac40e1806b207e3df46554159805a01142a689f3037a277a0abc09f019602c44b68ec5077a12bc20b8153805a35f20a3c00b1acd050e01681370089027e04f86a3016200b4022813701ff002c07f413797da04be7e580d78a9a27ca04fc6b71a361a8c05880970db600b4022809f01ae2a3c1eb8707006e04ba06bc09f0162346c35b86a3012e00b402280d7025f1cac460887d16920d442a68e3b1a6e034c51e85d10c7233e42fb410589f6316206bc6db005a02c42a08105113a2acc06b41058db61974383875716b21d640c484b1156622c204fc00b0162027a07fc54d148100de01b8bd1002903c631c82cf14c1036e75286d6816303c400586db012e1d940588091169a03fc3ae89fb14920dbc2e880db1bde0b0a078c6db012e1d9442f80b101222d3407f867b0eca1d74149802d008a1d1408288c1118e04dc43e888d120227d42e8863901e2133c6f689bf0402313c7278cd909461b5c00988aa820b353c39682c90c6e339461640ff80161d943ae8a4f04be27da058c091001602c436d876510be438c07f8a2713ee0b5c5278097148a24741b68347020a00540b0872b1a5a230445f90290d621abc5388a8310b6046e2ea85d706a9041605886db0eca438c07f89f7068e002c0588a4f0cfa43ca07fc02d195206242ca8b7d05663b1444c83bd091102c6005836d0db61d9442f80970c22256458580db099e02c41368a2b13f629242e8885b05861fcc31380f3137102c636d80970eca0db44ac8b0b01b6133c05886370c721c5438e89f5003f1a8c15f801e81630db44ac8b0b020a1b6c3b2885f012e036c01680450a9e03fc4f6851d0161043e7c28ded0b29041636d80970eca0db44ac8b0b01b6217c016804501fe02c428e872d117e29c405cc54f208902c600584cf06da1d942e785c51d8e05f483a85650b2a05646f68cbf063e1a8c0588c2b118202e443e8fc705fd03fe26787650a56173c2e281a10b2a346c65f40f98cea3412079c675009614ac76e40db90be19ec005802d008a036c07b85b301e624941368a2b141a27ec524863b068e1744572804f10b6204c40c8205040603a4073880910f620041e78325064e047c07c87bd09fa066c13483a081f31f5c3728e9b11d503ce61680f1185a184439087230ba2246439388bf08222a0c56940f181e20ff44f5809d813a2f62078c55914c1036e00580db01e2307452440f18016036c5248919016227d4512872d0aea0b5c20840db8016174406d88bf185609b45158fa91371036e5388a831026062c2ac82d7060a31d44f540b9917e29c446090051af611ea04bc0b90eca1b6c35a80972132132434b802d099a3f7a06bc4d91c7502e636d86b501722f0c26c825681731b6c35a8697012e00b405c86670c12138c73340b98db61ad434b8097204232bc33486370db61ad434b80d70172029402dc02d00b6011206bc6b50db6035c5e184de81af1b6c06b875f1a021ad434b80971eb61824306866709a644c206bc6b50db60d4c0528697012e00b402285a50b46096c09f82b10772319c06b86671ccd035e81087190c6e19a402dc727117e29c42a6805a8173369432880d4814b002c04fc02d1acd025e35a8a7e80df11741a840638016294c44a8a4880bf090c38c404f85ae3ba2014c00b186e28aa005c0b900160a0c0278063014a018c0bc802900160a0c027806f00be276409388e10a9a306402284db012d017e02f8c5102f2134c027806f00c6002c1418097013e129205cc03f00dd028e0168044809f013c02fc05f055601be031806f0052134c50a409f9832049c470406f80c601bc07b800b012e317a037c063136200a450a809f00de28f453b8029142a149c00582830cb2387204fc063136200a40828a1480df018c308800b00de1fcc02d406f80c626c40148a150a4e002c141812713be0c5c08d873d0ce2014202fc02900c6285402f8e4280c700a4031817900160a0c051837500de02e44ec804f0052018c0bc805f143201143ca85130a52284404f89fe8173002c141806302f2051c40487f300de00a40518909049e26ac6d6882b01f22fea037c029014601bc4ec817f017220144d540b98052028c0058283138601bc4ec806302f2051c404823713fe0dd41a383a305820e94470885105a205fc484849f1b8228445b0865f10361a0c0e480b701f23ad437b406f814600a44e1806f07da26ac289800b05060d1c031817906ea2424027832900be286450b80450c0601f410090130fea1b44421880b11c61abc647819480df028c01489c3014600a4031800b050605e41f682d714220d1c1ba8909208a26ac3f987f516921ffc40588e31f96394c5b08c1100dd028e005828300c605e428f8c3909321d9c38187370e762dc431b80a3062e1df426980b90fe61fd443e8b491016238c60c8b610aca036c0228917199615dc2be86170ba227144868a01135a0f3c1a381948173002c14182d71ede36b46f891048147002c141806302f2))))) (q (q (q (ReplayFast.packedGroup 6 0x28c10183bb0212352c19c90c316c6105a084c3350266011409c81e71faa233467e825121f60bdc614810900da131419685c68407028c0de829102f20cdc049833d2186250402283ad0066446404f865118e20edc72241eb84fa0b1c5a741db821a05262a78134823f2004471811e82430484058829906de043409a817700761794093880911c2052409387f30d5a17941a1836f02f23bb40fb8295013e07042ec8203194e0e3c3f280bf08363f9a0a4c17905221e4c47887e90cd904860a4803a823f0c9c1928121023e19fc12484fd0ea215ec3314149853205dc35181db1bc605245d1817e83b7079c08681350a9e020a0a4c2bb013d0436351803b029204340d6c3691bc504360a4803b0d4606b41028369174606241b0810c835b05dc0a486a307f600ec208815b035a0a641a38ba306de027c0bf81c10c8608043f98a970ffe44ca0d6c09f02b62e8c0bf86430402024404f8177052206f40058a96829305dc35183fb00761aac35685e502f202c40ca82cf02920a443b2809105320d941b781270fe606b47f381c71bc6027c0e08cd102fe080c33481eb03b6183c03687c9028214620d6c2990fca1ff419286810461052616786ad0bca05e4351837b089220ac32f8793038e06b43fa8de3013e361454481490837076c3e387fa882f32dc127441180760efc1fd421185f20bf40f6818080ab07743288de3052a1b8430381e70422369402a82350e3210bc6e142c5802a16ec7a582c4881b07dc22443fd8cd233221fdc3d9006d0fb61198daa87cf080460343e187c2181a1ecc11d02f90f162ab813487630be417b8e7b002d0b16022833e852f0b3c0584017867a352c00b418596c21a4a02ac6f300a903563b2875c80ab369425481dd0ca229e4373401f80aa259c4ef80b10122275400f8bcd03ee21b200fc96713be0154370801f003602c44de812313ae192c14b865114de369200fc05512ce277c04889d50eca1b8406a865b099e1c5400f871c81ab259c4ef876500aa1b8405889d701aa26f432582970ca2369442f8184852f259c4ef809113aa00b405882658e5e23045a480a881ab275c02a896713be02444ea802d016203544f0845d1f96191463940d58eca1b845c78e8480ab00b402a89e101460a5c06a425984e214fa06ac9e50162278c31c90f90de901564f180b111fa028c2f2802d13ca0ec44ea80d50b6643e41dc89d9077e275c31f87291182231c45f88cb0aa2154c5a48bd3111a29c43c08fcb0d5a1fec28188210fc220fc13289a5056a130c1ec800d0086096402a400d8bb2003484e42b58bb21b2457e42658fc21efc2d980f7221a26140cd807504b30b140b341eb8cd20b2c0f2871704ca07ac12c4265856a09921dfc4e105870b0c5cc8c8281ab035405843bd8c7e0ff21dcc54f01450ec6051829781220a5a1d5c3590a050e8614c81f115c904ae5be812a871f0b447f143718342171a1aac72112750d4e3908c42827b0ffc09e43518a7216c200cc53900310d3e29c846e827714e4239404582760112098c131008904ce0998044827304e4022434b8a8e011219dc58d00890cb62c480448657161c022432988d60112191c45f00890c7e2368044863b119c02240838106011218dc4db0089046e390811a862f2b0c25d4185830a106a18ac64b1bd10c1631c85ae8177008c05d42ff804a1e1217dc02710590bce012880e8013009c00442eda1d60a42164c4d312d508ae32d822a8587149432742b38caa2672158c6e31fd90abe32a84468557148460242958dc2319a144cb2702f10a0e222829084db00b44014269977e05e212fcd550521096e1db8596849f152402242438aae27620dac1b5052908de0b487148017002c71b42338016250a118c00b1295089e005916c840b002c13641fb80161b0201cc00b007107c60058e62839f002c3f5403d801600f20e4c00b0dfd070600585fe837b002c7f24195801646ea0c4c00b18b50606005831e82ff002c4e8417d801629020bcc00b124905de0058a5282db002c18e416980161da20adc00b141905660058a2a828f002c29b413580162872058c00b13cd028600589b8813f002c52740978016292202fc1df22c900de0059156805b00b40588e3b006e02c404b802d008a02841d680a50a9a154c2a88d37122a28f431c85d118562984460887d00be272472780f480bf1b6c04b80b1013e00dc02f80a1014a297c34b802d077a34dc022854d147a30ac45f8a830c7230342348135065626c461b802d181a01142a68a710aca05b4585875e826b00b451e8c0d0ba228141ff893a8143002c01680b11ace04d40168045012e02c401b805f0996027c36d872b1182231c45f888d150630345698297005a01145a487450cf615342a985511a6e056475f89150c72174475e8bc30a1e13f405086f71146036a09ac097016200dc02f809f0db604d4029802d008a02c404b805f006e132c0a38c0d0a9a34dc48a89b10c7217446158a61118e22fc4468a7115062b7c49380e505b624fc16c815788021dd426e8377061d04d6005802d1ace00b402284cb0e8a19ec7c587271182231c45f887d16a222345418b9b181a2b4c2a685530aa234dc4e485d11c9e2984009850f1156036c09a82df01422f0c4f940db8802036c54e41358dee089c0fd80750dad03560ac8b1e8197002c196405f8162) (q (ReplayFast.packedGroup 6 0xf4c3cf41d78d620d740eb88b6817b30bc61388f105461dd2000c001142e02ec50c88ed01e22762000c3b9017602f4182891914960004738842c81f304cc68d824a8003085405d80bd060a292c2368f8b0c6e133c20f8a45000214ac025845b01f21cac22684af1aca102446083f11692049c2a78475049e123c12589f4800326cc39585611182157c58a8b4916ee2ff471685db0bba0002236c919085b11cc393400187de0002182c0bd01760c1431c8a5107a3247423d4305817602f418280bb0e5223045b4887d1736227a182ca510ba230ac168c8c11d7a1c9c4608b491d7e158453082d505f6126c58040bd93c227a405d842d13c6085447e89db0e4e386c46088c7117e2d244468b07150615844ca88650d62166418240bb817a04d41dc80bd026a0a44058809702f20b3c0de881b0f261f6c32f8ec10baa075c2af80ba82370a440bc81bd10b102f605e811b003e00b404883cd07a227fc50b842b13da19141688a6087a30ee408d43cd8eca14ac2678225043716542e2411b8236287c4ec890908f5076e484889e8237085408d81db149628942af8e2d01d21cac46088bf16922ddc5838a7116b615841f78f29214d076e08d82890e56230445f8b4914e22a0c75f856108f628b42af81da83eb1cac45f8a83160e26540d941db879a11b208dc9e1090a02f439588c1117e153c18d8a8314e22c1c47e80f713d2153c5a4887d13b615844ca855f0436085c0fa856503b6275c32283d102361ac40e18742843726f4323855f13d22c1c54189db132a158453888fd01ee153c43e81f50aca076c4eb83d102361ac40e985fc82372c54287811b0f4a317410d41db93d21b6433d86110a56133c1b8882f1a36076c3a58799200a3452242c485090f11740154485890a27a21f9cb130cb61f641f944858e5608544ed89e513c223f446088bf16922c1c23fca8316b6265458d8854817b02f4016801f0772072221fc64513fd02f605e8171852205e409a80b102e2028205ec43f017a242450f847b8e5611ce5b4889e88d3157c27e40bd842a02f221fc0bd042a27621a9cc8d09bd08562a7831a8203440469640bd817a02c409a80a105222bbc0ac40bd88d210fc23480bd1232040452540bd88d20d4c05e89bb04da08544e940bd88d20a2439588c1117e2d245bb8a711506158475f8473017a0b3c564823d1b1911ce4d6855f01d211b608d8e2c88d30d4c4d289db01ca3cf439583f5117e29c4085882f105207dc187435388e60d4c21fc909143e26ac40a8a1086a70d4c5258a551376174c234435388ba34b4144835d06a604064d98a2501ca04021a9c353087e26da1a9c72b11822ddc58a80bd09d60d4c2364469859e11a223cc50f11d61bda0e4c357039111d622e8a6a88e71cac46487b1225622fc58388c1169227844f289e913b226944ed8b1b01c611be5ad885488db11a42b082d305aa0bea235c0e50fdd11a605e85f0842b14cc10a44678ae211863668c9288bf3e2c85d8a6088a328f44598a3e80131474226400180020022225c9f513da2fd44f5444795062c1c60c9124884318fc4ff42eb81760bac11ec5e904790ec60c083b0880328fc51e8feb13e50fb62ec8420846718e451e42098db2319a0a2c38d111501ee0be817902b208cc1f6807b2112386c05588e311c22d9c44b855509f60824342840103760512210c8c110b6231c44688bf06aa31744b08420888b174c35481d30bed009e0138023004a3e7447e4289851223f2221c1bd0e9510f65128639144d10e65128ac71ed110de1e88b348867285c4f68a111386191c6104253960e29c46478252885b40bc4f0442b9436174c50b4429833623ba139c3a904e60e92073c7f5040a206475085d70baa039a213c33b002910962d9888a884703a42ac838c81d316040748af288371fcc36287ff20310d0e1ba834305a20b9c5bd87e5057e2c1c214871881330b4c04c441797ce056a20ac0791b2d0d9651d86451409092e12581390d1d0cce39588bf160e0ccc1b28747175d10461bd863287cb33847d389da87bf20bc67443ad875a26ea1dbca0f0c8a292a1d6c9fd0c4e28b21b4caff0bf90c7e18f84d886cb3da43a4856914450cfe31c8a4a867b0e4400c43359486237c06c4333966e065c511432994962a7c52842c781a20b1a18fc2fd05f2077c0c042c787c6255a15dc00b21a6027a0bacd8f118101a60ba89908037006c6a68ab300d20d3a13ec68b0d0e1b3422c4251863a1a7a125c13304963534022424b863e1a5a0f0c1e10416088a101c32903f73e6c04141db8d2e10d418e806c838b2c1c5ad8c110d25070e2fa85fd0bae09dc17940e781d2039c0fd4121929a020a086c5c1010504260ac8f691896105205fc25b18e100ee22584b71db9003e01d81db014606f40bb8291021a04d405882cf02f21ab435581950f26112441587e91bee003c05f87f88077042435183fb0242076c01d80a3037a04347cb81c3038a080a124c7d70526092a0e2c0a3037a0a440bb83e5090e0f7c124804503ce071464a8de303ee18dc04f800b1ff90926051833f049e020c5b181e721f9070e7cb84cd01460a4412383330492121c127808306760cb40f381c321f509260bb8c710922027c005844f0bb2173447841098d460fec09081db007605dc086813502f215843fd810904072dbc041410982ee) (ReplayFast.packedGroup 6 0x1e040aa8ac902ce3f4c19742e7a1f20b9c1a189e2869333cc6c243438202275427b85b3200a1cac182c375117e0594583838711150bae4fb82b7137d0b9e39588c116d22ddc575889e8487190431f89c080b301644604101820205f42a6810102fa04b41e241018486040452142438a9a090a14bc6d90551090e0968e2b025a090c3958b690512227a0eac55109f9046e38489231bcd04064ef891508f5008e44f89e48003008c04b80b1052e040401681f1001e00040488299024e1fcc08d817f0246105a08dc091053233440fb8bcc8003008c080802d001e07c405882970eca025c000809f023605fc0ea863b02b6043e267810e83ab008c080829703aa0a9e048829883ab008c0ca8101005a003c0f880b1059e025c14b800106de134c0ac8fa9014232e41c78521078602d427a411b859e075431e8e088203008c14880b1012e05e4153811b02fe197408081f10fb504060bc810085cb056440a80a085c71c142e342a780460a7604f80b1052205e420c4297804605f408e80008203103475340f18f1e3f6c331409999da13b4470829d1aa101de3588624804701dc011802d08ba0402011c02300ee27840008a4b013203c423a88d1160e10e409640f1963e19ec03b8099144a03c42d98a4b004629144f089190002139c3958059969229ac2418127102e2ddc45f88cb16d22c1c54187810f2623ec6088fd30d26198c41b886110ee1ef4359805911de09e42b1819b118a110204cc077220203c42d98a4b004629144f0891909ee0a5c56390bb148e117423a88d911a2236c44d8b070f021a147e98ced1d26127434187a108ae02644094297963e19ec03b89e112322d245bb8a6b09062ea47f3814f04f22282141c7291926230429d860081e301dc8808a3b08aa292a03bc02300ee03c405184cb01e200b431c801f014601dc39488c10a9a0b8c51f40f180ee008c0788a3d13c629441ab845481e301dc01180010c721ca4460887d1736384431c8729117e2c1c463888d11822d2443e85d101e2277c1388d1304e7157430e40f181e218e439488c116ee09640ea835e81e318e439488c11692174443e8271117e2c1c463888d16d218741bf87928187216c56f80db013101de03b801f005a121a03bc0c3004601dc31c8729118221f45cd827301e227a2139c21704b318e439488bf160e231c44687cf118247642e8887d169209c44658781024a00bc1bf902905ca09ca092c6390ba22b843e782590c3901de0118a51163e008c4f1891d0b6600042738b491d7e29ac35780770ede053c41540778046278c5a48a6b16ee01dc2f78fe680ef2d2475f891d14d61abc2a9854b0f76004c455850f0a062ddc1ab8f771836049c40b8729117e232c5b48b070f021e4c749837d10b6374c16a80990af61ca464988bf00ee2c1c092834908a614fa138c6b10e8609dc2fb424b8c721ca445f8b07118e223446085531692185c31c85d115c24764432877111fd030e1258023018603c62e880f084b3198c3ef850c8187030c4e6424b80463e2c00088fd13d2278c4de87291182231c45f887d23b222345838e4f216a08fe096822f8e5222fc58382b90aa613f2110c2db05b21dd2037c4fd04e21f5c2014023844201bc0114221804600b4048822080df2fb403740238046092a110c45d0a8907463be872b05122da43c94163a30e2eba09fc37d1bb500de351845d0db21a6434b82a90cb640846b4822e804f1b6434c865b099e00dc38c813f2039008e0118a4b0002134c512857711b9008e0138163004609b452a85d3059e3bfc24541c98a9a290a011c72b02c623045b48b77113e008c76a402b95062c1c2bb8f6916b6265411f8414804f058c0138a4b00560402034ca83160e0724034819680572464351845d0cf611b431b838b1c2e28942bb807f099e0744241802a83a3163c4e5826703a20b341a18de513e900ae2a988a0804f058c000802713a6097c4d089d31d5a23045a48ebf125221f46ef85530a1e2ddc0ea835704423ddc173854d0bf2026452183c70a3a283a013c163004e00aa122cc8f0489009e0b180270c8e179c47c87da804f1ca44608b6910fa2ddc013889e848b1e3c7ed82448013196c267800882c7058c125c12d0001058e14189e913c223f4000882f052e19144eb82a70496238c47088e70fea2d2440b88970f022c6c0098fcb0fba1f8c0b18e17209a276a0b1c55311fa154428784fd042e279467082d10f1e1b3c046857d04e60f940b182db05b20962168c6870d0a0a7422b80331e49092e12589e8854f278432289d713d2117470b8af507bd0a5e4f48729117e2c1c1254283800204b44f089bd1d5a22fc58389e90002092e26983de83932c1c0e4878f1ed1075e0a885f70b8609dc3b741c995062c1c0cb8f69132a3d841538414806f133c32d87148003072400080368393075c4ec89090e5607245b4802d113e287a0ebc00121b6000439588c11692075c037c0a3005a01ba0ebc0010e5623045bb8b491c7a29ac75f845d0496075c6c6424b8e56230458a8b5516d21c84125889f0505092e168872a83af175c2ea855f05d502ee71c85fa8003000409a83b90496000405d8097026a075c04f85d10162204c46887e5032a1d0c2f782e68497000414b41d78522027c04b82970162075c05881790ba2216c40988191112238443d879315c2))) (q (ReplayFast.packedGroup 6 0x34b446088c7117e2ddc093888d1506154c57589f713f227ac4f789bf02ce251c1ff8ad309f642542bc866280e7008c034876507ae007c09580a280d3008c00f800100e61b8414a8da503ee0fd4034872b117e2a0c53880a3059e0c241b6875f0aca0412039c023003e00b4051872b11820b3c2a6845080d3008c051908100c3153c5b54059973234840364051949a24845148a0b1d0e0c0c4e74023804601445ff805100e601643088023000217942a789d9142224240ed82cf0aee11243ed837b0fd22ebc0dc8db50f890146039800100b2194401181011d46033c03080ef023605b402880b102822adc03691c300d209fc04940b1821602c41488a2d141e274c4dd8a550e560d5c07282cf16e623042a88dcd165602dc17f40698fb2033c751865117322adc03683e103ca0a140b58cdb0992391442b4051819e014403440b1851202fc17280b0817f0a2439588bf16d22c1c44f83de80e309140ea406180020164067807300460404077805102da0184034c071033e01a2038cea30ca20582030c77d00c2042c05f857702b201c44f741618a4202b40d08b9900da079426c40ef800201640678651059101a604380cf0ca201440348c55008101a62908651156e01a40c382aa817f02fc45f872b05220284061c47d02b102fe5838a71032101864f4833100c227f2039c0010202016426980bf00e605c401184d30e562da42a789d903b6287a039c5930ca20fcc28a819f01de137c2848073037e319c17185c8817f00043288bd10fb2005421d85bb1a1e104c7c182350002194405f86bf07d6371a05fc0010ca202fc38c40698e16378a02cc29d004604042d980010bca07340f0816100d2153c6b98059143d01a62f2806914a224a45168a0f06ae18fc1ff8b751a5a230446388bf119615442a98b4916ee2234541878115a62fbc2bc81eb0d061a4c03c86630a0622ac4a383ef018507ae1ab800d1d4a0fbc450406986ae07ac48e8a2714121cac69688bf0aa600ac034894683d7139c2d985e500b30d5c3958d2d1182231c45f88c911962da40f585510aa62ddc5e98b070f621e043d68ea91fa60ae424b881d107a13f402c84c304f223bc50082ef01fa0a6a0f5c357118222fc4658b4916ee2c1c3c0855314d60ab46478fd3057215443de842909f907860e68023020200041df84bf077e2ffc1df8d730a9e0efc2d985e5142224243958b090d8e01620e6c4f7004607342a78281143d0736011839707a2073401184d30a9e27fc0ed863f17a90736011810100020efc25f80010202008c1df872b16d2153c0ed40118022010c0ff8e790c450696269815882cf27dc31f89ea82c327a44f189d713b6213c43c412b89a601c43e640bd93de432c58440238202000401180bd02f202c41488161063604ac1724161817a02c414c81270fe60a440b080a1063643140ac4161817a0404058816702c20a6409388e110120a442d980f7025a04d42b08375039a30640d28a6c82cf02f40b38298834b3d744398fc082cf008c3ec80bd0162049c3f9829100020fe46dd40bd8002008c08080bd063606940b38001027304e419d8651049e020c1e08cc308e21ad40f08026834b0c6c0d281678ca2020c0968be302cd07461068f92834b19440a5c2b1034904ae18d8651025a04ac043814b02cf04844cb414b833e0cec267852b0b8d04ae09686510256052c0b381a58b76020a0b3c31b0ca2022c4cb414f850e07aa0a5c651024104ae267852b05660ac4328812b058902f613a81010b6600042f281d111fa275418d90f906ea02f4273872b1a5a232c814878104f6120c3b740bd86ea23f44ec855f0e5634b445f88cb20521e0405e827b114102f65418b07012a276c47e89d90abe2d6c2b0899503661dc46ed408f86760e0a011c29d02ce04b4000802314a2287c49489e906ae157c3958d2d119615843c0808f034a2952047c6a30bca19ec10181fb1e4e228418e801504ce09ec036836d18d6020a011c12d004623f44ec89e30636276c39588bf11962c1c54187810ac226547e981b306b234b4417827a804704b408082e70046023c48e8a4d1432289c1ab855f0e5634b445f8b690d5a2d6c3d4408f811e1cac4608b69162a2d5444f408f8b6624245088a1b0e560d5c46088c7117e232c5a48b77111a2c1c3c08a6b1cea23ec7e98c11090601e43b787e3029e052c174898505a60b5432080bc80470f4408082e702ce0c84096832f0e5613dc2d988c1169215844658781117e2c1c463888d112e2ddc5b48baf06ae29ac7e98e93055a222c3d080230e8e127425085d91cea251c047868c865f13dc2d990d921be286c1ab832f13fe18fc3948c93118e22fc465888d160e1e046738fd31d261e82197c32b099e14441bd834885cf059c07c832f123a1cac5b482e6865f04040008167063604b42f2867b06860cbc39543438b66242450880590e550cbe07c88c116d22c545aa82e78f260db4581808281e7133c079416782ce0a4413ac9e900e227f20b3c12d020216cc0b380b1013e04d414c812711c220241a681790ac21f441ba8a6d1d260e945b086d3065d059e173812d020243e40b388fd13b2278c4ea89db06ea1cac8148d2d117e232c5838781070e09ec0fa41678b6601c487c89f7120227bc4f6855f0e56386c69688c1117e232c5b485610f5209e413a8b77160e) (q (ReplayFast.packedGroup 6 0x36e269800300b6036c033802d0146046c6b9872d11921ec489588cb0f02231c44688c1169208747e583470aa6153c0958a1b13fe00344a382b50cc5046e00187cd0145036e001802d0006028c394809591821534200405b817a000c01680f700b6036c2d9811b02c201440b68003014624744fb836f0e5202541a382d720523c6c2a8816502b905b62ec872d117e29c488283bd2225058600081ed0cd2051655b8ed11f9a31ea08dc05b017a000c05184d302361f346b980030146153c2db89c2823719a44a684de81b7000402d80bd000600b40518729118222fc5388a830996036c269896f08024414495911281bb425c000405b800202f4001802d01460e0402d83bf01ba35cc00180a30e5a01a446088bf14e23fac38840dd8a56133c3b28b8c80b7000405e838100b6000a008c927002101a64608b15170e01a44f740db84ae000a05ec003005a117405e80dd005a117406d40bd800600b422e80bd13ee329439440bd800600b422e80bd0235019e2c8876500cd046e00180a30e5a23045a4810b9f961f3205ec72d11822d24001802d017a11747e58001169221f422e89f513f22afc60d81c70682062205ec72d000600b422e90bb017a23045a4810b09a63f2c087c9ef077a27aa085c765021d04160298000817b117400180a3017a036c06ec6391e6627da06dcf3313e902f639488c10a9a2d2405489f280d322fc54189f903260fb2001c0010236000c0348a5113fa1df416b8a7513a62cc452a85d90a9e287c4b789bb1f520a02034c11b00061df403489f701b635cc16b8347123a0efc50480bd149a1cac696809516d2154408f40bd800219ec5988253139a22fc61e40698efa046c0018069017a03742a78a1b05ae446206ec0010bca19ec59880dd056e153c4e140bd828a01a63be811b000602f403480010bca1ad45988c83003e1ca408588c7120a23e45a88bac817b046c08284d30179041600089010efa046c00186b51662320c17589bf003e27ac45f8a750472233c583872105b20b6c18b86d3191e2132034c72b06ea230445f88cb020a2d2458387811f963aa44788069070e09ec24190b281bb0dd446088cb020a2d243c0854f1f96242406e41458f9a046e0008003023629444fe877d05ae29d44e98b311e3a2952095c3731f71046e096814513ee28640b68a4d0236289c64e872b0abe03a436686cf020a02546e9411b828a046c2d984f702562bc20a2c16d02c205b40968269028905b60968003193e05ae00086b50d2e020c0f38b6f21ba18220b0caf1160e29c45ab861319a2432a0aac5ad1a0605520a2c729117e2c1c463888d1182225c08d85b3025a000c2f28161028a397c47d86c70bb2309c478858121522a7415185eb0abe158441d85e308b21a120b0c0030bca1ca446388bf111a2c1c72f81450bb2309c4788ae1053d05168a689f91242042a08dc12d217205a4096800301b60c6c08d4127a3c2270a08dc0010e56230445f8b49160e2fc488a86a30d8a1b1c8688b310d321a5c15490990cce408206dc9f7229e095451e401f8486282432589cc8007000c00f8a51125228b44fe8a4b0ba218e41a387291182231c45f887d1692223454185c31f96306c138811b143e0b742b08adf00ee13f445280db0f95046e00f8a4b14a218e439488c110fa17445a4827113fa0d1c60d85c3117e2a0c463888d000628b4494812d00262b4c2a988ab10b60b7406d84fd01df0b7c372401f803e29143959151123203bc4fa410b8e5203be46088bf119604145a48b070f023f2c47880dd84f6120c450401f803e24744fb914f068e1cac78d8d2d117e232c0828077160e1e043c583a2803f000c2e886390e52230446388bf119621f45a4888d160e1e045cd8271216a037400f89ef13da158460881b2803f092c00f80ef18221874082c375205103be511834706ea3a4c21240dd8c721ca445f8b070ba2231c44690b5118221f45a482711736476411f4003a10213dc3be8003148a292c4fa8a17068e0b5c1e4872b0a9e0c12001c77d2102000c5288a1f13fa174431c834705ae153c39488c1117e232c814887d16921ffc62e8a710f0209c460d8325064e06d46b540038efa42040778003123a28640858e71020a144426780dd0b660d1c27b832b0236201c67983a4800703bc3be908109ee18e439488c1118e22fc43e8b49111a2c1c5388b9b0c2e42d4001801f0216049a077c77d13ee240431c80ef0e52404c11c88c1118e22fc814888d160e3d0430e411b870a0b5c5838a7102363062095c9f7070a0b5c5838a710476046e7958b610235049e6ad82d70289046e1c687a082170d1c39488c1117e232c814855f16922c1c3c08617183229b474989870745041631c900082030cfc52840dd868e18e416b872b118222fc5a48c1b04a5000e034824b1d5234a416b83851b76000c4ae80dc81df27dc48089fd04b227d205fc2e1000102de2a8855309fa1e5c3eb824c80e73a3c6714069871223fa011c02f12f9007e2ae8d110c39000601180a3000201a400f8651016203fa00fc069032a008c016800f02ee007c167809f0bb23b8a034c06900e6008c000865101631d943708093860216743ab40738046007c01680a300e6153c39590df02e901ce0348023012201a400080730046007c01680a321f20efc69680930d460ff426c40938e56) (ReplayFast.packedGroup 6 0x16c0768b1f0207117443e8b490e8633541a389f50ba6112a076c06708ba016c04e80ed00ce117439488c1117e154c43e8b49160e229c3a18cd51f9627f4077c24506b20752076c06708ba016c076809d9e660272076c4e700ce117439488c1117e21f45a48b07114e1d0c66a80ef13ea03b42e985b303ad03be033826481db27f44fa89f316ae2ebc58d855b0d9e1e6a06bc645219e2bb206ac3451a8102a686d8645094d02764f5864513e9022e4fc8fb513e9019e04e802d011619ec02d80a907161ca446088c7117e2d243ff8a8300ce24a44fe8a4b141e28b41a38fcb0d620b7406a85d5078e0fdc3dc853b076903562a9855109fa03bc05b4067805a016c045809d01520e2c39488bf0cf61df403340a9805a19ec001826d0efa2bc4033c0030c222c1c538819700ce27ba04ec4d3005a022c33d872b117e2c1c538854f0006184450f806713d9022e00080a300b6000c04e838b0e52230445f8b4914e204b4054831b01aa1a8c68d87430682035c1d68181028e022c08885650e15035e00081a1019a057c17e834b23ae2aba06ac31b0006027402d86d90d2e1a6474883190c6902a60518169006e2fc204ec00300b6197418d810c812b1974086408b8e5a111c45f406785ae0e14795838d0f31016e001805b099e019c37087650246089404683cd0b2a03547c2839302f6073a033c05b099e000c087808b0d46025402681810e5634b44608341013a019c000865b17320abc5a9409d8006025439588bf14e21df432d8e170c0a062a04ac00301ae016c1f980950e56040c45f40958002016c26780d7021e000c04583f30a560254351809d17320acc0d080cd1a5a0d040af8fd50261025635a80950002346c06681a10d6a1a8c1ca800306e20cec19685cf0e1a0af4457890a81170004001865b021e035c02d80270116060439588c1117e2c1c07680671666137c0544067969211747e5806681db000400180d70116043c0c0805b004e196c18d809d1666020a045c00300b6043c01380d70cb60fcc045809d018f29e4000408b8002016c295800307e6043c01380d7099e196c04e8cc31bc60acc03681e7010600040d080c70b8e022c16687190fb203b4094811505e2057a045c08b010e0d4204ec45d1a5a335404e9148821f035c02d80030cb6043c351811b02561cac69688c1117e0d0466a8b49160e29c408980010efa023458b818b075a02a40fb874d18fe15941088cb71cf6093a095c001099e14ac1c08313009607a4226848f0d85046e000810f0efa016c00186110cf6385c1368d1b17e62bd43958b57117e29c40c582a508461e62087c00101ae016c00181dd021e117400a872b1a5a230466a8b490227042c06b872b117e29c418d809d0759005600084cf0cb614ac189804b08b6405c115840b002a031c089410f80b6133c001865b01b5040e58380a881b7163c16586d90d32382c75340d78002016c00180cf01ae036c0818ef7021e01340c0800907c63214361410f8002043c146828f1845043e00082c700d9040e000800300b6035c06d80cf08ba1df4081804d001213c47e7831e8207133c32d80cf02061c643ec819f0236000428e84d90b8e078c2b2810f1845046e000819f0a3a0b1c2e3806d0aca060c4ad810f86821d0c3f388d714962da417641038002034432d8263059a2f8c26c40db825a009c36c84cf0cb614741ed86b71d4e0ac41a7906c81af000c06780bd15ea035c36280b98cb602e206bc45d16ae34a44fe8a5505ae174c2b340158fb23fc400a40bd8cb61b6405ccc8d09b102a62a78a1f13da32c4508409d8e56230458a8b87117e2d247e58b0713da27bc23f89f4812b153c2198a1e80d314742678f851d8e173c0ce835080cf00044fc89bf13ea191c8e2405b80b6028c030805b005a028c00180cf08ba04da02dc0010006196c3be805b012a1cac46088bf11962c545a48b070f022e1c5f880690d4602740ee8a791986019c03690b9229605045b08347128e3a4c078409d8e5623045a48bf10d4622fc583806911961e043be81690006069c36c8717057e358204ac05b0006196c2078e171a56343c31886c503ee1cac45f8b0714e22d5c5fb89fc80b7000c06784d30e56230445f8b49160e01a4054800109a61cac45f8b0700d223243d88a710006033c3be809512e609b4487912b170a016a04ac72b117e2c1c03488c1169205a400180371f9501a60b189fc80cf196c36c87090d6a399c18c8b9d085e08da02dc72b117e29c458388c1169228b45118a250ab2185c688855b0aba0e1479585030309003639688c1117e216c5388a830205000e001802d001a01a402d816700ce0254597866e812b18fc4d48a0b1402176481c4067800202f4006805b0c6e134c64a84de80b7000c034805b00ce02f41df80a30e5622fc53880b90f9901a6000800d0c6e02f4034801f03da0512034c001000602f4006805b005a028c1c083bf1ae619044df8f1d139d016e001802d01460254395400d800600b402d80db001a1cb445f8a710cde01a406b85d90139035e5148627136d01a64fc85d9021d00461ff8ad300210036001802d00b6036c00680bd01460efc39688bf14e219bc05c8068801b000c05187291182231c45f88c911962d244468a830f621e0426589372256035c09783470a9a154c0958a3f1446251c0068ad30cc5)))) (q (q (ReplayFast.packedGroup 6 0xd4267852b0702199c089872a82372d6c0aa81f48227232c3c088bf160e000c00a837b175e1d2c2b286c506e22e6438c82bf029e0e8c1a08890808f27243208a3c806b0054161800300c2007604e80010cce330c53c8f9700da04cc0668fd51f61005600a800302260e2c39488c110fa046c00e8345143e3504017c54f0139007608d801502260e2c39488cb0f0222fc58388c1169200742d9802f01ee153c2a985511212285c58d8c8f0a9613f41bd8baf0f861d2c0cd8198805f0e2c39488cb0f0222fc5388b07118e2f4c4608b4910fa16cc001809d08ba1d0c45381510152157c07a8611006a272c5038baf148e0d641bd80d90a1e017428184fd16c21b3c41388410f1e130c0e2802f02e6101c10f83a8806b02fc1c58729118221f4001809d08ba16cc5a487430152157c0a888a7117e29c458a80f7016606a458d81cb04320c6c02387ed06f600d208dc001002a044c1c58729117e2c1c460887d003a000c068852109ea046c26c83c31cba0eec7b58f9b1a81046e08d812c8227007400a8113023e2ffc08b83f30a9e270c50b8a111d5a0dec64c411f802a044c00e852b0006048c6a7811f1182292c4e98a5110fa000406882c709ea450c1e181fc82470054001865b000203441638f972286475c2cd411f9a9e22fc583811b9c620a0208bcf8b0a9e154448489c3142e286480985e1045d044e00e8015000604b439588c10226097c4e98a1f0ac2027408aca4b10fa29546a085d3088a258462e82fa822704b420f80f507e6011e39588c1162a2e1c07a8611117e2c1c4638b51112e2d2443e85b30006027422e8d2d008e019c0898111960e191c4e789c516360442023c15108ba2c1c054855f008e044e5128a4706b20446074846e808f29c458380f71636143c02e8789115a011c1bd80530e962d844e78e790da9042e5ad8c1110a903d67c5872b118221f45cd88bf1692000c04e873508ba42ec8da85c3186217d41388561061a143a06bc6a3004e1172033c9c30c8e285a01bc05321b50076712801d00c2134c199401d82d20054096801d006e34b4081872b118222fc43e8b49112e2c1c53890db2296014c323812680a7174c0a8800306423dec69f85c304e2017428c883b0fba0dec5d780d908ee16f43678402803b3e2c00e81030aae0cd200ec727118221f45cd88bf160e231c44689c3142e285450c8d13202609ca00ac00100ce014c00a8bff0002014c00e809b8a9e03e200ec00100a6085c39388bf160e026c2a780010cba014c1bd81970e9628443628352802b000400e805300ce005406b8bfe802b000400a80530a9e024a06bc00100a6005410b809b8e4e230446388bf119621f45a4888d160e1e045cd854f142e28646478b1b0249007603381c90136019c030800121023ebc0ef801d0a9a0d9200ec727117e00745838e308137019c000897300c1019e00080030136014c033809d01ea0d1452580d7141d03d60008003013a117402980f506361cac69688c1117e0d6c1ac8b15160e2a0c5c380f90abe13f40838645175e291c51285811ec203c2083cb071402282c6088b5b01e103e621f8a1681eb0004001809d08ba014c2d9821716461c9c46088bf10fa2c1c54188a7063602a40598a47140e289460883591ec22152059c0bf0abe2c8c0a881c303520f2c274823d04ee03d453040a9914e285c21581d680cf0004001809b0626012c33a80150a562fcc22d81e900da0fd4054831b01e6019c04180b303be045c12082f7016a07dc1a080f91496336418340f98002117433a804b0a56133c22683c3002a014c07c809309d62e2c3a140f9802a42ec33a804b0a56133c22683c308b60fd439388c110fa17d452290cd160902a600086750626012c0f48bf300da005418d80f900ce03ca04dc2170136041485c8103015202fc22e87271646230445f887d14e20d6c1ac90db22960dec2de85d31f6a170c179409d8106000407c809c813700044b990b9000219d4189804b03d225cc001809b020e040c22e85a103a2405c1308fcf169d041e0008973142a024c04691b111b9026e00080bf12e6085c04d8727118222fc43e8b4914e2040c22e90db0ac2157c8a58b1b06f616f41798fb48207000400180f90106027612e89891f2e1adc128409b800225cc10b8909142e28543968259117e2864583808d17662842049ca190c72285a045c0011646026c6184067865a0c8c1274015800219745f980151a3604aa02dc32d084d015603a82a5062a066a001c00300ce016c02a86e10ca2022c3b280928117050c02d405580021a8c0ee80550eca041a02dc10300b61cac4608b490216000c03381030116016c3958b690139016e000806700b6040c001810f8ca23254041410d82d222e426841038002019c0018651018e3a8c03680d302062fb4000874306820c42081c0010006019c35181ac81db27fc32589c2814f274c3258a0e813b120c2a787411436287c48489ed1ab61ab416b811e8117194406387091c160822033c05b013a0e2c081809d00b60e2c033845d0e5223045a48fcb0002019c22e805b07161ca44608b490e8633541a0887d114e03b405185510aa627ac4fa89bf01160d6469f81c70396143c1e386f712aa029c0558c2316e6269a04ec06708ba016c04e810d0207019c02d872902062302086c0030cba016c16440ed80ce) (q (ReplayFast.packedGroup 6 0x1443a185510a06143c3df87a5017e0e6c1cf874b00aa1e62028c6af008601dc287883f0f4a2cd405f85f3045a0e743c5403b802a0014006872711921ec445f8b0711822d2443e867b0c22085c136912b0206153c50b837b023e2c6c81482531c2e1c8416c82db13fe0f3c0b68478801b000c00286d9086a0054006818102e200540c080030d2e2f0c0c381f3010211940aa40258db2147426c822b0035004600180150cb60a5c0c08170801b04b400284d30cf6184400a821704da1cb446088bf119221f45a48b070f6200fc05e802b2256280458d837b002640a412987c90e420b6416d83cf028e11e2002c005014600340168051000a00b422e800d002a353c4608b490e860d0443e8b9b11921ec4463888d16a2225c05185530aa242ec1ac818102c2140c0458143038e26cc4e58a45148e02d47a187d501c21a4a002c00d01a200ec068801121761174006801500060c8427381910e5a34b461888c1118e22fc2a8855306820d640e3802510fa225c4468b0709fa143c0a285f5104202d406e89d314a226ec52a81cb212a01bc22f800501562dcc1ea40dd8342091452640d1802242ec22e800d002a04b43968b2306b2230446388bf1192054443e888d15061ec45cd831b01a2287c4e98a5113760ca452a8a2d0abe42542748adf0a063ce434940d1801a04b407a4011801a0044081803b822e2ffa008c0030cf60054006804d1a9e230446388bf10fa2d245a88bd3111a2c1c5418b9b09a604b406880dd0b6606042a88011007605c635b8170802300447e9822f1636289443c8a06802300544e989bb145a004450741a1991e187201dc51d099e13645e1868f0d2200ea06ec00d1a9e230443e8b9b117e2c1c463888d10fa15342a98a23147627245218c111c9e1872006c00d01ba000c0cac0a30122018201ac035149503760ca90bb08ba003410b872d118222fc43e8b49160e2e6c3a1815701ba05442af8271006b30c401a8a60832b003410b81030e5a230443e8b9b0a9e037650f8a1704b22862006c0dd0146134c0068217002a065485d872d1182231c45f85510aa621f45a4888d15061d0c0cf89b3148a2894523892715a60d6436590a6833f154c2a885f704e205b40d88812832b00b406ec00d042e037485d872d118222fc43e8b49160e1d0c0a881570b8609c42fb816d035613620abca4502ae292a06ec67b09a6003410b812d0e5a230445f85510aa621f45a48b0701a22e6c3a180dd06b2292c28785d10f8e23a442d414f8682053a0c8d0bb1496291c866828282af3004523400d88ba00b4096845d0cf6085c00a8729118222fc43e8b0714e22a0c5cd84d301a2037451689bb186e03942ba8579001a3cf416c82db02ad037612c803e81a3289c0158a50819b06540c8403f9c62289201ac1b102d900560018015012200540518061019a000c01a80dd002a034401f82950a823a8c62a8162807f005405184cb006a0b0c06e801f019a00fc48a89c914460c0c502403f807e0052000c3b1000106765d180008337257c00041998422000202fc05f0001015e02b8000832f2cc40004195873200020c9c381000106461888000831725bc0004189928200020c3c227000106167ea800083072d4c000417b84de0002064cd9f0001031606480008103020400040bf817e03120bacc95000105ce0ee800082e30dac000416d817e0bca0b3d1c500010596552800082c7450c0004161831200020afcfe9000105767cb800082ab3e640004153962e0002069c0d3000103460688000829f0bdc0004147817e07620a2c2fd0001050e17c8000818302fc060413d86c2000209bc363000104c617a8000824707bc000411b83ce000208cc1ed0001044e0ef8000821f0c4c00040cd82a60052028cf8b2176353c46088c70a9e15442a9887d10b622344e18a171432286c8cd8fb5182a0b6c5c483af0ef500d600a800301220054051806100020054016845d014600d469683411846071c2a6807f1392046451f403580023f3c0d140158006005406e803500a224a405389d3141e1ca4066854f143e134c516813d010a2942066c00100a200d400a812d019a043c52840cd802a037401a8051014e1ca450789d3125204f418d8a2c80a3000401a8003002a03740288637003e021464a84df0e5622fc58381230105014600080350006005406680510ca21ca445f8b07010a325426f8122810b00040688ea31f2e0c42028c0cd006a000c00a80dd0e52231c45f888d160e021426980e900a22ebc2bb8f9e81d3000410988bb09b1021639488bf14e22c1c463888d0a9e24244e189ff14320dec6478fd30402418c544872105b60212066c0010006005407480cd1bc6079c04140cd80021ad45cc8363026603347ea8d1881d300d4001801501ba03dc18d81130b6604b439388c1117e2c545a48b07170e0274028811b11e2289c07480ea825f289c4ca80ea82371c9c4608b15170e2d2445f837f023603ae5838a27143229345ad80ea82370dfc1be872711822c545c388cb0f02231c44688bf025e158408d8a01180628a464982b50f4104be4ff8a111536437c5bc41138636000c39388bf013a104206ec0010626037201ac0150586044c01a8bfe8253153c092412780021ad4793826f158104964e186411431048e2a7811f9c622842089c003003a005201ac001002a) (ReplayFast.packedGroup 6 0x22fc58a8b0709d600c2019c0050c6e000c09e813700b100660038005000600ac00f83bf023a011a003c005000e024c1dc8005000e024c00a80190e5622fc4648b0715061ec4895802f08ba153c696831b087a2d6c4ca80330c72291c1ac885480671cac45f8b0700320014003809311822d2401780150a9e0c6c21e8a83132a23243d8912b01d500660808004800f00147388f8b0c6e001c05180190eca133c28e8cc504350066002854d046601fa003c005002a001c269843d0e5622fc5838a8302ae18e44da8a5108d604b2003c0051ce23e2c001812d09a6135c00384cf0a3a136412e805f169e057409b8a8107c61b7420e8228800f001439584cb117e18e4583803f1495001600380050006024412b8006800b00cc0018005005600dc0018005000e00540c08035014606640b080d30236006400b833d015d00660518337067209840578087003100de002800302ba0fa435f819a806700b4003c007006600dc00a872911921ec489588bf160e23045a4855317fe1c7c12281d5128e2c62019c03b0e5223040038a1f0ac2001418d8a2d006e295400a89bb11921ec489588cb0f0222fc5418a71112e155c024911b01ca30fc6e5880d0b0a3adc1bb886b10ce1c84019830f128e0ecc1528684800f001402a80068077001c002803700aa001418d80150e5223243d8912b0c22232c3c088bf150629c45838651007616cc035813f01163044046856116b60142046c01506f633dc06c830f0d8a302a045c015135a01241bd888a80d700544db8a2906f60394024874b061e0a943cc403b802a1ca446487b1225622fc583803b027e01ac5118baf142a16042bf856100a101ae39488bf160e04fc00a88c90f62001489588c11692000c68984670ab61a4c331806b00020d04591855d128d01ae328811902e62adc351814107561d0a02ac0150006194401580539d46031c0c0815d00da034c0a14037800a001c00180370e1219440cb86d90632399c093825b0c5d00de00280070006194435a80c901a60332003c72911961e0446487b111822c540028015000e014c5aa8055006e29444dd8a55145a01241f640378e52230458a8b5509ce22fc5418b07169200dc097872911822c545aa88bf14e22c1c0358a2906f63f14072874b06aa186c187406b8e5222fc583813f0ac2231c44685d911e22b841bf805080ab001c017c02f0005014e10a800680a3198c34989471a5a157c1d54049802a063c1bc80e1074a0d0405a8198806f00544da8c01136d001e39488bf160e001c0188037000e1ca445f8a8314e2231c4468005002a000c015805100a624a452889bb13a6295484a820107ce462c024822080a71ca445f8b07175e15dc0964051944e300c8d34037800e1ca445f8b07210200c201ac06b02460552018ca1f06f6441a015c1190cd206743078b99001b034c0b140078e5222fc5418b071182205c0028003032e001c07486b5002a000c50c8a1f135628447e988fb013a000c1908b09209a1fbc2bb86c501be396c3c64007800a065c00a84d30302057c26f4005800a028c00a8003005a024422e872d118222fc43e8b490a9a01fc51f81670ba6060410b819e800b003422e802b0e4e2c8c46088bf10fa2c1c4538151000a15442a78359143e286c12284fc800b003422e802b16461c9c460815110fa229c45f8b07118e2f4c44b8007006216cc054855f06b2140c27e883f0fae20d418d800501aa014c00a8035006e34fc79b847708c1001618d800d08ba00ac39388c110fa2c8c01885b3015205440038005022a274a002c45d16460d6439388c11692157c0a8887d114e232c3c088bf160e231c5a88897000a0144029ca4702162892028c41f16460d64281882514e22c1c3088053160e00544db89cf145207d45ad837d05821d2c1d48e7901f603f461f8405178100de00a8003064206a401a85d30d162ab40d78acc806b26dc4e78437141500c6006845d00562c8c39388c1169221f445f8a71160e225c8a580372171001e006845d00562c8c39388c102a221f44538897042e001c2d980a90062035418d80b306b2291c51280d90d9e07d2018c00d00561c9c460845d164621f444b8217000e16cc054855f02a2107c18d8359004200c45258a550ba600d2018c45d16461c9c4608b4902a221f4453855f06b2143c3e384fd11921ec445f8a71160e225c00a837b16c200c44d98a47004603c2018c01500a623a437c400782a21174453914b2172436c7da85d304ee170c27e816d106a001c0d7827c8057003422e80050c22005402a8729118222fc43e8b49114e1d0c0a8812d0aa20144269835909fa00ac4e98a4b1376283c52a8d411f6a0f1c4aa81cb0ef60534018405180a204b4006845d002a015439488c116921d0c1a088bf160e21f402680050012134c1e18d4102c200fc0e3836880ab003422e8005025a014402a808080572c1c122802b1451020632e82c880ab197400a8003011a1474267872d07b623045a480b909b21d0c371811304160d04034813b028a0d9c37d80d300da13c42484051825a003422e87271646230445f887d160e229c2a68553147e03bc521403b947e2ecc514400d800a184400a867b001a1c9c46088c7117e23245a48b5117a62c1c3d8803b2256040c030854f043a16cc50f8a17138600ac58d8c8f1422385c4ff80430aa6))) (q (ReplayFast.packedGroup 6 0x5fa00ac001000e028c0a480010016001c04f802d02ee17640068159002a0284072804f054d005600080070016024408280ca801b0004003800b0eca027c01681770bb2003c1eb8299068e1d0c11888d08017000405280078002001c0a48001002a001c0068291013e00ac0bf801902ee002c2ec854d02fa0efc0ad84d3021100660008015001a001c148809f0d6a320c0ad84d302b215dc1ff80190d8a01ca00cc00102b2015c1b6830a800f0004148809f000e04b404e8177001e002c00080050bb204d41908291037a110c88c88e10abe158416c8b49112e1d0c343834106b2091c27e8249169d00260ae8339026639ec0b2806c800f000400682910532001c0cb817f00321b140048a6c8033000414c812d000e05ac006401580020a64003800105220a641ba8347001a027c35a819702fe08140e082010836304a006c001002a052400080050022056414880150aee0034190809f012e1744273801902ee003c0058ced1b56154c2a888e311c221fc6248b49112e0aec58d80130d0e1a1402e87c90fba06ec22b882301320f5431e81470bf500660008291012e00640bf807d0d8a006e26c8d5f2186006a00cc00102b20a4408280a100323da447187f509b2044c11181bd03ee247a00cc01f16361b4436980050aa615442818018803f00040ac857711a22c1c55184d880330004050815901c61a4a00ac001002205640068321013e025c2e88291025a04d404e8177001e002c00c817f0c7a404c2f0855f000a158401185190fba005404c40198002027c1488097002204b4006809d02ee003c005801902b2174400f80a101c6386c010869305260df402d88f10e26020c470844f02262d2412787431cf60d040a24021800204d441b8021004700142af85610a050086000800f02ee025c2e88b1b06b22364468806311362c1c135868519da11dc05d401f8002027c006812d013a003c0088159012e04d4148800b2012056c33a81770032133c08780f308b6012c295812b037a110c04484b70e32239c0568083057e1e040c68113029e0e9a00cc001026a174403d401780020fea008c00109a6004200ac5810afe1a4a006c001000a003409a829105320dd41a3809f012e174400a8159040a08c401c881911a216042bf880111c63f2c2b0832516ae01dc1508692802b00040068011842a04d2006c001052204b426981590aee00e2004c8e30fea0702003c0010522003c005901a800b00040bc40038d8a2eea000c0110006065400c801f0a9e0064002800d014e005400f80070012005c01785b30e5623243d8912b11961e0445f8a71160e23045a480110c22000c18d8001068201ac2b08743027e1ab40fa808a802f00340048019000a18dc0638011021a1a8c35a80610636005a00fc011001a03b4002401980320024661800302ba0044006801500010066004800d003d0046004800d000e001431b801500a6000a004c00d00060024051809100310026006800504be004422e800900ce34b439588c1117e05442a7831b162a2d245838b8702220d645128a47027e07d2004c00d000a0e2c00a804d000e000c0c0802100120f8c0ae84f102850086096800d003300142a68a3b0c8e2722008c00d000a0044017806680230034002838b000e00540268003025a00940b48010801b001c0028637002a000c00680c7023205cc0158197156e1afc09b81631cf600640328fb08033003400380050c6e046455b800302e61afc0b1802b002a39ec09b8197018e00648488fb08033000c006800702e61cac46088bf14e22c1c58a81190d7e058c0028637156e054c0cb802b042e0f7406288630032153c01a400d80060034051809100c2001c006806509b100360068021004611743958d2d117e153c2a98359160e242450f80711435008e0108007001a001413680231c2e026a011c72b117e2c1c017811e8043005400680050206117401080f90e5634b4464855f0ac20d643d8831b225613f41db872b117e2c1c002810706f619143a58a4700622892010c10308ba0054003800d042e1844002841f0e5634b446088bf1192054443e8b0714e21ec4895831b002e16cc00c855f06b2017427e802110de224c326802314aa174c4b08c5d02da0bec2fd4023802a29c4583837b175e1d2c5b080330046160c0db8662806726dc4d6803198221e3a00cc015000e18444d58a1f143628441bd813f18223f142188b6100f20b641034017802a1cac46487b1225622fc5418b071a5a42e48a58a5922ea0a2c60880e506b228546e58854801b04b400380810a9a001c0028637002a000c26980170032147426784d901720f6c089820b0dc604ec1b380690df647ac006806c80330ccc5214017817a001e00b80a3000a001c00c8128800f005c051854f0006005c003802b002a046401b8033028a39ec6a5833907222c2c81b84c7014601842ca85ca802f00640028031024a153c00b401f800a18dc00a800302f61ad4661861f02ba01b40c08182802f00c400c8003000a049400f8007013a1cac4608b15006a00ec0a28185002e04cc0228b990c3d00ee019811b010500d600a8003013a001431b80b51cf600d400b8dd90c1500d609880328063006401a80310a9e00de0028421143100d60038019000a18dc0908031800e065c08c80050c6e00cc0a2860b016a0f0c00c872b1182) (q (ReplayFast.packedGroup 5 0x1c32880c7002e002c0088159198601b400680a101ca004c00780030e863f2c1a082990266002409c8fb121860622009c017000a001c35a8197004d00360008005000e19440638cc300da005c26782910a5600740c983710532159480786a3004e003a002c001001604d42a78001012e002c09a80a3002e0064050831b02b206f4072800502b600f40068177001e07c47d4855f0ac20b6c16c801502fe004c10740158016001c10b865d00060092006c00102b605642d980a30522027400d800d02fd001600080050636056400c80a101ca028c0de82910016001c09a80e3012e196c0108023053202740bb81f11f520b6c16c8003003e00543c786e511c61c4c1d98e96800700040de829111ae23443fa8b67160e0c3c28080030885009600081351636007c0b682fb17620052011caab218900860008017099e001c32d86a3001e035c04e80da803f001458d856108d1006600080a30522025c00580070c2203dc18d8159003200f40de801f0cf61b6404e801b053205fc01082470d321a8c3ce900f203605bc2bf82a1082900860008299068e081449e8325058220043ff80e711c22d8200fc001026a025c0bb81f10abe158400f8b1b11ae23444238819160e13ac16d80150f46030200fc001000a04d428784fd0f4a005447188e1108e317406084ea803702540034019802e001c32d84cf0a56023c0a5401580020a440188442802700040de8159052221ec4428b070f02110c5b08c111f921b3c0118692801b0004002800b026a010c5658649053208141c290c51f521fdc3c88bd3107a157c59a400b800e0034328800b0162000400680070ca2134c0ac812d019e0a442bb8e3111c61fd45b38029014202140208463053100360008013005a07c400680a1002a024414c820506de3ea40d2401580020294009c001001a0284148812d037a134c061400d800200340518013012203fa009c001000a003401681f1001e028c04b800705320d1c00983cd02b608141b7810502fe19241d081f91c12206465c81d3100212041e38797064d004e00080a5001b00040028097052204140bf812d001a0c840de84d302b238c447188e10fea2d2444b90631636004c3ee801502ee003c0f88fa70aa6154416d850f09fa01bc16880750f1d0056006812d000e1b6400d400d800200140968291012e0a641a38375040a134c0ac85771f4e38c480785d30baa175c47086b10ffe02da005c00107b1001e000800b026a0ee4003400b8002002c00a83bf02b6001c0068159013e00b40bb85d9003202840728ef1009e05fc01582988033000400a80070016027c01681770bb202440c582991e0e) (ReplayFast.packedGroup 1 0x380050ca2005c0588001001604d42a7800b000a001c328800302ea020a001c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h105 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z907 27),Z4103,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1760,Z2580⟩,⟨⟨(R u71 Z308 71),Z3780,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R u46 (R u6 Z1923 6) 46),Z2707⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3911,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u27 Z1333 27),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z726 71),Z3994,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u27 Z1545 27),Z2401,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3635,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z958,Z4123,Z958,Z958⟩,Z1803,(R Z2618 u59 59)⟩,⟨⟨Z368,Z3817,Z368,Z368⟩,(R u7 Z1126 7),(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z596,Z3929,Z596,Z596⟩,Z1428,Z2262,(R u57 Z2927 57)⟩,⟨⟨Z778,Z4014,Z778,Z778⟩,(R u32 (R Z1608 u28 28) 32),Z2424,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4144,Z1001,Z1001⟩,Z1842,Z2656⟩,⟨⟨Z442,Z3859,Z442,Z442⟩,(R u32 Z1168 32),(R Z2034 u56 56),(R u120 Z2792 120)⟩,⟨⟨Z633,Z3952,Z633,Z633⟩,Z1481,(R u105 Z2313 105),(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨(R u65 Z824 65),Z4036,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u105 (R u65 Z1684 65) 105),Z2479,Z3471⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3743,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),Z1881,Z2682⟩,⟨⟨(R u27 Z480 27),Z3882,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1269,(R u121 (R u105 Z2107 105) 121),(R u120 Z2837 120)⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,Z1512,(R u62 (R u46 Z2348 46) 62),(R u120 Z3295 120)⟩,⟨⟨Z875,Z4056,Z875,Z875⟩,Z1727,(R u57 Z2506 57),Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z4107,Z925,Z925⟩,Z1773,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3786,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R Z2724 u61 61)⟩,⟨⟨Z565,Z3917,Z565,Z565⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2221 u123 123),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z732 71),Z3998,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1550,Z2410,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u28 28),Z4127,(R Z975 u28 28),(R Z975 u28 28)⟩,(R Z1823 u44 44),Z2639⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u71 Z1991 71),Z2760⟩,⟨⟨Z607,Z3937,Z607,Z607⟩,(R Z1452 u61 61),Z2266,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z791 u96 96),Z4020,(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2430,Z3427⟩⟩,⟨⟨⟨Z164,Z3712,Z164,Z164⟩,⟨Z1019,Z4150,Z1019,Z1019⟩,Z1849,Z2663⟩,⟨⟨Z453,Z3863,Z453,Z453⟩,(R u120 Z1196 120),(R u120 Z2045 120),Z2818⟩,⟨⟨(R u6 Z644 6),Z3958,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R (R Z2326 u110 110) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4040,Z847,Z847⟩,Z1699,(R Z2484 u110 110),Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3752,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1060 6),Z1890,(R u120 Z2686 120)⟩,⟨⟨(R u27 Z493 27),Z3896,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1292 u28 28) u58 58),(R u46 Z2135 46),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z695 7),Z3978,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1531 u96 96) u126 126),Z2385,(R (R Z3313 u96 96) u126 126)⟩,⟨⟨Z882,Z4062,Z882,Z882⟩,Z1736,Z2545,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z945 u91 91),Z4113,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1784,Z2594⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3794,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R Z1952 u110 110),Z2730⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,(R (R u27 Z1348 27) u59 59),Z2254,(R u120 Z2903 120)⟩,⟨⟨Z746,Z4002,Z746,Z746⟩,Z1576,Z2414,Z3376⟩⟩,⟨⟨⟨Z88,Z3658,Z88,Z88⟩,⟨Z982,Z4133,Z982,Z982⟩,Z1827,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3833,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1148 71),(R u71 Z1999 71),(R u62 Z2771 62)⟩,⟨⟨Z613,Z3942,Z613,Z613⟩,Z1457,Z2270,Z3095⟩,⟨⟨(R u1 Z800 1),Z4024,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1647 1),Z2434,Z3437⟩⟩,⟨⟨⟨Z190,Z3718,Z190,Z190⟩,⟨Z1035,Z4157,Z1035,Z1035⟩,Z1860,(R u120 Z2674 120)⟩,⟨⟨Z463,Z3873,Z463,Z463⟩,(R u57 Z1223 57),Z2059,Z2823⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3962,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u62 Z1491 62),(R u62 (R u46 Z2337 46) 62),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z856,Z4045,Z856,Z856⟩,Z1707,(R u57 Z2490 57),Z3509⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3758,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1069 6),(R Z1901 u69 69),(R u120 Z2690 120)⟩,⟨⟨(R Z521 u91 91),Z3901,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1306,(R u105 Z2152 105),Z2847⟩,⟨⟨(R u7 Z703 7),Z3982,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1536 32),Z2390,Z3320⟩,⟨⟨Z892,Z4081,Z892,Z892⟩,Z1744,Z2557,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z4117,Z952,Z952⟩,Z1795,Z2610⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3805,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z578,Z3925,Z578,Z578⟩,Z1421,Z2258,(R u120 Z2908 120)⟩,⟨⟨(R u32 Z758 32),Z4006,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R Z1585 u91 91) u96 96),Z2419,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,Z4139,Z993,Z993⟩,Z1833,Z2649⟩,⟨⟨Z425,Z3840,Z425,Z425⟩,(R u71 Z1155 71),(R u71 Z2004 71),(R u120 Z2783 120)⟩,⟨⟨Z622,Z3946,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z4029,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u65 Z1673 65),(R (R Z2460 u44 44) u64 64),Z3445⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3724,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1043,(R Z1874 u5 5),(R u120 Z2678 120)⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,(R u57 (R u27 Z1231 27) 57),(R u121 (R u105 Z2100 105) 121),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z670 70),Z3966,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u62 (R u32 Z1496 32) 62),(R u46 Z2342 46),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z866,Z4052,Z866,Z866⟩,Z1718,(R u57 Z2499 57),Z3519⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3771,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1076 6),(R u46 (R u6 Z1914 6) 46),Z2697⟩,⟨⟨Z528,Z3905,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),Z2188,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z717 71),Z3988,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u27 Z1540 27) 32),Z2395,Z3331⟩,⟨⟨(R u27 Z900 27),Z4085,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1749,(R Z2565 u58 58),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z913 27),Z4104,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1763,Z2583⟩,⟨⟨(R u71 Z309 71),Z3782,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),(R u46 (R u6 Z1925 6) 46),Z2713⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3912,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u27 Z1334 27),(R (R Z2195 u44 44) u59 59),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z727 71),Z3995,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u27 Z1546 27),Z2404,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3641,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4124,Z963,Z963⟩,(R Z1820 u44 44),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3818,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u7 Z1977 7),Z2753⟩,⟨⟨Z599,Z3930,Z599,Z599⟩,Z1449,Z2263,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z786 u96 96),Z4015,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2425,Z3412⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z1002,Z4146,Z1002,Z1002⟩,Z1846,Z2657⟩,⟨⟨Z443,Z3860,Z443,Z443⟩,(R u32 Z1174 32),(R Z2035 u56 56),(R Z2804 u126 126)⟩,⟨⟨(R u6 Z635 6),Z3955,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1482 32),(R u105 Z2315 105),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,Z2480,Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3746,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1054 u69 69),Z1883,Z2683⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,Z1274,(R u121 (R u105 Z2109 105) 121),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z688 7),Z3973,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,(R u46 Z2351 46),Z3296⟩,⟨⟨Z876,Z4057,Z876,Z876⟩,Z1730,Z2511,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4108,Z928,Z928⟩,Z1775,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3787,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R Z2725 u61 61)⟩,⟨⟨Z566,Z3918,Z566,Z566⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2250,(R u120 Z2899 120)⟩,⟨⟨Z735,Z3999,Z735,Z735⟩,(R u27 Z1552 27),Z2411,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u28 28),Z4129,(R Z976 u28 28),(R Z976 u28 28)⟩,(R Z1824 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1142 71),(R u71 Z1993 71),(R u62 Z2761 62)⟩,⟨⟨Z609,Z3938,Z609,Z609⟩,(R Z1453 u61 61),Z2267,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z4021,Z792,Z792⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2431,Z3432⟩⟩,⟨⟨⟨Z187,Z3713,Z187,Z187⟩,⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1850,Z2667⟩,⟨⟨Z457,Z3864,Z457,Z457⟩,(R u120 Z1202 120),(R u120 Z2049 120),Z2819⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3959,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1487,(R u46 Z2330 46),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4041,Z849,Z849⟩,Z1701,(R Z2485 u110 110),Z3498⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3753,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1063 6),Z1892,Z2687⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,(R (R Z1293 u28 28) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2843⟩,⟨⟨(R u7 Z697 7),Z3979,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1533 u96 96) u126 126),Z2387,Z3317⟩,⟨⟨Z884,Z4078,Z884,Z884⟩,Z1741,Z2548,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u91 91),Z4114,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1786,Z2601⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3800,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,Z1958,Z2736⟩,⟨⟨Z575,Z3922,Z575,Z575⟩,Z1415,Z2255,(R u120 Z2904 120)⟩,⟨⟨(R u32 Z749 32),Z4003,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1581 u91 91) u96 96),Z2415,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3660,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z983,Z4134,Z983,Z983⟩,Z1828,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u71 Z2000 71),(R Z2776 u56 56)⟩,⟨⟨Z616,Z3943,Z616,Z616⟩,Z1462,Z2271,Z3097⟩,⟨⟨(R u1 Z802 1),Z4025,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1653 1),Z2435,Z3439⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3719,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1863,Z2675⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,(R u57 Z1225 57),(R u121 (R u105 Z2093 105) 121),Z2824⟩,⟨⟨(R u70 Z661 70),Z3963,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1492 32),(R u62 (R u46 Z2339 46) 62),Z3247⟩,⟨⟨Z858,Z4047,Z858,Z858⟩,Z1710,(R u57 Z2493 57),Z3510⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3760,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1071 6),(R Z1904 u69 69),(R u120 Z2691 120)⟩,⟨⟨(R Z524 u91 91),Z3902,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1307,Z2158,Z2849⟩,⟨⟨(R u7 Z704 7),Z3983,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1537 32),Z2392,Z3321⟩,⟨⟨Z894,Z4082,Z894,Z894⟩,Z1745,Z2560,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3629,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z4118,Z954,Z954⟩,Z1796,Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3806,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u7 Z1971 7),(R Z2749 u113 113)⟩,⟨⟨Z579,Z3926,Z579,Z579⟩,(R (R Z1422 u91 91) u96 96),Z2259,(R u120 Z2909 120)⟩,⟨⟨Z761,Z4009,Z761,Z761⟩,(R u32 Z1590 32),Z2420,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,Z4140,Z994,Z994⟩,Z1836,Z2650⟩,⟨⟨Z431,Z3841,Z431,Z431⟩,(R u71 Z1156 71),Z2005,Z2785⟩,⟨⟨Z625,Z3947,Z625,Z625⟩,(R Z1478 u125 125),(R u46 Z2278 46),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z809 1),Z4031,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u105 (R u65 Z1675 65) 105),Z2466,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,(R Z1875 u5 5),(R u120 Z2679 120)⟩,⟨⟨Z474,Z3879,Z474,Z474⟩,(R u57 (R u27 Z1232 27) 57),(R u121 (R u105 Z2102 105) 121),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z673 70),Z3967,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u62 (R u32 Z1497 32) 62),(R u62 (R u46 Z2343 46) 62),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z868,Z4053,Z868,Z868⟩,Z1721,(R u57 Z2502 57),Z3522⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3775,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2700⟩,⟨⟨Z532,Z3906,Z532,Z532⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z720 71),Z3991,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 (R u27 Z1541 27) 32),Z2396,Z3333⟩,⟨⟨Z902,Z4087,Z902,Z902⟩,Z1751,(R Z2566 u58 58),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z916 27),Z4105,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1769,Z2586⟩,⟨⟨(R u71 Z310 71),Z3783,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),(R u70 Z1935 70),(R Z2721 u61 61)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3915,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u27 Z1336 27),(R (R Z2196 u41 41) u59 59),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z729 71),Z3996,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1547 27),Z2406,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3644,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z972 u28 28),Z4125,(R Z972 u28 28),(R Z972 u28 28)⟩,(R Z1821 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3820,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u7 Z1978 7),(R u62 Z2758 62)⟩,⟨⟨(R Z601 u5 5),Z3933,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1450 u61 61),Z2264,Z3052⟩,⟨⟨(R Z789 u96 96),Z4016,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2427,Z3415⟩⟩,⟨⟨⟨Z162,Z3708,Z162,Z162⟩,⟨Z1003,Z4147,Z1003,Z1003⟩,Z1847,Z2661⟩,⟨⟨Z446,Z3861,Z446,Z446⟩,(R Z1186 u56 56),(R u120 Z2040 120),Z2806⟩,⟨⟨(R u6 Z638 6),Z3956,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1483 32),Z2317,Z3211⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4038,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1695,(R Z2482 u110 110),Z3488⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3749,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1056 u69 69),Z1884,(R u120 Z2684 120)⟩,⟨⟨(R u27 Z484 27),Z3884,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1277,(R u105 Z2112 105),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z691 7),Z3974,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1529 u96 96) u126 126),Z2382,(R u120 Z3298 120)⟩,⟨⟨Z878,Z4058,Z878,Z878⟩,Z1731,Z2541,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4110,Z931,Z931⟩,Z1778,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3789,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨Z567,Z3919,Z567,Z567⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2251,(R u120 Z2900 120)⟩,⟨⟨Z739,Z4000,Z739,Z739⟩,(R u27 Z1553 27),Z2412,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u28 28),Z4131,(R Z977 u28 28),(R Z977 u28 28)⟩,(R Z1825 u44 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3825,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R u71 Z1994 71),(R u62 Z2762 62)⟩,⟨⟨Z610,Z3940,Z610,Z610⟩,(R Z1454 u61 61),Z2268,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z4022,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,Z2432,Z3433⟩⟩,⟨⟨⟨Z188,Z3715,Z188,Z188⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1851,(R Z2670 u56 56)⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R Z1210 u96 96),(R u120 Z2051 120),Z2820⟩,⟨⟨(R u6 Z650 6),Z3960,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u62 Z1488 62),(R u62 (R u46 Z2332 46) 62),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z850,Z4042,Z850,Z850⟩,Z1704,Z2486,Z3505⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1065 6),Z1895,Z2688⟩,⟨⟨Z501,Z3898,Z501,Z501⟩,(R Z1294 u58 58),(R u105 Z2145 105),Z2845⟩,⟨⟨(R u7 Z700 7),Z3980,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1534,Z2388,Z3318⟩,⟨⟨Z886,Z4079,Z886,Z886⟩,Z1742,Z2551,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3621,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z949 u91 91),Z4115,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1789,Z2604⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3801,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R u7 Z1965 7),Z2742⟩,⟨⟨Z576,Z3923,Z576,Z576⟩,Z1416,Z2256,(R u120 Z2906 120)⟩,⟨⟨(R u32 Z751 32),Z4004,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1582 u91 91) u96 96),Z2416,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z4135,Z988,Z988⟩,Z1829,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z421,Z3837,Z421,Z421⟩,(R u71 Z1152 71),(R u71 Z2002 71),(R u120 Z2780 120)⟩,⟨⟨Z618,Z3944,Z618,Z618⟩,Z1468,Z2272,Z3098⟩,⟨⟨(R u1 Z804 1),Z4026,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1661 u41 41),(R u46 Z2439 46),Z3441⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3721,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4161,Z1039,Z1039⟩,Z1866,Z2676⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,(R u57 Z1226 57),(R u121 (R u105 Z2096 105) 121),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3964,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1493 32),(R u46 Z2340 46),Z3257⟩,⟨⟨Z860,Z4049,Z860,Z860⟩,Z1715,(R u57 Z2496 57),Z3512⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3762,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),Z1905,(R u120 Z2692 120)⟩,⟨⟨(R Z526 u91 91),Z3903,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1312,(R (R Z2169 u110 110) u122 122),Z2850⟩,⟨⟨(R u7 Z706 7),Z3984,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1538 32),Z2393,Z3327⟩,⟨⟨Z897,Z4083,Z897,Z897⟩,Z1746,(R Z2562 u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3632,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z955,Z4120,Z955,Z955⟩,Z1798,(R Z2615 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3811,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨Z580,Z3927,Z580,Z580⟩,(R (R Z1423 u91 91) u96 96),Z2260,(R u120 Z2910 120)⟩,⟨⟨Z769,Z4010,Z769,Z769⟩,(R u32 Z1595 32),Z2421,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,Z4141,Z995,Z995⟩,Z1837,Z2651⟩,⟨⟨Z437,Z3854,Z437,Z437⟩,Z1158,Z2011,Z2786⟩,⟨⟨(R Z627 u69 69),Z3948,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R u46 Z2280 46),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4032,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1679 65),Z2467,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3737,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,(R Z1876 u5 5),(R u120 Z2680 120)⟩,⟨⟨(R u27 Z477 27),Z3880,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1234 57),(R u121 (R u105 Z2104 105) 121),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z676 70),Z3968,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u62 Z1499 62),(R u62 (R u46 Z2345 46) 62),(R Z3261 u125 125)⟩,⟨⟨Z872,Z4054,Z872,Z872⟩,Z1722,(R u57 Z2503 57),Z3524⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3776,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),(R u6 Z1918 6),Z2701⟩,⟨⟨Z538,Z3907,Z538,Z538⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2192 u41 41) u44 44),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z721 71),Z3992,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1543 32),Z2398,Z3335⟩,⟨⟨(R u27 Z903 27),Z4089,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1752,(R Z2567 u58 58),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3614,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4106,Z921,Z921⟩,Z1772,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3784,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R u70 Z1938 70),(R Z2722 u61 61)⟩,⟨⟨Z559,Z3916,Z559,Z559⟩,(R u27 Z1339 27),(R u105 Z2198 105),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z730 71),Z3997,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2409,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3645,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u28 28),Z4126,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1822,Z2630⟩,⟨⟨(R u1 Z376 1),Z3821,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2759⟩,⟨⟨(R Z602 u5 5),Z3934,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1451 u61 61),Z2265,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z790 u96 96),Z4018,(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R u32 Z1611 32) u64 64),Z2429,Z3425⟩⟩,⟨⟨⟨Z163,Z3710,Z163,Z163⟩,⟨Z1004,Z4148,Z1004,Z1004⟩,Z1848,Z2662⟩,⟨⟨Z450,Z3862,Z450,Z450⟩,(R u120 Z1193 120),(R u120 Z2043 120),Z2817⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3957,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u62 (R u32 Z1485 32) 62),(R u105 Z2320 105),Z3231⟩,⟨⟨Z845,Z4039,Z845,Z845⟩,Z1696,(R Z2483 u110 110),Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3750,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,Z1886,(R u120 Z2685 120)⟩,⟨⟨(R u27 Z490 27),Z3886,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1291 u28 28) u58 58),Z2117,(R u120 Z2840 120)⟩,⟨⟨(R u7 Z694 7),Z3977,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1530 u96 96) u126 126),Z2383,(R u120 Z3307 120)⟩,⟨⟨Z880,Z4060,Z880,Z880⟩,Z1733,Z2542,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4112,Z937,Z937⟩,Z1780,(R Z2593 u122 122)⟩,⟨⟨Z315,Z3791,Z315,Z315⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2729⟩,⟨⟨Z569,Z3920,Z569,Z569⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2252,(R u120 Z2902 120)⟩,⟨⟨(R u32 Z745 32),Z4001,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1575,Z2413,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4132,Z979,Z979⟩,Z1826,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R u71 Z1997 71),(R u62 Z2770 62)⟩,⟨⟨Z612,Z3941,Z612,Z612⟩,Z1456,Z2269,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4023,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),Z2433,Z3434⟩⟩,⟨⟨⟨Z189,Z3716,Z189,Z189⟩,⟨Z1034,Z4155,Z1034,Z1034⟩,Z1852,(R Z2673 u56 56)⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,(R u57 (R u27 Z1220 27) 57),(R u120 Z2054 120),Z2821⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3961,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u62 Z1490 62),(R u62 (R u46 Z2335 46) 62),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z854,Z4043,Z854,Z854⟩,Z1705,(R Z2487 u110 110),Z3508⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3757,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1067 6),(R Z1900 u69 69),Z2689⟩,⟨⟨Z507,Z3900,Z507,Z507⟩,(R (R Z1295 u28 28) u58 58),(R u105 Z2147 105),Z2846⟩,⟨⟨(R u7 Z701 7),Z3981,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 (R u27 Z1535 27) 32),Z2389,Z3319⟩,⟨⟨Z889,Z4080,Z889,Z889⟩,Z1743,Z2554,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3623,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z4116,Z951,Z951⟩,Z1794,Z2607⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3803,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z577,Z3924,Z577,Z577⟩,Z1417,Z2257,(R u120 Z2907 120)⟩,⟨⟨(R u32 Z755 32),Z4005,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1583 u91 91) u96 96),Z2418,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4137,Z990,Z990⟩,Z1830,Z2647⟩,⟨⟨Z424,Z3839,Z424,Z424⟩,(R u71 Z1153 71),(R u71 Z2003 71),(R u120 Z2782 120)⟩,⟨⟨Z619,Z3945,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),Z2273,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z4027,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1670 65),(R u46 Z2450 46),Z3443⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3722,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4166,Z1041,Z1041⟩,Z1869,Z2677⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,(R u57 (R u27 Z1229 27) 57),(R u121 (R u105 Z2098 105) 121),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3965,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u62 (R u32 Z1494 32) 62),(R u62 (R u46 Z2341 46) 62),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z863,Z4051,Z863,Z863⟩,Z1716,(R u57 Z2497 57),Z3517⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3763,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),(R u6 Z1912 6),Z2693⟩,⟨⟨Z527,Z3904,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2170,Z2858⟩,⟨⟨(R u71 Z714 71),Z3987,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u27 Z1539 27) 32),Z2394,Z3328⟩,⟨⟨Z898,Z4084,Z898,Z898⟩,Z1748,(R Z2563 u58 58),Z3577⟩⟩⟩,⟨⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z957,Z4122,Z957,Z957⟩,Z1799,(R Z2616 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3816,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1124 7),(R u7 Z1974 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z590,Z3928,Z590,Z590⟩,(R (R Z1426 u91 91) u96 96),Z2261,(R u120 Z2911 120)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,(R u32 Z1601 32),Z2422,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4142,Z1000,Z1000⟩,Z1839,Z2655⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,Z1163,Z2016,(R u120 Z2791 120)⟩,⟨⟨(R Z628 u69 69),Z3951,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z821 65),Z4034,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u105 (R u65 Z1681 65) 105),Z2468,Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3742,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),Z1880,Z2681⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R u57 Z1235 57),(R u121 (R u105 Z2106 105) 121),(R u120 Z2836 120)⟩,⟨⟨(R Z682 u110 110),Z3969,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u62 Z1500 62),(R u62 (R u46 Z2346 46) 62),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z873,Z4055,Z873,Z873⟩,Z1725,(R u57 Z2505 57),Z3545⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3778,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R u46 (R u6 Z1920 6) 46),Z2704⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3908,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1321 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z723 71),Z3993,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1544 32),Z2399,Z3337⟩,⟨⟨Z905,Z4102,Z905,Z905⟩,Z1754,Z2579,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
