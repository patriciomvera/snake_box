import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2464014 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 139654620758136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128107132035269) (lf 15906709731)) (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 62128917192783) (lf 131407411962027)) (node (node (lf 6241361941) (lf 3506547) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 119311441764553) (lf 140203773452495)) (node (node (lf 8338730055520019054755) (lf 1523770) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5570617411) (lf 69825498701903) (lf 141304224653533))) (node (node (node (lf 13423149193) (lf 3490073) (lf 13423149193) (lf 13423149193)) (lf 4094009387) (lf 13893198019) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3195219) (lf 118208171548823) (lf 118208171548823)) (lf 1466531) (lf 132506252353737) (lf 13429788191944845393964)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 123709622395033) (lf 141303419363565)) (node (node (lf 56627600613411) (lf 1917034) (lf 56627600613411) (lf 56627600613411)) (lf 13758931139) (lf 17114587351) (lf 141304358887647))) (node (node (node (lf 13825851550) (lf 3408169) (lf 13825851550) (lf 13825851550)) (lf 8707709976289488486564) (lf 14832738507) (lf 15638257865)) (node (node (lf 101715094462613) (lf 3342687) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 1531274456545771588) (lf 16980484269)) (node (node (lf 12819095703) (lf 123155503644696) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 14899822746) (lf 811059)) (node (node (lf 31338833174565) (lf 126458065109076) (lf 31338833174565) (lf 31338833174565)) (lf 12027664488512367419458) (lf 123710025212121) (lf 141304224686305))) (node (node (node (lf 801725406134829203) (lf 3359035) (lf 801725406134829203) (lf 801725406134829203)) (lf 11745452199) (lf 7449731143) (lf 132506789159081)) (node (node (lf 10671595675) (lf 3391851) (lf 10671595675) (lf 10671595675)) (lf 104465954029718) (lf 47834326425623) (lf 69826438291535)) (node (node (lf 2617548835) (lf 131952670539816) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 16980353237) (lf 140754200363192)) (node (node (lf 97318121808009) (lf 136354475212896) (lf 97318121808009) (lf 97318121808009)) (lf 1035945575865450695) (lf 1859683) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 8560226109437932765320) (lf 15235326117)) (node (node (lf 810733705035423890) (lf 3375433) (lf 810733705035423890) (lf 810733705035423890)) (lf 131953275011240) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 34638710399027) (lf 136904298930391) (lf 8855513644349823500462)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 15235326147) (lf 12913153249393488019486) (lf 140754468831452))) (node (node (node (lf 147339658756124) (lf 3277083) (lf 147339658756124) (lf 147339658756124)) (lf 7315234853) (lf 5436448843) (lf 1612349146650951718)) (node (node (lf 14429642899) (lf 3490133) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 1080987069898670280) (lf 132507057873069)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 8265118743802991411352) (lf 141303419314385)) (node (node (lf 96218610196643) (lf 2080894) (lf 96218610196643) (lf 96218610196643)) (lf 14295834821) (lf 140202699579599) (lf 140754603065534))) (node (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 15906513101) (lf 132506789404841)) (node (node (lf 119309428007063) (lf 3490145) (lf 119309428007063) (lf 119309428007063)) (lf 846776247694688404) (lf 1531274456545656852) (lf 69826572574827)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 53332555767837) (lf 1851570)) (node (node (lf 31339370061833) (lf 138552693194836) (lf 31339370061833) (lf 31339370061833)) (lf 118210990497987) (lf 123710025179297) (lf 1157564759124345056))) (node (node (node (lf 46732801122323) (lf 3522875) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 14966989007) (lf 61030211084331)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 1540278906820018198) (lf 132507192090831)) (node (node (lf 3422871587) (lf 102266661453876) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 123709890928845) (lf 8523849851)) (node (node (lf 128105521225897) (lf 131956831289446) (lf 128105521225897) (lf 128105521225897)) (lf 40136939708425) (lf 7181459523) (lf 3514795)))) (node (node (node (node (lf 1122313) (lf 3227925) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 1663051) (lf 15906414757)) (node (node (lf 1237015) (lf 3490121) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 12684894365) (lf 3539321) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 136903762043033) (lf 1974385)) (node (node (lf 11611185315) (lf 136351925076026) (lf 11611185315) (lf 11611185315)) (lf 1613893) (lf 17114603743) (lf 1153060608667254972))) (node (node (node (lf 13691617436) (lf 3211553) (lf 13691617436) (lf 13691617436)) (lf 12684992683) (lf 5436448837) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 5704933395) (lf 139104127639757)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 14967087307) (lf 8892402629997261095088)) (node (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 43435608825923) (lf 53332690051153) (lf 141304359002361))) (node (node (node (lf 5570256915) (lf 3309873) (lf 5570256915) (lf 5570256915)) (lf 7449468971) (lf 8707854109071898132676) (lf 16712081641)) (node (node (lf 7969714099905612644488) (lf 3228003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308695) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 1297089471455674396) (lf 102265856147496) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 139100905971869) (lf 68725718556701) (lf 25233924152)) (node (node (lf 10920724719606218145800) (lf 128657222615126) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 127008023060679) (lf 141302345474265) (lf 3187075))) (node (node (node (lf 46732801187861) (lf 3277119) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 16040714443) (lf 109412288176133265261609002)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 139103322218653) (lf 8523833403)) (node (node (lf 8560118009301034123400) (lf 131957099724906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154248) (lf 1925347) (lf 3211529)))) (node (node (node (node (lf 145140367032329) (lf 3227927) (lf 145140367032329) (lf 145140367032329)) (lf 1053944578930204834) (lf 13893214411) (lf 129757540286628)) (node (node (lf 1252047977422446610) (lf 3342667) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12550840499) (lf 132506252353743) (lf 68726792478765)) (node (node (lf 14832607389) (lf 3391869) (lf 14832607389) (lf 14832607389)) (lf 94905178115550791936065562) (lf 136903762026697) (lf 1657386792662171696)) (node (node (lf 12148088997) (lf 1736788) (lf 12148088997) (lf 12148088997)) (lf 1459208065542299714) (lf 123710025162911) (lf 1720444884832075870))) (node (node (node (lf 148439304618014) (lf 3309861) (lf 148439304618014) (lf 148439304618014)) (lf 15906250925) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 10330428900450345598996) (lf 3162463) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 1744981) (lf 16175177901)) (node (node (lf 14966595743) (lf 1245208) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 14899970250) (lf 1007715)) (node (node (lf 15503515811) (lf 138551887888456) (lf 15503515811) (lf 15503515811)) (lf 56630151028807) (lf 1585320401457348640) (lf 141304358969569))) (node (node (node (lf 12013707411) (lf 3473717) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 6376005711) (lf 16712016041)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 88521290514584) (lf 117659019165736) (lf 88521290514584) (lf 88521290514584)) (lf 1135011022429847708) (lf 15101305037) (lf 141303956185273)) (node (node (lf 128104447402149) (lf 139652339056726) (lf 128104447402149) (lf 128104447402149)) (lf 127008023109831) (lf 9445746397716005191840) (lf 3260675))) (node (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (lf 1369155862660481064) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3359091) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 118761685827734) (lf 131407411994831)) (node (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (lf 4765294659) (lf 1826911) (lf 1711436586065690716)) (node (node (lf 32438747488291) (lf 136355548954736) (lf 32438747488291) (lf 32438747488291)) (lf 128106595147973) (lf 15504007363) (lf 3244301))))) (node (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 139654889193596) (lf 102816082665643) (lf 102816082665643)) (lf 128107668906181) (lf 15638225093)) (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (lf 97318457409704) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 136903762043093) (lf 140203773452463)) (node (node (lf 1351717) (lf 109963645616186) (lf 1351717) (lf 1351717)) (lf 6644359235) (lf 69825498701855) (lf 141304224653501))) (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (lf 7315234859) (lf 15772278987) (lf 1612349146651181126)) (node (node (lf 14429659287) (lf 3375445) (lf 14429659287) (lf 14429659287)) (lf 1466515) (lf 1008921229322191048) (lf 16175177963)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 136904298930329) (lf 141303419363561)) (node (node (lf 56628003282983) (lf 1966192) (lf 56628003282983) (lf 56628003282983)) (lf 14295802051) (lf 14967038111) (lf 141304358887615))) (node (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15906480331) (lf 15638257833)) (node (node (lf 119307280507029) (lf 3375457) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571364) (lf 1531274456545771540) (lf 9298240007368015970476)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 1810525) (lf 679987)) (node (node (lf 31339370061863) (lf 128657088397396) (lf 31339370061863) (lf 31339370061863)) (lf 12027736546106405347394) (lf 123710025212113) (lf 141303956250849))) (node (node (node (lf 1220629) (lf 3391803) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 7449862223) (lf 136904835670185)) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (lf 104465551376534) (lf 52232641372183) (lf 69826438291503)) (node (node (lf 2885984291) (lf 136350717116456) (lf 2885984291) (lf 2885984291)) (lf 1432179320012783646) (lf 14832803997) (lf 140754200232120)) (node (node (lf 128104984289445) (lf 138553498501216) (lf 128104984289445) (lf 128104984289445)) (lf 1035945575865442498) (lf 7181492323) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 8560262138234951729288) (lf 15906709701)) (node (node (lf 954848893111279762) (lf 3408201) (lf 954848893111279762) (lf 954848893111279762)) (lf 1466419) (lf 12396644407632502292552) (lf 1062978719843958954)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 123709622509721) (lf 9372026984762365821102)) (node (node (lf 1315075283132653602) (lf 126456320278586) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 13624729795) (lf 12913288357932668928030) (lf 140754468831420))) (node (node (node (lf 1417373) (lf 3440925) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 14429708439) (lf 3359063) (lf 14429708439) (lf 14429708439)) (lf 31339638579221) (lf 1080987069898653896) (lf 16980484331)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 9150593986187843240088) (lf 141303419314353)) (node (node (lf 11342766243) (lf 116561655005256) (lf 11342766243) (lf 11342766243)) (lf 14295867589) (lf 140202699579551) (lf 140754602934462))) (node (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 14832738501) (lf 136904835915977)) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163456660) (lf 121510599237829) (lf 62129856929839)) (node (node (lf 53328528793625) (lf 138548666662936) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 68725987057741) (lf 2039929)) (node (node (lf 89462576903014139050622984) (lf 139652204838996) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127007083520195) (lf 141302345490641) (lf 1157564758855909600))) (node (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 16040730831) (lf 59930565173291)) (node (node (lf 10671579283) (lf 3285391) (lf 10671579283) (lf 10671579283)) (lf 66524279119897) (lf 1540282755446259734) (lf 132507192090799)) (node (node (lf 6644097059) (lf 1474612) (lf 6644097059) (lf 6644097059)) (lf 17114325179) (lf 139103322218709) (lf 8389615723)) (node (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154308) (lf 7181459491) (lf 3547567)))) (node (node (node (node (lf 40134926082057) (lf 3277077) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 58829040083011) (lf 129757943185604)) (node (node (lf 47830433718291) (lf 3162443) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 132505178595533) (lf 62129722712141)) (node (node (lf 14832378013) (lf 3187075) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550665770) (lf 123709622493385) (lf 62129856946257)) (node (node (lf 12148056227) (lf 138550948364346) (lf 12148056227) (lf 12148056227)) (lf 46734143692867) (lf 15101321375) (lf 2089087))) (node (node (node (lf 385055) (lf 3244321) (lf 385055) (lf 385055)) (lf 15906218155) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 18143619768329) (lf 3490135) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782372) (lf 5839151171) (lf 139104127639725)) (node (node (lf 86441664369572614550798358) (lf 92369177608216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1548349) (lf 14967087259) (lf 9445818464107209818288)) (node (node (lf 15503532199) (lf 128656283091016) (lf 15503532199) (lf 15503532199)) (lf 47833655337027) (lf 53332690051105) (lf 141304359002353))) (node (node (node (lf 82814444134824463330082835) (lf 3375413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 1695823) (lf 16175145161)) (node (node (lf 7969822190145161576596) (lf 3309923) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819259559) (lf 120960776315028) (lf 69826572574799)) (node (node (lf 88521357631641) (lf 1376296) (lf 88521357631641) (lf 88521357631641)) (lf 851282596235411612) (lf 12839366271999003951132) (lf 25233924152)) (node (node (lf 10920724719606218129416) (lf 131955757547606) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 118211393151171) (lf 141302345474257) (lf 3195139))) (node (node (node (lf 10182981046451145187346) (lf 3309887) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695672361) (lf 14966972615) (lf 109412288176133265261412394)) (node (node (lf 1286173) (lf 3457393) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 122609976533143) (lf 140203907735759)) (node (node (lf 12013838499) (lf 123157382692916) (lf 12013838499) (lf 12013838499)) (lf 17114325151) (lf 139103053717709) (lf 8255266875)) (node (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142137864) (lf 1859779) (lf 3227913)))) (node (node (node (node (lf 110512261243017) (lf 3277079) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 13758980291) (lf 129757942939812)) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (lf 12148170915) (lf 123709085556937) (lf 68727060930637)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124557991190806554) (lf 119311307448473) (lf 13577312605488510795824)) (node (node (lf 12148121765) (lf 1753174) (lf 12148121765) (lf 12148121765)) (lf 1459212463857246274) (lf 140202833862863) (lf 1720444884832075838))) (node (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 7315628109) (lf 1071983720075411622)) (node (node (lf 10330428896601853558792) (lf 3211615) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 51132995625029) (lf 139104396091597)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 14899970202) (lf 1007699)) (node (node (lf 15503581351) (lf 139651399532616) (lf 15503581351) (lf 15503581351)) (lf 56630687899719) (lf 12986944728738600452128) (lf 141304358904033))) (node (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 7449747535) (lf 15638012073)) (node (node (lf 32437673615379) (lf 3457383) (lf 32437673615379) (lf 32437673615379)) (lf 104465954128038) (lf 1761367) (lf 61030076833839)) (node (node (lf 123156108132508) (lf 123156577386536) (lf 123156108132508) (lf 123156108132508)) (lf 1135011022027194524) (lf 16980386013) (lf 141303956054201)) (node (node (lf 128104984289447) (lf 126458870415456) (lf 128104984289447) (lf 128104984289447)) (lf 963883583378350274) (lf 9445746397716005126304) (lf 3285391))) (node (node (node (lf 99516339626131) (lf 3227973) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 1712209) (lf 130307900334283)) (node (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 999917878962077846) (lf 131407411994799)) (node (node (lf 15235080355) (lf 136351522422836) (lf 15235080355) (lf 15235080355)) (lf 5033730115) (lf 53332690001999) (lf 1711436586065690684)) (node (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (lf 119311039013063) (lf 15504007331) (lf 3260685))))) (node (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (lf 129204361732267) (lf 8560262142083443769540) (lf 15638225061)) (node (node (lf 117110136316053) (lf 3293511) (lf 117110136316053) (lf 117110136316053)) (lf 131953275027628) (lf 62127843418185) (lf 1071986469458690250)) (node (node (lf 85837127663781805736280084) (lf 3375481) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424494424216) (lf 119311441764505) (lf 9372026984762366017742)) (node (node (lf 29139809902627) (lf 116560715481146) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 69825364418639) (lf 141304224522429))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (lf 4094042157) (lf 15772246211) (lf 1612349146651181094)) (node (node (lf 10671546515) (lf 3391829) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 1080978823360118984) (lf 139104396091627)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 136903761928345) (lf 141303419347177)) (node (node (lf 1324083581899038754) (lf 2031736) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 117111747322053) (lf 17114587343) (lf 141304358756543))) (node (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 14027432133) (lf 136905372803303)) (node (node (lf 101715094462601) (lf 3408225) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163571348) (lf 1531270608053633044) (lf 1957999)) (node (node (lf 14966841503) (lf 128653061865496) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 53332555767885) (lf 1666398938913718322)) (node (node (lf 31338833174537) (lf 131955623329876) (lf 31338833174537) (lf 31338833174537)) (lf 12027736550504854511682) (lf 141302345490653) (lf 1157564759124410608))) (node (node (node (lf 29138736029715) (lf 3440955) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 14027448523) (lf 9150666052579047833768)) (node (node (lf 10537361555) (lf 3457387) (lf 10537361555) (lf 10537361555)) (lf 1515577) (lf 1540282755446358086) (lf 132507192090855)) (node (node (lf 6644080675) (lf 138549740404776) (lf 6644080675) (lf 6644080675)) (lf 1432213954964602910) (lf 16980353229) (lf 136904768684216)) (node (node (lf 128105521160357) (lf 139653010145376) (lf 128105521160357) (lf 128105521160357)) (lf 1646665) (lf 6913024067) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3391763) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 8560262142083443769480) (lf 15906709669)) (node (node (lf 954862087519248530) (lf 3424585) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 12396716465226540220488) (lf 1071985919098699946)) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 136903762043081) (lf 9372026984762097385646)) (node (node (lf 11342749859) (lf 128655343566906) (lf 11342749859) (lf 11342749859)) (lf 15235342531) (lf 15101321431) (lf 140754468700348))) (node (node (node (lf 1679517) (lf 3440927) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 6241755211) (lf 131407277777095)) (node (node (lf 963857191877664914) (lf 3408215) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538661834773) (lf 5839167571) (lf 15906726093)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 9150593986187843141784) (lf 9445818464107210014928)) (node (node (lf 127004935774371) (lf 117661166649416) (lf 127004935774371) (lf 127004935774371)) (lf 954875284611965122) (lf 9371954918370892693662) (lf 1153061708313116862))) (node (node (node (lf 3422740499) (lf 3309867) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 15906480325) (lf 136904835915945)) (node (node (lf 119309428007061) (lf 3162467) (lf 119309428007061) (lf 119309428007061)) (lf 12416606375) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 53328528777241) (lf 139648178307096) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 68725987057693) (lf 3080313)) (node (node (lf 10920724719606218145828) (lf 123159664394326) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 118211393167559) (lf 141302345490593) (lf 1157563659344281824))) (node (node (node (lf 46731190542357) (lf 3162431) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 13893198023) (lf 61030076801067)) (node (node (lf 12550660251) (lf 3375473) (lf 12550660251) (lf 12550660251)) (lf 66524279021593) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 6644129827) (lf 109963242962996) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 123709890928797) (lf 8389615675)) (node (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101424440460528091144) (lf 13060772241828601151522) (lf 3383707)))) (node (node (node (node (lf 145138219417609) (lf 3162391) (lf 145138219417609) (lf 145138219417609)) (lf 837765199746654370) (lf 1486230763086635074) (lf 129757943185572)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 123709085573321) (lf 62129722712109)) (node (node (lf 12684861589) (lf 3219847) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 62129856946225)) (node (node (lf 99517413531813) (lf 139650460008506) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 123710025162959) (lf 69827243532351))) (node (node (node (lf 647199) (lf 3277089) (lf 647199) (lf 647199)) (lf 11879686309) (lf 7315529805) (lf 1071984270166999206)) (node (node (lf 31337759301641) (lf 3277149) (lf 31337759301641) (lf 31337759301641)) (lf 11363464596172608782356) (lf 5839151123) (lf 16980517101)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 14832722075) (lf 9445818464106941382832)) (node (node (lf 11745419427) (lf 131954818023496) (lf 11745419427) (lf 11745419427)) (lf 56629748359235) (lf 53332555735073) (lf 141304359002337))) (node (node (node (lf 10134659219) (lf 3391797) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 5436465227) (lf 16175145129)) (node (node (lf 7969822186296669536392) (lf 3359079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259543) (lf 118761551593620) (lf 69826572574767)) (node (node (lf 123705863954585) (lf 109962437656616) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022429913260) (lf 12839492372788570325020) (lf 25233924152)) (node (node (lf 97318121824421) (lf 136353804124246) (lf 97318121824421) (lf 97318121824421)) (lf 127007486173379) (lf 9445746397716005191888) (lf 3219847))) (node (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (lf 1369121227842879528) (lf 16040714439) (lf 109412288167125515646877738)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (lf 16711622837) (lf 122060287959238) (lf 140203907735727)) (node (node (lf 15235063971) (lf 126455917625396) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 139103053717661) (lf 2072701)) (node (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 114912455614661) (lf 1859747) (lf 3178765)))) (node (node (node (node (lf 11275534473) (lf 3408153) (lf 11275534473) (lf 11275534473)) (lf 1417261) (lf 129206375243971) (lf 1892455)) (node (node (lf 118207768879251) (lf 3211601) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 132505178579145) (lf 68727060930605)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 136903762026649) (lf 1657386792661942320)) (node (node (lf 810742502202319010) (lf 1835104) (lf 810742502202319010) (lf 810742502202319010)) (lf 117111478853827) (lf 140202833862815) (lf 1720444884831944766))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 14027432139) (lf 16175145191)) (node (node (lf 10330428900450345598984) (lf 3277151) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916265447589) (lf 51132995624981) (lf 139104396091565)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 122060556288154) (lf 1007667)) (node (node (lf 1035923583082487970) (lf 117661971955796) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 56630687883331) (lf 1585320401457250336) (lf 141304224751857))) (node (node (node (lf 12013723795) (lf 3522869) (lf 12013723795) (lf 12013723795)) (lf 12819243183) (lf 5302214727) (lf 136905372803273)) (node (node (lf 1270031589472165906) (lf 3506535) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 104465954128022) (lf 52232641470535) (lf 69826438324303)) (node (node (lf 123156108132504) (lf 126455112319016) (lf 123156108132504) (lf 123156108132504)) (lf 1564735) (lf 15101304989) (lf 136904835801273)) (node (node (lf 128105521160359) (lf 128657893703776) (lf 128105521160359) (lf 128105521160359)) (lf 1035941177416278210) (lf 9445746397715736690848) (lf 3293443))) (node (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 6241394717) (lf 3424627) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 122060220711062) (lf 140203773485263)) (node (node (lf 12013887651) (lf 138550545711156) (lf 12013887651) (lf 12013887651)) (lf 6644342851) (lf 69825498701911) (lf 1711436586065559612)) (node (node (lf 58827831861283) (lf 139654083887216) (lf 58827831861283) (lf 58827831861283)) (lf 128107668906183) (lf 15772442819) (lf 3293453))))) (node (node (node (node (node (lf 141841429446674) (lf 3260687) (lf 141841429446674) (lf 141841429446674)) (lf 102815948431523) (lf 7969930299079227113608) (lf 15906660549)) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (lf 131953275027624) (lf 62128917192781) (lf 1071986469458690218)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 123709622509769) (lf 9372026984762366017710)) (node (node (lf 29140078338083) (lf 117660227125306) (lf 29140078338083) (lf 29140078338083)) (lf 13624713411) (lf 69825364418591) (lf 139104127525053))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (lf 7315267629) (lf 1053955576194228418) (lf 1612345298024710182)) (node (node (lf 118208171532435) (lf 3424597) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 1080987069898670284) (lf 132507057873101)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 9150593986187843240136) (lf 141303419347121)) (node (node (lf 1324114368627269666) (lf 2064508) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13758963909) (lf 17114587295) (lf 140754603065566))) (node (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 14832771277) (lf 132506789404873)) (node (node (lf 119307280507017) (lf 3440993) (lf 119307280507017) (lf 119307280507017)) (lf 828761849185206420) (lf 12544200348022960848916) (lf 62129856929895)) (node (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 68725987057749) (lf 1859763)) (node (node (lf 31339370061861) (lf 136353669906516) (lf 31339370061861) (lf 31339370061861)) (lf 113812943986883) (lf 141302345490649) (lf 1157564759124410592))) (node (node (node (lf 46730922074131) (lf 3506491) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 14027448519) (lf 1925227)) (node (node (lf 12550643867) (lf 3195245) (lf 12550643867) (lf 12550643867)) (lf 31339638497305) (lf 1540282755446358038) (lf 140203907735787)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 16980353181) (lf 1153058409375531192)) (node (node (lf 128104447385737) (lf 128658296356966) (lf 128104447385737) (lf 128104447385737)) (lf 44535120453701) (lf 6913024035) (lf 3482023)))) (node (node (node (node (lf 13020446866) (lf 3522835) (lf 13020446866) (lf 13020446866)) (lf 129204361715875) (lf 8560262142083443753096) (lf 15637979301)) (node (node (lf 954862087519273109) (lf 3457353) (lf 954862087519273109) (lf 954862087519273109)) (lf 3557187619) (lf 12396716473473078771788) (lf 1941613)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 119311441666201) (lf 9372022478413690945710)) (node (node (lf 99517413499043) (lf 131953878499386) (lf 99517413499043) (lf 99517413499043)) (lf 1017924579749298371) (lf 15101321423) (lf 139104060407996))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 7315497035) (lf 131407277777063)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (lf 33538930286613) (lf 5704933443) (lf 15906726061)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 9150593986187708924056) (lf 9445818464107210014896)) (node (node (lf 11745435815) (lf 123158724870216) (lf 11745435815) (lf 11745435815)) (lf 1630279) (lf 1843297) (lf 140203706269886))) (node (node (node (lf 5570224147) (lf 3178801) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 15906611405) (lf 128108608430249)) (node (node (lf 6789122479188201341064) (lf 3195235) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606359) (lf 120960776315076) (lf 62129856897103)) (node (node (lf 1297054836638056472) (lf 98967321215016) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 139100905971885) (lf 68725718556749) (lf 25233924152)) (node (node (lf 10920724715757726105608) (lf 126458199326806) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127007486189767) (lf 123709890961617) (lf 3162371))) (node (node (node (lf 46732801155093) (lf 3211583) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 14966972619) (lf 109412288176133265261609034)) (node (node (lf 12550627475) (lf 3408241) (lf 12550627475) (lf 12550627475)) (lf 1405189058262794264) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 139103322218701) (lf 8523833451)) (node (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477220814650114056) (lf 1892579) (lf 3178761)))) (node (node (node (node (lf 145140366901257) (lf 3211543) (lf 145140366901257) (lf 145140366901257)) (lf 1053937981860438178) (lf 113813212455107) (lf 127558517031076)) (node (node (lf 1252017190694215698) (lf 3244363) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1482931) (lf 132505178595529) (lf 68726792478797)) (node (node (lf 14832345237) (lf 3375485) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550600218) (lf 123709622493337) (lf 1657386792662171728)) (node (node (lf 11611218085) (lf 1638472) (lf 11611218085) (lf 11611218085)) (lf 46734412161093) (lf 140202833862871) (lf 69826438225983))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (lf 12685025453) (lf 6241755205) (lf 1044962122311188646)) (node (node (lf 18143619751945) (lf 3342685) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 12470386349580669698066) (lf 16175177933)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 14966939803) (lf 9445818463007429755056)) (node (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 47834058006599) (lf 1585320401457348688) (lf 141304358969585))) (node (node (node (lf 10403094675) (lf 3424565) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 5436465223) (lf 16712016073)) (node (node (lf 7969822190145161576584) (lf 3408231) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12013854871) (lf 120960574849172) (lf 69826438324327)) (node (node (lf 123705863938201) (lf 116559507521576) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022429913244) (lf 15101305045) (lf 141303956185305)) (node (node (lf 92919941079177) (lf 138552827412566) (lf 92919941079177) (lf 92919941079177)) (lf 127008023044291) (lf 8302034753247350751392) (lf 3227907))) (node (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (lf 1369155862660497452) (lf 16040845519) (lf 109412288176132714901618730)) (node (node (lf 6241361947) (lf 3506545) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 122060287959190) (lf 140203773485287)) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 9298167940976408625308) (lf 68726792364093)) (node (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 119310502125765) (lf 15772475619) (lf 3195149)))) (node (node (node (node (lf 13423018121) (lf 3424537) (lf 13423018121) (lf 13423018121)) (lf 3020251173) (lf 15772262603) (lf 61029808365639)) (node (node (lf 10671562903) (lf 3342673) (lf 10671562903) (lf 10671562903)) (lf 1532083) (lf 132506252353741) (lf 13429734148749316948012)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 136904298930377) (lf 1657386792527724592)) (node (node (lf 1368103) (lf 1884262) (lf 1368103) (lf 1368103)) (lf 13490495683) (lf 14967038159) (lf 1720444884026638398))) (node (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 13758980293) (lf 16712016103)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447573) (lf 51132995510293) (lf 16980484301)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 14765605018) (lf 811091)) (node (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 1585320401323032608) (lf 141304224751841))) (node (node (node (lf 12013756563) (lf 3227961) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 6375989319) (lf 136905372803241)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 101167016493206) (lf 52232641470487) (lf 69826438324271)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 14832804045) (lf 140754200363224)) (node (node (lf 101716705222821) (lf 131956428636256) (lf 101716705222821) (lf 101716705222821)) (lf 1035945575462789314) (lf 9445746396616225063072) (lf 3326211))) (node (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 62127843434569) (lf 131407411962059)) (node (node (lf 4093878293) (lf 3473779) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 123709622509781) (lf 140203773485231)) (node (node (lf 15235113123) (lf 139650057355316) (lf 15235113123) (lf 15235113123)) (lf 5033746499) (lf 53332690001951) (lf 1711436585126035516)) (node (node (lf 10994520702001000833058) (lf 138555109113976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119311039013061) (lf 15772442787) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2464014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230c2db4c05819a03240304c03915a246c47d4c01852e2ffe2f787488fcb1f944844bfd86661df25fdc2ed0ea52fe65b2890497ef12b42604bf585f22eaa5f9c6c90f312fc617c82de97df0ccc3c74bed895a130a3fac029082a0d5c3fa4beb895a28563a28a150ea52fa60dc863a97cf06e431b4be58ab61e325f1c4270a812f863d9878a97bf1ecc3c44bdd954a0aea5edc6d70c452f662be879897af122438b4bd58776189a3edc6d70c49155601487fb0fb622d42aa4bd38af214e25e8c7c10f112f3e14b82c8979b1a3c3c74bcb895e12c451a43e987d202ea3e9c9150fa528fe51f8038979322241f54bc78cee19c42178414978b01ac15a4af580de2bd2516ca2d11a92f0e0cf8624978315e429d4bbf8fea00a25decbb10ef9286650c8908977712b45dcc06f09851f4617587508f9f1f443e74bb7877613925dac74d00de2ece48787e909852ec6584891c975f01bc15a48938ed61a443bc87e38fc624621abc91311250d561ab802b06a92eb63c6878b0aea2c4a5d5c1b303e12ea622484450c252e9e37881b70c692e061ec8b80974b112c1d64ba387ae18cc27e86f10dde2e860558040973f2e7c4d7850913592e7e286851f13992e763788734973717bc30b4b9985ce004c05f4b978a8214e427e805b0ace03c25cac4f707f613f2529c56714a52e4e1e9838e90ab0f3c3194841908221525c8c50509f12e3e39b825f0e59229626288a50fc71f8c5c6c9070e992e2e3ce8b8992562e1e585874c911f23d44474ac5958a1d325c2c297058d2e0e486874c97031bbc3194b7f8d1e184a5bec19f0c752dee1d484d896f32b3c4834b77847600c25bac6cd16b12dce17d876296e3067c16f4b6f8ef22db6560891696d714443b24841923621025b4caa709c92d9e48588ae96cb249c4554b638d561e3a5b0c03906c6201c475887096bf067c3144b5d8332195430a4b5b8bc62d661dd862296af17c43a44b1b833219542f886a30c2922e622c8b1a9017244c45c47e180721f844054b55900e1f6c45e858896a70ce418a4b51891216f2444c8d5124e22225a7c0ef0a812d36452891b11892d2e3a184c496930e141ee4b4785ea1d925a2c3490f1d2d0e077833096831adc0184b3f8dc21e62421c90b10852cf61d4861296271aec5894a17942e215a59dca17114d2ce632c8760966f146459ac6570ec92cce0d9863494db0a7c5364b318afa1e72597c5a9165b1c043d34b2b87a218ca594cac11185207658c881c964f099c02047e58fca231a592c6450ebd2c8e1d7862296430bd43b14b1f8b022c762de8b1b88b61e6258cc91b10a92c5e5588798962b163427b4b138d7a00c2588c90f1043232c41045978b2e1eaa587c65d0ebd2c36199832a8c571b5c3154b0b8fca2422411c91310452c263f289090e9d2c1e3ce84630f352c1614c832a904b24544124b0389ca11843cc4b018da61e6257fc34906552bf614f82dc95f70b0430c4af9921a236c3124af7875600c257ac4ad0989211614b82f505b91f9e3f3884495e7167c578c4230a812bbe3608030924b1fb4492879895db0f5c27e4aeb920e2ba648d891895cf140c3b24ae58a061d8a571c7e311ad2b862d184fc95bf2a941594add884a150242ec5570a751fae3f5885c95b7142454f4ad9920e1d4256bc29705e20b7a3f4c7e911512b5615b88a915a7232c42d4ad191162b3e48d88a4959b2b044444acb85fe1d92564c6cd158f1d54562c79b15872414560c92712492afe3aa8abd8c462aee54d89049573242448588f0956f168427e4ab58772188a558cab1124920f6481883c95670c4c430c7ed10c12ac63f689050ea51f5601c87d510052abe31f875e91231fa44484aad8d561e2a555c5190ebd2aa61df84e508c6188a3eac7d5104a0372553c8af121624aa441c90311052a963a98a6f94de2152551c29705ea0b7a550c645153f1f0c3af4a9d851a0ce41594a9b924e235254cc44b006129fe2208a7e952f140c27b4a958c2e185422686b900612a4e30b8615089a0eb2548c47515112a3e381847500812a36109868c9517245c46fc92711bd2a261358040950f1edc3d34a8586d61eba541c6c713b52a063c6834d069600c435f878894ff110c3c44a7d84060cb253dc36f06da010253cc0ef001e17cc3a44a778bf61d2253ac5f50e9129ce3798a718f661e9a537c91b120d236e47a88da943b28740034a6d86d60caa535c063098529a60c1861894cf0a7c1954a6586de16ac3d74a638656051429d4a61801e297e077853a94af295c4554a5d8b4e296e2d2804094b317dc3a44a578fda228a52ac6190c2619640ce4a538aca00c2528c34d0d61293e1528a4d854e003a525c6870d1a08fc524c4430061291e3d887aa948b107c0184a4381de003a520c6fd008128fe4018a3d80521f543fb4a3b8d8e18923e7c7cf000d28e62fe84250d1528de2ff800e946b001c01487cf12261fd2519c7b10f4d226e44d880094630a7c1944a2f915628b63f68a2b920a1d3244dc913113528a61b583288d631acc3588030944f108c512c5a50a71288e3a38a0c94430f4427a4a1f878e10841c74a1d80721f4c48a88029437200c01c4a198ef2285e3f2891c942b23e4493890494270e241c3868494230bdc06b4a0f814613e2506c1b30c6d282e03f84d49413021426a4a078332185a502c1090061) (ReplayFast.packedGroup 6 0x60269ec1b70c7534ee1098cf70d0d34e667b86849a6f00fc2378d358d1a232c10a4d338c8e18ca698c76d0ed62632254c469095134be23983e28fb7178c3ed4d2d93ee27f44f78d2b8d8e19ba694c13f01e1349e2f888eb1229349623b870d1a4700ec2d64d218bfe347e14d87489a3b1c8c39286849a371db43b48994974717f43a44a83828602b2493c5f90c65246e54189dc922b17c41d1842509ae1a14465853f0d5a2812489c3a3001d242e26a8117099d23ae2af88ea920702a416e490187460a8400748ff8d0e23f630c88bf82e222fa47dc2fb126923e62f886870c2a05f445f48eb8a62158c465803091cf192c3b248d385422346151800e919f17c41d188cd884a0e3a465c68504661a3245fc22f033921d62fc8ba2805321d4014400790ea001a01cc8bf00711f7645f87dc910b22fc44247fb91d61fea3efc8eb0fbd1f6647587d89013240c40447d792061f5a42fc90310bd20de48188369033240c40c4811920620423f9c9030fe517b648a85ec896f245425b48b3922a239a44ac9151129212648a8848901b244c406486d922621b2423c913108d20ee489883a902b244c40a482d921620b243bc91b11f5014e48d805290c7246c431482b924e20aa3ffc8770ffd21a643b88689143232c459474592021d12416c8fd0e8920ae47c8744901f23fc3a245ed919e17b2406c8cd0bd9202646885ec900f234c2f644b7914212da099c82d02650416415810480a7203402947ff901e014a01cc80900711fee403803880531ffc01447f98ff200a23efc7fb0051001e3ef80068fbb1f7400347d98fb2001a3ebc7d7000d2a362ff8a8c985b17e46164c2b8bf230aa67ec5f119f934663638b5a8c57178c3154cb1854232c2667c303199d2bfe14c8afe974f17ec5d34d178ed21e6a606c6571819322621f8c889a2b19643b24d13853e32ca688c1190aee343e017835a9a1b108c29c4d0b87b218ea684c4230d09341e397846b0e6d341621185f70df21a12681c01b081923d6211847891cb23d4472491992321d42680c19703e52ac65588c7c99e324145608bf290af242c42b48e1832e1852401c91b11c11fde3b48cf30dba00e440189150fee33c434c8697005133fe1d3861a99fb1ab4342843f0c25246648c890699f704fc1954cf980ca02e267bc6a70d5200c267ac20b065120064008038998308cc10b439b877633021bcc3f107e60de41cd4cf38a9a0d043be4cf18ef61de41a0833f0a9600a2677c5830f3933b60358341056933ae08082b496ab2d5401c47fd805222fc3fe4ce9970e23c2673c68f0c3133963b58ce38d221dea670c77d19bf2ba44564cdd875e13d265eccbd0e2d336e5f98b6d96da30d266cc7690ef51f4e3e9800690f7240c43d48af921622bc2734cd7875e13aa66ac05702120232669c01b019d33460bc81770651333e00d852501ad246648d89190ef5333637b87ae915722ac3a64ccb8dae1e6244dc89b007133261098328998f0a641944c57854e315a662c5a10f5d3306660862298471c5c46acc2311a9330e331876499831cfc2744c27893a1cc2484c39f081122ae482892711562424485892b184e1e6265fc719197b1dec65dcae911dd32e61d3861294970cc4194810b14952d0635c8b40996f09d465ac0391002213a43fc91310fd32ce0d982da996306e41714caf8ac21e34656c53b0a7208fc0858a7f006132ae1dd874d17f213aa633c91d118e1534633877c9953161c3ce4be78bf62f9a653c369152132962ba85730061328e2b7857100613286016802f06a5327e0a28374993b122436386910e2d326e16382c3022a022a64cc449094523ee47d8744992f0f9c2db4c95831a1852649c6f506da1ea2648c6510c35323e11b8352991b140c2694c8b87762b8e3a28ae30c452006489880099130e1c2134c87822a2c4a601c74518061392642c7cd0f4d320e01c8097100e23ac40d4c81851a0aca63fc7b70ebd31f63b48bd898f71da43bc4c79833e189a63bc297058931d65bf877898e70a7c1714c718ef231be59d84c0914f242c4534c6d8ed23122271c4e307e1207e485881e98d72474446c90b111931a62808a2098cf03ec2dc4c658016016c5f14c638ede1e6a341c68306613186363862298bf0a8c0784c5d852e1d2262dc6c50d0d312648d8c4898b30a8453a4c5780b60caa62ac7b30dda1e9a629c4e50c46314646d88b0989f301c3cc4c4d85322d5a625c63f0c69312648c8778988f18143a44c4582e61862621c2d50e913106496871d11e723d44794c3f877612241f54b798e9a2de42604c3d853a1d22569c5ef0332190c30b48a991522b4c15a4c3b8d9a0eec5b48798900b201401c4c39877613a255ecabd0e9930de31e86129193232c4644c358ed61a443bc4c33801603bc5f14c31853e1d22617c6e70f5d2a2e5458670985b0e8c615c6130c5a0e3a614c09109d5309e39d84e6984b1db419c877c9847249c4764c2196da1df250cca190e9d307e3668b890f31307657488c498370bec06b4c1985421d2260bc6c70bc6188a60ac07f05912e460518b908d031a041984c1397122fce3b78bf298230a7c5ab47e598121f943a64c0f87a2192c286840c981b14343b24c0b80de0ada604c4890b6d2b8e57188fa980f24ac46cc90b11b12ece5d987529187028c06b47ed8776122427288ab0fda)) (q (ReplayFast.packedGroup 6 0x16ec6b1828d1bf215e43cb8dff1c0a2194703878d06660c54704c0d90a75381e2b38e069bff0c1c362828d0f161e241998ca10ace32041a98853046e08c4430831501b237fc36289a30d921b344d0899f0bee1a1a6ffc72f0e66197425184650a8137e64a98d631bfe38144958df89c0f2c4c3588ad49c0b215c6408e018666379c3c64dff8d8a0c1c3c587890666150c2b38c8106a6214c42d821d046e2b04464879d06c20d7c6ff893905f637dc3b04dff8b7216dc0a6847b09021ccc4d14d639ac606240c28dff0af237cc0c186c5060e1e2c3c4856706a608dc6fb8e010c2a268c2f78e038d9a267a700c6510e5d37fe1468df70ec20bec49c8def1bf31aac35a89a117e6268a6f7c78b0f120ccc2a18dee9bef36cc32886cd134537be03782b510b61fa44648bb9099216e42db8db7029a10c45df4d639bde358c35586b515ab268436489a28b77254c2dd85790b0616042be8df91bee1e6c1af828d13361fec6f8881b195a01bc2a182b715aa216c2588821013202ec00989970a1a37ee32b875e9bef24ac42b8df69bf316ec2be85810b0615e44a98185031237e46fd4dfd833e1f6a6fdc79b06be0a344cd8805143636f46568a530d821e2c1998df100de0ad442d87e9177212bc25887d69bf316ec6f7c57d0af237bc6f9cde7195937be4958857051a1e2c1998df3056916ee4a987991256215c6cc8def0b7637de6408df5866637b22ddc3610f32061449588571b322df4146892f119224a44318d631bce1aac35a878d1342268c1998de5056a0c54034811f0fae1fe42a284870b75358e1468d629bdf37bc1af87991256215c5be828d125a23cc6b1868f0d6a268c24087169ac724ac42b878b0f120ccc2a182b51ac637ce037899b1be324e42888d689bdf1e64495892910c6215c5be828d1bda0ccc15a831500d201bc06e8829104620bc0a7892f11921f7c2a285b89bdb1e346f3878a9bd714946b24de98e321c5c13884809bcf1b045294de5895e17a44164dcf8bfe08243434dc3895a139a634c85f05dd2df6146833700e20ad225bc771135101ae6e789a680a725944ff857d0b02160c2bc82e90e9e241c58c8dbb121a1f9c146806b00a50c3615a80f5062901ae4eb896513fe0ba44e4830d16320adc36289d7139236b44a5806500d627d42f8874905420a8c5be800f13da109436686850d4627ea035c9d713921b7c0358a1b000a17ac25b8876861b25944ff82e9030606144b28de500d736b44a586d70d921b7c4f68801007231a4427883f137209dc0d3801303a1014e4eb896513fe2724174874f120e2c646dd890f11922414560890d11b61f9c4018863051a1e6c1af8a1b100200e46d6884f107e252c02982b3056a0614032806b1bbe1f4c51e84130bd221dc337838108761a4c21a862304ee16fc0d380b703a1014e4eb89c91b5a252c3cd835f14360d744b289ff163236ec40182e9051a0cdc186830b147a014c15b80651b8627d42f8874905420a8c0078377084a35e43e984b707ae21dc2f389ec9b8710bc2f48dc280a70a340c182b100a637964fa85f10e920a84151800f074610946bc86170c320f5c1e486a30cc9014e401842f0e7e17a42f18dc313da010c02980911bc713f46588de187ae003a217c671085e19da5becc69137236b415082a31296003c00983d716fa073a6cfc6170c2605bc6cf4ddf904a212410083191bbb011c06e4dd58bde1a8c6ea4ddb8be21abc30c4dd980260fca6ebc5ef1bab18f430a4dcf9b9e26626e9c14f0b75374617489a49b9f0c1c2b0878d0f1208fc1a98cad0216045429f84d708de37363558c889b9724ac584cb09134937266a58b088fab09443ea4cad8f1a32b43c44caf8ac21e343c4823f195e1aac35f80310216045429f84d71b8f11bc6444dc59b820c526e1c5eb0fa6286c1af86df0f35370643489309b7f18fc32889db0d9a277a6dec5490a8a28f26ddc2e91b330a346cc4bcb830a06245e54db98a222dca56ac2e700de2b545dc4db7895e12c43e74db58a8a36926d9c63f133d36c63c5878d0aea1ac26d7c5030ebd36b62828dab814613da6d4c1a3034228726d3c14b100221e26d2c4830b6d368e1c88da18c2e184c6cfc23d0339367635a872c97532ea425147918f22134a6cdc0a305b9366619a8189056505860e981d102c2069a6cbc9970912268a6cac9f1091226ca6c9c357177d1e4626780630c160ad419987909ac712b4495892f114e2d9c6b1882c9b2312b461d4d8f987626e26c6c5e31b170eec6294d898ca218526c3c63f0cae26c26c2c0dd00e620444134d838bc61b5c43b8d8192521e626bfc47507b535f62f7863f0c6535ee1388a3e9af30e8c1c74d778bde184a6bac467094535ce138871c9ae30d841af8a3e9adf1d1c16e4d6d85d21d3a6b5c6450ec135a63b182fb1271359e28e8b72902f1f4c40b80969acb192c3af4d639192139443f85b69ac30e64003887c90ff0e0c22b84c3098201a41f3843110fd357e2928b72897f12fc15c4d5d851a21da6adc2fb0ec121fe1cc887910fe1f3c2f383c29ab30d7c6414d57854206f26aac8771251354e0a787df106935463eb88969a9f20bc0a74d4d8b722c7c2a28a3e9a97254c174896a9a9308143444d478b5216ac0204d4588d211cc2064d438426292a240c487090228fa6a0c3ff08061cc269fc26504d2) (q (ReplayFast.packedGroup 6 0x140c28e893e802f219c49088c9122e2b0443088571b320d7c1b080170b0237c445c854b1aa616f200bc33910ae32040c2828d056a366442187fb0072201450d8813106a20fc42887f3147a377c039814f0a9601242df882d0902120c2f18277002e069a433c33910ae32040c2828d056a36641af8361184a33cc3bd854b1c8e2efc51e87df108e20c4409814f00e60124400882d0b0216cc18c886710d223244988b1c8b6719ac10040b390ca231c48e892b16122164429885b0fce20847208c250a960ce43bd8cf30b661e645b283390ef630942a58cf306be0d843fb86211172118436985bd13321e6467c8189044e386c4cd84eb0166074a70dcdf71b5d33e63fe88e90d3d18861af83610ff6286c41486208b670d7c1b0828d0b0215f42d987fb143620a440d8a3d04460c6406e8e1b19f1390658488590fce214c48e8c250a96150c19c877b19e624ac432835f06c2390472c8e3f0f321886612854b06721dec679835f06c20a3451e87f70312088c113831901ba01440008003105618842f64e5f927a381c4de4b09923a395a1d8c3b11612247272ec3a90c35245636e820087db1b5c13b81a7834e07421d8cc2519e6150c2a5891510ae22345b38b0b051a36643ef881306720ad40318a3d06be0d843a889c71436160426984d707220ea44db847d1cba01940098e5307620fb272ec9c700e6252402480450a0a139c4ea49159cae1fac488892b10ca0ce43bd8c250a96150c679835f06c21d444e38e590f321b143fb89f30be2245472dc8d30e9139661af8361051a0ce42bc8581143628f41118e090631395e4958865184a152c679835f06c20a3419c8c811b32391c0c28a3d0ffa0c6450d884d0b0208043fb87989c9b0d7c1b08e4c9cab0ea42674e5399023664728c1851469393e25a804b09cd39363a889071632366451e8a1b0b0238fa725c3a3099d188631081cc9c931b4c34f4e47851a366415a87df008e20a406e4e458fd624446b14e3f9256231c4188e3f1435390e5528dba9c8324ac463882910461fec41785811c7f22e40a785bc9b7336e44d44e39824616e26dcc06b060e346c6dc8e39133919b6146891d122e215c4168861062a0c4c0b6866d0402008c0c480dd00d20ae271ac28d067238f4583892b1252215c574886316fa366461283150a9e38d44118bbe9c7b0a3419c87fb100220a471e8c250ef6153c2a88bbf156736641118ab310a538f6146891d122e215c4308e35062938ee703899a9c73151c612891715821e742c085830f360ce414688610626094418a891d10ae229c71587fb143620a406e80710572130c0b18e1c9c6f01c415c4e29830a38a271ac28d16fa0ad403480dc9c6701c4716c2b90986061470e4e2b896201a42614db9860e01ac68d8e2d1b722672407c8db101d2c0e2c28b0296d316145b48b3e9b73254c2a38c25122e2b0471582e7127236e46ad899b1bee31f2716ce2d12b6258c2a387e3184938b61af83611c5a2784718c2e90e9e38be174828d0672241c4828ae91632218c612877b1b7632045be82b50876061403484bd177e1fe43eb882b1046211c2f480dd04020c62716cdd11c57151c61289211192245c560891d10ae229c1af8361051a0ce46408b7d1b320ad40c280691c530e546f8c5811be10e564008395143501ae035896a9c4f17dc31d406d8c8e2caa033c801143636f40338e1d1765019e0368067072b2efc1ca87d29c4b15f46e1406b80d62672711c5ef0be2276c36b89dc9c432fb421b84c480d701ac4d34e1f9b7a2ee470ec4af09621f4a70dc04b013138662f886149c2f05dc10a4d5986c23562703c5111b5516ee3a88907163236645be890f119224145608771030a382c703836106be1e5c6a6406b80d612dc2dd4e158342005c0e745bb8b7626a26f7c4ad13b116ee2dd8def1c2a352c4b14e159bde16ec6e84e139bf213f4706c59f008137e61ec80409a9b37e40a78d4c83970a343a8890716320adc03780691b322df448788c9120a2b0448687e710c61e6c3ce85830b0238346f9880114361fbc417884f177e20946de814f01ba16fc18d8483090e059c00b8277039538463f980169c1f143c6d54e0d849609540e6480790ee13141be88069be71d444838acf1be5382e3a8890515821e742c085830f36241c58c8b7d10c62b3c0c2828d1c16218c5678189030a0a342a28dbd17961ff450d88770dbe1b8c128880706fa0c4c15884c49c1737fc70584af09820df443b4e0b8fb21f5c414880501ba094418d4e078ea2241c58c8b7d120a2b0456787990f36160c2c0835f1be720044028a1b177e36f41ca8dff0fad37be2dd89531b9637bc2bc85830b0215f44d2899b1c0a1e5c6f98751120e2c645be8863051a1e2c3c483330a860c541898dff0fa938163a88907163236645be890f11922b3c146879b06be20044028a1b105e2efc6de83951bfe1f5c0c282b700de380649c814f014616fc27b84830a1e265a6ffc4b100d22eca1cac4af072a13026f7cdcb051a1e741b0835f134a1d44483890f163223245be8d991a9a37e40a7806f1bde380415a4df9905e20c44008dbd1be322e42db4def80de0adc0c28dee9ac71d444d245bb92a616ec17282e71ac523164628c089ac724e46f88d690a4a1d844cd89970afa358c4958df70f31358e2568b6709ca0eec6d945bb92a6) (ReplayFast.packedGroup 6 0x19d2724c5011ca9390604880ba9c27024c3e984b310ee0e0c272488380a6019c174828d060e158429d88830fa2241c58c8ceb0ee21e740578e3f09ae1f44174890716322f14486888f1b4a1e6470983a90a5938fe08480570111384e3b88501132e004c7098aa51ae1220e17487710f3a0d7c1b08799051a0c1c49c87511b4a241c486890f16162c6444788c919d6146c4cb8e1b1c9a38fc4418483105e16dc400843708c20faa70dc7710f3a0d7c1b0828d066e201c07c82b4910728f40a784830b79014e4d2806709721dc4029895311060bac3a88907121a223c03387711b4a386c3cd82eb16322f1443185790ee20a34183856119d614ec06c831b062a0ccc3c782510af2158429c853b0afa16042c18e4114361ad442489d30d92274410084250d62057c721c0e5001d39061288501132e16042c185791436384c51e4e1b9b4a0bac3a889071632243444782eb178a15e4146830719d615f44cd85011c3538a638887ca9c3715e42b0853b0b02265c6b88e13815e004c24183f107e60ebc1c884fd09ae02a4084808899d7158426784d30a7614e4031810900ae03c41c3843f056a00f419984270d621e3a441c7d500cd201e1468cea8fab15f42bc89391b5a266a033c067133916ee14682b5062a0c4c034812b0fa9072e58e8e13086628f2082c35f06c22b3c3b88b1d1ab20e5440287fb147a001444188bd0b1212b427488770982179c1cb83c280cf04140e589530b7626642a48545134a01bc17387710f3a0d7c1b08799051a1f446d28907159e2c6415b818500ce1ff459f86dd1796201a2ddc5bb133133ae19b8cea8b7715244d287710f3a0d7c1b08da50b75072e0e589529aa7352c3a841cb9aa6072a709c797163a1c5c21d8a3c8397072c4cc4e0b9436212410041cb934a16046d28dbd163a072a702c201063504160828e0512a626643b8879d06be0d844d287710fa2019c48788c91be138166a989529b731aac30c4d539aa626625e2c28d066e2f126a9cd531b722692700c849104a0a340c282011c3a387c18d88a301ba20ac00185ec9b7301bc1738771051a1f444838b191c160ada6a9c35f0b02160c03389a49a9b1dc41468acf163238ac6cc8e29056d019e03782e7051a1f446d28907159e2c6415b818500cd04164a98105133235344d24d4f81460b741708cb1054606ec0078e1307ae2b826a6c7710f3a0d7c1b08da51aa616ee6b6890f11923532082c999020a26940e5c2e90ee216ec0e541059b7204146a74db9961635b44d241058afa354c4a4810513a9354e174875114de2df2082c071066e0d742bc80a309ee143c0108d53014613f407982dd05420a8c04680cf0292041406c85410716003a6a7c8c71a9e26946d2c2e91c85353e2be8d4f1335354e17287970b02160c2bc87711c0a26926a7c35f0b02160c2bc8b1d100228f44178e0099db0cec3bd822306252c761b0835f14352a9645c846107e1005e00b896a91f301f408d48b7887a128a45ac8f90e91219e3ce892915d2219a07ccdf10b72200407c8d4e802f005c4d44127824e012c06e484384920742420ca1b08fa0edc1f8481d8252391a00bc0171339154e1468339184a1dec21d884303a603dc0808315056a215c43240bf851a0ce4612877b087606240e980fd020233b440e80be83a7154c3ef88b4831306246cc82271082074a059caa5056901ae21d8553116e390c01440179b7201ac00b80b312a524563fc830d906e062a0d3c033040102ce1468339060e346c4cc830d05d20b9c059879d125624a442b8b6710c60c541898ae9051a0ce41838d1b184a33cc3bd854b044626946b48d53034d02ce2be8b1d01662522186c30d1229219e433830d851a0ce41864915851a0ce4433891d122e215c4308ac1056a0c543ce80470b0603744138811122a01ca433c28d067230943bd854b1086219c3ce892b125224bc40f885710c6232464082b5062a0c4c51e8bbf0fbe06140238e47113a211c4098033006a049c08f807304021a442de80bd002612326a9cbbf0fbe1fe441188131c9e01cc06e82b9024e061427584e707021f5a186ccf3123a245c42b886106192ace6798a1719d924562c08583051a0ce4433891d122e215c4308ac1056a0c54189879b00ca1f52433c5810b060a3419c8c250ef6152c4218a3d0ffa286c47488670f3624ac494885710c6391c18a48678dbe1b5434f4843851a2aca00bc01712a50fb62a58da4809f13ac272804f012d005e6dc830700d6346c00b83ed13320b9c6b4851d1271011602284b509cd104e2f8861887db01ac1838d1b1b72374400b43b183120ae205bc8311436053c23e85bc816715e42be8dad13a9005e1d880b3002e0ce41468857056a01946768c81030a3664421835f06c2219c48f8917124223944308ac11192104c3cc80b71c8e2efc18c8847122a200205bc79906be0d8414683390a9637c42dc85b70072286c05b8481107e21441f68dde88270d7c1b0828d067216043cb880514361f5c51e8ddf08261a5c2f4866e90cf0ce41468857056a019467680631b3232041af8361184a1dec2a58e47177e1ff4729880111d21604433831910d224c43cc87f71c91219e42b8ced0a962efc4238543030a16cc41684b3133232344cd401790ae0ce414682b510ce248446480170a9a03e42dc85790afa397c58ecd69034f)))) (q (q (ReplayFast.packedGroup 6 0x269a0c4c0911b85047e25684e480cf1ef40c484bb1346266449c8067016f15e42be8e3a80cf24e449788c9125a23cc4958b67111a215c494828d0706019c17280b7023e265c2448c090e3a1c5c2a181c9038e1a3c3c783f3066612fa08fc2e515c502de49c86d30daa1b344cf80b70042265c2448c090b7a15240a48b1f0242370c4cd80a30a22035a05bc52511cd019e49788c9125a23cc494886312562d9c42b8771051a36645be80671c02265c2448c090b7a1c7438b85431b7a09c434780b70f1e047c199831480cf24e436986d500ce0f140108997091216f40a481211b86266c60dc0a30a22306a1e2c6cd133e149432583c385f61d921c1c9390ee20a341ae836106be0bec1c183c309122b8c4cb43c392722b8c4cb8c090e3a15241398e1e870724e436986cd0ff61f844cf881b106a221c6a7899b095a013c1e2887707060f0a70fcdbd016d380649c8dcd85f62b8e2928b3480cf286c3fd8dbd106a019a25dc9a3097615e42be8e3b127112ee3b8828d0f3a1e645f9835d06c20d7c57186d30d9a266449c8997133e200440282fb1a9e20bc40c899b095a0f144638b67105a370c02780970706000440443c5891216f4732814e83131dc414682e713460624495892d125e229c42b88f3119236645e2899900de0adc0c181851cd6387c1c883c50b06160450d86d504e212ec4cb8d8389121c7225dc6571d02186a1e2c06f05ce215c45382b71cd60e440c182b5066612ec4168bb90bc2150c30b8b631b66360c4d0418985ce1dc46e681890f3a2cc43cd8b070b061b5436486cd078a215c4468d99178a26644cb8801177e120473e43c58ee221944cc89970fc2286c0098489110e380442c888f1bb20fc41c983c49c0301bc173828d16fa366470082b69a9b1a14445c7810a7106261b0835f1332265c24481890b021e5c58e8e7f091201bc17388c711e21c741398dbd0b7e05346a68a3d111639f20c4c48900260b9c3b887990da62c740c48e7f90ae22343ea8e7d872e37620c4c489118e23c46048dbd04e6062438f4dcd8ee20a34571879d16621e6c2bc86cd1336267c510c50d14412b8e3b889991b9a15e42c0857d0f2e2c744cd850d09ee13d405483af07920f44007899f02be0a8470e87490bc22b8a6e6c79917e61b1436689a1133e17dc32586350c6606e41e58b239cd2003a3eac2e7178a366451e46758bc22c8a2aac5f70eb218d416687488763269c33a80530ee20a3400b87bd0ac21f543cd892b125a24bc42b88f31192268c2aa89390a3a134c26780630a3a0bec3b28e7f076239f415c455589720a3418382e7178a36646e685030a32266c4cb857d091230242aa87169b9b0b9c057856109a6133c67580631c7e0ad429f833308de37343c747d5802e014c3de830713461f54366851d05f639ee4cf8e1b8c7e1d923eace1b134519d602980170faa24ac496885711e639ec4d382e705ca0d841ae828d060e1ef42b089391346147426980630cea0cd41d882b906660cdc3c78e818d1e37a21d8c2e5038e1c742448b37132d0cd61468335076119d636286c90ce939ee00b80530faa24b4479892b111a215c4d3835f06c20a343de8561134639ec49c851d05f6134c267876500c639fe15a8e7d8666182c3c74e7b8ac236641468307015e2f142408e1b1bd21a3c3c78333056a018c26984d70a320e446ec89969ce3146472a4e1b8ac21b143648e1a8fab0d743b883071cf61f5473889a70f321b143de89a305f62fcc33ac6cd134219d44cf4e7b8ee20c1c0578e710af215f44d3899b0ac239e66468e779c7e14ea73ac46d084d39c67388e738ac2269a738c7990d8a269c3de89a317e6386e36689a1133e17dc70d874905460a840078d37084a14fc09f8e3f191a16b2241c4830a7139be351861280a7005c02987750f8d39b645f868a979715240388bec89772f2c25d84870b6d39ae26484c50a8a2f2a734c2a30e91399e31e85ef0d6a1852029c05317122692732c489181203f42de455588761552029c0531339398e24286930e2d39861508e4d8bfe1d2204cc013173202f403280989c533164007405380a6269233ac5f70ac2353c70d874905460a8433a800e9c3717dc2b08dd38e92398c29c4053802e014c3e3488380260fba029c05312a519d669b84250b5a120e09f853e80a7005c714805280cf12046e94053802e019c0298883090619d258fc14f0ff620d233ac7710f3a0ba41af83611ada241c482890f16162c645b288c91c36393433a87fb106a053c36ec5bd086616e233ac79908a6118458f814f105e2054027899b0b461b72241ce290ee21e743e8890f11920ba44838b19178a24344478da50f3219d42d1859f0dba2c7451e8e61132e120c6ec84370b6d39862b08e488dbb1b1459f86dd1cc2267c4d085f70d4a1d243428e6385460a84212800e9cc327c44f485f70e920a8c150800f07ae397e0208e59837618ea33ac5610fa2243c464890516ca241c58c82e90ee21e743cc828d133619d423086dd163e13ac05882b506661e3c72c86a5134139665b189f08ceb266c2b087d105d2241c58c8bc5121a223c6d280af163a28f433a89970a5a120c26783911bb119d658e856105d21f444838b19120a2d9440180af0ee20a341d484d700c638fc15a82b70a7e0ccc185818508221e3c5b18e130d1e1ad427389f10e7e) (ReplayFast.packedGroup 6 0x1dc44d187910a461454284851f127226644cd8997156624ac4484ab3802612b403782e7051a229c40f8857105a131405d82b7178a36641cb837d01263942448c79917e61b1436689a1133e17c43558d7d0d0a20d61c5846d07b51e463df88351256215c146875f0ec60b946b48791133237d440e47918ad61e4241ac7710f3237dc3af416b877626aa04cc953096605ac04c89a6903723cc38b47d58ee20d7c27dc6d50f35138e35f8aee89c3224442d4337872e0faa0e5c56b09a505ae25989a71ba2072c4d28dd10ee2268c3a7890515821e645f986c51d1905462f18876820b0a3419b8e368133374404c89a302a226943b8874f120e24344828b1910c623cc5b28ac11b320414583879b12721b244d0828d0af21dc4183855b02d626645be85bb06662d8a082c579127204144cd82b18a1636aa082c939051a2c642bc85af060e04144cc816b8a2e33aa0a8c9a31ba226943b885af0e9e241c4868905121e2c64479888f158220846cc8bc502d62c1c3cd86d5132e073c4cd84e102a226620b5c771132e004c158816a813337443b885af060e268c4d2874f0132241449c8b6515821e743cc8bf306ba0d841af86c50d9a1b4c4d0899f0ff6206c27183af009e266c28580a307ae234c17181bb09ee16646fc44e38bee18ec0dd81b90d561a1c45f82150c3200bc1188a1316c615ac1d640998ee21d3c483890d120a243c4cb87e7111e2d9456088210f3a1e641b0835f0da62c743fd881b106a02620a8c06f173204943fd883502a11386009857909fe13d427b83af01220fc405e8485024a2aca158c8b908be0fc20e7cbc5002636643b885870b0a05ac3cd86d50ff6286c41a87d502a2121427180bc82d71e5c6b884850e2e10e46ec409996320ba41468013178a1f540a88485017a02641f88e1309c2061443b816b039d072e72289a303962f342bc87710562358c3668939133e266c29084fa8563268c0e58bcd0ee20ac46b1cdcb0f350ac62c285871346072c5e6857907ca1dc414683070d921b547028d63120e24344828acf10c61f9c4d28999100a38441584bcd8af2269449c82e90e9e14844838b191b762f34710cdab13352f363a7890516ca24344798907163215e414685af060e041471041cb93460b9c0e58d630af21dc4483890516322b043cd86c50d921b34173828d060e156c7028bcd103a0ccc5b189a0979b270c73589c083970b9c3b8828d0f2e26943a78907121a24145678b1911e62b046dd8bc51d26266c74b8999103a01bc19982b7030a2f3458e81cb1d212f3645c87170ab62f3274bc5071d2b15ac72a4e93978a15e414683070b0a072c5dd8e21933238162898cea89f70f4405184fa8563286c42488251b760ba414684ad16fa16ec4158a3d1c420a341588069039e03740b58e04820b161458c8acf051a2df40e58e2b02093a4670e8bb49d1f144c2ab8e549d1b1b344d08e6b133d3a2e1dd8e898c461cfc2724c418daa09c46204e878a9a0cf43be4e85918e319c1f68bbe9d070cec740c69d0ef509de60e877883a3092c12a81d082c32004402884f107a09dc0b04e7f84521dea13bc277044e0cec3bd4c4198821e6a5afc3af16bd39f62f381a10c4939ae2fb86ab0c8222d272bc53b1c7b38fc26b44b3896625aa71dc48708721c5a584c0d9063112ce00b89a887670ecc25948738a02133a1b2c03910e60d92559c7d51435285e2b084d2924b24a45748552802f005c4ce4901825638f22d9c16d0b65219e5748863184a1dec67683150d3603dc0e948418a9e15441398d7087071ff44268339051a0e0a05bc3390ee2214c3f58ac112461e64612877b0da6153c2a8869d1ae1019e2f884d3099e1d2403c8900802f005c4a9405384ea1c7200bc0670672014c3b8828d002e02dc4cc8547184a245c4308ac1062a1e74336cb07034f1e6c09581a684a3245c560879b034f0a3448b88610626094418a891d10ae00e43fd8a1b109a20a433684b11c3a03740c28e3681f31ff4723884d034d02de19c8771051a0d841af89990a8e309448e89171242229c42b8ac11192207449c8df1163a38b405b80f8903b0b9c5d74759942e0ad21e2cb1d1bbe37943e94383953a20741e2401780ce1dd402980170f920e0c2bc857d1336140c6d684f5152e24e473c80a905ce150c2b18c250112247426a8857070a2a7400781830bea194454a4383870624e428e82fb0ca21d921c1c4b90ee20b9c1c188668aab0ea426a438385ce0ce43b8828d0aaa0e0c3cc892b1252215c57482b5184a018c2a18b37191a265c3ac899a87071dc414682e715660ce46fb87650a0614644cd899707062474490885716ce232415a8d9907da01946b88e5308c212ce25984e48707004c173875910a6215c56083828eb330942a5877100260d7c1b082e716121f5444688408aab0ce43b8828d0eb61d642aa82b5153a018c0c184d30a86158c6128a95122e17bc2f88ac10c43267c66589a08aab1dc442989250d8a0d7c1b0877110b2214c3f587e710c22b0449187f70c42268459f8555133d387e0008047066a08026a7c1c70e3909ce139869d0e312a9634d871691cf309460e85b6897f1b5410084bb8ffa21321e2c319030a08021d8cb1f0b790e0e3b88865123a395c42c88530fce223c552862080cf019c4a941c981aa035c087815a80cf014c00b83b100ce)) (q (ReplayFast.packedGroup 6 0x2fc2bc83390ee20a342d78c250ef63a0c2a785510d221f7c0148a3d177e20a444f81c70b0e16142568a1b0daa09c43ea892b125224b446c882d10c623cc18983151012093406e8003101a1c7431483bb091502fe3b885af01ea24a405f879a81eb0ce43b8828d10cd02fe6fb8764806b02fc19c8771051a00d408280bf11d2214c05f8c250aa21dc42a783390ef61a3c1468a9d056a060c25e89010ee204ac18a886510d220b449885e10f3637dc30a40358ee200d401b8e34817f0ce43b8828d0b5e02fc07a8105923a245c42b886115822a746cc8313062a1f543cd818502561b2470540bf8ee224945834025934602dc19c828d0b5e1e5c01285230a2a142428f80bf05ce24f405c837d163a247448f8917114e215c479886115822104139816d1c5a1a6c6b440bf851a0ce403380b9017e1fac491837c817f0d7c1b08339051a2df454e82b51b3206140348d6306fa2cec1ca40b98b0a117c22c8b9f127e004c40e84e107e1019e3b8893d137a26ac00980bf123a247c48b881f10ae22344798ac1039d009605b89a300ce16bc0af80b9123a247c479891710c22b040b6869d0d36215c17387970af2071c2c280250209071e710893882db1e5c3b88717117200961b0835f0fc22304402828d0672215c3cb8841163a229c3b88589095a20b40b68431004a131c6f285eb00d21f5a0b6c339108209cc34f4025804e00920afc79706be0ce43b8828d0172247448f891710ae23cc4308ac116fa2a7415a8d99030a01a40af85ed0e2d057e1af83610ee222e41e240b98af20ce43b88c250ef6150c34889a10be2374a033c9a3016e02e4173879706721dc414689391332057c48e88571122155c03182b9038e019c65f415f93320ce43b88c250ef6150c033c69100ce268205cc0b713460ce414689990172247442b8d4f056902e64cc835f0af20ce43b8828d0b5e30943bd8e830a861a6c34881d301e6201c08080fd01ee214c42d886110420c640e68585163a2124100815f02da20ac26f84d3099e02e449c8079122507364cd8c8d152e01546d6808882c31dc4432892b1be903d63b88552816f0ce43b8828d016e148c28a85090a3e05840e6879d125624a442b8b6715d2218c612877b1d060c4c18a869b0d2203dc3ef882901ea0b9c49e8d59127d07360e682e7127a24fc457893a839b0a3419c81cd123a245c42b8ac11332207419a893e839b1dc419c877b0d221a6c7418c25039a12fc3b8893d13561fe46b8801310f61b4c23f8799159a0de20b0c3390ee20a344a389c513a626d4173881d095a2acc009885910a620ac48e892b0fce2d943ce879909ca0d841af861f08c2058205bc3390ee20a342d789a3016e1e744958929114e215c46c8ae910c630943bd8e8306260c5434d869101ee1f7c3fe8a3d177e20a4426889d07061c5440482011b6e00cc36a824d105a03740018069101a18a4577848b07ce1312404c857030a05b415c84bd10591c5601a80371c3e03721c1c0f701f316bc0e940f586722a740c280f701f102de4d180b70ee2245c56087990d9a1c5407a40b78ee20ce43bd86910d363a0c61280f506be0d841c185511ac602dc3ef87fd105221343b886d30f3224b4479892910c624ac46c828d0e2a39f4100831901ba01a415c81c1038e18a422b871c87071dc414685af03a6040407b87150d9a1e64495892910ae236443182b91cfa0c641c18e0a8e2b0b9473d4383838e070417287710da61e64495892d11b223cc38e84570c5239ea07ac35f06c20ce43b8828d0706247448b885710c22b0454e82b51b321e645f981850da6286c4248201063203d46ef43838ee20ce43bd86910d363094741835f039a35c43698799125624a442b8863070512fe19c8c250ee21dec7418691039a1a6c1af8d63016e1b4c1c18dc10f3107361af83610ee20a3440380f710b2214c3f3886115820c643cc86d30e2a382c0c281670399094604c84bf096507e612884ad06721dc41468c250ef63a0c2a8854f0d221f7c3fc8a3d1052286c3ea892b12522d9c416886306260c540fc80dd024e000c27483bb101135a60388d709a9f018c448490186721dc41468e351c8e37143ea48e986721dc4146886115820c543ea8b07120104166b88d4f02091a7e58e828d1c6635c2012c825051a009421884c700d2377c06e816d063112fe34f89a506721dc414682e90e9e241c4828ae91632218c5608c250ef63a0c15987d5100e1a6c348818511d20c4c25f879a91d3201c3b883828d3f0ce43b8828d0b5e27e41748d6d1b4a241c4828ae91632218c5608c250ef6201c21d87fd11d21a7c6b48df5862619a43cd4d69920e2ba4612877106721dec58c82e9100e0d841af8e2f00d535660938dc2915f12b419a892b12522d9c57484e5076e0df219ac0b7095a1dc43cc8bf30d9a1b4c19a837d00d224746ac88ae99d71dc471845ed8d3633aa1bec771184a3a0c6b14335963a0ce43b8828d066a0ae40c28d63184a2474453882d098e0df42f64d638aa2153c6b84ceb8d220e0a620cc25179b21a449140998132254a5e2c7e90e891e462568956813302642598791134e15e418387bf178a147c2ad87890f1a328411f83530216044429e85db08ca12925e2c7bf0af20c1c2ad85d90f121e34088823f06a52bbe3b88a1b163a3102448c55709a51e4604c84b3134e) (q (ReplayFast.packedGroup 6 0x3d661d484d6993700240c98c9a9eaf0a943a44f558efa16e411580fb9cd603ea7a9cc890a7133a667487169ea30c043b24f4f82de18da611c4890d8e308c68c4f4d8afa2fca7a5c29f06d60b6a7a4c29701460bcc16f4f47801202227a2c29719362d2c0048ee49e87151c5d88c7a9e8328f41384b778eda2dda3acc76d06721d6279fc35d16193cf62c08b3e9e770bc41614f3986721dea79bc3030ec93cd628d84d29e6706ac16d4f3185ea1d825d9c73b17653cbe1998f2d8fc61df2795c00b01113ca6610879a9e4f151c63d4f258afa12b42a384e519be31ea791c0a900c10f9e14b83e69e430e2c1ee4f1f8d4a1e2278ec79d025a139a78dc5510ef93c662a783970981355e16e8d5705c12bf61b58afc9e2f0ebc7134f15895a2de2789c6130c3207943324b0396ca2b045814f11925624a44538ae918ea13025bfc39116fd118e22c84630e2d3c3e21285389e1b08543464a0d8c862832785c2e70fd52d2e163805519350266175809900de2d2a784c38d07b93c1e1c683e283bb0b8c0ee82dc9e0b03bc1974f038136033a780c0cd011d3bfe05484fc98db1d342a38c6d120d31c63488c709dfb236c4968c7c9b1712b46c54efb8a8e30d277cc0ef0a7d3bde64e854711de2ba461a46d396ca2b041db86d31deb1cec3cc4ef38722184a63ac39118e93bc634787309ddf02142694715881a1c542074eed907e0692775c6ad07421a1423a838e9dd3197c773c2f90ec1331e1a48cc69dcb0b7c71b82dc9dc7002c0454ee184261a2a27dc2c70586045427d4edf85320b0c76ec345068e00c276dc29b0bea0b1c16186150c2e045422684fb847e00c2124c24909f53b663bc877d0d360cf45df4e8995362d947444ed78a5200742044ed58bea1862769c503099d3b4622781190061328e14c88ae8ae33b3c2b88ca316260d2c3c54ecf8f1a1e241a68b129d9b1ac41a8878c9d97128428985d49d931924763c1b10c6921b619c833f06c621b45df40fb87da16dc2dc847d01f628fa762c55711d13b0e31a8633079606e40074ec1822a022275fc6c712ed3af63d58a8305c53aee08c810d065931865168d189793178c1dd8bc918c13ae628d8088863f08c418f4eb7821603c275ac22f042909c622c82709d6715f42db4eb189d2117c2734d658a3e3592757c57909d53ab63d987a89d5704ec0564ea98a3e1d7a753c5a309ed3a961ee84fc9d47174429d4ea183462d8274fc585167d382e0de82691c153a7636b8c629d371bd41b387ae96e302445b84e998fde005274bc7b30f553a4e2a38bf684a319341284e918bca179c3eb4e8d8a723a0623b86849cf71bf42d287ae9cd7048c092879c9ca309741424e478f5e1c8c3d54e458146142c58a4e3784ce06f271ac19f05c538ce3b5877c9c630b6c17180a3060936e62f88db89c5f0d2416441518ed60542716c36d06511ffe03487fe9c43151c6124e1f8dce1f32709c2110661384622f86229c1709843434e0584221a326fac21106da0cc26f2c7bb0f4d0ede2c283b709c9377e3648c629b8b19343b24dc18aae135a454c06f11522eea3acc7590ef5369645c848a9adb098410b4d69867e3a026b1c75117f32fe42744d598ac2135a6a7c54f0ef116ee2dd81d286f70dec20a486b8afe38e21a1c7df10d60d0a57ccaf90e9d28ae4158a2a99df1dc41b08cee9a6b0bac04c4ceb8f6a1e9a65fc43108662fda5e8c10301fe2fb25cfc6d30b021e6218fc31f04292df62c887aa96ef0ce448c4913922614ea59dc7e30ef52bbe1088686959b225420a406d8dca01b242dc145027e0cb242cc825024d1fa61dd801300de12b442c885310b6223c5b287e910420fc45db84c3173211ec2bc85430292176c3ab85d69567153c51a47ed895a1fb254cc6a50d0929be5948c0894771bd449fc3710f5124c609e8540924b20ac48b49238bc6314a489c46f0a7d240609c815a91d313fc26948b58d5e1ab401848af810a0b1244ec4e918a2189a43dc88907e121a61de83bf1439219e1a78351006121063c58789069e0d4454c481f8f161e2430a811916ed206e1a5834d194a00c42268788901b039c29f48098d4622d23f5c4ad00de22a42624715870a0f8a34fc4a10bbd1a761958231066119b638b8ab90e9d17b6126816703fd154e582832f04c63302270c1990c29137e3a082b2898f04e40ac44bf83321abc35682c3058e118608a803087cf0bd416d43c58a0613d21caca3d06690e0e2fc837d8bf6003a19ac45f04e304c450d425183660be40f7406580ca0a4415a421f8cb6006c20541f98bc628ea0e7c7471a6907361d2887280d701ac4d2810506be0d8467541c78dca18d20d3c43b03a501ae08283390ee212cc2d78dd1134a1d3c4838ae9163230943bd880700d505b627c8473169105963e186510ebd057e1d58c36820b02dc25989a701eb156c35a8bd081731f042b580b8817f018c05940b98d6a1e2205bc00312a5026603787d114de0ad2033c163043e080201ac81b123d00960b2818a8007026425985af04a202dc4d180250006148c28a85090a3e0a3419c8771006a0b9c49e893f127602e42c381f8806b0a3419c877100ce02e401a891710c22b040d38314806b0ce41468c2511d2153c2a88853103a24fc2c38900800700d417280bf06721dc41468003122e2184560866d0629000e01a82e505ce) (ReplayFast.packedGroup 6 0x178c4d0509d87762f6a84dc7690ede27d284cc7bb0ba941ee5008a03139641ec4f250978e9a27aa7e3cfc713d9425683f879a9f8f276c4f589c112ea3f1c4e7509385860b24179808aa1230bfc161508f9406275c2be89e2a11b276c2be89cea11718a44d983bb13a1422677a8d18a10f27f44f489f121021b5c491508593fa27a47fd89f0a1070eec4cb508193d20eec4da507da0fa276283fc7690ed627da837d06f13f141f64f28e93139541be4f989c720de278283dc54716f141e62fa8c30a0ef27542be89e0a0eb1f2c3c4507383560602838c5fb1ead41be2a38c70a0db151c449506b8a8e2672834c34d0061419e1ff9065888a0eb2831c68f0ef14186018841f1a71417e2b18c8ca0bb194c59e505b8d221dac36385e30c4619c482cc80311ad415e2f784f909ee11cc78446db83461b6c312480f8bc6203a35ec34f0d7a1e2a717c2991c5d41564898c890a7d02fe05f84d6a0a7244c29f8c8909ad4146399872d04b208b432a8282a09f19547e9504d852a20aa825c747058d029e05384fca09317bc321818d15252dfe479888f0e2e2dfc1f543658262118c1b250478bde18ea80bc5ef0c8618d242ac5ef10a937e604d83048b3b0dcc2ce87ae9bc717bc3208fae9a1701041b88fd6965f3e4c3d446318b4218c46858b2e8c633bfc318837106e637e2318ceff05461ebc3188fa69a17342c3d790191bc5342e1b883730f46342c6fc800f0bf2405c16c863a965f2cbc7ca87aa979b0ce479c8bcd06294116198826105c53ab637a8eaca0870ce46715041835e0b8a81fc4d51216022281ec1af05c140ee26b80c3099d16ae2e385aaa073193c1e58a2299d70bdc81a45ab8b8a133a2cdc59b19d516a677f85ab0b51405e02083d3202d40de1b980a505c540d61b99033813e0b8280cc0ab203116a677f85a90081034617b802101a128362f78a0ca0630f5c31d45df8bbe1654252502f84ba1cca816c477028a2a22815c6fb0df20102814c7350e5a08e41414837906e1fe2813c4250429409614b82f11965342e0dc85fb00821c046855023837640866fc84fca03f150c704428583e207bc11a8284962300c41d584ce81770bb40098755162202ea80ec5170ad2134a80dc193058d406638087030081405e6a384fc9f57164c7d550158dd6404e13f8730a0230a7465fc29b001d0cde65f83369b1b1b5c6c64bf9895a2fe43a6500f99261ea43798040a01b06cc16f500b8e561c9412050098a7614e40738a44a00f0bec17c801c99eb0d2c67a50058cc6146417c8764a0070bc414b84fa898f177c26385d4a003146432e8c7e9fff0dc47d14ffd831a185a7fdc6d7189e1f6a7fcc78d0f121aee35d88669aff18d46bf86369fef0c3c3384ff5803a101a107c20f008128562f18a149fe71c0c3d44ff1837206ac33248558c8221527f7c78f1fdb0d341a580309d9f1ecc7674feb86d63d2c3d782e305ee2a0a2b8c7c10ae13fa63d487ab04ca11dc0204fb3864e3eca7f3c0791e690d0e11583429fcb191c37783cf0c71230e17b88c29fc7158c2af80309fc3044c2694fcf85e602147e74fdf85ee366a7eec5f30bea003a7edc23d05913f662d380409faf1ea47eaceeb05c53f4e0cc84e10c2e3f4622684fa9f9f22bc1638fcd84763f2e08c83589f9308fc11e82ca9f8f1d3448788c9120a2b044838ae90afa12b42a38c7d0ed233cc2dc8bb51be21e747358257163d3f160188a53083614e27b0c2df0c6e3d8431a4fc388e23f062a08ab70a723efe0868f749b4f0db419482650f5d33ee0a28cfa86f30de46d385bc88fb0ee423e83f08ad315a42b680309f7b157c29f42158d161a1413282149f771bf47dcc37300813ed63428fb50d113ede3738d390d121ea47dac5ff1f67098c10a4ecd9d9a1e227d8c11705893ebe1d48e550c26185c485844f1f5b08f40184ef591b624b446e88a10d9a15f477a8bb698a331442754fab883e00c42ae8fa981c214ea7d3c0a905c534fe0c68d3e9f4b002c0564fa38e061eba7bac13b1ee93e8634889769f3f05147cb4f9d8c7a18d27cdc6410c693e6636b89769f2f04f429d4f9586e63e4e1b88040897712ec2f64f918de61e9a7c7c27d0e653e360a08060916f119445b4f8b896625a27c4c22d05053e1e286831e9f0b142427a4f83837618d27c0cc510c493dfe22084269efb12b449287789ef7150429c810d01e13de601585769eef1db44c04f7580b603c275fc9791d7e25d27b9c57f1b5110f6232843d094d203e4078c169ee306bc16d4f6f82b60574087801b01a93db608a835a9ecf0dc47b34f6b8b523da637e87a69ecf1bfc3d44f6584d61c227b1c25d03e13d860a08a909dd709a40204903815613da082c2a9020921fe39f887e80d70aa40354003837e000a05bc793016d005e1548016882f17f420b47078546240a382c705007e1c1a082c793020921b61a0886c80d706fc03540038f26000a638c76b18e102de15480b699db1db467640178f26005a20bc4171dd53a1e3b68e8682bf1adc0af4e838eda3a0a69bc4771a6d2f6e2f18bda9e731db479c4ec98de23b2269ec5fb1a793b862ff8ee09ebf1bdc7134f2189fe072a514c29f145116ce11185b29af317cc6bc4e1784c2385a18fc46d1e4105f60be831e9d6b05c475a4f5d8816119c207485590aa0102755c05b1d553d6e4b181b313d5))))) (q (q (q (ReplayFast.packedGroup 6 0x32ea6e5d133074644940a2859f164e0fe43078dcaa28f0fe489983a3070a0c9489286030a860e4431e864322b630048a3855b226145762ae8030a2b705142cf8b27008209ac31d43f987f244928acc9ad139a27444e78ef713a5455e2d69105807e0dd265dccbb220a1d3287fd14921fe1de28aad02f0081454e3e58840a2a31d34843514f939212b44eb514d853a003a892c325224a44ca54dd0c9225a45346c88bf71146229c5608a9b123a44dc8a48161131945364fb89d913fa31c62568c70a283270c8a089caa29744043f1912f228645266128979186a25da8a3d08716ee44bc6c880b71e2a25ba8a2c9c7132227cc4ea89eb12f612b45fb85e3051a2f1289fd101227e022c17982c30fc62ff48a1c9c91e2a275a8a0ce9d138144fe5c282c905ca1d3c483890515d22b045fe89f513da3a74501513d822e0464164513b85e22e12563d0d1096626344c5899112a226544b486d705d22b1a89ccc35131932ee4f989ff13c226dc4f589f9218e32ec64e5137a15a25e289ac9f51372275c4f68d1913f544ce3018e5aa263421c259912f930a428c5bc512d930a272c05b896ea2570bcc5c25129828204f400782a300c1449e19c896aa05f09ac817512580160e1c193512384822a8c1aa5121807a04f46448540a22f1d344e38bf713a90c9e19385409a1b27244eb8f1513fd0fe62d28f94864f043409e80f0864b31641fc91170c0642f419383a31f3e0c9488a800e864b14ec1928b56864f0fe430190bd222e31646868145222a0c9c88fc39f001d0c9e686911707f2438c8168326a23b316488dcf0f14c1446676e82c8864f1a24193853ea22f0fe430190bd18b2343469bc1451a6e01027cbc145008134361fc8603217a3e5c6868040980f301c74e43f9a2260fe288ac04108de3be2889c6031861444652f90e70a71431e4c889f313fe27e4863897aa21f27dc4dd89fd13de31844ec4b77932a280c4b3897f21fa0ba45bb510d853a3052441c9b312be279c4e888831289058674e898b051a0ce40b08f38a2171df42a389c319c62712884c9f71406272c4dd89fd13de3bdc4f24bcd851a2f32882d0d1120e24145748ac10f3a43ee4ca8a0312fe43f479c50e9938e27cc88589fea0db41b450150e5895a3632836c9f7139628044fe906d13c9438e21f83870759437e27b90e509e943364c889f313f225ec1468691179942ee4c586cd131d421e4c88a01016e25ea821c907120a2ba4560879b132a27dc4fe904312fd0fe685d860321d20dd401f8c8907f21e3c29f810b1aab39a40784403932225ec146831487f3316430183f907462c8a1fcd0df0af242ec874837504ce183c1ae839107f2194431f86590cae100c6aa9086a193264c50180b712f9421e4cc90d318261e746c8892b095a421c5b388d909ca42b44cf83bb016e260a6c8c987016e25c26aad0d315460bd414b8091170a0b0c03183331aaa272450189d713f626e46c889ec9aab434c4cc8c130f3a24ac49488a716ce2ba42628dc30ef6429c34889d0982727dc4dd89fd13b227bc1dd84ad0bc61b1c629440384ce16348648aa321e50fe686f8579217643a41ba826704d600fc869860306ba43ec1fc90e30c7626a45c58d5487f343ec87490df0af2316485d837504ba09ac01f858d08021f1c39983f9219a27d450189ff182627ea1fcc40307f20e7c87084f8a19b16342bc90bb06ea00fc644825d04ce09ac869860f0c060d74882910901460b7c14582a30a7e003c06c83850c7643344e389f3221726dc4f089eb1dee27e2884c01f03d6441a882c58d05a2441417b910789662602882c3050a5e190c5a484f891070eec4414dcb8af23d246e59103852e2d2c16f4dcb86ba0b948698dcaa1bf42ec87490df06e9440650089f3136e27544f58e9d0776301c5ed50ff931a1a444c750fd93ee1a444fe50e9a1d242ec2d28f92a1f7180c62e50f99336265c4cf8d19134542ee01e8c89217543de4828ac121d935564e3899113e627544f5897b051a12b42f18d551d3943d62f18beaa1e742d487790f1016e26144c689831316263c77b8988a1e325e44ba896d12e625dc77b896ea1df12cc4ca50ed934243ae74e899ea1d3180c62c87490a7614e402f90e7870e003a6e5c9a91b961e727cccf9912e9439605483d3001d438e1fc90dca1c302a400750df807e3d4a86ec38507b5436e02d80aca1b3243486144018802111425150a195822d943ce873b0ede26cc85089e6a1af24a43ce50d59d6e1e3a869d0d30ee21dbc4c650d3932a1dcc4fb50b980ae42e2868cd3113261dcc4fa506f938e27fc4ea84ad20dd432601d803f219213bc2d650cf805a00bc1ac50cd8e9a241c482886315821e744ca8b5312fd432e27683daa1930b443e48762a18f1a4479c50c586de010218ec78f063a14fa861c74d1349426e1b38040a0ff41fc84d50c19a361dc44c950bf9322261469a8936a17b09ac1318686a137426c50150bb828a04f429e50b9821203c2844c6510cb212cc4c18995130e262c4c689892112263a85bc97512e225cc4bf897912da3bd485650b58966264a859cac11d3942c61468b52979312245e450af9a32235646a8c9ca15b25d44b889771a3225b2855cd310e9a241c57489811342410c4b550a98bc61892853c9c5095a274a852caf5128d428e4c384ad130942865db89d0a13f) (ReplayFast.packedGroup 6 0x4fc2bc863d0caa26a45e7d0d1134a18844958b0b179e354a927c9a5249b2e24310524b907a069291fd23f1365492612d8240a48f3b741945245938a489478a89d2a48706ec1365241936628bc91fc9c313ce274491ec4ad176d48b6916879913e626dc4f5923b93aa468e49585e311b22d62746c4831d1a468a77acef516b148d63db8c928d071d1c29b868299930a946645233a46a14dc9108a4d0662082c1088031022a003c9199114a473484429b8a4d065548de08a8060a46b14fc191868aa4430a94910523382860182918d1690f3147a68f4907aa45f14e429d843f01ce00c2916cd4b162d30fe1a5878e95a30a94007488391062b448f34a8b8ed61a445458ce2911330fc4449134a4570ef451a5227920e2434574880311e6489a914c9d115ea2512913cce3186a1a4408187190ce219cc11285e90fe9489690289c4a447200c338522184260cc290fc3ab22312aee4ff8a0313da275c4fa89b90e9a178c55d521d8a8e270a90dc289036a09b290cc0ed0b2614f290bc5910a7136366c68a00a133164484c52158dce4182909cee1001d4846342919d0e1947468e880ac9a4700fc691520fa3023b92609cc131395483609f9055191200f485c520b8fd20ce440e5203a4061d228dbc983132626244c58985131e46dc4c35209a33e2702903d1a513ad48164fd854713bd467e8cf89eca40714fc2418c5e96fb1ee45be52019a361df2892cd1b23fd256e8928998917b26bc4e689db13ba256c4b985e311793dde7bb91ffa3f61df28fed14b198a11d41ee4c3f93da275c4fd89e3187e26e28fdd127130147e686891f7226937266e4891ca3ef458c3bc4abf93422afc4cd84ad13312afe4ce899b133e2afc4cb4eed8072179c77651cb8ee2472a8facda90c4d47ce4d491f1930247be05b896aa3bf0a5c6cd8f449b1b280c4e589e50a8e1d344838acf15d213248ef877c957f15f46c648bd85d20eec55f48718dae178c5ed87db0f32094c22f81310ff622f4438858906c62d644aa806b12d947b616d80c105c52aee36b8abb16b147ae28b8eeea3d347a484b874d13e626dc4e390e513a947a64838905159e2b043cc91e70dae27b44e789c11d26276a8f3c9f513a2277474989c2a3cb11cc1ee51e38b1a14e28f0c6910e31477e1998063059147764c687db1315476e4c780b712f147664c680b712ed3e867d08978a3af12cc4c451d5932626242a38984a0f737bc83d51d18286474283bd0771401474e09d84fca21f443c50051d1827614f26f7cdef139547068e0906ea39f4144343501d81064072746c4231d193a062118e80a39b26242be8986a3971e64701ce0313453cee14b8f3aa393018400751c78216317a8e2c4232387163c29c51c18e9a241c56791bf9332269c4ce8e93133546f629d853f0b4a3222468c74922fe23428ddc313025203728dcc9db16b226ba113c71d044e1c5a4a0c9bf139a25cc57a894084030c6418a824f0401394e39c8b5880cb3a4c4c283391d0e26144e0893d12ae309479c83bd05da019421d8e52a36f12241dd8e9315a20faa8c2c76d230946d61dd8628a36725c44b78e9312e546c602080e5232200c28d7c6ff008146b64f689d7195626e28d5c9e1138e151c8a251a993ba07e44ed4a5794ae370a8d3c06f114946964e685471379468e8ce8040a17f42fc4b44b79914a04045bc51a1808234f4007519f8a8e276a8cec68504ca1a2a8cdc1a9030146660d7826ca32f275c4e4897d15ea252a8cac03b0e19464e4c78c2512f1464637f82050d0d463e075800ea1b701040d782db05c60bdc86d518d8f5e461c29c518b8b1a13d28c4cf3912e5461e2388c88a30b0ce418c518389f2460602a800ea2ff17fc1078686841317fc104868aa2f303840759179006137e617182db1bf2003a5ecc9a9133626748608bd8a2fb1bac020517b80fa003a51bc4f90e9202a451b413f8a7204fc29f51799b9e003a8bbd0b9059145d67ba82e2a2e7275c4f68bb7137145c682a8a17027f04fc85c516f877a13928b6c1bb05c545ae27f8b14a2d345a436686c913cd45a64f486d713e1459e70683c4a2cb098c12e824098e3271c4f989f913aa31c44ff516393421a444d151618a8204342bb515f84161a2a8adc38918610c968898324a2af27442be89dca2430514890514d8c061d2247ac5a50dfa23d28a5c5a109e9446614c9118a28f42f410586870d1644fe211870ca24b3c544cd502f94a634de1a58dec87f330d44d14325864a180c1fc90bd1cb6003469b83269b2336444ec4dcb8a621a1423b870c958f2644612897a95371d24690914c864f002c212832687f3180c192854306ba0e448929133073e0e8c1fc8ac70ca218fc32c8dcb205e17142ad85c116422a6a817c63f18ba42226e5c6590ca2434c2bc854306ba163462e90ef0f3a24bc46489a3197712cc4c48c0913052b1e1fc913307460e7c8928145064a183c1c8914719762b1c2ad9156958f434c005854306ba2b1c6e5914a958f434c005814506ba19546e58ac70b1e17142e191549b97150c14b913d227d32ee1fc90d322660e7c8928145064a15e4307854306ba167c2c680410802098c12e8cbb14a609043c2902f1b9629be50089b713f22784537879c9b971d344828ac10f3a26ec4f287e513f932ee892858d07f2451c899839f0af20d746e58ac70caa)) (q (ReplayFast.packedGroup 6 0xc941c89211043609041998867216e45346ab828b05ca0bec259912d130e1fac49b4a57928244cc1c390d5011a0194225832514ae2df48b04b2996ee06f252bc06508960234307911322660e1c4a086510cb2003400586030a8204347ba80f1006200f401d9211037a086c1439122942704342a04941a22644cc1c3808d00ca43541c285410a860e44480810d1eea13f2491c9bf091226aa480c95b1349165e2cb85d12295237688c8299045e491a444c9d713722d644f648838dce284a395c3bb0bc6189a2e1d15f0a6a2ca2200c2310d150236200865721aa02342d1859f0b42163420085c300ca14cc29885790a860c94301863f0cb2453402092110e56294c53e90d318ba43bc918892f119232ec8ed472b853e3174856408d8b86100403285790a860c941c8872b16fa16942d3888914a6159c2b087b1120221043c587a904621b1477591331472002c441808d0cae266c4918bcf169a295c04882e10eba03444cb8b5b11ae237456788c9181225025a6cd8713b627046048b4d17ed295e4918bcf14ae26ac62889c094af295c5fb4c5196b60eec6284bcf936627744f387ed1385248e4f889e9214e4204491488980ca0c94200872b16fa43542d385a50b8614c41c886030cae4534020919d053e2222395c0650e56156c89983891a4615842e184010af218fc32b8dcb182645a45e790d30f3234964958d1d91b243e25e7c0650e5646ac529472b8b861004032853108960c94301863f0cae1cac6928d230d0a43541d6915b21112ca68428a4d0d391cae20086570c7e180c2e180650a6215e422585430aae163c1d69211182641fc918892b12522364574915b23f1170e32884019a3a1cac2d0832500ca14cc2e18a532266466453e84010ab615e42a190d3073e2ca43219153179e421a686c26504c218ea5e7d0ef0966476c4c187e513112ca65e789e113f226dc5008c09165248c25e7cbcf0e9a2414560923113ca1f944dd4bcf98e227f2441c5a50b4e3fcc020472b880201942e1855b14a6435468e913307120e142bc8543064a0e44307839f0e5616942d3804111061c0c7f9863b0f0a2dde13092489107220c4f089c713aa27ac4fc87ed136d220e4418f1513a627343f289ac910727144e189ab137e26f45e489c08e5744cc1cf80650b86156c86a84011a3a15e42a183250722220c86987cb108244c4321872a9107294c299907a88032694200863d0b8619543078d1d064a01942998a531106466453e90d321aa15e45bb8401135129f61a58a7c9107100403285c314a6435468e91330a660c94441440180ca170c2ad8a530b4a169c3d9840100821bd47c74893852e424a441c579073e18f483d90d30e571cac48290c28b87435468e913300ca15e42a183910b86220c5e785a107120e7c8368c311a1a190c60091db210e432444991d89a1b41b483f90e898e32e249184bcfa0de450c922874d120e2b3c5748c3523cd220e2e18c711a3a168483f913300ca112c86a85770232045c1c485790722183c32a863d18622f3c8778297110531c6032844b21aa170c2bb81191a3a44cc29985430af231c41c483910c7a343453690d118ba45148d9c7e323fd31c683f8391073e18f48f445c3872201942a1858d21aa170c68e895b18e1170e899919700ca17142e1844b0aba00c413e87330de2099468e859120fe163486a85790a860e44307839f04823434395891717f946ae299832520f5445e2998fe320f70a7c34e4d1da2660e2400680650a62112c1c88a1314723a048ce86c5232e466402085a721aa41ec10a802b046215dc68e87cb1559347668e878aa0f7169c2bc85430416294c83d8d0d0ed21e6449588a71616445a86ac3a322654216152820706610196899800b070e0e2484280650a7142163c7853f09061d241908eb680cb4354899838707123a340328325222642145be85a107120e441cf83a31113317431f91b7111243c419c91ab21e7434488590f313b946ae48e88a7237d43ce86891f719c64892842d11321aa44cc1c383891d1a019419291ab007e00ec1d190850b5a183c1cf863f0cb242b417a91dea15b18fc32c90f2a10b0e8c8d58389070e0034005839f0cb216342bc863f182643442bc923112562364382853f1a5200ac10c828904da067c84291dd18ba02dc85651aba32e42248ccc59f0b460102844c00d0cb218fc0de839f07ce42228cbc58f0b260102887d2070a8e46e287cd0f9134128c61998a30a21348744ee50d58ca20196899838700ca14e27a0c249044a3d026c6ceb722ed33c618282dc80cb44cc1c3800b2226019429f848321a92dde310892b1616354c3a782e523bd220e6c690ee8e572b045b28621137627644f78def176d01968998389070e3a345bb85a10b2201941c883a3238101965bb85910b4a44cc1c384830082168400683891d1a444c005853f1a5200ac10c8107064a0192166c27f2331019637a90d107120e441cf83a30c7a19542938021229a1ea4395826d033e0b5c62e82cd01ae220c03291ab13fd01963a68907121a2b3c5748b1911b625048cb91ff133e46cc90385e300ca189a5bbd133070e444c1c48e8d0af20e7c1d192512212190c6788a0118022dda678cc0122a2476c67891d8a21343442bc910f221243a692690e8a21f43442bc858d249e443a928c60f00160e1c29f84831d6e) (q (ReplayFast.packedGroup 6 0x18142fa85f305323d541728edf005e361c0074f55a2d21d3c4828ac10f360d746268fdc9d733f8c26b4d87853203bc6c38a5e989f41fc07d8c4f0cb630c47aa8579246224ac49688d911e631c475c4f558e8e45a483f8f5516db27e44ff89f31fba313452f835d0a862db43cd4f558e8e45a483f8fdd189a0d745624f239c8a24e275cc9eb136e27e44ff89f31a3232744ea858d13c131c683f857918e13a1629d853901ce106c0184e3993ea305c4fd4b9393da27d44fd89b90082003c63084211726275a339c691186a19cc6e5c5431b6b104429c4c4f81f645a483f8dcb186217843a385f51fba03bc62683310d3a0cac2bc81f5042e0ccc1308c4f13f227fc54589f2989f2c5c17282da989b03bc52f869d065615047f1837902322e66220857695df17cc007484990920cd255dc4d71d72133a50fca1f001d24be8a7917281f703ec32a8941189a24ba45ec141117924be2f881a10766010430c80ed117e28e4497819d06d24882497c23b0322293419748bd822e0182444c4ad187116d61bc900887db2414560890d11b61e6c68b873911110ece3758aee86f315648ae4207863e13f20d0c4230dd21a1207dc9a901f6081c2bc907f0ca619540d089eb136e27cc4ea86d7189e2d6a0d0d07f0af2267c3a6890d120a236c5608b650f321e7459f86d7136627444af83b3077632ac7428bb681f7081c2bc907f0ca619544a0858d0b3e168c07d829903422ddc077807f1e4506864a086550ca641fc10385790b1a167c2d180fb05320aa418381a113d6271c4ff89f313c2151c36b8ffb0f32067c49788c90b6e2ddc3e3847b22aa3e9a0d0c74d120e24144878b0b15d22b044648799117a1b5c4f689b11382276c633919f1e4e36d41a1877c81f703ec4f589f31ff6067c14f8c311fba426c7d340fb83420de44f6895d1362279c4ba89db00820ba41218753162e241c482890f15d22b0446487f70f3a03ec09684cf09ae141403180bb12850de60d084b90e9a241c4868905121e2c2c574888f1582208446487990f3a2cfc12b8f990dae27d44d9895f13ba319c1f680fb099e135c2828063128a02ec0098b99025a0de450d85b5147a0cfc3be40fb8f3a1e6412b85431fc61df42dc821d01f5068655d89eb138e258c4db89ff13e625ec4f085470dae3fec3cc81a1125624a449788a711b22ba44648e2b169a3c9c6798db5076a1a6451a4abb8e9a241c482890f15d22b0446487990f3a095c7cc88bd0dae27b44e089db0fee467c71c48bd8f3a1e6412b89f51366270c4ee85471eaa3c9a103c9a91f8e081c32986551282422445e9095157638c626784d7010a14b255dcfe303363f7430c48bd957622f44f589b713e627544f086d7234631f245ecabb20fe267c3a6890516ca2b0448688db1c6214e420888bd136627444af89dd166215f41dd8e9f19562edc1d98e85825a1cfc25a91f4917b1d3448388030bc61b5c3378699117938c63a6890f11922414560890715d22c2c2a18fe30ef2087445e89b313a22774598857d1c6221ac74f8e850dc6200245ec74d120a2b0448688db120e2ba436b8bdb0fb63a7434b88bd1c621e64129897119e60e5284ac299001203bc52f807f1b0e157c0cd9118a113194c5a7cc310be617d45a7907b9dfe3f72836c69d1fc53f1e10389410aae217452f8539099e135c28b8e3f1fba18640cd8193140a106c0074f798842003a668c421008132ee0778fdc8a6b00bc7bc42079352081c66886530a6a27ac4e389b713e6275483b90e48a6b1954329820719a232ec29a8a5f1f1f3f7462e45358caa194c1038cd10e9a241c5748cbb05322aec83f89410a861df419985351f1e181462e4f8fa27a424a29ac5430532002407785411aae110429a4cbb935232ec55d907f1f8e3e3c4f990770dae48b27c7cfc71aa62414560899b1c621e5c36b92409c6331f445e4cd1840e194c6688539063e13f427a80a30a5d3346103865519a20a643a485f30bea181489e8577005e290c6c34cd193521f1c6688dcb86ba269487b8d5299a30a7c688832b065204342bb802f088e4144132821719a238c26c3c54108823b746abcb05065e098c10b487190e23a7265dd1011aa6241456090ed13512dde7ee8748840f081c52f8bce965308ec1ad4a31863e15040778bce840f269c4a086550ca615642ae80310a8628c429a820707be0a7c1c687488a6b3b7414c819b1dbe0b2430c82e500c617cc2fa9181165214d41ae91010e9e241c4828acf158245045f689d9139e274436b90948a6b0a6417142078a8641fc4cd8cbb123a24ac3be89a106660a7c5bb869d065214d411782070be60e3a65dcb0b1aae354c4f583bb136d081e1948207165237e2518c6530ab215740188a311dba0a640cd8749059217cc2fa918109fa2d3e18f8b4f001d28c632a86530ab21574018854319760ebc18f8d57125626845188b7786ba2dda518cd8720fe0ebc6ab891d14621df26c3c54101de081c101800f07a6291a6abc8d91616354c5a68a00997713f40548bcf9fba30c25bbd0eb13512d364f58bdb13e52506032863f1281295e0768040948f01040768540864b26ec4f28d8313f9023637a87ac80cb0234192894114ae291c0328a570ab643548899133073e02341c289410ace0e1c2a08f7509fa112c3288659001603c401d8287001a00f4529860f0c06) (ReplayFast.packedGroup 6 0x10be14b8c5d0be617d4302920f20950e0686885bb120a2b0448688db120e268457486d70bc62f6c3ed8e9d0db61e6422f83610702480466c843b0d3210bc26e83bd02a20a546d4442f86c21f846b888c10a9a16221c0c45f0bc61b5c40183090616054433b842f0702105444a8b1c8b772414560890d11b6260c4c5898d0dae2f6c5ad8799075e261c2bc8403a0f63172032c60b00c902ee5d986550ca602ec4f78a01132a43bc50189f712ce25fc14683390b5e0ba4059874f120e2ba458c8151184a3ce46dd84bd034f201c0d340bba1a202ec4f689ff13ea25944be90b505d216bc2dd874e8177312486880bb13d627cc4b1897b132201ac259833922023a742c689290a76218c06c84028177434405d896912ee25d425985af0e9a16ee486890511b62b0443840bb8e9a4344483890d120a2c2c5748b1910c6236c56080bb0966309479c85af087638342dd887112bd16ee19c806b1b760ba468b81618f3a2c1c40385ba81772414560890d11b6241c5748b0b1306262c4a8898d23ba0ba436b816117b62c5c5ad83af08be0ed42bc8131130e36a414884fd02a202440518049017624da706c95d1d02279a624c543189228044ca8a0312ce25fc61282e9176131266248105932604144be4c498a8631244f589f3158e258c4bd8991122e01ac8594c498a8643443a689071892241c486890516162ba446d8ac1240238344ae89e712ea262c740c06b02c138368688e0d12d225dc25985af10e1383619c8951131a0ba436b88710bc61a5c36d8e9d162e160c4364d519b924492670d1690f3508ce119832899bf200c3374c4f9a4a48c25d9c0fb0c0230c25b6cfe312252d3e7f1853a8e1b391c2c886530b4215e45a786050bea17cc3a3870d1c622ecc627833314860cc410b826105c602445b689ff13e627844e389d50ed6151c6708dc296db1d344828b6516da481c5128c719956370c4e04c4f8bea1d1c65d8d56976700ac34e834501de424a386ce470b4215e42a1870d0a6614c41998edd068a0cc47de821704c20b8c0488b6d13fe27cc4e389d51c66337c6e14b6da4821d344838ae91c6646b2512ca2513712d3e1b58e470b4a17cc3a38fdd01de1a74195835b005a0464537c4271df128964d58547135d22f688a8a5e91573de451248518b4a3e42386c32b0a66391a18ec0fb1282186462e8655063a3d5c0ce431d8caa22fc11d8a2881f7250407d831d0be2186413985370bda10a42e18a5316c60d34018841f1df2484a2e1c5f10476451c2e18b628bdb17c432a8723117e1a1a29bd02f0f110c7607d89410bda0c7461885f30bea003c386865b0a6e1e2483a8a5f0af216342d58c128e1b30c42fa85f3001e03bc3a385ed01f614dc83a8b450f1e297c1a5858f0b26426c45e453794a6156c386431d8bda03ec8b48c310bc21d1c2f985f5063a27ac4fc89f31fba1dbc07785370cb626dc42890750a86294c1a5869d08260d740fa8c6314de24a42bc88030a82104433b48518ab6297c2bc858d24762fca29bc9f313d621442ad8b450ede156c52f85790b1e164c7fd8041033e0d9c6fc431d8bda03ec4288537186217b407d855b0f1e0d341a5803111560c747cf8419213522ae2fa874722d23f740778a5f066215e42c68217035e077416d809105ca2c5c455876f13a114de61885ed01f62504332853710a341d4529870d86961f2c6f645378bea17cc3a391690ab62d143c7834d0696354c018890509362b04228870d0af214dc3cf835d11791c3652f8fdc8bdb26a461886050bea17cc3a380fb0ae2194c32a85ed1fba03bc3868b451c5e2bfc2b0918100ee0d74297905722011c364f9876f13d61c342bc8ffb033e37e41ae836906ce3834880470d81de297c5a78a5322020d7434e45ed986218143a380fb0ae2194c2f68b45069238bc2a185610586018c1728755120a2b0438685790a662bfc1ae914117661e72386c5f50be6003c0778aff0a820d7418f8eff097517b661886050bea17cc3a380fb0ae2194c32a89410e1a17b442887890f1e1ca41a6834b0062114429b88bd169b0da484d48bd866235b46fc485194a614cc1a5869d19f6459402045ed807a00fc007859f222a03bc529869d1aa60d742f6470d8bea17cc3a3800f01de297c2a08a53063e1a741ae8d531dfe17b648284bb958242848468e9d22ad104e1538f0484e72d140cd8a5281f709cc2f880fb08263a0425d90bd1f2d12ee7409211084a14dc298841f244248cc91c4413928203ec13984130be210a42f692130976107c211821303221a1c80480310e1a42f475d45ed854e03bc6268a5f0a82451c85e841f084600c445e8040897725040078429884a0e3c3428475242109ce07d907f0852280450182730be617d40078b8d13de27dc2f190fd13fa2ba44018c351a5a150c2088ef884e70c1c50085ed12fe250430c819912ce1d344fb89ef13fa1b1c2f190fd120e2434574880311e6236c61a8ce31a5a19c41398625020610b425d45ed93ee27bc4fe86c70bc643f45c68ae9100630d46718d691a5a19c4081842d0ffa213442885ed03f2236c46c890d11e21d3c38c82e9048a09d2214d07f01f645a46278c310bc22db42bc9231125624a449688d9100623cc63889eb13f227fc4f98fdd169a3fec34880430cde19c438b845508520dfc20a81671aa12db614c916916da)))) (q (q (ReplayFast.packedGroup 6 0x1ad407d85ed06fe17c430c819b0326294c10a8b63083e219a1bfc37f13491d4e310899d0afa266a1bfc0bb0d6a03ec86985ed01ea194c32a874d120a2b0431085790ea642344d086d706fd1d4e14b842f18ba100c53a82f3063e3c2429c90df0ac214ba1bfc90d120a236c5608621133a15e42be837f133517b605d80f50d6a03ec329865500ca17b486984b31322262c4b48951130626344c48d4b1aa61b5c2f18907121a241458b8b1911b615e42be85830b022f6c73e86db130e286c1d783b51dfe3f743e986190522060c4158049056d17b635a85f10c3217b43c48ded0476294a05dc0bb135116ee5c388e283b315442a78bbe820b150408688b48177269408282971766430405d806503b20bc425f85bb0e9912fe0cc85f1097e18622ddc9051582243446d865b19c20d7487c83ed18b907660ec8105176602ec33285bb0e9919d689f86868ce7026c00745bba18207044828ac1121a236c483916919c248c41af83610af216ec4f6896513ea0dfc73e85e317b6275c26e8869052a21da2ddc905158248c42bc836106be45a448688db07ca268c339869113ce0dfc2dd4673920e2ba448688f3120a2b0463d871708c610cc2d8889b1b4916ee4838ae91d060d841af890515821a6c34889d10afa3a7c4ee88011ae23a3c76c855113850dfe62e867520f507660828bb3218202ec1bf865b03b216ec3a6437f9766264c08290c1017625443a6898b131e1b34483890d120a2ba440188db15821e6c3cc81c113161b348ee898d0346178c3488bdb186a19bc19a848f06fe10b4566466d8bca188a247c46308be23c446c8bda890b1b34562447f89fa0ff427b4105820a1d32185cf3912d504160328bb3017604140ec8905158217c43a488d3084a10a445a830b142614e2185c579239507662f890c100ca264c3a6898f13161b34483890515d22b043cc85790e920a84151800f1e1e10a42a19062820b2ecc05d810503b20c263a6865b03c7243446d90f883b32ecc05d90c10e0a041432d830903b206fc8b481e3137225f44fd82eb129639144f184890e9a243448288f31582089c38e87d519de2e7c65b41e3976602ec86081050cb60c243a69169120e24148218ae910062b04918857922c6078a0ecc74f121a236c32d90f922d21d3c4828ac10f360d74483880316322ba458b85790cb60fb40ec868f03c60c2c4dc43ed8e8e3f7405481dc83b3019430c81d9032e36b41cdcb4f1fc638f2185c4db0e9e2414560879b06c20d7c48688f3120e200c5748b170af2078c4fd866d08c612245aa41e39e7233644bc8977061619ca0ecc74905460a8432d80650c323c4c0c1819703b2078c007821905c209b40558b930082452454e84210a86478c8784309a2d243044c989831316263c4c6896918c2261c18482eb126e39144c4874d15723272184c6910e9e2c5c33690430912121423f8131244e093c5aa4105a2d2430433291db219247643488105016e12cc4ba894f1d1e0c24283858d1c8a13d445c83af0e9e416c821830b12310c2689690c91b224544256890720860544574830919c507d63a483c911a504168ec91db0d2245a44c5895112d2178c174874f0cda2c5c483890d20862ba446d813119c630d436d843310d902ee5d980bb0be2041462e8a03132a195435185f100ca25fc14683390c3228044b3897f05d2060c56f4105820a02ec0e0c5f118b905860438eb8820b2ecc86080bb0d46194c32a871100ca04144ff89b71322058425941a78fc2227c247416192f62644146833912c627ac2f8866700d6058442b88d9034e27541dd81f50ea625ec4c8828d06721e6c314892903822ba443182b9158e33b466c8101087633e20fac85714d22a720d3ce4512920b9c40e82b5138e018c6e0416190ca24ac189879b03ea316a082cbb301761a8c2f881a10ca6195403290c1020a069c25985af0e9a241c4828ae91632218c560839b13da25744ba8339184a3ce403582e91b3210ec0b083ec87371d344828ac1120e218c57485f1073625944aa894f12b20ce4612828d1d3e21c4362868703ea210c18c8797163a03dc42c8caa90e30eec48688db07da2d64314835f06c23bb21cdc74d0be21d4c1cd484386720a34189439b87da01ac4b541a78be2264c4c1898b12a225a44c3875305d21d3c4828ac11d3e2d9448688db07760e6c68b8b170c5204bc7504105820a210c4ae897513160ce414682e909661d3c2d78e45120e250c5748b191a6a309479c8d99034d210e26d90c10be2210c25985af0b1a391446088710d8a1a14212831f1dfe13f4055917f001d23064a7893306720a3417580b31a6a018c762895690e322e43a7890515821e6c035887112d922e617482ed126921c61af836100d624d417680130eaa2c5c486890516aa223c5608870908717c43a9896912a20ba43a789051582243444787e71306430458b879b0af222e44c48843126e36b48ea8d509087160409882e90e9e24343f3801310862d8245cc13109b616bc72289370026210c5aa887191720ee41f848438346210a3a9c6c511fd02f61768013012a1d4c482890f16ca208427581250179123e1f783f10862123a05dc9a90176269a1c0c55723d502ee05d8bb3134a1d3486886530caa243448288db15820e044ae895f12aa1b5c5ed879916b60ebc2bc840312b10e063298381133d) (q (ReplayFast.packedGroup 6 0x38c40b08b5b0a8614c45a086190efa35e43a385f506663054007472b9f2a1caa3bbc5910b4217c437386a30d0e23ac498416b81760c5c2c886530b4215e432a80650e4a1c8c3d2816b134e1ddc3a6890d120a243c46d8b651192265c4cd8c71012223f4480c99b132e0a5c171819f18ba17844808bd524112406480899d133e325c31348fd8e9a24145b2890715d2265c4cd90d123fe482491e89988eef02ec18b85910ca6168403286550e4a1c8c3d2816b21a21cac7188c5d1f9e17cc2fa852d1416003a395c74d121a236c4838ae91a9647fc7ab85430eee135c267852d2076033417082dd033e0a2c05f897712ea25b4395897082d716442d085a70b4a17c4343868522fe109429889310e9a24140208b65040a48540b588fc926338c447e43178ca6019405d83170d6a03d43d98f1b17be2f845398a530aca08dc11d84a30c321ccc2f986f51c8e01042138930862f02ec18b8e4696b7066c7f18e30862f02ec18b90268e53042c1ac46698882150223cc6e70d463c1218bc9a701760dc423c835d1e5e02ec03286550e4a1eec39186531e0a4344704874d120e2ba448688db10c6402c5cc8ffb23aa266c4cb835d052e1ca41998f030e92178429d80d9062e19a45ad910f13812e66868874d120e2ba43be83330e530dcc14b87490c0a45dc29d447986ba3cbc05d80650e4a1c8c78290d11c120dc432980bb0f763cbc39187290caa402c1b982970e9217cc30283df008244f45cc8478a01702ec7d9804118ba10bc2fa82f30a5e437a704c0bb0f761d3448391b30a864754704896f0a8e25ca704c8631c1242c2421c76d10853cbe391872500ca3c148688f2f134d3f3e14b8fce9e5f01948298fe30a861c9480591b303363cbc8b2500b80ca414c39287231e0a1f8c80550538a76135c09e90b8a0171c942a18fe323fe1df40cd83330c32402c10dc5f504353c162f890bd0d0e3ad430c4c939e0a1c946494f0584221bd41b683b31e0a1a22826c2a72011332e2118cca9e371ecc78d504399ee0682817c6f50f51409e1b9837110a201025c9c7731725403e1b5900ea01314cc8364ffba21227d27e3c3711d593ef64d589ad12da12b45c94fb79316261c4c190a3176d3ece2d08141027a15047cbc47f040d3e461b68f8d91fe003a7abc90715d20c2c4c04f559eaa14ea617c371185d3d5685c84d69e670dac6174f1f9e3616942514ebb805a00bc75d4f1b8dce1e9a746c5fd084a3a32789c0bb06d6391a782c6831c8d058601581609e071dfc3bd876d23a93b2e2d087a69d773aec018416b801e01ec721800f053a14ec03085790b4202444cd8dc309d605ac4e04ec581ce29b204ec09d001d3aee20f8fb69d731e947d985409d43020c79a4e81827e135a706c4ad1b01370626984cf1b6f38fc82a4da58a7611fc02d8eb69b332eec4cd4d95a39626026c0c7711b0235763b88d5c9aa3146c2674d438e86130a69ac5650f11338e11d823703d5337e20f8fec87c7106420d83e29997232c47149358bfe084c49a4cb79f923f8a64ec10f02220b12643cdb7209a1f3a62dc3690661313667b89b09893150408b8b9897670a941974bad84c60caa5c9c28d10552e1e1018328962715845d68f1f0f122c4c6438b838216414a583ccf70dd6352256fc76f19952b3652985310a662b32118c2310f1d2b361a5820b22be1d1c1974ac793120a344b94ac585423cca55fc1af00812ae6129879a832b065479d4a698ef23ce48ea49b18bfe06844d88040942700342fe902693631bac8bf495d8bfa10944654943854e31347c68040926b0a9483949338d3a2d3a47fc5ff054a350a478c2a71899238e7f190088d4f1a9c20f849d074a157c22848cd90da33d483448c190ce1e3a436c32b0652039c43648718bfa2332436c20b0061219652990088e7b178462e434186823c6a2f6c55117a21df222fc1350853041c0ac43b98aae3b2a1a8c0a90792003a0f3d003219e3cea05dc0bb1351079603f84d683bb0d4422f40fb87263dca05dc9a500ca02ec0ee86ab0be2186407d842917660ee40cc818d032e079c0f2821514a6107c5b1803106660454088810b09ae2e2470185ed0e7a1dc40078f03217d17b65e087988773019405d81dd0d5617c430c80fb17660ee222fc19b14a62d8a1dcc6ab0bda47c41a8c23b0d5617c40c98867083e08520eec9a5176602ec03283b9052e117c1788199058e3cec1a8886709c6159430c85f30bea04fc8c0841903ba2b5c7cf8b269093294c3c7445f97120ee414b80fb22d22ecc86980bb0c4215e44cf89a10bc6117c34784e30d7e18342b3835109f60b2417281090a7a1d542088cdf120d117e5d980fb21a633844d086210cca0ee48b480bb00ca17b443385650f121f2c2d7849b08a210444cf874d0bc604c4483890d1006236c337867717b61f6c111824f02ce117c5aa84dd10ee0c4442481fe8fa7241c486880311e60fb433785e3136227a45eb89da87db27c44ee8d950e2d0ee607d91691766434c05d8b8711c624ac31083b90af2267c4d0868f09c6178c33785671b690ee63e98bb301f6434c67089a1133e178c32d899706ba18848b480bb00ca0ee43e58789195e294c55f819707da18621dcc5af170604c446d8b590c4618941dc885984a62d523e9c0fb176647c22f6c78f1bda156c3e5437f8b2614ea07dc0bb00ca) (ReplayFast.packedGroup 6 0x76c78d80f1195a14ec29c87a308e23bac10d8309238e042c8ba4309852e2bea10dc16b182a076c78d80bb01e214e42388eeb082204cc65687a30a760fb4332806520ea354c48389051006086c6fc868f13020a1c4cf906913410a1e4f490a713e22f844bc421b8a72104478d8da50f1e1a3c4d089a313021dcc5cc899e81e304cc2b28a5302d630540ed8f1b01e2317414b819b069e17cc1648f0321721502078c0bb026605ac60a907300ca076c78d907507da19942b2856714a6087436083fd0a861b146a58d53120e243456788f311b603c43a4828b043626843b9899b133e43d44cc421b930a25a4715847e81e30fb405d813302d63054839806503b63c6c83a86650aca159c529821d0d820ff46a9890d11b623cc4838863159e150c36285f30c0a3c0c2a080d901e2010c23f821b04d609a46da421b8bea0a1c0de821b1b6a0ccc1ae8309134111fe4c5898f12a226244c2898d12d2261c897906d182e39f471d807124550ff6032892f08fe1ddc05183fd20f631743a486191a96354c1458183120e2c644cc896b181624e21f6c0bb026605ac60a907300ca076c78d90750d8a196c75b8cad0a7614e43d1841108e21c24775825f0c1a436c3a691c7121a38243c788f30d1e0fb43b987d28c1b196c05d8539063e14ec7cb914b1eea14bc06480c7021607ac306878e9d6f02ec0b58133182a196c03281db14a6159436081970c323adc78f4f0388e2109a75bc92f1e052bee3c784e30c1a407a300c4d702c2138c57d878e89e3138c3c7861904760d4a0edc1db026613c429d80d90176305429c900b20b61ebc668835d11a629d43a486010f1e3adc02d80411dca106417288670eaa241c43186010f1e0ccc4d0898106131dcc18a828d12d5076e099816b182a076c184501f82120b22623c199227513c60b58133182a02ec0ed80650612294c36085672016416c3d38041050e1e147fa821b11a6311a0edc0bb203e076c29c84f11f2d076e05d901f0ace076c332847f1eea1504278ccc520b602a416a8cd114ea003a0edc7a70f0a1e042b28a53198a019432d81970c3245943a385f51e0641ec10d90df03d2076c27882dea0eb15847aa50738ab61ed4656506d930a428c2614beb97d6266a834c7731731418e4348c16a0b70dc43d7501f9f663312805c3730f5d3fd601e800b084203c42a04fcf96c614ec7e1c23b021600c260ac133182a17c435580650c32077445f8a391cb5305609980650d5617c460a861914a606645b18fc186a6042c29d419594a61e140ca41338266269a056c2f3015937e66da87490c320a8462f802b033936d63a385f30bea37e2099c16b026643443a6890715d2200c8fb85431342268c348899f1b6a2e625a9c28d15d2218c87f901f16a53e4e23887089e5f11d4238838f001d3c7e0f1874c9e3700f401d87089c13262c4c78983130e31844c6413381763c6c37f81330be2382403280410be21d2463286af1bb608bc51c88d29e3702ec09985f11202382637e842311960de429c4d558ba22c52684c6fd1a1131961bc8fab0a712f8e0ab85d697c3178c5c9492f88ea3f0a099cbe302d602ec09987cd125d2f560c482e28a57150c91292091ff614e43488be08313016c6328541088214ea099c16b17aa199470490d117c61b1403280bb007a11ac23a84711f8204cc295874d120e243448288db16ca35544fd89ed1326278c4e4896513ea275c60b90a90bc612b436d8e7d033e21dc5c9828b052a25f443482f30afe062416f4d5595d211c401e90d11e36150429c810d1aa93c6e3a386050a8214e485c85430efa0ccc1648a0a826743440328f550a82150c2b180d9217203c426a80430a361d34483890d121e2c2c57488db11923c6c4fd89ed13c625944fa89d71296305c2f186db1cfa21a42bf886b012a052c0994f1b8a8647da5eacbe302d638245ea8f6501763c4e3e687aa9e0717cc78484271f812f5632d8e0921a22f8c0b580bb08ea11c47e08f030e9a241c4868ae911b644d45ea91f69e072f8c23a80bb08e23f0401e865b1c1201940b58f550a863aee3a68907121a2ba446d91f88a5714ac7fa4eb18be21d244698e479e1e14d40824e0980ca325e64b8d2b8be2396a64bc1050d5e376c649c22f147131c634788b50cf21de407085430a7904162128f0f020a284a60ac1971bb52f8e0b58c8501752f862088b9897ab48945129207241234647fd4bcda2fe46c40074b998bc634aa589c5631fc622d46ed822f0d0d282e8a491392325232e21188ca926322d4782421b9bb6186410d8240925f1eac1358fb892031ebc2ce8f9291fb3ac42c54137826e050406b477788fe452c7ba83c917c51c9640189a10cde1b1c4d1470d8eda2f3218ec44f0a710c5e3d98b1282d7269405d816b0eee16942d3831d062e403a18ecc9300810c5e05d831700ca1c943d2870d06390c5e35a83168eef3c4c0b5473386de1cae478800e862f1ecc29b41a18be206820b5c65301760c5c2d285a70b2205ac35a87b317be2f845298565046e128c498873282d702ec18b85910ca616842d385a50af21954032816b0e561d344828b65125e1ddc3a6890516ca243c464890d11b6265c4cd8c71012223f47c989008eef17c437386a31d763c7c8e7472b934e1ddc868872a92631bd4020472b8b2216843a6890715d21ddc2d283e10e56))) (q (ReplayFast.packedGroup 6 0x2f1a416c9a7004e03c43b087b713323034758899f133a268c4cb8ef71341203e22186128fd324ec19992008fbb066479d460d83263b6a295c44b0c25009e01389a6825704ac3ec4027804e03c429582f5052e3cc41e18765129e3a8a295c9810c1a03c4013899b0a56346c4cf89a3133225ac4d48e03095a0a3405b82f90eca1d8428f85d1132e0eec4078c8b134217846e943c38a460f0a306c52b004e03c45be87b90f4e1d7c135851f06e6267c4c089a31332266c4cb896b00821db425683bb051a1bf440789a08853176c214853c8a57009c07887c30a56183477487d91336267c68d89811332265c4b589a9134212b414685e30dae322a3ecc5f10d46184c30a90e31cd918363e18ea88a571f0c4b08b7c804f269c4cf80f10a56009c30687298f923cc2306c0f1115214ac394802705ea0a5c3b28529133226744cd85471a3603c43ec85f30bea29ac3ee877d0c1a003a3eec5471a3624744a288a712763a4c5f690cf02160e440318eb700611f6625685471a363c4457d89a88e5317c435186130c2a438c0cd8193042918361998077058914ae01388a901e214ac2598c6f1152009c4ab852b931247544c38995224a15f448e8b671f6d04ae2f886a30c2618548718197031a0852013c8a901e237bc01382f5052e1d942948c5d0be2355453590b922560b140cd8728804f26044ce876d01e222a46f789990a8e47fc48e852b015e009c2f085f122b21e44256828d1059009e3b6854723fe2484464891d16ce229c48b891f224e03c43f4899b0cce151c74983910c261a3c45a80f30c1a009c1dd923d09122dfc2bd857f1b6a16fa013c8610a8e1db44b68fbd051a38ac2f285e70fb2001c3ee882910fa21341cc802708620804473812b01b918362568e930a8e1db44bc89b521020a34715923d072613a41fe857f0c191fa63b685470fd114ae07888a91bde14ac4cc4def98fe1edc6ad85289b6b1b4458f4d99a1c635768ce8ae39d6a1a2a454c0f111522b8c45482f519370a5c4a78a6b94d614ea571c5251ea122a645480f1130212cc5718c6f8f923b9a571c8a912af03c447d4945923a245c5608afb1bde27dc2f1882c91f726644ce8d1b0a8e251447d85f10d461cfc309839118dd25162a3909f11f522a64c0895701e22b8c4cc8dcd0a573ac4893876d21e6247448f88a711ca14ac4b5876d051a36644a285e311512b8e17a829715c6326c4a781c11ab931be63791fe9abb14ec2a08535088215dc7e586c3022e0b143a3829d21ce184a6aac03d1e361ebc09e91210a76150429a84410d86109c2f98612995b1d240b9861495130c0c57149578f6e1eac54386f312ad29ae2a0853508823f2c7d8857692c3214454389578dea3ee2103c50d008204f40a082070a8125466ae8928929f022c16282c7219e3f0a045c0570212022a49ec5111e6d24ee145874314d60b1247dc9a9218225ac14689a7115347fc48e882d10f712b44cd47878ec20bd417c910681f7113c223873681e303c407d8787195e15843ab84d30a76133c08489410d6248323c3c0fb01e2258443d855b0f0d21ee3d88cac8f0f03c432b865112c22a2407d87b11bda0ccc5a9865900ca1eac51986c50a86294c3c3823b1bb63b5430c8f650bc21d1c23887771dca0b9417d89a311f6267c43d893b131222a44e6493b927a266c454c28d095a22a449d89450ee6322a49ec98712a2260c6aa893690f726ac4ab89bd124624f41dd887a91f725d44a7897112da25cc47d8d558776122443dc01310f534d63d58d1d86e609ac5204bc581523b925a9cded102e219a4a3cbc509810c763df855b17ca1e244338443063923563de86bd14a63fe235dc6bb0f1903ee07d899e8f2325e44b9896d226e23544bb40fb934e03c403280fb1aaa258432b8db5192e43444c0896b01e22a243c8835d0f561d5c26785430fd347fc68e891c8f232d4c46b90f881f73554078865712c22a2432c8db501f61ee460a89a70f721e9c36289471f7643444b5898113320a343f4879112aa256469a895e8fd30ce4146899b132e12b43f483bb101e25127ddc7b91f6503ee4d38d5501e2195c32c896115123ac407d4fb38f561e9c7b38fba92c335546da896101e134d62f18c8a928f251c4bc496192d6260432c80b71351251e4c789d3138a25844da8d35128d2a2654480f09f2f476c4fe4f7d807a465268fc5f51a3d3ade0cd904b1f921862704d1690d8e27da6fcc5570a2a133a62fc10d18bd03ee07d89a1132e37e477b899c9bf326fc85789bc81f743444c789d313e227148538961136a489484089df0bc647dc48e88a716ce23644168e93176e2aa4313829501f536d6078842f8cb20bd4217487b90f6188a6d2c29b19352a2648087570f561f4c3d38fb31ed62a2244ec8450122227201ac0350ef1355632880f09a6b0a3490547e98fd2207260ac52316e52f860b7800e8f231e444ac4901920213da57dc9a10dae2f62476ca9711da0f1244ec89d09d2067c45682db051621da480c4f511db0c7c3bb48df8ac232b23e9c7a70fa61eaa40bc6bf1a691f4e4978f648f47478c6aa87778a723efc2a046938d262efa306c5e7102d1816787918f0a7511fe5cc871911be23b2078c0f113490ff62a38f7c87db240464243098d82064430c421b94a61e040edc19b0c3104ce5c9896a81e304cc05d816b182a) (q (ReplayFast.packedGroup 6 0xce4185868f0c2618541d3839f0306065c0c682b90062003c03180e502351a7e331851f05f21d9a18ec5e3063a1a8c4d0431d863a010225bc99f13021d4c10385910af2207434f89990e8a266c25b87f68e8b1efc28f8dfa8d3f1efc2ad878d05521e2411f835302220a3435290d313321a7c4cd84ad0e8a228491e89968d3f147c34f481d8ea6081c2c8858f0b2615e440e47f7851a12b460183bb21021fdc4dd481d9332266c256828d0552269c3b687451056228448b923d061601043478997103a0c763e1865d09422e3a103c753040e0c744cf48fb8e7e1ce45018d8f13f50c764c0899b18a623ec39c873f0bc615e44a882a9096626a44d186591876265c18e89a092a326642bc895091f7314c45482a90966197c15488fb134d314e2d385a518a61ec42f185e10082268435586ff217a1ea2629c9990af226044cd8951934e267439f87390552151c8ff88e7123a229c5b3887f09c91cd639a8c990e5d081e103899e90f70dc43f6c7b7205d081e4c08d8113321fb4103481d935225448e542079352268c36682068fdb1d4c6c0899910f615e440e899b095a269c4ce89a30f62357c4cb83bb0fda314c2a186c70f121aac4d0482d8be242f240ec75310f6169c2d28999134e1ec46f6833313361ec414684ad127201046e98f6712a62684416881c9ba70be46e985290ec5374e3318ee69b03260443d8d810552269c6dac4b31b331ef47744d818ea621ec2d385a5134e3f1c02048a98f7a1944454487b90f62602492c5a50b4e1edc51d804090f7266443d892513390fb68d783ec9a0714842508d029a77409c3d5454980e2152426147f78d9a360236fc6df0fed2f167418d3a8c0300245e2421b8436180264dc5611935355e2d7801689630a442584c0d8e2230326aac2a3206d34fe1518fa69a771db476c494381de250a5ecc79317b134c669890cc8f2318743c84d359a6247da369c5850da501ae3c9806a96d30efc5b44bc585462f12683c2991aad326e8b88a6a8aa70a642a940038552000a589c5f11625086e10d8b5291bb00bc46e47ff899a483236dc00d2091034e2f186da81a303440694759851a1d62258c4b10ffd322e2b18ea0960f00ac5834c6f8dfe3e42606c61d1c112fae146918497d313fc8c54327864e3c3a5dcc76d21612dfe2fd8be896ef17bc7cd4b6b8bea34fa57dc5ff1a750c262fa830894d71584267496188e6432a215c29b20350dee215837a82bf17bc0af49578642471a4a7c23f1da1249614685470eda24946124947895a2ee42db85bf0afe053a4a2cbbf1be61f3c2bf916e920338ec1cc480f8d5638623a9c027134913ee2be8ade83431a8c0d043e3808e08020c7cbeb1349009e013818f07c603c423fc5f10d56184c6cc861487c7009c0c780f1063b1aac2f882d78c260e7c72d4207933a266c2be8e0c83bb17c435581dd0c29063e103802701e20c743df82d7031e2dac1818301220d063e16b818f004e03c417d87650a4a1d4c14b860d07c60664772809b1f1d0f8e29c90e30c2e186c3a386bf09f50b5e0c78027040e240438290d307c614ec29c84110f0e3dd402d80ab0056042c7ee878f0e921a3c15082d505ae234c10c8cd104da09bc4d489a322d2267c23f89a08f0f13dc7c384fc87c7063c013831d0f7e240407883e30ea71d4c4c043e385ea0a5c3b2853b0a723174045843d170a0b140cc860910ce0f8c76b475393360c7401387bf0f0e081c4cc8753213e267a3a9c4ad21a61d4c4a8896a8f0f081c4d441958f0633fc433418f804e0c740788787101e0c043c28a53032a0a5c3b282c3058a063c0618ee4901f1e1c18e80270f021e1452985650f7e2404078819b0c2a186c3a385f321220b0c16483ad003a1d6c0458541087a3224236840c8f0f0c74013878114a6150c3df820701e2203c3c38197220d0d4628684f706a213d2407d0d3130225ac4cc828d0966065c30a861b0bc20e4443d89468f0f185430d85f3174a143427b84f5079a203a18ec207004e03c43c3855b063a2f943c4823f1f81240601387bd01e222a63af87bd1bda1ad416787890be6294c11d82371922419c39b47eb8e6e341c2514207804e03c43d8876105ea009c3d88fb3004e1ec43d58a3306e62a440788761200e356c3af88a9040e41cc7b2852908d610241c88ded0666266c4c087b10ec20b944cc896b051a1fac49c48a9804e28cc3d887ab04d621447dc482d9726214a167c8170d6a207a013c02701e220b4284876509ee0b3c0548b76905b20b417a88a8901f203c3bb42078f4e1f4c3d58f6b0dfe081a454c82d004e25844d388a90eb62402454c94f004e03c44b088a90be2391c3a48a93128a255a4a7c027129e1e9c69a87d2929f2584078812b14d61edc4a74a6b81e2258409580270ebe29ac579c9a7115322a44cc4a6b8f4e1eac42886f5040d2586416802701e2143427b84f5079a0f243bb880f0be20b3c3a4480f831232242138fdd101d253e4a789a680bb13dc2f886a30e92185402e895782e6003a4a7c82d05f226a47c580171152261201ac489006920b607880270eca144464d882c928b017c02e8af31d4920b601380f10ec230344cc882d0f9204ac4d388a9933e26744d490d10a8e449448f89171242239456088c91be218844d085830bc61b5c4b589811582318c5c9835f095e286c44a8e1d03fa) (ReplayFast.packedGroup 6 0x104c3ab822f0c352ff60778a5f1df2167c277842700c200b40474189986217d42f9874704e6304418e800f01de06242cf85a300822f0e07789df01520d9c030832b022a023a0c4c4f509ee062423685409777106c7f648e18ace294c27188e0971f097c0f84b7586d2010252ac23f06b5277e14f8e0705f6366c2cf8b4c9237108c29f48f781ce22d246ec8d51249207635b8cb88aa700b401586c2863b1d2c234831d0aa6304414c82f506d63d2c422881d0be617d47ee918101de23746b68330903b1d2c61884688b87308c4cb4553863a154c40e85c2914700ac0cd8a94913b3b7401880e71a0d2076328874b08d20a6417a860d0eca30c42f9881d0a5222740cc819b0c1200747728eab1fba341c6c38edd1a5e1274204489d9dbe1adc1d38c90903b194417a860d186217cc14c881d03322ff4772481d8ca20bd4306912b00ef01dc00745c38e9611a418e82730f9210bc798455383820c72292c2991dba3b7c162819b010200c2139c52506920a6417a842f0c1a0b0c13984e301ce154a292c5f10d5609cc1fcc6191282185218ec99b133e1d2c23483f90d8a0c7429285c313ca20744ef92350f6e2a1c4288fd8903b1b1448d85f1053e0dac7348ba31f19170e36286cd1b7e1b5c71189df13ba1a8c0d0861507661a143438041045e03b440e9061054e227467d8143246d14963a5846907f20c744cc89a712d614945ba873313461b1c4d045258d8a12b44d4857d0dc61da436b8e031bee26842f886a303422f7c1d986850d0e1d4c0208391115a047440e8e9309ca010c451861f10d20a3c415431d8d8a22a4523831d13fa45a42f886ab0a490c7652388a90d8a1b1c3668c0d063a17c4292c5c30d0a1a1c871820b042629521fcc9990e9611a4292891d1256267447b89a70a8e31f44d4873313420fe45bad2350f6e214453d895192a20102399c5f10e6629ec2d286fd1196108c3d38a8d1d721a32399c8d51cf61ccc02048f7933a22a452389a313523d342be89a10f321ce42e18d8b132d170e35585f1148e195c4078613073e0e9c2e18fed109121e634e8216905f0be468a452593321d2c23488a716ce23644ce896b095a19b441789a90afa38945db84e5132e0ebc29289531cfa38045dd8af501262e3a292c9970cae02444ce88791272314c29288a9043e0e448df4879812219b45dd8af5012615146b0893b0bce2f0a417c66d133a25ac52389a7237e151c1c88bbb1c5624e460e895316ea39f44d187cf105e21e447b83bb247a18a42bd8f7291ef38ac33684ad0a923014480848711ee23244a34c1d95120c0c60e899698a70c0c00d8525199e087c2068f6f074e00f4253466d877a19b2492c925008130761dd8629033e3d2a602cd611cfa37344aa4bfd81363f725efc6510e892e3e2a28d6096eb194463f87b710a21d845ba87470be617d400780ef18092dd630b86131b4222fc5a08a7b054a039c1984b538b4e0dbc3d54a478f62205e6f688171fd925462d387aa92770a7c5f8492586de1cca46ac8d5054e03bc6fa473381da488401d85a70e6623fe2128a4691ab1bfc1088c6f0bfa22c6212868c91431e743cc835d0d8a23fa44ec03b01da14ec2a084411a2214d42bb832f022e250c40e8427001a085a40ec4250426003a3f4c98112d620743f4899e903b1efc5a947e9804e16442bc8767103a22742f187e9239624ac5b382f50fee22844cb923d03822742450c2f50fee1cfc4de89c5187626aa44ec81d004e15e43f491cb12562d9c46c82f50fee22744cb923d133522764de89c516ea26aa40ec0270b2215e43f482f50fee070460947f78a3e2cd23f4c7c30ca23cc23b3c76d0ee2280a3a9c547159e2ba463a8e9288d311a44d246bd94a614ea35dc7b30d7a294c35d8bde8e8b17c4737473d828a2112234c469040e1cf44b54469933e009c1038469130e25a4851898513121d144c787531a46265464f86cd07ce21140cf80911f0238923a9c0270af216942d3804106e20f9c422826901221ea427387b1115a264c8ea8ae9038234d23a2c2f5130e26144c490a311aa264c8ea89251a46265468d8c9f108a024471288ad159e2ba43f4887688d3081c4cc899b08d21d140138d23193e25ac4228091095a15e42738b671256472c4d447458e8a1ec45a9896a8e8b009c2d385a508d215e43a289d712fa01044fd84ad06e20f9c422819f0122139c45888db03f207044fa47459336009c2d385a50af225ac4ce82f5095a1db42a3804106e2211404884e7115a2b3c574887717fa24ea34fcc1d181111a6013874508d223546da44699a46327c2bc896b108a050c020846908ee269c42283e7052e0bd43b6899b095a1a7c4cb83bb11391a7e25680910cba1d9429284e7169622b40b78ae9037a1a7c0ea8ef08e8b2494013469f8eda41ac3bc44b785ee40f2103c9a502571d4c10384b702562602331c55b0f7e1aac3c4412b8b2215e4095855b0f7e1e24454899f0e7e1ce42f1831d0e8a266c355866313e10c7635589f68257267c2bc859113321cfc2f087390b1e0aa42f1831d025626a48e580b7125619645b3869f13ae48f44dc469fa39624a457482a906161a3c30990e3242227c44e88663987626ca095c6510256268218ec5790b220aa41aa87410bc2163c2c9831d1352472c05b892b1252198c42b8ae90d3e17342e289a70552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac3c845c39346170c4d04791908a169446f88510f4e11c429c85570a8203642a1803d007e1eac548916706ba03c4798875f0a3226044d3879118822ee2422c84510f73ee44a8484593e221ec4224c198c0e25024f8c5571bf216447a94845927e359c65e803b0d8a09ac775826513e21eac2d08a8318322114170800f05f21d761d18da10eba40fa196cec1065932f601d86c504d63bac13289f10f5616843a38ebc93e315c44f88e6898a346f426b47918f2225d24f8caab0e8e32bc86887ab0b4215e47eb83e7012226044f889ed13ea26e462889d693e327c48938cbc93e327a44da89f118a2274a65ec99b133e26843488c51135e365c65e45c3933e26742e1899a9a5b16945964aab8cae2aaa692c6fb1d8d34561ed87d89a232a4c6d0819d005e0eb2687c1b305f23d846594ccf8e960e2c3ec4cc38df61a325fec5410a7204347fa4b7f81da0dbc2d3803b10f20a6429d8b7f0a6a2ff264cc00d00820f6c3818d3c98eb06c46d04c6f8e06003c1e5892698af0db47d14c4f8e020f543194a6f96fa34445374c4984c215c2619c03b001e0a9c43c4ba7974e0102610c76918421e6260ec47308ee18ca60ac5ad1bc21f6243cc8790661304e12f825b0c692f9613082650c692f3e3cd89a8978703b462946a984161aa4343466981de19a452f4b7f9a2214ea5bec02d1a1d19a63348c32968718fc0134b0f8fb22c9c548863492871cb44a14acb84d61c2a523c47108da2dfa518c5ef004d287e0dc872a8fd318dc31982690e151f6631b8eeb0c65023e2f783db011e2a4a3a5c47108da18ca395c63508ea18da33ac0270ce317bc618408f97c218da013c31d011e1644013836b16f9172e23890790a8203bc7ee8f2e898f0104095c2f9180d023e047831d0b1a009c2c6907906a216345188f84811f0c743a5812b063a023c28f84c70f862c3a119c2991dba08cc36145c18bc619c2263c4c7063a023c28f82f5166913be20d8450898f0c7404785c1098e147c55f801d09de0d9c1b4835d0cae172c83f867513520074670892915d21cac63d85430082163c24a840d0bae11b422f853c8e5724ac4538fa10082125420783910e561a444e290a513a51cae91489c28ceb27b450189f50082125460e840c8b970a7c2f88ba31cd2172c35783790082163c211872a8b9717c430a9213117e19d2263c51f0f7e156c3c6834d1fda126c26344ef863a023c28f865709de17043ec801d0ebe1fa401f87150b962f0a3f4c31d09de2b2c5e788f10b1e01023ecc31d011e147c55f45c5992a447c50f45c19b9a023a2b8c2a7168513be2ad8be4811f0c743a5808f025511263b48f28885300346d0420394be08341018e85001d023e0478651063a15c43e18b391e621d7c3b087d90852163c2c985c100820d9c5e7844918ae13ba224c29f18622f3c2f980ef148e3be2214c31d011e1f0c59c8c150ca22b2c224803f093240a423884290ab215741bc8b410e6e08d46488a9507120eb2224c31d011e15c4565909b1785023e18e874b011e04ae09587e8811f0c746098379089217142ae85330b82023a5b9c5f1041622d4345408f853e2dcc59087630d3a023c1688061179d304e18e844917ca304483f8579189e304a523c4270d3a291a5f2c7bf1501292611e8a490c2523de82c866e8e573c3c52f921311ee14f2224cbe506ba0c74224872b20fe41e461885e10be6003c07785410822349467089ef13b226ec4fe89f7140643f469690591a312f9618e8449178723c45e7472b863a11242f8911d0aba0de445a915f228e41e4212872a975b41e4007423d8c2e08f43094af395de03b44789221001d2bbe01d803d11fd2b5e1818d14959703b414f83690d3a0de41bf4a47805a0d6a224c7bf0ab62f9429b834d1fda112453f85db0baa4864291815893bf0dac3d5431d863a02a42d0802720f2291c2d0836b186223c457748b18be63172454c06f05711e1e134868c89df0a9c077804100c21cb408a8f00889f113c361418984fe06bc0f840a983121e1c18e80a9004e168c2cf88a9052e0bd4328860d0eca13bc77248a98cbe2b2c2778ad68f0f02a43c38af3015206246cc91068f0f0c7405480270312441c2d1859f0cbe0be445887648e5b2eb419741758bfa10948cc86eb1c0902a6454831d02ea02a2300c7370e5a097c141417585321d244ef82f50c023d140ba8aee815330c418e85f30bea003c5e180ef01521e1c2a04bc38b46167c14f80411786003a45ec2a51c9922a60c4831d11520a7c17c8c31180e17cc2fa800f01de02a4383806106d22d3445e859f189130761d78c04885f10342058445094d062660e831d0312009c2d1859f085e13bc8838c6f154510be60e8189220e0bd42178764983b0c7460e850d157d307617c831d0312009c2d1859f105e1444277801f0cb2307256bcad718df2c9c4224c1d808206bc7b182e0957f0be466148b189de2afc16f82e10e8e0a84151837504c609ac458800e97fb085c1964189853e0c7460e851103121f246088c310be617d400780ef0152018459c8ee505ea2ff408b808e96730be459c4c538a823dfc29d4c1d83121f2418e875f1862195c2f985f521c2415a603c29f06ce3dc2602cc0717b509ce3c784511fd906260c48c310bea17cc3a3827318220c74288850d001e2ff42b2856714a62e947f684e31bda) (ReplayFast.packedGroup 6 0xe8c5d640cb8b2216840f984d7099e14b481d80cd15f901961528041041a29ec194405d83e616842c8803500ca150c2b080cb1d760172119c5c3134d032e03285331fc616940658a7b2109032e01a85a10b4a0f8403285311af2169c5a9804080cb00d42c880cb046607cc13d80650746415416985a70b4a1f3415b42d39a52003c2a985f519590ade02f805b1a1509ee06584d7027e169413d800d0bea109c3a48443188909ee26b85a103e61644267852d00f2020c81d80cb027e00d40078a5d0be629243328371096d08ce06581f30b42164401a8c9b0a5a08cc1c8827b136e27544f989e113f22f244f5427b8b4208e601a8f1e846738c426b808300f23f7427840cb8b4e169401a8239019601946e383a30756415477c80e70062003c15281910082083453d85f50c2a0ca41198a5480bb27cc4fc89ff0d220172065c23914ba41e426b85a103e61644267852d00f2032c04180cd006a16941f085a706da003c7ee838f083629243e680310cca1ea40cb827b1dd607aa11cc591095216840f990790472371c1d182739df2003a11cc4d7099e14b4041807904e6003a02ec9b713aa27cc4f089f9184627aa01ac0350b4208e466682b7064e0d44169863d08f2132c02e4351806a08e415b85a105a6155c13b42d3999a17dc513853b20a604f465e8b0e856f1bdc2fb85a118ae332c5328040847300d42d085ef04721bb431e8cc517020adc58742398bde00d42d082390e021c0c16983511fc615842028965047a1ddc26584f6880b00d411c85a10c5a406427e43518bde1d2429c853b230e34f402f8f551bc2474a169c35105a615845684239806a0d442d08a4d047233142f787490b4214e429d8c5120a604f402f8041197a1012526c3510b4207cc642856105a50e362d0803f07b23bfc1c6462f81d6314a1a8c5a122d621745f4813b07b20f5c54788bd14f63312169c5a10a7614e462b8a5f01da33445264035806a0b4c2ab859110ba289c7878ccd027a0f6c5938f5e85a700d437b85f705a618bc2b18b1304ee410c86e83508c5f00d433882d3199a0c9c37b85f7144e414c1ed8351997a18ca169c03514b21bdc2fb85a50b4e23ac1a88d2707b6468465e805909ad09de37b82398f4e07cc2b087cc806b09dc01a85ef0e920b4c11c855711be259429c42d38dda1ebc1698634847318bc2f78749006a09dc4b285391fc608e411e49658bde1d2c64486130aa62922317c5ef006a09dc33881f30ac214e465b874b19110ade01e8a8681ff1f8c50540b39a9602ca01ac2770ce207cc2f7863d0c861d241458cbd0c5e150c7f185610aae08748688bbb1abe1b143808041023a0a5c01a868f0c32060c07f89f313f21a444ff40ff8e9a241c486890f15d22c6447988c9141627ec4f189d7137227d44b2897d1812122473182e9056e0acc2bd871d01fe35ea01acc4f0e9a26dc4f089f9006a27fa6afc1f3190918be65e85ef0e9209dc33881f30a76017c8298f5509ae133c3d780e10c5e357c28b8c010111357e29680cd206934f600681731e06110c30c4cbd8c16250265bc53b1c623d5407084f098a314e401f803b19123d52627c907121a2ba4479877913f6278c5eb89b897771c0c64248df8f6a237a5add0530f5d09de13b863d06a1291e38181b10c6a291c31c43518b4a169c64c85ef06a20e8c65b47e5a312262213bca5d03e615e42c88bbb0a86158433885ef0b4a1c0c13b83db1cb109de86883a30fca26dc4f989e113f227fc604869104ed1f9686887e50e9a241c574877914161a3c5ad86188fcb27ec4f187e513712eee2d285a7008217bc38185a50b4e19c43a48c4f07b62eec8d04c4f8746135c72c838b027d1c364d3870d13012eee02c805f18a12d4e1b6904d001d2b460f980410f9a2d4a526cad106fa1d22139c4e30f1e2eec13948ffa0f229343a446698bf2313a202c74b0bf622aa1a8c5910b4e16940f985ef047a185c3ec8b5b033a297454781b1202d07ce0f983510a32378a16ac3cb080907ce1a881f30b422a5c1e283d907ae19a445e8a5905aa333245ec777084e314c0168f748cd30d442d083c507ae0f6483888bd0cd2003a45ec35114b222f446a82a7171e003c52e88fe996f16942d38d14992f06c431c4b35853244641a2822f065d2a1e3d7813d18a61504493c38b124d291e2fc83da91db1bb4543475d9fc60e8c74041f386a21e440f982fb05f20bd42f78e690eba003a0f9c3510f2223b400f85ef0c7e3004734800f0ec20e8c6d08c4103e525461b88ff291db0d4428e8e1a8f230a8453b438d871a3dea1cdc1b305090e366688a47001d0d461cd85a1071a31641a8438d873616841e2850311da0dac618838d23f90e6e3c887b70f720e6c28c8b350cae0ea48038f5d12a10e6e3c887b1134e32dc2f88e691cc21e441cd87a11a4e003a1cdc7910be21d243d88733192e08e61d188d283e70e6c0cb81f30472186a65bc7910f721edc2e14c418b4a169c3d28041035e0b8416d82a315052e3e2d286fd0846332c2a085fd1485296e0ad810f1fc129062f88fae941301047758b8e93e314747778085060232dc28e8301141225043b245c39346268434885c292a3146473883a91f5e157c78384a708091e463c88f6712a21eac73d8fd892a33d9c1b9895114821e9a4a8c37314b5211643881e5001d1e4642285a50f56)) (q (ReplayFast.packedGroup 6 0x185439882591d6902360468557006a01741c080f100b6029c046805b00ba155c51381f311be0fb2046c381006a0174078805b011a00ec2f880a70ac63f8c45a82a5047a18541d18197001e06f46aa40a79e1e14e429d841f01c203ac01888b50b85023602d85f1011a289c37e88cb1fc5023602d85f103e6029c4db89f913c2122401a89eb00820d444ea83e10776233c04685631fc622d48c8408d806a01741c080f100b607cc05380410dfe33f404689ff0be226444db853b1eaa2f341c8822d0d1e0fac4bd8c6b1e710e0602e805b11c623542028381124908b62f88bcd116a18440728cbf1b19029e02d805d014e155c787885d006a08b4078847918ca03ac35785c3854a003a23cc05b014e155c51391af014e01742ab853910ba016c513841f1e1e17c45e688b505a70394714422d80ba029c02d8557144e217446a8a56814f017402d803503e6029c373816b05a608b42f886a303421d144518cfd11062f345a7422d807a154c2b18fe30abe33dc6e784a30e6208b411b823514720ada169c0a705a600d40f9816b00b61b9c23c45539e1e14e429d841f01c233dc8bc44798be21a8c0d08ba90c2a1a1c3988eb504fe22fa1efc13d0f5d0b4e02d805d1e65029e02e805b006a0b4c053847901e20f7c69085c30aa6016c02e803501e234842e181f300821f347b545c38ac21814046455380ba016c0f98c85052e39845d18a9b001e19fc0758540893f17c411e4479814e0b4c02d805d11c60d14017829910da0dbc02084058dfa108c5468b8e814f0b4c02e805b006a1014078847907be127c36286fd00821d34483890d15d223cc2e185530a86029c4b68c251305154e787853b07ba04ec55b40a780b61bf4362803500ba03c42a9876d0be231c405345539312154c4c745c393c626e44fd855389121c5c34785f1014f184c30a874916920e8c0b980a7001d13467848b490c250f7e01a805b080a0f7c1f085f118b2233c59143df80ba016c01a8a2708462ff42af83df095623d224fc40508f207cc02e8c8488f300d402e80f100b615840468e610c09101602d805d11c60e0420286fd11b910160f9805b00ba238c1c087cd06d61eb21c0c5610d6630fa1a8c03500ba016c46a80f10dfe00ec0f98ecb011a1f32169c1f3006a017402d88d501e21bfc01d8c85011b158483a83ab1f9e203a02ec1f3134a16942d3874d0082265c2d08579120a2d9448688db011a01744cd83bb19562edc048873f052e0dc471a8626811b00d44cf405d80b616940468035062e16841f085a70af20174467899f134e01044cb874d121a24147ab88db16ca1a3c4d8800f13360eec6558bb701221cfc3138371054638d214dc689045a1cc2046c1f3134a07cc046859100b616942d387cd1ece0102060c8d500810236657805b006a15e42d085a50b4e1e943d0808d084a17c435588d0811b265c4cf83e1133639843a6890516ca243446d85610a7e0eec6558bb701221cfc313819f05c6017c467800e80bb235452e405b80ba00d402d85570a720c7c5f4805d00b6155c29c841111be00d40f9808d136e27cc4f589ff13aa03044fc87bb1a7503062f1876b0d8e1a4447b8d18811b017402d85570a7200d40468f1f0f760a6c24c8c8920a61eaa046c03500ba016c04680c10532155c29c82d3068a2a146d38f9285a7017402d80c107022174755829901ce03b42ab853900621064542836b1fa9023642e80ed0aae14e43dd829b093e12642138cd106da023214dc7bb10ba155c84c85db0a2e117a060c1f300ba016c2ab885d0a7203b414f8a8506d611c48c38eeb05b6436c17183050182145c268427b83361ae430d405b80b6032e0f989a480b70a6c01a805d0196016c078827b0ac207cc1a882d3134d0d463e687d2853709ec01a805d019603c402d856104660a6c169c7e30ac243447f185430efa228c0cd85f50be60ccc15bd10d001d0a6e739805a84f7016c2b080cb0a8608e686891b3134d032e02d8fe301960dac02e829f150a1a7437a86f314ad032e0f9805b0ac21f341b5805d0f55016e02e80350a7214ec18f80cb047213f402d813b008231644554239853607cc13d87ff09a614b411c8c5d0c1244aa11cc1f3053609ec02e85391912119421f8387230e08e418b803502d614ec06c918d06ba234c62c87491156181c072873100620a046a58751120e269c4b588631772260213dc1f3047200d40b5827b053700d40f9823902d6017429d80e7053644449178b41054b17d40c886148537017429c853b01ce297c01a81f3047205ac1064239819600d402e8539063e14ec11c84fd00b604ec02088ab19a2234c53a41a99eaa3c6c5ad410989c600c43c7823b0c29032e065805d0a7200fc644803b1d363d52065c1f301961f3402e8539007e322401d8f5506da1eaa065c03f00ba14e4644803b0a7635645358f550212015c1b68203198e0224066803b007e2a147758f4a80bb017401a81f302d616442d280cb0abe128c7f1856314ba1bd413e8b410e61032e0f989a500ba00d40f9816b01960c5c2d0859104f61ffc82a83a30756169c2d280410b22169425182a50d1e2d0430880e5001e06a4085829b059106a64d38f570ea20b946a581a904fe07b2152c6f50e6209f401880e51fba32b4007427b89ae133c09f852d010601e4106cfdd1491032e0658dc71df2) (q (ReplayFast.packedGroup 6 0x99c2f78ded208e1d244ab83db071614fa0b0c7030b4a16842d38c99148e17bc31990dd1b4105762d285a10b4e3264381805b197a190c2f784f100560864144924280b716841b6805b0f421c0c119808d1501016e1b685a10f521f34046805b02b90236529853314f9016e02d836d0b4a1684046800b0ae20f6c1308638811b016c1c18f8280b70db402d90790952168404689411fde13bc00782a70e9217bc0aecf1f134903064ed89bf135e48f44e6408d86da1ea43c18ec509c500d601a808d018216443dd83b8818302340b086e70182402c0b081f3006a023414e815d033a1b9c7f1856319ee010424b8423053506760b08a2702ba030404686e70aa601020aec0c1011a30bc0b040c18b4e16940208161011a0574060803503e60584046829d0752348446a85a1006a135c0f28845027e31bc1f640c182c2023452e80c102bb3f8c2988b06818305840608f66829b1c9c12c86868183169c01a808d02c206741ce83df02ba0c5c0608355059a053410681a8829b07cc01a808d02c2169c0ce839d07be1a9c3738cf7006226c46a09191001e134c3a3805502990f7e7f38c8b189a003a166c6a70e4e09f44d88031001e322c0ae820c833b02340b086e71626169c2d28041011a00d40b086a7033a33dc01885f12321083607288f8833b058406084d7027e01f421281a88183169c2d280c102c300d41d481611fc6158c16681f3006a023414e8b410b85058601a83a9059a00d40ce853903e6023414e81e502c20832166c03507520f7c0ce81f3006a023414e82cd0ac63f8c5a082a5047a186c2f98235001e181437984970e61181631780408bb712042a043df811a06741a8c6f520b50b361ef819d833a0ea401a429d8c8e05aa0cec2cd011a00d4329819d053a079403f8fe30296170a0cec1f3006a0b3404686530b4a169c02086f5001600242bc8317033a150c2b18fe316a62d0413e90d10c361cc40cb847b0c0a354c483890f15d223248ff8350833b023401a86530dea002c00485db09ae01f409f8b41084e186c017849d20260672302c9e112f6264447389fe829b0dc40a645db8016023418b80ef1df20a9c1b6832b16fa109a166c03507520b3213dc27b0061170e0cd861a859b0b340b0808d006a3f745a0905c859b00d41d482cc893f0dc40da82a105c50b3652e85a5011a00d43298fdd1f5e185c40e823d0a363f8c26b8e3f1d8214fc213800d033a16947f184d71c7e14fc213800d011a127c10c86f506e20b3224fce3f14d9101617b801b031105360a68cf0811b02347478034811b00d41d4808c856f1bfc82d427780361c520d4ce61001d052e4a78fda811b02340a581a904ee3f8c15b80f1093d0ade04681a90ac2101446e422d807a108c7bd41a98296023478781a903ca348400741a987be052e046814b035214c47f185630be22c4c45a8ddb0dfe2b8a0fdc65b1ff906a6046814b09ae04fc21285f10e920164714414d86e241020a5c5a70b4a030404640ff80b2003a046c0351d1e00d41d480ff029602340fd8035029a03c468f81a91fc6066c11e861b0be6253c15b414d829a17bc68f822d068b30f400741fb81fe052c04685610a7641d41a2856103ca0e0c62e40ff806a0ea40a5808d006a07cc0b785431fc6158486885c301e208f42f085f50be6003c02180ff13d627cc4fc89e112f627fc4c890c70d8e1a4419c891d123e248454588d911ca23240fd81fd0cde10442a080d900ae34c426a850113aa21ac83140ff811a00d40b7814b0ac2150c07f89a683db065c0f645c38c8217bc11e448188da0e2c62943df82de00d21a2cf1b07bd05be6a88e568297023401a814b075205841a2816e88f3064c76a43458ac2138c5a2432d86da2e1a101c2031c59052e04680350752052c2b0816f853e0dac3a488f11fb9052e29d8a5f01ce2aea065c36f01da1a72046c0cb011a150c2b0814b02de1d344838ae91a6a269a0b7c5331fc60a641a2872d14b9052e0468fe3043a15842a185a70b4a15e40b7832d0082090c3a68907121e2ba44648a0b13f6278c0a5894a865b05bc04685610a62150c01a83a90a36378c26a80790e9a241c4868ae911b6282c4f68e39075e31646bc800e82df02341b59116811b00d41d4808d03ca3e3a046c0350752135c72a851b1c7e14fc208808d029a05bc0f4d0d1134e267c4d189a10d221d342f18725120d05be52e808d03e61f3401a83a906da0cb413287a8829b19044b2408d806a0ea426b8e550a3638fc29f85a10b4e16940f98caf0f4a1e8423c814d02de109c2f98749133e268c4d08a5d011a06bc36385e3033e352c57c416f8d7e029a046c3a909ae395428d8e3f0a7e1d1c02c84f1011a2a0c0158427001a0864170826d060a07a40ef8616829b19045cd8b7702de053223cc5a70b4a010401a8caf0f4a0ea4196826109ae11e4153805505c511e601a8e550a360ea426b8e3f1d8229b2196c5710659053632085ef16ee31d442a414b8b6e16e40a6814b090110c61b882e280cb3b74032432d899e135c28d8e3f06590fb61c58d2e871f10dc21885b6870327d44c98b9312f90d462db89e2845b0f2c1c741a18f9a2542053cca10f1d023601683a5157501764bb897919ca25f202dc7cd0f5100d601a805b011a1b9c02e8de4806b016c04686e7006a01741c080f10be21a8c0d08ba90d0e) (ReplayFast.packedGroup 6 0x136c11282870486416c36289a703ca434425684db0e9a241c4868acf15d223cc14489dd23ce263474380b11c763a0c14d428990062ba42f18efb0d2205446728ff713110a1e4ed898b13da1db414385f10ea6241c84b4287851224745859096844b26fc4e48351056e0892032c06500860d42032c19d030a23541b682870486267403289a0853715fc2bd8a3e80cb1d344838ae905122b3c256830700ca27ec90281510ed638cc5f6877917a20ab434b834280cb12b43a6890516ca243446d85e315521b1c630866d095a1d344828b65120e243446d88f303420194273428993b627a44f68efb13cd0a1e0ce804311aa061401a89bf13920d441124261952a065c018422593861dac4e089c50e9a1a443638907121a2ba440188f311b630d48858b990e321c5c336854b0a9a089422a87f4833b00d426d8243008606140f984ad033a0a1c078846904c2267c4ce89a313421d342f186c718c2243448288f311b62d94099866d1552068414e4287808606140ce81f3095a090c46a836d133e26744d289a313421d342f186c718c2243448288f311b62d94554866d043206846e141e5931e1d3401d803f006a24140f2828684c300ec01f86ff0be21aac67e919114262f3435e41e5a0b60dc414b8eeb03c908ce14b81e597aa02b614b82db015a0b8a0d0c57f0fc2286c43e89011e2a16c41138dbc833b1bd4538418784060cb4529418580863ffa02dc63f0bde1f62021ca5d00b6010c01a80270bee1bfc0dd8c4a82d717dc3268d248163151c4838905121e2c2c5678b651192319c5f6811f1b8616dc2dc845701610116517811e8087016c2f881f300b623542d0803502d611a412185790e9a241c4828b1916ca0dc462e819d133a266c4cf896b095a047c6e183bf051a0ebc048849f008a010c0c28a1b190621a45da8c0b030e36f20c2c74d120a2d946e18091120e2b3c5e5811f077e48f4256890f119224343f38b190486048404a86dd127212dc4a98dbb147a25143f881851c290116172903d1a95010e256874d120a2d940218045001e22941c88870833b016c46a898082d726943a681f30b42266c02d890516ca17dc37f8579023e0ebc72c40c193e627fc4e389d513c227e477d8ae903c901960488ae9133a3bec0d089ec80b7169401a805b0dea019401387ed0f6e1914133825d164a18e439a83fb173901962d0899b0512168401a806508d215e411980c113321d348688907120a243c585819d16ca23244cf8dc313420efc56784ad0486178c43b899d02d6151c2dc8c6717da02c609080b1163d05ae026828b0122090c4c9829306e221a416e809505e6252a060c03504660a242d0806508d2030402d816b0dea2664256808d1aa61d441728405188224fa046c907120a2ba44cf808d13ba26344bb8e2113e9023686885e30702023411cc54723fd08ce7e3805a826704cc4c0408d92e62e4c4c44065934a16844cd805b01820a240b5808d059a169c2d28fdd103a228c032889c811b016c06085a1051205ac2d3808d1aa61d44172900f080a3102046c0350af2016c388899901820f941218907120a243c5678b651192047c6e1899d011a151c74985b70b720e3c22b848d0242226a046c05b011a269a060c5a1133600d42bc85a1051203042348999095a1d344828b65132e2edc4cf40c1934a16844cd823304720a641b68307006a016c35d82a90b420a240b585a50af203043a882e50c1a09842b8832906623f740078edd0a662ea435b83a109dd09861308f4a818312b44838905121e2c2c5678ae916ca232491f80c122e6151c749876b18ce38cc3bc838f068508ce1b680350b420a242bc89c7137a27044d58cab012208ca11cc5a1051200d42bc829b08d2266418b89a721a208e44cd8a251ff6467c2a384ad0776178c5638c02862f016c144816b0dea16943d9873504ba3ab214dc9a500b616842d2899b0536016c2d086f507720c5c6a943b98b4a016c1ef8035011a15e42d08289133205ac483890516ca48fc1dc80c087bf0a6c7ee43b98b4215e425691730ed61d4a18bc29f035e3faa046c36d011a3b3a144c05b0dea18f4144419d920a2d940ce42cd8dea0db40778571160a096476e849d0e62253c2218ef88537002c01a836d01de0a9c7568a6f0e59016e02d8035004e1c0c31f82898bde3e0a02dc2890b4200d4166846906da016c2d382990e920a6c7ee42cd8b42266c4d089a30512016c2bc81f3053b12b43a6890516ca139c048890d11b60a5c1b882e3033e07e44cf429b81de15c457f87cd1fd10a264d285a11336016c0f985790e9a24145b28dc306e2024414b916c80b7016c4d241e5915a235c0f2405b80b6268a119c29f0511016e2d0899b0466016c01a8999095a15e43a68907121a241446d8b651b86024414d89771d7e25a44ba90a90ee6178c0cf8877051610c214dc9a1095a267c2f18b93130108ce11989a085131d247ee8c4905c508ce2d0899b00b615e40f9874d120a2d9448688db06da370c10cc091133e06860d081f883e700d44cc41e59b8607e404881a1833e31ca02dc70300b606ec5bb419d823e266a0aec64f192d016e01a85a100b6057478f846882bb05740d08a53033a17bc3818f82833b17bc3608703197a190c30c823b117e08d46f687a52485058649189c482bb06842d285a10b4e1c0c0b0815d0f4a)))) (q (q (ReplayFast.packedGroup 6 0x14c02187b50f7600ec2c8837120b63e8c1348d3f00b63dec20881e880b7010c3dd89a300861ed4029859106e23e8c82d86c504ca28a419982691e960b9414f82e3012201744d08bb100b501760218e450b2200d44e489f5129627b43a785e3120e243c55e8acf10420ebc27a85071372100c4be809900de0fa2029c03500861ed43dd805300ba0184056820712f502b64d390ab13450186021859120b609a41b8803b007e08ca02ec0430b22416c134826506e2014c3da87bb00760a7c4788a291e960b8c19880ad06660b9404880d901ce0d6c10e89a5134e266c01a8999095a1d446b1890712222ba402e899f09620ef44d08ae90ed605447198341051e2aca02dc0430b2230d467285430666080a029c0430b223ffa021c0350086014c030802700b61bdc6be81a1006a009c1e780c880b7010c0308035004e23b402d86750c7e17bc4b287490a7215040628c5e819300d401385ef0c7e19a43958a931cd22f82062c03500c2009c02d863f12ca17bc02185390a8214d422780e10a5600c2059c38b07b5016e02180610f621eac1b980b3006a018401380430f622cb402d40b3806a018402187b10f56009c5198373151d01864d28061008602cc06280c9125e331464281d5156e41ec62141fd8d721cc20eac043125e07cc078803d00a600d41e6846d07a6119c7bd85390a821ddc4698535174a03945a087310c360a0c0ef81d505bd03260598043019107de2f7863d0c65031605980610086032449787a7018a108c2f88d4c818b010c03080b30192316401e8053018a2e5c2d48f78818b010c03080b3019207cc02983af0e9a24344cf88db1342305c06241f3807a0e32064ca85053e11c406440b380a6010c02080b303e60dcc0fb41f380a601041b9804300a6018405981f303fa03c401a8cc50f56085c2f882d708fd085e33c888a83fb010c02981a10167010c0298061008202cc0fe8cc50f56085c07887090e4202ac55b84f709a20f241fb8c5311a6186c0758be105c5085e318806083fb050409e85db156d07ce43286b304160d2c2098a39218a332400740b380c2014c021804101da150424080ab15c101864d280b300c2010c0f981fd0dfa39ec3d387cd08461bf401a822d144e150429a80e519ee3ed20ecce8303b22f120fec04300a601840f98fb903ef1ebc70f87aa83e701840f985f10d5634220f9c99b00c2010c0598053006a06842f880f1101e2664355847f0c260e9c1c88f150a863f3a0d0cfb9199902ce0308053008602cc1b58e7b15e60102059c06100a6010c1b5829f1cf633d4466804114a6107c076853c811b037418c4061934a266c3a681f3095a07dc0d0804303fa03c40598907011a0864835803515d20a5c56790d100a6010c69a8bed17ee1df43bc899d0de6018c1c883330d1e1d4c3d78c47042e0b147ee82d10a6a018414180e50e62124c2bb4219a1a2014c021899d0ea617cc2fa8c53001e03ac020421798ba3f7429d853901ca106413d41fd83e602cc0d08053008607dc0fe906b0dda43440ce8c011b9247fa0fec7cd165a3ee43d541f78166269a0d0c0350166014c0218a8506d61eac3e686f300822dfc076800d18a506160cc861a816726940298043016603164d18e9714e63ee2059c99b0166010c062803500a6267c0c28453133a07cc256874d120e2434482880311e6236c4d089810bc61b1c63087730cda20ac14a82930fae001c3e7889710fa2f1c48081f712b62de42a28bbe830b1c443848fb90f5d03164cd803500a60dac059871100862a1478d81fd0e12114c362899f0e9a241c4868905159e23cc46d8b650cda03144cc89a121f2318410c8dc3030a0684069895281931d2465d8540818b00d44cf874d121a236c4838acf0e22014c0218a850e1211ac23a86c5053e0dac4df89dd2352178c0cf91b91e960b8c0c28305018a03242068cbd080d07f61a48cc715fe039c07780ad112605dc0c7c22f042d061632d87af08e206142a18bf70722172a0c2ca5f0a7a3f742e280cb81ce138a060c36f0f5d02ce0218c55134626940608043006a014c4cc899d1342260460080cb1a96254c4b5828d0ee6266c3a8818f120e24342f485eb159e2c644798bcb1b7607f408e83730f5e1b146f481850d1e1f3c6ff80690a862fbc05941fd8ea2241c5678bcb121a23cc02084530e0221544cb848903fa37cc3658d7283fb243c464890516ca15fc6e181210b79032e506819d01962a3a0cec1b3202d061e1498c86830b1a4c6f440cb8bde190c470853b01c2138c05381088183010c0298a85053e1c0402080ed01961af2029c03500a606140134053934a010c15b804306a2014a032c5ef1f39014e4d1874d134200fc01d80430182061c1b8905b1dd634fc7bd8c89087a1044362818501e201941218035120e243440188f311b6267c2f186250c460ebc55b84f5117a028c1bb852f07ca102400e81bf13021dcc5cc86770d2a07f40d2883f1076221442783c108ae014a0c3c06513350306021835101820db40218f1281830db40218a85053e09940c38571069a0d2c7e28bac80cb090c021803509b606740c2806513d611a446a836d06a227fc4f9876b138e278426d89f9018241bc77d86910af615fc48f87e111ca22641bd8b9880cb010c1a8806483cb1a8c2f88ef280cb010c15b8035008606740c2806501e2) (q (ReplayFast.packedGroup 6 0x2d648f88f3161625342d787d1140226ec4fe8489003e0aa425882e5016a19345d581b304de405c3628324816b2d9c446894d13de0eec1f883eb016a0e4427585791cad12c6585894d0fa228044468857132a0ce41468a9d056a060c03184d707220fac1dd825113dd12a63b287630cba1f22214c72b0c6e35fc86e8428893f1ba48be449380122f9c76184750e1512363df87888903193c17c87610eca11ae28f87c888af0a64197445586ce384a220c03d220910f6511900c8863158c01344138a2a101c2698e4b22f5030e83f923080ab183414b8b8508263b94061805523022d2c7ee83a30c2d104e2f78b9b1fa21852109c21317651046371835f0f3509b6142803b1411083e1d481fa836f01040db820f0df609b2144c4f9051213d2203c5691621100e30a861303362bda200cc1d0fb10f7e32183de87f717dc01f86f91e190fb63198f2f0fd10fa631a872b0e150f7e2f78fd287b7038429f41c7836619240e343d38a462a821e7c6f10dde01021e5c3cf1a65071e2fb81c687730bcc6cd42ed8a42006c17641cb8a2e072a1c6c77104590e0670b868c86f7006c6d580a3118604e47b74377833a05640d98a0d1522050416f837187ae234a151c82f16721e4c32c81b3141a06742f78d0f0e560a8c15088d306e20e141c58721047a0dcc3c083790f910dce29c84830b8e30521b8c74711a6196430983850746283401342578f32095c3ce436d8cb62cf2180c5f10d561e24309844b103d01761b8836d168a1b04355834900ba0c040458d0705ea36921b8c34905320dbe17a82c480bb0db45a283510692138c35f808700ba38bc3ad861109b10db62b0867486030d241808ca30ce90d4614c83490f161e3455684e30d82043489e81931a0d0d1634c833f19b10d0e2a7832d8d2e31ea18bc013034d0c3e1a487dc861737c458f85b885db1284330840c85af144c74a42cd958613ea15dc7630eca197c3e4429d8a2e392a14dc9cb0a8e280a149c2971fa50a2627981430fb1056650683d70366190c2f7872b033a34fc00782a119622dac5d041138baa17740898158850f253c08c85fd0c32112c1c3840100610a0e1d184d7129e186213dc7690d9a08cc2be873f1875099665e8df884673bf45ac422d806a26a2112cfe5008108662be8b31154e047a0ddc1bb0c8a0bd430641bb8bde1914112800b04661f0c1328b4705ea0a5c68782191afa019476183d7070a0f540dd85290042184c020822d1681086611987c3044a1c8410c4265846608942f786451146057c1d180310c26242c043875b09ae253c63b42338c8a3cc2112c5ef0689086637285ef0c8a184c8c386f10dde1384451839f074201040108031168e0bd414b8c9d044a086443a80ab0e79089604f8224845b027c0a982258102033a10ccc2d073e14a210bc69d1eda0caa10ac503105d05b6281816d152d081e26a903f00aa002c54b91e509f1080e0cd80308403060c15d41f38c9a1d820eac5f70c9a343a0d0c38b030f1d2c21340eb9c2e1e1a06dc143018103661e58908818b00c42718cb8818300d42d640bb806a02ea056c5ef0c82184a030ce612305017614c82c51dbe021c7d6405b93221d644bd40538be222d430c819b0326085422080308087324c509403580a6010c2c887b9006a009c696805d10f5014e4d280530086164402d8f6900a6016c030409983361852030cf6710f5016e02187bb1346014c02d842300c2010c0568453006a16bc3c98099133626044cc80c1133e1d34483890515d22d940ec880b03aa265c24a88f5075e2fe406c811e81833414347874d1802241c574830a815b010c2c887a280c3108c37e80430b222a342da854112ba290a02dc0430f76268c02980610086164415b87b50e6602b401a89a7133626044cc899f00821db42ce874d0d8a241c486890515d2236c0ec866d00b61d040c3405b806a26643a6890516ca241c57480430eda199c2d787930382449c4b5834100b501860218591056e02b45d0806080b72ba4741876d095a016c0ec40ad999a0dc40d040618086164458a8ab70a0e174478783dc80b7202c423882310c621dc2f285e70f9e08040938e4f01b623f2029c9a500c2010c2c8805b00a603143d38851015a150c3f18d34815b11c490b804280a7016c029887a80c3016c021859113bd016e4d080c100b6010c3dd80c500a61dac05689a301d601844cf40eb8d2226040f980410e9a04ec0758907156e2ba46f08d1f061502b6060805b00a603b40568040818326844cd80c50eea030486880430f7600d44d1898113321a442568203133e178c363874d21b2241c4728ae910ee17041878ce4840703043f180c500861eec4d186911302300418541e992a60bb449c40c1818226820ead23d01b22222064c69b1a9d03064cd80c50ed60324060845300861eec01a89991346267c34885e30d8e1d3455e8907077a2ba44018c3519ca2e642e085510a9e10541108d9281b304bc2c540c981821c0402185911509030602187bb00a61644064870901820102064c053018a01043ba80430b220dbc4788383186103164d380430b2241ca056c0430b220dac542847108ea165c8f1409980861ed44d340538086164402983710f5501865c68691008616445748803186a372c5cc405d8e061e9a029c0531349016e02185910a76176c2e884f480a7) (ReplayFast.packedGroup 6 0x3bc02c8e61001e039403e885d112217241aa820c80171abc077800900b217c41be40098d46268c00489a50236002401a800b0d5603bc08688b501e609c44c589c113da27bc4e79097120e24145748ac106e60fb2138c035021a08b43f189a70d9a03cc347877b04e226143a680c9121a241460f88f315821c5c38c8f410f3509c634787790d9a3a0c138843319d109c636680f30d1e28f43a6890d120a23cc56087170faa1e64138879a87db1f540648e83147e35c4654411b8d5e0de445a91e30b1a398429d84251c8504363b38d1b132503ae0c6919a80173984357837901de22d42f8800b1d1e471402c800f01ca01f429f885d11223eac33c89611cbd0166212875c80171a8c01a80090d5e0de407785f10016003c7878425232e15e42c680eb0df601641d78c01033a421c89680451b2101664388cbd0c71002e2f88e6880131abc1bc80ef116a1aac2f8810d0012002c072853b238a104c2c68593004e18fc61e8d150e92359402c85cd06aa046a086c6af06f217c462c800f1e1e10948cb8413004e18fc5f28cc281df03bc1f6867481df03bc45a80e70d5e04341bc85930b1e010429f8425149e1152086c03501de22d4356868f08020fb420b89e11402271c7938769122e2b0414f857901ce1e741ae810d10da046448d4417880203bc45a84170af2039c01a868f021a26a448d87690f3a150c5b74417916a039c1ae84170666299a20bc6ab006a10041f6868f0fc633643bf829b13390fb645a80e70d5e0fb2200c6ab134d0fb67f1853f084a0e0e5278b56821b039c14f8455008233ec1b48119066219f41ed40ef916a039c07792210426046429e8423169903be45a80e715ba293c35786ab223603bc007894f022e250a077d11b0846150408680ef0062105c0074373895a2c0a100c78f0c360ccc10042d5873e0b52181c74705be05ec77240b1920a02c456082568583020c2b184d2854f021489542a5806a27f2144cdb106962944652878881ff03fc02f408f8bde023a136c51115ad0686013876500be00d43b182650ca21f220c3cfe3099e134c82a83a5140905ce28c84a8826727744f389b304662742053cadf17b615e41d783c4814314741818dc4813714440508ea6811f0a245954089933612b4099405f811e15942b38a5303be022401380350cea18fc2f786c10c260a943a4809b006a017c1c28ff50fd1017e0c3800f00be150204dcc1d0fd20e14469408f811e0224013867501361d2414b80a681370bec01a87470706026c16e82df1f3e099c1ba40a78112009c3c8808f05f600d433a8e6902e61d843b280a70a7230741b940a783be029c0d0417381122d0a070c2f91b89029e22180a6811f023c04480270bde39a2047c089004e0e0c153867524060224013863f07060a9c1608a1f03be022401382a7058200341c1826d003a00b431f83ed094e023c3a48c0f02e62a4a047c089054e009c160863f07064744047853b01c22c3c658408f854e077c044802707060b0400683ed0c7e023c01a8d2309250fb6013863f23c61efc6b2808e858318fc1c1800f0a7e120c29c810b080230746f683d7058109b604480270c7e09b429f84830a72042c60e8ded05831efc06042a783be00d40448027054e068420d800f0bf60b043c7867519420df68088748854f0b0404480270c9a123415388c10836003c8088a768583077c0448027006a110c31f81a0854f022401a821b8cea441a0d0c1a1124e0df40c341a188e21c2c781803b0706333a0bcc11504760b041a94089811232bc3df856103be00d44d189a1135226740d087ff20aa285c64687570a32266c7a6892b11b243e42b083a3075617bc6bf81090e9205e472141a1995e077c01a89a90f7e26744d089a30ac229ac769851d0a32266c49c89971e9a1224495888d11b243e468c85ef04360a8c22340898ac2077c01a805d09a21efc4d189a1135226742a782a713363d3449588d90a6629ac6ac851d0eae146471f808921f214fc01690790bde06841f645338ac2415407385328a9f158402e85031da6153c2b08dc0854f158400482a68a9f0bec618854598321d9229ac0350a1914ce1d584e31fdd14364d0876f13510a9e01a80ef054e297c4898d230b5a3e7c43c44d1995e19d223bc30303e5112e5408d3719490f663288c7e85cf24e44b582e712a508562ef85d881ff085440783d90896140c5ab817301fe285a225c5f10d56184c407847f21c6017473643d98be21aac309880f07460e1c2684215842a009c136ca0d036619641ec85ef189624f41e8801f03be0be41364447933e17bc6d98953002637641f88391075e185c7a78da08473269c68d899904722672059c5f704c639640598cc2837b0b7416d8a83001206f21ffc95f12aa42744ac42698f5205143d340a5814a003a0efc7bd0ca21ad413487610f121e2c08c82370062112c2238c9103be1802134c6b50ca21ef439b875f0f121e2c2e780fb02321fac01883ff0476324212dc26904b61cba144c50d0c960f4451084770511148e329881c89f30e8c30c41698bce21dc0b4862689df25c42be803512fd0d462f78c368103020417982c480a70d443558ecd155a210408c805280f701ec00744e78d820262270c3f520c9080e10182c289b317c43518d8889a317c433a8d5c89630bdc81943258a2a2a7a137c60909ad))) (q (ReplayFast.packedGroup 6 0x1a1c102906080bb017433a91f280bb017432b8f3108d62d1a02ec05d01de086a02ec65700ba077402f4217853e13542078e3f092e085c0828b7488ef064401844339862441a192c65106490ca65a6832885b71f245554095812a024c50e425181c210cc0d982510a521d1c0638bf084bf0bec12f425184a210cc0d982f917561d1c16d82351ca111c6362819c854b18fc8b482a5006a11be60689ee854b45a41524469853e2e8c6188e612236290c082853f122601047cf868285a700d416944638c7e35da169c5030a1219d44c082d30966140c2848c0106390b4e169831c88ab1b9434341f385f21f240f9444988921cb429d853f08de0102224c0ed14c50cfe19f8e7f09bd111e5178bb68597193c5d542c79c7e085a141c2c705060b2a1f1c57d04590dbe039800107c50d3e5f28f890e610c2614b836e85071d1c1419010859332941a782c8851717d414542c98aea3294271819b06120b243a384f920210c26652819b0aea138c266830884df158413743098c320c24145426f85322d1427186bf010e4464137874884d3166c1348b2e8867193459944178dae08ca209c5991205095631382550c45104617988ae8803140c17d82f5040d0ff603c80d4872b1a6456f8e9d072a2f6a1fdca4323910fb62ca859900810dc617b80a3087a0dc480643b98b0e3c721d8cb3f0dc238421c0cf6105b50df63a68aeb06810dee2858a0e86ef1b8455a4355825a1e72169c2f906ed002e2fb800a82830bd414b82db154605047d241d580fe0752160c585160105b6870816c85772b7c4958b6711b213ac5b8862a85370a4c623860d051717cc00741bd9a46327c0de427185f20aea136cd5d07f1097e28e8764849727c401342459d1a34aa10cc1b300fe0b8a10ac48917ae1c7c231824b1001083680882c8836f160c73585b8835300d4869416b85ee143c1bd40df8a023eba052c0a501be47220b0c51709a6392c03c414d894a119c2ca84f481871e4c061411b91a628da087c7710821043612f814c81d303a46194081852e0202082c29f08a903ce14b83b881df198c02f407fa072234a007c07f001d038e071800e81bf037c00740e981d2003a03ac075001d01e603c800e80af015c00740e58ada23a40878214816b020c2b68b7a8153006c508409b8a2a20ba030c0630122035202dcc1f13d900260e080ef0d5e17c402c8008801739a40d4400980b6269401a86ab0d4603bc04d90c90be21a3c355803501de0024030800b0c7e026c08680b523aa26144b489370ef201bc48e88a70152132205ac0350012026c25940a98f22368a04dc6ab01de002401a86a3001601842f886af0c7e026c0b5804100fa02a429487490b46041446940a98d461aac01a8481001501f63e48aae80c3016c00580350d561a8c00480ef00c202a403e91d6815300d405487c91bd502a601a908680fb018402d80350d4603bc843806100161aac351800901de1abc2f8863f00fa026c587804117ca304c66181b7084a344204dc4230df20e04395407d934600d404d90ef21923644086857d096644b48ea89830ea62312030c05b001600d435586a3001203bc08686af0d1e01f40548a0313c627fc4e48a890db605ac05a8061008102d621183fa81531aac32181bf015e00d4351800901de043445a80f30d1e17c4534891d1242229c42b88c9015227f4500899513ca0a6c4e5826d1512276483e89bb0722122430b8947030620cc6348a9c81531aac01a80090d4602a44f087c908ed02a634786ab01de00d408680090d4629a449088c9122e2b0405788b501e602a44e38985138a09b454489bd02c226ac67787d50afa1b4c1d840a98d1e1aac0778035021a00243518a691242232448b8861123e23cc32181bf015e187445a80f30be202a44fc8991016a26dc00d82f71eb6349414240b58a8e122460485bf0b06160458f86d506be1c6c12288428153151c34786ab01de00d408680090d4629a449088c9123a229c05785f104da268c5448749051602a44d68f251d6621fc1fe40a99242232448b8ac101de22d4079848918123acc2df85830b02261c3ea8b1e80fb00d44bc897f12fa25ec4b9896f04da2a24793854709de1a7c4b6405b806a1aac004868f00b625fc4be897318da25ba02dc6ab00b6269a030ca0d075e06cc17b837713ae08641ae84b080b700d435580090d1e03bc08687e314d1002e01a86ab01de002c4d3810d0d1e47ec59d400b806a1a8c00480ef0d5e17c400589f90152016602c8e5a80171aac00486af116a002c02d80271349016e01a8fe301060b0479a851d0a0a26dc4ff8a0113d6278413d89d48017002c01a86ab0d46002407786af0d1e009c23489c713fe28044c889eb13c2421c4bd89490d9a151c03783391842112402d857906ba0b940828707158a003a005c6ab0d46002407786af116a1a3c7f180590016269403091991cf101864cf8e71006a01848778995140627944ec897f1e7202d448e40619ce200d4086806100fa0392030c6cd13c6423c08d400b8d5e03bc02c8fe3006a002445a803f134a39c41ee80611a46002a08dc9d7137223ec77a400b8d5e03bc02c88b51fc6002a072c9951306262413d898680c3140c030905e80fb1b34738807d125224b457488f31e721f945eb896c80fb1e642bc800b85a614ea004c6af06f20024355800b116a) (q (ReplayFast.packedGroup 6 0x47821adc6cd11e6236c38c82470fb50ce65218492865317cc2fa807686270a7c1898040848b066417882451dbd0c5635b861a847f46642ed83c4819b0c540668aef084a17f42418fe30416457c11f885a862b033400680ed00760a7c189c36910f105de076803b0d3a0cac43c83db06b5033607680cd169e293c0a1c3690d3903360668a4f028a050c804831309050336527803d178605148048483084e00b4076833101d205dc67d80ed20aa135c0a18145019a0afc17040cd81da415426784d7028605147a380cd05c10c4e076832b0d3a107c91083db00610c361d1838320a90c2e2f985f5094908261178a3911a608ec19484a508460822177c6990d2e2efa174c03520ed0b9e91188ee84af231c12b42bb933a0f8c4cd42b98ca22d0420142b58ad223a212bc25718ce0c2a058c769016109d62ca82b0848b1adc67f42298a021552111d07902d908760cc88410c35083672e81971949074e2fa85f308c102ce220837504d602ca0c5ce432391058e39c8624825314041d4890a82030b2426b83ab0746219c10640f98516135a07bc00315b10376178865b0535026632d8292811b14746d68c1b0272296a02ac2f500aa2d1a039c6a308a901b62fb902b0c7501ae124827480cf17c404c40518bee01b2024cdb709a5011e32c829a80670e2c3908385185500965a086b92039000e01a89a915d21db401281bf00060d04019402580a22ba43b683390efa2c641548d571a96005c024802480070144574876d067208e43be8f390d1e000c58c828d060e06fc019854d100e0bac49c89a313322674240851700cd00ce5748f390eda0ce43be843b008e08a4431828d0fbe20a4035800102c600cc189406b808e2ba479c82290eda0ce43be843b1229019e1fc889080b306fc2594025900e1db4146804715d20ce43be8f390876009443b82290b5e2c640e982b48093011c5748f3904521db419c877d0876000c58c828d05d20ad44038cf903a60162023cb19051a0ce415c800310c62ba43b68f390efa10ec0808049008e1f7c67c882910ee19ac15d405995d23ce411c88630eda0a3443b806b0cd6210a023cb19051a0ce415c8ae90eda1df40808f39190200d411c8863044633b418c8129008e019c45480dd104e217c0398059140101ce58c828d06720ae4574876d0efa04044318f3904460c640238ced0252019c06e882511521a64024868f07a6320401a82a91a9624e43b680731352268479181c7163a266c5b4899e80e7151c25c835d0a861db43ba89e513ba3a340e38b1d11a6467c7ef8b692349019e58c828d06720ae43b6886315d23ce41118319008e33b4094877d0202320402882eb1b09016603582ee80a308e44d2404996320a3419c82b915d21db43be81011e72320411c8863060e12f40248051043a1a641118ced063204a406e8827102201cc17589f3138e17c402c4051809212f4080843b0fbe204c03982eb134900ce18c836101b9000e00184b915d21db419c80350efa3ce421d8d6916320aa40198051037e0ba4259880701f1014601982e715d21db419c877d1ad23394431806680670c1c154877515d208e43888f390d1e1db419c877d0a860914863400395d208e407b80350e22271c0ec884710461db41a08a0106721df479c886316320a340018051057212f4034803310ee023418a40f795d200d4388876d1ad20ce4672877d10c60b9c1b789cb0006019e02880f717d6019c0b1830d109501465748f390eda0ce43be843b1ad23394431828d0fbe1ff401288291072213443b818b00ce01441af436f85ce2ba479c876d06721df421d8d6919ca218c58c828d068207643fe8823108e20e40338033056a0ba40c5800106bf058c8dd403395d21db41a083390efa3ce4431828d097a01a443b80dd025200ca173cae90eda0ce401a87750e221df42a18f3908761a3c6b48ce510c62c6414682a9060e320415c82e505d604046a587df0ffa1fe44148813109a0dbc25e806910ee00cc1ae808d21f63a344698cb31d2227ba046c35f06c216cc046403390862ee401985b280cf1db419c828d062a2fac127806683a712f40e94025845220dc0124239847208b215dc313063204a46ee423985ce08e415d8515105e02da173c239064a0aee4ce83d310c62ba43b68339051a33cc79c877d0d1e10ec2a182bb030608a464884d90ffa20e400b81bf0316058c584905485770f4c574876d06721df42a1823916320a3464082b900c6118c32882e515ce2cdc15484d709a60e8c28e82e71336265c46982a30afa267c1dd82ba88c70f4c11c89a117be0e8c69543d395d23ce43478339060e268c6728043134108e63c98ae90eea0aa418382391332009c30e8b1915d20ce414683071b6617bc1e989a31e72339434789a108c618540c18d5d1902438c17287f687a71f0c6b583d305ca2ebc49c44558bee1152019c03301b90fe603182b903060fe430d85f10ffd134614b8f491c6e366a254c39d1e561352253c5f314851296521832e892744446e3853e891b18f405d42ad855a350a240c6490175027604e91c888d72b3c57483410e76152211ec613047a1b0a180c08709c50a1e3558aad060236e43c482870cb62e921edc119022a0f6c21291c888c301e426a43958d2e0e5210dc23b08c1010e2f883f90086396a102ca430a7e337c22441dd8dd6) (ReplayFast.packedGroup 6 0xbec17a805f053e19d43a48519030e00ac25485f50bde155432b8a43058e0fe41b3823e826719d459b812b053e19d43a481330bea17bc1e2840a826719d414f874902f604ac2fa85ef0be60c0c0d0918102661d8412f84cb0671097e14f86750e9217d42f98a430256017c01a84d70abe158c7f18b350f922d046488b29042d04ce2f985f50bde0c0c8c0803500be269c0bd82bb0a6a17844d48651197a0a9491884d7026624ac2a18cdb11b20f6a0bdc5150a8a37e2095c05f006a19d480282f90cb2097c3b28761003e14543e4812b1fc60a04680412b825619d480282f90cb22b9c14f80cd098e097c00f82d90e9224ec0bd84a712250b6616c8eab046a2db2095c12b05f20a7c3a48ac5094e21e2047c64b011d1206145810084830d2c10582810481040626b81010756184446042038d4617c4343905d0d0a22dc82841a58fb600160d28167000a2f1a074c29f186229642fd85f901d2438481182e281030bcc14b88670102080a234c28b0c12487a07cc2c9075603e2194c5f50bde0ca433982f3090102fe3c78333017d118e2f984f8889b0a443eb43c18c4a18a42f283c08863094c5b04429890e2a9220bc54b0d2e2862200ca2d182d0dde1bb8b54878706642f78ad30c861854226900287131b344828ac1121a236c72986cd05820eec5ac8eed0c510cb64008e99034d029e32d80a6860b01e40078304842308442f88a4a861b0bcc57f808b1c5d0c2e098885881a7034c2f183b11d3a2b7c0988b608527000c86b41d98faa20040ec42238cb60664111829285b7228c30042d38cb62902154ce9714e63e52150c5ef054201fc3a442a39c7e086c197416f8af23f8c0b742a18c8217bc1d48bff052e0a846d04065879e0192107c5f5041d039601684ff01c909ee3728730840b293c10242579616059412b4271844e28f211cce4b09a6133c03c8083075617d408441d38a36074a119c2e5052607a2111c3292095085e3a388bf0615080626b8063040107ce32983a90a2612840e7840f032e00720e7c5130ad239520dbcfed0ab62d8a0b2c90f1192241456081b6814f065c72e404982ca267c0f9808d039e266c02e8999200226a43ba81730a320aa413882fb200e12cc4c08217134201241118ae9014d088e14f90011352146432e82a90eea31ec1d4868f09aa242c7ae90791cba38fc1898b290e5901262a1804910e5081e2a5832c839f01744cc877502ca02340f9900102e6197428c84db200e0fe2046c1f3133e01744cc816505521dd44cb808d0a3a140c00f82bb13360eec01a89a90ed2081c4c084b30472197c456892909d61e745ec862101220be41ae86c503122b1416e88d3084a073a103c03502ca26744d48997133e01744cc808d0a06266c15d81f3040e2edc39f8431082e2682103c99f16ce24ac56f84311341023601a827b02ca267c4d480171302265c01081f300ba26644ce82a91862178421889a10dae08cc4cd808d040e0e2411140a791ae24a4053427b83e605943ba865f18fe09c20f9c22d13461dd402e8999133e05944ce87930f920b6c4cb827b13362b946d78cbd0801059601a89a9004e14540f9882f02c907ce192802682cb02dc4c080d78a2a155c6fc830d1c9641e4521405d80ba12e4518405d98ba017203ec155013e035a02ec05d097201f401386750c7e17bc4c0816523f60f0c0f984291b3e0e444a9896b051a24e4785899a83e701f425c80270c7e059433a8981006a26a456d91ee82cb12e40138035054626a202ec4b900fa00d428f8165157e017203ec03500fa26a425c80270cea06ec4c082a3096501f625c80270c7e12e403e81f30eea1f243af8d5b00ba14a20f9c77503e501f625c802705a61dd403e40ef81de269a218c29f08d203345d184311fc6127c7308cf70416118a10bc29f0a0619745a38271003a085c5d184691cc2133487083fa890b122c014889e8907051459340e381c64722019c5ef1a1e2ccc506803311a512066238ee4870f17cc1c38612874b1adc29540718e8e0e92034c06900e228d2231c6891486108c1fec10500810e962f98a431265010e004804283a70ea40e9905c873b198424e840e827720644024135826a04ec06b413980360bdc09c80311eba0e7411a81ab0ce60ff211ac1ef046a07c209cc3a50922103a060cd4501b6030409c80d688c317d42f783c488bb18fc2f781df1a1e2ccc50681b3053e11d4170847f159500ee01f803b018110b69258804882342a484543e39a3a0f8a205c50302da20bc20185f307463174103440391a6438477243f98752102c20784671e0e3eba1f1cf7d06e90f6e4e989b516b227a20b6c16d074610020b6c40118b205b2106c65b0aea08321e9c65b1c9204a4106c4e304190f162f98673060509b6004826c87370a5c20843838bde2fd4609839a8507021417e819905050c561d5831486df00ac0fe823515290a6e32a82f105350d7e0d58ce283b7021c14581db00610d6e0cc865b1cb905e60bc861885cf2e041e782219f0601020e1c6531cb9040e08185e30ede1b342478799125624a446c88030c4611745cc410397122fcc2dd82e706b604c4402883d14361dbc3668b990b82040c48e891f11b22c2c47987db0e9e1c640b381c30349040e66c8779020608842168a3c86b71dbc24242e78bc61dbc366835b125a377c124824f05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x125c175893902d6266c00d82e5007a072428d8999095a0aec3a68907120a058c5678b65071a047c4c083af053e10241c88bf7098a150c03180cf02b6041c088844882c70b9401e81c90a3626642568907120a2b3c5b2811f075e10241c88bf7098a150c03182ab019e20ac0ad81070bc6246c4d04153826e352c0d78041033e25ac175893902d60aec0a980c18e9a243446d822d1346187470180c080bf017c4d441539a9604dc0d5896b05d624e40b5899b00ea269c3a689070006054c1b4898082a7269c0018981053e05da09dc35d06d2058a09bc96b1a960bac49c816b0576266c1728137080a04ec170835d02a63e5402089a900ea0da402189a702c70a4c4c0415385ca352c4b582eb127204ec09b801b046a07bc0b582bb133600f424b81c90a3606343a68999095a241c4828acf16ca13941d7840907220e7c1d384c511a600c4031818a827704dc202816b0c3a024404f804100ab125c51782bb1336370c02a851b133104de00d823503e205ac15d899b050a39443a6803f096e24140488b651b8613ac4cc83af0a3610ba09ac64f00fe0624112412b828a11cc020411d9a9606bc051919909f903460d9900d05c21d1c46983d7206240b427e40c182c6307a03acd4b05ca0bac49c809f00ea267c0d981c70c9210f4170813d028a176a03ac0350c3a0bac49c84db057604746a582e51352013c4cb80c10a3601d2027c74d077624145b28e89009e1b84371813a80eb2e2432a899d09b613ec4d085f1101e1d140c68075074a0e841d3843f04e611fa03ac655101e06343a285f10d6a027c130815300ea11fc09580d11fda045c3c74075873e01d466940c18cc2101400d818f133a05ac4cd80c105761d34482890f16ca232402a847b092e16f40208149013e04dc09a814680ab006c3308055081a00f41d78c290391063e3308405003601f42508d030f82010423a8d9c80ff06cc03f82cb046a3944659418781460ac41bd83ed035e12dc0b6826304d61d1c469838b0d1905ee23a8eeb0e1e09ac171417589fa119c5ca83dc82db028c17b82de823717cc2fa90e080bf472c85d879e80130024416405d8ee21e7202dc0a3096d014602189fb00b6031a023c6a302ea011c02e8980808f01448cc86eb060e05ec352805f1d1a05b43a285f1059e011c23f810d1a82046a0bdc6a302eb466437585a30b3e45fc01a858d02f61d1c2fe85f70176438406b825b0e5e09741714047a3321bac4758175005601442cf85a30b1a45fc3438a1322f6343412c84d709a602ec023873082f701448cc86eb0d0e343405d82590e5e00d42c680d682eb33dc0ee4027804e0c120b9c02705d105b6013848c8177009c05d4141804e3fc2099c0271ba104ae013852681ff009c3e240f1804e258a077c0270f95038601389f281b7009c4fc40d7804e1f1a063c02713fd0286013852c8137009c297408f804e25ea046c0270cc901c601389a480bf294c2988d4880bb168c2cf91990dd61a948bf817501190146013919900be017402880bb011e01c4352901507ea1d12038c027006a16348cc84f300be017402883c9011e09fc05d86eb013601c42ff874719ee19ec721818b022e14fa04dc1f500b9023e01380bb0dd617c4404408d959a081202ec05d07ae002a02ec59f00ba466418f80092339017e01391990dd616342cf803500be17f421283d707922a6434680bb04b21f1c39a405f89e60234690805e811b009c8cc86eb0b3e33dc0ee85f700ba02ec0468b070d1200c412c8c26811b009c8cc8cf703ba17dc05d86eb0b1a00d420f85310062230413e80718f8e1cba02fd01100f6062a02ec5f71e1101563308276808f11146a084a2808700d44d38769135100ee28d83f8806706cc03f85ef0701009e01d84b9004e00cc01d808f00ba03fc4d3403b80762662019c03b004e00ec4cc803b0136010c019805d134e015401a80470c9a094407081b30c9a0bec2f7845d0e56031c04f8a0880ab010c01d809b0a52038402a4043807600d44cc805d134e017c0ea804680770154046803b00e2010c02f408da00a028400f82f9006619341c140478076260404d8047096500ce01a803b1302011c04d84b3011a19140198ee8811b077c013805500e3011c4d39005011a25aa02ac09b006a03bc023c1330256015404d82ff008e0c7202ac035025607040b6817301e2035c4d4809b007614d415d8621125623644d08651133e1b5c18e8411033e2a8c1f3814100e2015475584410612036c7e690cf084e14f2078c173134e017404d8999006a1f240788503164103c604d8173006a1f24095803b05ea0a5c79881bd01e105ce0e0805e82db0704095809b006a0c7402f82f502e504ce125812b806a00ec04d81bb008618fc02f872881ff18fc07f40ef8076441a06bc1df134e035c328803b1302140c1ec8ae701360bd425940d780ba266204dc0ef00ba2664192809b0a2a00d44d4803b1302099405b8b4712d503360b8818e80e3021c14582b88093293c34088fe80770a7c5ab817b02660bd402f89a7053e19d43a4803501ae17bc0b6803b019a012485b403b8be617d45218879007601c2066c03500be269c33a80d7053e1d242f7812b02f604cc17a816d0be617d45218535135203341ae836705a212ec02091c9122e244c266917b0a862d043be8c910666085a0bdc133200e) (ReplayFast.packedGroup 6 0x2684483890d120a23cc44788db15822d940048447187201f402080150b0a08b200ac12f10c624e402787ef002a0fc40348b590c521ce42f3819f085a33ac1298bce80fb0244097886308a6013c3f7801507e20fbc1c8806916b218a439c85e7033e10b4170824704a61c643cd868f13521bf47a58f0480d304bc2bc86c50d9a1b4438989a906ca320c542807f00961c32027c091102a200404b86d104aa0a4402586290e72067c126825305c20c6c3cd898106d626a2004c73f0c4600d436689a8800f25ac17589391a96004417280070012013c4cd806187da0ac2027c521003601f4020804f072201a41d4899917f20184452406989b61cec39f874307520522027c4950cb6103a003c01112d60bac49c85211a960ebc10f83a90046267c6a5801112d60bac49c83af06f6266c1de85210036268c4cc874d095a241c4868acf11e6001c30f85e70cb6087c206839108f613044528717044e10ec0344007802225ac17589390a420b946a5801b000e0ebc1bd899b133212b40278149071a260401a850d029a0e44452806301aa19cc0c68934829b148410f40078046267c008896b05d624e41d7837b0e9a241c567899b133212b41de83e505220a3c15580070986229443e84370731013e0088d4b12d60bac49c8521075e013a0a4c99b133212b4515406b80d609e2058c57d0161040e348810281fb17cc07e402b80562dca0a2c775008633ca09dc77500861df209cc739067d04de0d48620826b1dac20b412b8a3604e2092c26b07c5048e0a684aa8243195413041018592040208fc2a107f104763298244814b234c052410785e6134207ed011065102661788098816b146c05a40f18c820b52075c5f501d5036637783ca81a3190406c40c18bea07ea05dc2fd044502ce2b981cc80cf1abc033407f8f6a09a203ac38509c101b66a580f0809f0e7c10f40099a9625ac17589390022268c02781870a420b944cd81af05a626645fc809100120b82027c04f075e0156011899f08022682027c023133e2684200801112d60bac49c837b1336008c4cf89a104861d34482822d15820efc2f18adf1d3a161c26e8b9316c1008e4b582eb127200446a582e50046013c4cb40238036148403e8022809f0b946a5896b05d624e401a89a90366013c04f84b1028a04f4806836911a601544d181c70c92176c21e405586ba1d344828ac11bbe0c9c4d0404f85ca352c008896b006a26a40d9804f13421434238874d120a2b04631879906ba15e46598d1305c21d1c46987770c86333a027c2e505d624e402783e5006a06cc3a68907120a2d9402a8981053e344c603900d00da0104653883507aa2a343394055933606cc1838003134e02cc65982e111a602448158e27075e156c7578f0e804706cc00d81348023352c172896b05d6267449c8011133e008c4d1874d120a2b045b2804f057608b4027899b03663d344d080550122027c8158f1709d501560d9900d05c20a7c1ae805d1301013e05180d0808f006c327807e8047352c4b58011133e06cc1758939038e19240ce83710dda0f3c4cd82bb1352143425880750276269a008c96b0c3a0bac49c874d120a2b040088023009e01544cd80a3018213f414f8981071a00d40238621135101560118055132e1d344828b65121a236c74580bb0dc208b2060c96b05d624e46a5811d02d902ee011896b00aa265c3a6890516ca2b0448688db05d60eec6558bb70e761cfc25a803504aa26a41aa8c8280bf3f7c241816c809f008c008896b00aa1d344828ac1120e187417589391a960b9418f804f08e60f84784805f053e301c0958fde80bf26041c68003134e017c4d487b31476351a02fc6210f321b1454c404f804600444b5899d00aa265c3a6890515820bac49c8d4b05ca017c4d382a913522b7c4d086a5017626041c6805d19de1e641ae804f0d8a266c34287471b3502ee3a6890515822b7c4d086a51dc2446c52982090481017e011896b133a1d344828ac1120e0bac3ba80030086260401a89a904ae2b7c2a189a11142446a011c96b00aa1d3448688db120e2ba4567861d05d624e41728579057636b4051899909fa0ebc18f805f0046010c4d38f2d23fe0abc14f84c305be1cfc63c402380aa18742bc896b05760bac49c80a31a9613f418f83af00221d3448688db055226a45ed89a10d4a02ec2a0853914a615941408d750e62127c23a80ed1e1209b2008c96b133a01544cb874d121e232448688db111e23cc483861d05d624e46a581bf1346122406080a3002215e46d684fd13320ebc18f8c1707d60fc41cb80150fde1fc43f988b31066017c2df8125029e0854011846b0d41017e2a18538802325ac175893900aa265c4d180c101462674244874d121e2324486888f0c3a352c1728b51181205242a1805f075e0c7c1f880111186033c28284ed19aa14f202fc96b00aa265c4ce89a30e9a243c4648b511a9606fc175890d11e6223c60480fd020e048c06089051582187449c811d02da0a7c01a805e820f12240a7883110661fcc00a847d07e62c7c1c786d104e103064ce874d121e23244828b65121a236c4cd82bb19563a2c7328b510da21b3c0908b1e80ab187405d8d4b12d60bac49c816b05ca04dc0cf81af020e024404f80410576187402a80c0820f04dc0cf896b1a960bac49c816b057603040a9896b1a96)) (q (ReplayFast.packedGroup 6 0x4243c7899f0666043c79e82b3100a286c0c1883d112a203c30a89a10bc21b5c0d240bf80ae03bc65740b380ae26744d480f912d6112c07786b50ce2267c05f899720ba074c0e187470be224e405989a10fa20b344cd40bf80ae112c0778671133e26743a689051582243446d86b5135203e44b580110ac204fc3c7850d134243b47f68f3d0fb62b7c5ed825302620eac40283b5017d042e0c1880e816708a405983d3117e0a8a05fc0bf051e1132084c63d0d6a025c733815f0bde0a842b0878f021208ec0d9810b030e1154372853b12c2385c31c413f8ac20a2409f80ee81d330c42fd8c3101d217e41b3836921c2408209fc6a50f1e3fb405cc41f0a7e02860b780ed093d01e6073905509ae133c04180a080af02e42b5813f1e4213fc20984cf0282283c13a80a3070a01044698079036a47b413182d700ae415c0c88180828304fc07c81aa808f0bdc023413f85ae01c42b5813f0a2e0a740e58239099e234c03c80830c16183c3018141080e08c40c0413f837617c42b581a1195e04fc2128e5a8377068407c81bb0002078c3a841bb8ad603e42f78e5b074613c426b81b31c7e06c43c641a18ad6068428b81ba834303e4225856b03422d8c3c780cb036104fe09f85390b8e134a0a3c369028d06ee26782390756182c7f741b3822a2e0a0d8c53b20aa16aa0d0c56b1fda068453f881b1c7a14fa0d5c56b1e42163473b403b933a266c01d899e8203473409b40f98202219c2b980f882031584080878e82f310848e141018602040207cc86706921afc1d580f902f2135a0d0c1a11c7e14fc29d843f0b55068626984d70b8e10fc29c41878062329426981150f1d0616065853a82e719540c2416f81ce052c57d8a42829710942fe868480370b4c00d411fa33a01042c985388057108c015806a81c300dc2c440df8a862f4a06dca450d09031e34286a91489030e04b8186809f15e4027406b86f2471202bc40701060ad2011c5830b021e543cb871d044e092465a806a80370ea432d801b05ae08347ac802306da185c35f821b006a03bc3c640238036083416b8481004600440384023803608341078f590be645ec271878f0666196c1d4861b0306120403182a101be0b5c0118bdd006a25d44bb897f12e225cc01dc2cd0ea9008e00d820d041e3d642f9917b09c6120415080df05ae196c1d480e101b6023c0b9820110a62b045f9822c80370a8406f801b041e00ec01a80231eb226a471f80570e8e17cc8c080c300e226a40218751120a2b045e092308187010c17280710e9a241416e8ac106ba338202bc2a101be006c01d80231eb238fc32d83a906da08f4221853e8047196c0b78faf0542037c01a80570046155c15080df007600d402b83a902961d4405380c280af150c4d48557018d008e172820f0be605bc2aa918100ae1d1c15080df0cb6047c2a1803b00360b7c0d781d71cba1a3c4a78cc1065e2e340218ae900461de44be416f8a8600ec01a82a101be0ea428989a9018e052c053874d018726a44828ac102de030a0a5c5431352031c347814b00221d42063c0e101b6031c0b98cda829726a4483890515d22b0463d908f018500ee32d83a906b6281c3a3828b09ae052c227401b8cb60a8400d803a831f11bc4fe40df8a02083c114865b01be17cc8c084f70af20f4c1d488730a86010c11691690f3224a457491f7134d030614f833101da290c02080c1243506362ad878e8317156c29c41898caa09fc3974187815229820bbcb5d0942194c16d416d85e614920b1c5ef0c7a0b9a0add0b90a75055e8718a4882a703b41bf414f8ab62d120a6c38b1ce9009e4698027241d04be338898080fb293c0208ba717ca01f2095c1b307d101d632185ef0de206c413f86390e6201d430940d58caa02a2066c6550a7615042b38565070e109c781803108ca0a040fe40b5853e30c483c8a790e5a0c4c8cc907b0a820f3418f40a98bea325204bc5f30746184a048c65503322d74234861a80ff09bc1a482c50586022c030407d94860cc2034c5650f1d019660088b10805018622b872d0199016e2f186d91569015602a80b51682074a02ac1f3039e1ae40e140458cb6186a01fc6130c32196c45f402385d62604001894a802b2c9c03240098e3210d438e40079e92099c079400192d600441758939000239144cd40018022352c011899f12d60bac49c8007001204cc26d8015132e198400d82ed0a42128438a83c71a5e00d44d48001007e01144cc400188a624e4176846d08ea1284330803f133212b4000404f82ae15742eb403f8a4204ac2ab8be28003161c49c852100121d34486890511b62d945ed84e91342024400080a90bc2055c69c4015802225ac09982eb0046267c0038d4b1272002438885af0e9a2434482888f11b62b045b280351352005439d873f07620954196858706aa32aa00acbb718720edc09780010e720cb43718ab90c5100063138255085a00046414009875e0dec17690831335001e4b582eb1272008c4cf8011000e265c00483af07760dec4cd4009800e265c011899f12d60bac49c81331a9600441728015007e00244cd805b030e0d747ca89a1180a26a2004c2e512d600446a5813305d6008c4cf8007132e005412189a300aa1d34486890511b62d940048447187215e409782b7071226a200ac9a3127201844cd8c610e9a) (q (ReplayFast.packedGroup 6 0x79a07cc005211d03d6002920681df00b458b40eb800a2f6206dc005219d035e0168b9e819b00b412440cb805a35a2062c02d1d3d03060168918816700b46f840ad805a2cc2055c02d159102860168798812b00b43cd4093800a03fa047c00501ad0226002897c810300144e4407f800a278a036c0050aed01a6016831880c300141ac405b805a19ba02cc02d0ef5015e2fb86e50d0e1284323834e806f360c1e04009805a00dc124800880a700b42c38b8b025a32aa023c0e719ee0282021c02d0e9a241c56784ad1e3224145b288890776243446d8b1915d20df417591a701260e4c3e78095177e04e412a403f8b1a141c25085d708be14ea01dc005134d00b600280428047053440640198912008a005c8b900d9001601a800b000a2d5c00c85f10d4a234c0a584250dd61a2c6ae817d101e1c8c55640198d4a028400c856501710066082829f1fda0cac19783690416010401884230ace203200bc3330e59002e03889a1002e178c059899f0e7e178400286b50016399c1a88c5d03060e440088751120e2b3c58c84c10a861e3c19984df12d5005e4d4800500160064016801700221d444828ac1007604dc2bc9107000a1ad432a803f0e8e234c30983a1070e04842b38538807f001435a80cd0caa00b401d8c590e9217cc08d907b02ea390c8c7817b0e620a046478069006100ee62c829f186217cc08d8a43007629848cc8367208900ee40b87850169005e002802d0016005c14b8c5d01fa046c01d803f0af2466409b892b16161d4417281e9035e0b7a01fcc5d023603f462c86b509fa13dc04d865300ae0fdc032861b057a066c424403b869202d2016cbff02c6234c2d180ab15d90066059800b005a0064008803a806726744cd84fb133d0066059802d0016006415d8b89026d006614b80b3000a1ad400b830f168a150c2b3856502da00c403f81e903361d44717830d120e2414031835d159e2b045f68018805b002c2f78c5d00221d44482867101110016002800b01de26a400b86ab00a62ab43c48119133a25ac40b898106a6355c11d8286800b01c43a6800b135200cc8b480ef120e2434482880311b62b044ce850d1342268c4cf802d21da48c45cf85e3182e07e412988170af2160c1d78335130200e483d8895107e317402c8004806700cc5c48981001600b40758c01096500ce00580ef0a6e002c0778de7150100b64d48ad50a1a0aec3cc400b81ea002a00cce9d139d002e038800b0196016c005802d007e006428380331f2e26a46a581a922d247644cf874f162e24342bc88db19ba305a019c03f0016006402d85070b5e0a5c5ff89a300c207a401989f713de063c2f18047157900ce8b48033133d018604081070d7e0e9c23c40338352136c019403f8032002c02d8057019603ac4d48001133e268c8b481a909b616bc019cac90e9e2c5c4d08131121a24142f188db158218941d88858805b141c1e8918a8033002c02d85070b1a30c408d84f6801701c402d803f003200cc000800b0be21aac172805703d20204016856f09360e9c23c84511c16107433982e1024a24c2019c071000200cc00b80571352266c0d49169134626644d08981133e254c3a684ad0bc62da460f890d14562af42c388db052a0ef46d4862480af196c62381990fba04540ca84e3043900ce17286410bde00cc6a581e909ce020401680c4807f006402d80570d5600fc0a7806d1a9604cc047405780e20064000829f05ca0d24161805700c100660388019135100fe2f886ab0cb632e40db4019807e0064355805b0ab6063405f833310ce1d3c4838b1912d626048f78c810cb6042a005c6ab015a0e7c00540b3802e266201fc0b30033016c00b803f01b6266456a89a11346266c4c084ad0ea2241c4868905121e200c46d8ac116ca0dcc41083b91bbe1f541ae8b1d100222543f78019133e178c50a866d06222f1a00cc019180247ba01fc05b0a1a1d444828ac1007e19c4382403f8ce2156c9188ce10af20d740c28b45031a0d2c7f6849b074e114420d841914c203040bf803e817f126c1d380be811b04c42184047875e462a00cc3e5037e011c8128219003224e4046896a8013002407c40bf883e1142046c06f1c81016e03889a900b61d3405f810901962414560898106c2268c3ea801708fe265c4cd811f133e02340df8388823f26042f88643016e31744b541098166016a05fc5f10d56005c3a68905158202cc06d879b0f3a1b142bc86850d0e438c6dc822f02e2156c05f40cb8196109469540bf8be21aac0a580bf1c8614ea07cc4850e39036e3b88980817f1ac406d40b38be21aac015855b031a337c08f405b934226a405f80b31346016c03840eb8bde190c0ce815904d604aa02dc99709b61b240d485af13021d34486890511b62b046ef87990faa04c407580b712d60a5c5aa8bff00b6267a075c13106ba136c0ac899f0bc60dda05fc0710166268c36481a90e9a243448288db15821e642bc898121f230048f78a0d106a062a059c017017e02ca065c58d031502fe2c6855b030a1e3c29c853b1fda0d34190832321c603b420c841b17fe010453085f501d6023452440b380e21d3448688db0ce243e202bc0cb029d005e03880350166260402b899d135203e44b580110ea224145608cef121a236c48388031632005c0df828d071a158405f86b50caa) (ReplayFast.packedGroup 6 0x15c183899f12d60174005899c805326a401d80110ea2241c02b8307133e25ac008805d133a1d444838ae90196051401440198076006404440279c9208a408b8f2b1e8e009a00cc96b00221d444828ac1037e26a407b80731a2e26740088751120e2ba40a2805d019600644cf405580aa001603a8015000a26a203ac9a9133600443a889051582267400a8e0318f9015600889a900de00ec05180110e9e241c02a829f0e9e2414560890d11b601cc4cf8d1701de0d742bc82e316be13f2039c0151c0501be6d68579002a017e70180ee80bb00544d14057807601564b5800300e62622028c0151b5a2e442bc84731b2a0a7c02f40498ab21ab405f403d8aae31640b040098d9a0284098886f007a0d8c12991b50011010e06580c9021228f201ec13110de22ec0708362806f00dc0a991c5008100de183824304222d84028401b8a26006a019c58706c20172014c0190155002e00586cd1562002c3a786cd0156241c486890501de2ba447988db1582160c2c080cb028a10a40148b6080331d444828ac101ae243446d88f30d9a04642148ab10b06006451e8b611102094c1e04029805203341298887006d001607c8004802b01c4000801480571a8c24f8730802b00d400a40258d1e0532011c93912a6010c5fd401d862e004c0d181d10c51005e3a7814d023e2434482833d11b62b040878394802b01c4015863d0bde005c02480150046164c076801d02a615042ab8096803b03b42c9803d0942054c2ac855d06f22d042a08025003a015c0688426804b18f4140819704f6322430d4023802a18f41e78023004a155c2ae8379168201fc0418040804b008c1e780810c7a17bc24c858f00de14ec0af80e706de00c2011c3cf0c7a17bc250807d09420f3c31e85ef00460074068852300660dbc01880e7101a015429d402385420f3c012804100ea05743518b410d6e008a012cfe50b1e05e40d68a60802b18f42f78025002a164c076809502a6150404bc55d02ad02560aa80ed0b26128429080f10bae293c0a18378802b00941e7801500fe0202041c27d0e5e174c3984081879e17bc31e822080ff18f42f784990b1e01bc03ec36f06f101be2f7853b0a72039c0ab401589421484078801480ab163c21340158bde036431e85ef002a01f2012c15f0aae145c01284d31bae05840418476805701c44d4896b133e00ac02a83070ea2010e486890511b62b0401fc06f134100ae4cf801700aa01fc01f803b0056011c4cc80810ea2241c486890511b602544cb899b12720eec256812b024a010a040c02b1332011c329874f0102025608280410b26055404f81468103241c567899b1272079457a407f8d46011c2f8858d0a7615042ae8379084a031c1058a4f18b6127a037c5e30282023202ac04900e100fe03889a9002e01240a4805500de00fc3a78307133e2414560890d11b60ffc06989a080f3243446d87db134101be2ab81530ea22414560814900de2d0407381b30a76163c020829f0e5901be32a855702a6030c06a80970af2163c52180a1008206c4362818880931d3c4b5803b012a241a00bc07100fe005c02485ef086501264d48017009200ec3a889070bde01cc03c896b0ea2241c03981c70ea224145b28ac1120e2ba431e85ef16660a7c506806f079e329c09d80ed161901e6764919901d101ce5748f7712d6151c0404049935200ec00b815f0bde04842b182a100e61d444828ac1013a012403c409d8ea2241c4b5809580062602039c15f0bde04842b1863d00e501fe03f8973002e1d4448380030ce22622039cb811d9246647d4804080df442407a8ab10afa02b436286df03ee04b466b403380e622fc6ea401780e226a44ce8017012a266401d87511e8625ac4838ae90a8e04ec199822b120a2b0448788c9016605645678803060e11ac156899f0162266c03789a121da178c36b803280df243c4648907159e1c443338cf9008e10d421c82130b6e13242bc806300de150449c8425149e027204ac0950ea2241c574896b010200ec2a38f76810302040018984806705440198b61095e0d5c127810a812b25cc03f80f71311005e00b8070806705141038164802f26a400b84b3130202543a88905158200cc024c08f0091025600b80898966260414f8c3120f217cc08d802707f5012610186c5014202542bc835d008e2b740244017811e005c053897f011225cc4b88ab10d8a080c7cc40a7935200ec00b8751120a2b04483808f0006029c5608c110065029e07581010d8a080a019c0331341005e4b5803b1352023c05380f713020a7c5ab801707560e8c0b4829f0caa02a43f590e1050200c48bd80e2802f195414f8b570ea2241456080170d1e2d0406080e71e7e43b200bc0a9012e186c0c18197002d029e32a83a90a0239240948b41014e3974018839d03c203ea0b4cb4101ce158c82a401794863f8c26b80c300c6466400b8bdc82cb0d145df408d9d3a2b7c04687da8293155c0a98047238a0ff201fc4ff0aae16348c582b10a7200fc18f40518d8a0252016c02d02910016002805082c700b45c54159805a05920a7c02d0581034e01680d2829b00b450c414b805a17b20a0c02d076104fe01683b8827300147e64133805a3cb2095c02d06e504960168168823f00b45de4119805a307a064c02d0191042e0168bc6821300b41a040ff800a)))) (q (q (ReplayFast.packedGroup 5 0x7a4083800701e600342208c9f0146383c7524013802600043a689051582267c4d480eb0dae2c6c4d04013805200ac000829700060b940cc80130caa08cc5a5809b20ad004e0008b1b0cc2004a015c00102d6001c07980a323320dd427e813d063e1502014c29b0001000e0128002804f00040798f4903722c9c03b9128804b30040004003806a000a00ec001010a146c2aa401980020bcc14b82a7073602140c981391dca005e26b83a30ce500568278000800700ec4d4899f0006002c002c9a10206268a001c9a9133e000400c800500061c443a78907121a24145678ae910c6223c5608b65002e2c6c00d8015015e2604087899b132e266406280330776222419b814b190600e44008bbf009a012c426833b005a01a42d980c0802f1d3c4828ac1121a236c483880315d22b3c00285af0006005c4d08137018a1b5c2f187db1d3a161c4cc866d04a61f841a1814b11320e5420a805a8037000425086530be21a8c024874500ce05dc30a839f0062064c03d806b014a0104086802a803300142d784db0016005e3a7890d120a236c56081371342178c3ed8e9d02820c2a002c0051351004e00081990fba311c05d80ff0c36036c08a808b00da4152002c00b133e000c4c0899d134226642a380168007000438880030b5e3a3c2ab91eb000a1d4448689050fce223c46d801913de26ec4a689d907760a6c4b38013017a0fc400e845b08b23a2200cc0010006155c8f58e8f000a1c4414d899f002b1d444828ac1121a223c2d78981021e266c4a98939132e031401983bb062d000e4d4899f011e000c3a88905158203ac36286d704062682001c00b0e9e000c483890d120a2ba440188db158204dc4d086d70bc62f6c3ed8e9d028226744cb813104a604d41da87e10072200444c884d021610540b3805b0d320bbc74381fe802300040cc80448013000407e8008801717c4004cc5d0001000e00083a91c9208a400181db0a860092002c4ff0aae134c2c6841302b5000e2af81cc800301c44b5803b000200143a78907000604ba002c03500e226a401d800112d61d3c02e800b000a267c2d780ab120e2ba406589051582243446d88f30006266408480430011002e01d896b002a006405b800b0002001474780108033002c0008005002a006c3a789070006004600a874f120a2b0448688db000a267c4d1899b1302265c01f80ab029e0a7c2ab805306ba00da005c001000a005404984ff08260044037802701ca101c01781230015004600284ff0826000400a8093003603943a78407120a00bc560812300a2002e089857900bd0016038800500aa26a400c8029007606fc0088751120e) (q (ReplayFast.packedGroup 4 0x241c48285870b0a2ba456081d913010036007800c80230004001800f03d20b9404282a7073608ec09c8061022200742158021002d003e000800305ca00644d48297001e066462387dd0786036c08a899f00c23b8c11b8011003e0eb40f5874d097e067c03c40118002000c00c87dd188e04540308237001e022c1728199052e2d2c07f80990cb600442f88d6f03da11040d78c89193e1502007c001000600641728199188e03743ee80ff08c6021c00f800f06be018200cc0190002000c172829707bd006600080190332311c05d80fd01fe018c30c839121c6004c4d4874d120e24145678ac11332365406f84c880330a0c00040158e9a2bac02c40079b36001c2208c9f01462bb40134013804a000c009801503d226a4722899b007a00ec001899f0e9a241456080c516ca243446d888f120e218c5748acf05ca07a423080af0b5e1c444c0899912a6043c01984ad029600e43fd8a1b109a20a400c89970776222478c81a71906049c51e81c5052a0cec3138cd90b6601a200cc0010ca6128429085230036228c09b804f006100560148015133e26a4000800305ca1d3448688db163606644d08dfd2205005600182e500020a5c07e8014802700ec00989a9001a00644cd874d133a02c44cc4019800600640f44017802e033a006c0010006) (ReplayFast.packedGroup 3 0x401c800900060c1c011899e8003003c32a8001062a2d0400c801e8073304400140018122000201bc173000100ce3ee800080630194000402f96360002016c3df000100ae08e800080530a2c000402780f60002010cc470001007e88c8000803b3b74000401b9dbe000200cc0870001005e15f800080270a640004011868e0002007c199000100360008003008e2c141ae836902c601042bc8af0800f150c05c4003806a000c1728013001e07a44d4803b0022268c4cc800d1302005c0008297000d005e4cd84ad0e9a241c4828ae915822d94095813f03b1003600889990026268c01d89a9133e00344cd874d0232))) (q (ReplayFast.packedGroup 2 0x339c00a4001804a00044d4800b000b00144cf4001800e00044d4874f00060c1c4828ac1121a236c4cf89a113360314046400793521a8c00185f107660034199801d000e04ca000c001001612e40018013186241e42f9811b148647240138b41003200c400b80b4803300ac01b8ba520a900064cc89a90006) (q (ReplayFast.packedGroup 1 0x44d4800903d20084001803300223b8c045800b18220012005c03300222d040178018800f00041728009000607a400780210066006c01483330756) (ReplayFast.packedGroup 0 0xe200d401d80090006004c00082e5000a00b40f44005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464014 : (runProg 6 (evenMask 217) (s2464014,get4 s2464014 0) p2464014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have good : Claims4 f s2464014 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),Z4166,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1837,(R u114 Z2568 114)⟩,⟨⟨Z459,Z3644,Z459,Z459⟩,Z1202,Z2019,Z2739⟩,⟨⟨(R u6 Z651 6),Z3840,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2251,Z2849⟩,⟨⟨Z840,(R (R Z4077 u32 32) u96 96),Z840,Z840⟩,(R u1 Z1655 1),Z2390,Z3198⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3437,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),(R u109 Z1889 109),Z2607⟩,⟨⟨Z507,Z3699,Z507,Z507⟩,(R u121 (R u91 Z1257 91) 121),Z2054,(R Z2778 u50 50)⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,Z2267,Z2887⟩,⟨⟨Z902,(R (R Z4097 u32 32) u96 96),Z902,Z902⟩,(R u114 Z1725 114),(R u109 Z2420 109),Z3245⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3509,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1105,(R u70 Z1940 70),(R u114 Z2676 114)⟩,⟨⟨Z556,Z3757,Z556,Z556⟩,Z1312,(R (R Z2138 u44 44) u58 58),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z729 71),Z4024,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u57 Z2927 57)⟩,⟨⟨Z953,Z4117,Z953,Z953⟩,(R Z1768 u3 3),Z2462,Z3304⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3589,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1148 71),(R u7 Z1977 7),Z2692⟩,⟨⟨(R u109 Z610 109),Z3803,(R u109 Z610 109),(R u109 Z610 109)⟩,(R (R u91 Z1373 91) u123 123),Z2185,Z2823⟩,⟨⟨(R u1 Z795 1),Z4044,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,(R u109 Z2361 109),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z989,Z4144,Z989,Z989⟩,(R Z1797 u67 67),Z2488,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1848,(R u114 Z2577 114)⟩,⟨⟨(R Z468 u66 66),Z3652,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1215 u72 72) u96 96),Z2028,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1429,Z2255,Z2855⟩,⟨⟨Z856,Z4082,Z856,Z856⟩,(R u65 Z1676 65),(R Z2404 u45 45),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3446,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1076 6),(R u6 Z1909 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u91 Z516 91),Z3713,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1269,(R Z2062 u72 72),Z2783⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),Z2271,Z2902⟩,⟨⟨Z925,(R (R Z4101 u32 32) u96 96),Z925,Z925⟩,(R u114 Z1733 114),Z2425,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),(R u70 Z1947 70),Z2680⟩,⟨⟨Z563,Z3762,Z563,Z563⟩,(R Z1320 u122 122),(R (R Z2143 u44 44) u58 58),Z2808⟩,⟨⟨Z739,Z4029,Z739,Z739⟩,Z1514,Z2342,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z968,Z4121,Z968,Z968⟩,Z1774,Z2468,(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z431,Z3596,Z431,Z431⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2704⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,Z1390,(R (R Z2194 u44 44) u59 59),Z2835⟩,⟨⟨(R u1 Z806 1),Z4049,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),Z2366,(R u57 Z3106 57)⟩,⟨⟨Z995,Z4154,Z995,Z995⟩,Z1803,(R u57 Z2505 57),Z3337⟩⟩⟩,⟨⟨⟨⟨Z141,Z3415,Z141,Z141⟩,Z1045,Z1852,(R u114 Z2586 114)⟩,⟨⟨Z474,Z3658,Z474,Z474⟩,(R u57 Z1226 57),Z2038,Z2755⟩,⟨⟨(R u70 Z673 70),Z3864,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,Z2259,Z2859⟩,⟨⟨(R u114 Z878 114),Z4087,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1693,(R u109 Z2411 109),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3470,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2639⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,Z1286,(R u57 Z2074 57),Z2787⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R u109 Z2304 109),Z2908⟩,⟨⟨Z931,Z4107,Z931,Z931⟩,Z1747,Z2437,Z3291⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3550,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1126 7),Z1952,(R u114 Z2684 114)⟩,⟨⟨Z575,Z3769,Z575,Z575⟩,(R u91 Z1354 91),(R Z2165 u105 105),Z2813⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4034,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1526,Z2348,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4127,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1780,Z2473,Z3318⟩⟩,⟨⟨⟨Z440,Z3610,Z440,Z440⟩,Z1170,(R u71 Z2000 71),Z2722⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1403 91),Z2205,Z2839⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1578 91),Z2371,(R u57 Z3118 57)⟩,⟨⟨Z1002,Z4158,Z1002,Z1002⟩,(R (R Z1824 u44 44) u52 52),(R u121 (R u114 Z2519 114) 121),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3425,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1055 u69 69),(R u109 Z1880 109),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3670,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R u121 Z1249 121),Z2045,Z2762⟩,⟨⟨(R u70 Z679 70),Z3874,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1453,Z2263,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u114 Z886 114),(R (R Z4091 u32 32) u96 96),(R u114 Z886 114),(R u114 Z886 114)⟩,(R (R Z1716 u2 2) u50 50),Z2415,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3495,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1099 70),(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3750,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),Z2117,(R u114 Z2792 114)⟩,⟨⟨(R u71 Z721 71),(R (R Z4019 u32 32) u96 96),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,(R (R u109 (R Z2323 u105 105) 109) u125 125),(R u57 Z2923 57)⟩,⟨⟨(R u91 Z939 91),Z4111,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1752,(R (R Z2458 u44 44) u64 64),Z3296⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3568,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),(R u7 Z1967 7),(R u114 Z2688 114)⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R u91 Z1365 91),(R Z2169 u122 122),Z2818⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4038,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1531 u96 96),(R u109 Z2357 109),Z3096⟩,⟨⟨Z981,Z4131,Z981,Z981⟩,Z1789,Z2484,Z3323⟩⟩,⟨⟨⟨Z451,Z3632,Z451,Z451⟩,(R (R Z1189 u8 8) u32 32),Z2005,Z2729⟩,⟨⟨(R u6 Z644 6),Z3833,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1410 91),(R (R Z2220 u105 105) u123 123),Z2844⟩,⟨⟨(R u65 Z832 65),Z4059,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1644 1),Z2382,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z1015,Z4162,Z1015,Z1015⟩,Z1828,(R u121 Z2528 121),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z4167,Z1032,Z1032⟩,Z1839,(R u114 Z2570 114)⟩,⟨⟨Z460,Z3645,Z460,Z460⟩,(R (R Z1210 u72 72) u96 96),Z2022,Z2745⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2252,Z2850⟩,⟨⟨Z845,Z4078,Z845,Z845⟩,(R u1 Z1656 1),Z2392,Z3199⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),(R u109 Z1892 109),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u91 Z510 91),Z3707,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2059 u72 72),(R u114 Z2780 114)⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,Z2268,Z2890⟩,⟨⟨Z905,(R (R Z4098 u32 32) u96 96),Z905,Z905⟩,(R u114 Z1727 114),(R u109 Z2421 109),Z3246⟩⟩,⟨⟨⟨Z368,Z3510,Z368,Z368⟩,Z1110,(R u70 Z1941 70),(R u114 Z2677 114)⟩,⟨⟨Z557,Z3758,Z557,Z557⟩,(R Z1317 u122 122),(R (R Z2140 u44 44) u58 58),Z2803⟩,⟨⟨(R u71 Z730 71),Z4026,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),Z2329,(R u57 Z2928 57)⟩,⟨⟨Z956,Z4118,Z956,Z956⟩,(R Z1769 u3 3),Z2463,Z3307⟩⟩,⟨⟨⟨Z421,Z3591,Z421,Z421⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z2693⟩,⟨⟨Z612,Z3805,Z612,Z612⟩,(R (R u91 Z1374 91) u123 123),Z2188,Z2824⟩,⟨⟨(R u1 Z798 1),Z4045,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1555 u27 27) u32 32),(R u109 Z2362 109),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z990,Z4145,Z990,Z990⟩,(R Z1798 u67 67),(R u57 Z2499 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1849,(R u114 Z2579 114)⟩,⟨⟨(R Z469 u66 66),Z3653,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1216,(R Z2033 u8 8),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,Z2256,Z2856⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4084,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,(R u65 Z1679 65),(R Z2406 u45 45),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3454,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨(R u91 Z519 91),Z3716,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1272,(R Z2063 u72 72),(R u114 Z2784 114)⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2272,Z2903⟩,⟨⟨(R u91 Z926 91),Z4102,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u114 Z1736 114),Z2427,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2681⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,(R Z1321 u122 122),Z2154,Z2810⟩,⟨⟨Z746,Z4030,Z746,Z746⟩,Z1516,Z2343,Z3052⟩,⟨⟨Z972,Z4122,Z972,Z972⟩,Z1775,Z2469,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z433,Z3602,Z433,Z433⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2707⟩,⟨⟨(R u109 Z619 109),Z3823,(R u109 Z619 109),(R u109 Z619 109)⟩,Z1391,(R (R Z2195 u44 44) u59 59),Z2836⟩,⟨⟨(R u1 Z808 1),(R (R Z4050 u32 32) u96 96),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u91 Z1573 91),Z2367,(R u57 Z3110 57)⟩,⟨⟨Z998,Z4155,Z998,Z998⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2506 57),Z3339⟩⟩⟩,⟨⟨⟨⟨Z161,Z3417,Z161,Z161⟩,Z1048,Z1858,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z478,Z3661,Z478,Z478⟩,(R u57 Z1234 57),Z2040,Z2756⟩,⟨⟨(R u70 Z674 70),Z3866,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1450,Z2260,Z2862⟩,⟨⟨(R u114 Z880 114),Z4088,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1695,(R u109 Z2412 109),Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3471,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1093 70),(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨Z532,Z3722,Z532,Z532⟩,(R Z1291 u58 58),(R u57 Z2078 57),Z2788⟩,⟨⟨Z709,Z4015,Z709,Z709⟩,Z1481,(R u109 Z2306 109),Z2909⟩,⟨⟨(R u91 Z933 91),Z4108,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1748,Z2439,Z3292⟩⟩,⟨⟨⟨Z391,Z3563,Z391,Z391⟩,(R u7 Z1127 7),Z1958,(R u114 Z2685 114)⟩,⟨⟨Z576,Z3773,Z576,Z576⟩,(R u91 Z1359 91),(R (R Z2166 u105 105) u122 122),Z2814⟩,⟨⟨Z766,(R (R Z4035 u32 32) u96 96),Z766,Z766⟩,(R Z1528 u96 96),(R Z2351 u45 45),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z977 u52 52),Z4128,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1783,Z2475,Z3319⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3611,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1176,(R u71 Z2002 71),Z2724⟩,⟨⟨Z633,Z3829,Z633,Z633⟩,(R u91 Z1404 91),Z2214,Z2840⟩,⟨⟨(R u65 Z826 65),Z4055,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1579 91),Z2372,(R u57 Z3123 57)⟩,⟨⟨Z1003,Z4159,Z1003,Z1003⟩,(R (R Z1825 u44 44) u52 52),(R u121 (R u114 Z2522 114) 121),Z3353⟩⟩⟩,⟨⟨⟨⟨Z187,Z3427,Z187,Z187⟩,(R Z1056 u69 69),(R u109 Z1883 109),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u91 Z503 91),Z3689,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 Z1251 121),Z2048,Z2767⟩,⟨⟨Z682,Z3875,Z682,Z682⟩,Z1454,Z2264,(R Z2883 u64 64)⟩,⟨⟨(R u114 Z889 114),(R (R Z4092 u32 32) u96 96),(R u114 Z889 114),(R u114 Z889 114)⟩,(R (R Z1718 u2 2) u50 50),Z2416,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R u6 Z1925 6),(R Z2646 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3752,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),Z2122,Z2793⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R (R u109 (R Z2325 u105 105) 109) u125 125),(R u57 Z2924 57)⟩,⟨⟨(R u91 Z942 91),Z4112,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1754,(R Z2459 u64 64),Z3298⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u7 Z1968 7),(R u114 Z2689 114)⟩,⟨⟨Z592,Z3789,Z592,Z592⟩,(R (R u91 Z1370 91) u123 123),Z2170,Z2819⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4040,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1533 u96 96),(R u109 Z2358 109),Z3097⟩,⟨⟨Z984,Z4141,Z984,Z984⟩,(R Z1794 u67 67),Z2485,Z3324⟩⟩,⟨⟨⟨Z453,Z3635,Z453,Z453⟩,Z1190,Z2011,Z2732⟩,⟨⟨(R u6 Z647 6),Z3835,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1411 91),(R Z2221 u123 123),Z2845⟩,⟨⟨(R u65 Z834 65),Z4060,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1647 1),Z2387,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z1019,Z4163,Z1019,Z1019⟩,Z1830,(R u121 Z2529 121),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1034,Z1846,(R u114 Z2571 114)⟩,⟨⟨Z463,Z3649,Z463,Z463⟩,(R (R Z1213 u72 72) u96 96),Z2023,(R Z2747 u125 125)⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,(R Z1427 u96 96),Z2253,Z2853⟩,⟨⟨Z847,Z4079,Z847,Z847⟩,(R u65 Z1670 65),Z2399,Z3200⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),(R u109 Z1895 109),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u91 Z512 91),Z3708,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 Z1260 121),(R Z2060 u72 72),Z2781⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2269,Z2896⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4099 u32 32) u96 96),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1730,(R u109 Z2422 109),Z3247⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),(R u70 Z1944 70),Z2678⟩,⟨⟨Z561,Z3759,Z561,Z561⟩,(R Z1318 u122 122),(R (R Z2141 u44 44) u58 58),Z2806⟩,⟨⟨(R u71 Z732 71),Z4027,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2340,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z959,Z4119,Z959,Z959⟩,(R Z1772 u3 3),Z2464,(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z424,Z3593,Z424,Z424⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2698⟩,⟨⟨(R u109 Z613 109),Z3806,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1375,(R (R Z2191 u44 44) u59 59),Z2833⟩,⟨⟨(R u1 Z802 1),Z4046,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1559 u27 27) u32 32),(R u109 Z2363 109),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z992,Z4146,Z992,Z992⟩,Z1799,(R u57 Z2502 57),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3403,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1041,Z1850,(R u114 Z2580 114)⟩,⟨⟨(R Z472 u66 66),Z3654,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1223 57),(R Z2034 u8 8),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3862,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,Z2257,Z2857⟩,⟨⟨(R u114 Z875 114),Z4085,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u65 Z1682 65),(R u109 Z2409 109),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3463,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),(R u6 Z1914 6),Z2626⟩,⟨⟨(R Z522 u67 67),Z3718,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1275,(R u57 Z2067 57),(R u114 Z2785 114)⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2274,Z2906⟩,⟨⟨Z928,Z4103,Z928,Z928⟩,(R Z1741 u66 66),Z2433,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3524,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2682⟩,⟨⟨Z569,Z3765,Z569,Z569⟩,(R u91 Z1350 91),Z2161,Z2811⟩,⟨⟨Z752,Z4031,Z752,Z752⟩,Z1517,Z2345,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4124,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1777,Z2471,(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z434,Z3606,Z434,Z434⟩,Z1158,(R u71 Z1997 71),Z2713⟩,⟨⟨(R u109 Z622 109),Z3826,(R u109 Z622 109),(R u109 Z622 109)⟩,Z1395,Z2201,Z2837⟩,⟨⟨(R u1 Z811 1),Z4051,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,Z2368,(R u57 Z3112 57)⟩,⟨⟨Z999,Z4156,Z999,Z999⟩,(R Z1821 u44 44),(R Z2511 u50 50),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3422,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),(R (R Z1874 u5 5) u45 45),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,(R u57 Z1235 57),Z2042,Z2757⟩,⟨⟨(R u70 Z676 70),Z3868,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1451,Z2261,Z2863⟩,⟨⟨Z882,Z4089,Z882,Z882⟩,Z1698,Z2413,Z3227⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3472,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),(R u6 Z1921 6),(R Z2642 u123 123)⟩,⟨⟨Z535,Z3746,Z535,Z535⟩,(R Z1292 u58 58),(R u57 Z2080 57),(R u114 Z2790 114)⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R u109 Z2311 109),Z2910⟩,⟨⟨(R u91 Z935 91),Z4109,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1749,Z2450,Z3293⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3564,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),(R u7 Z1962 7),(R u114 Z2686 114)⟩,⟨⟨Z577,Z3784,Z577,Z577⟩,(R u91 Z1360 91),(R (R Z2167 u105 105) u122 122),Z2815⟩,⟨⟨Z772,Z4036,Z772,Z772⟩,(R Z1529 u96 96),(R Z2354 u45 45),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z978,Z4129,Z978,Z978⟩,Z1784,Z2482,Z3320⟩⟩,⟨⟨⟨Z448,Z3613,Z448,Z448⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2003 71),Z2725⟩,⟨⟨(R u6 Z638 6),Z3830,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1405 91),(R (R Z2217 u105 105) u123 123),Z2841⟩,⟨⟨(R u65 Z828 65),Z4057,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u96 96),Z2374,Z3158⟩,⟨⟨Z1004,Z4160,Z1004,Z1004⟩,Z1826,(R u121 (R u114 Z2523 114) 121),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3433,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1057,Z1884,Z2594⟩,⟨⟨Z504,Z3690,Z504,Z504⟩,(R u121 Z1252 121),Z2049,Z2768⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,Z1457,Z2265,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z892 u66 66),(R (R Z4094 u32 32) u96 96),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1721,Z2418,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R u114 Z2674 114)⟩,⟨⟨(R Z552 u44 44),Z3754,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1306,Z2124,Z2794⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R (R u109 Z2326 109) u125 125),(R u57 Z2925 57)⟩,⟨⟨(R Z947 u67 67),Z4113,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1760,(R (R Z2460 u44 44) u64 64),Z3301⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3570,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2690⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3791,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R u91 Z1371 91) u123 123),Z2181,Z2820⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4042,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1534,(R u109 Z2359 109),Z3098⟩,⟨⟨Z986,Z4142,Z986,Z986⟩,(R Z1795 u67 67),Z2486,Z3325⟩⟩,⟨⟨⟨Z454,Z3641,Z454,Z454⟩,Z1193,Z2016,Z2736⟩,⟨⟨(R u6 Z648 6),Z3837,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R (R Z2222 u105 105) u123 123),Z2846⟩,⟨⟨(R u65 Z835 65),Z4061,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1650 1),Z2388,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z1022,Z4164,Z1022,Z1022⟩,Z1833,(R u121 Z2531 121),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3386,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1035,Z1847,(R u114 Z2573 114)⟩,⟨⟨Z466,Z3651,Z466,Z466⟩,(R (R Z1214 u72 72) u96 96),Z2025,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2254,Z2854⟩,⟨⟨Z850,Z4080,Z850,Z850⟩,(R u65 Z1673 65),Z2401,Z3204⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z513,Z3710,Z513,Z513⟩,(R u121 Z1261 121),(R Z2061 u72 72),Z2782⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2270,Z2900⟩,⟨⟨(R (R Z924 u3 3) u27 27),(R (R Z4100 u32 32) u96 96),(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u114 Z1731 114),(R u109 Z2424 109),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),(R u70 Z1946 70),Z2679⟩,⟨⟨Z562,Z3760,Z562,Z562⟩,(R Z1319 u122 122),(R Z2142 u58 58),Z2807⟩,⟨⟨Z735,Z4028,Z735,Z735⟩,Z1513,Z2341,(R u121 Z2943 121)⟩,⟨⟨Z962,Z4120,Z962,Z962⟩,Z1773,Z2467,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z425,Z3595,Z425,Z425⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2700⟩,⟨⟨(R u109 Z616 109),Z3811,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1389,(R (R Z2193 u44 44) u59 59),Z2834⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1571 91),(R u109 Z2365 109),(R Z3104 u122 122)⟩,⟨⟨Z993,Z4153,Z993,Z993⟩,Z1800,(R u57 Z2503 57),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3410,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1043,Z1851,(R u114 Z2583 114)⟩,⟨⟨(R Z473 u66 66),Z3656,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1225 57),(R Z2035 u8 8),Z2753⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,Z2258,Z2858⟩,⟨⟨Z876,Z4086,Z876,Z876⟩,(R Z1687 u105 105),(R u109 Z2410 109),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z2627⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,Z1281,(R u57 Z2072 57),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2275,Z2907⟩,⟨⟨(R u91 Z929 91),Z4105,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1746,Z2435,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3545,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2683⟩,⟨⟨Z574,Z3767,Z574,Z574⟩,(R u91 Z1351 91),(R (R Z2164 u105 105) u122 122),Z2812⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4032,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1525,Z2346,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4126,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1778,Z2472,Z3317⟩⟩,⟨⟨⟨Z437,Z3608,Z437,Z437⟩,Z1163,(R u71 Z1999 71),Z2721⟩,⟨⟨(R u109 Z625 109),Z3827,(R u109 Z625 109),(R u109 Z625 109)⟩,(R (R Z1400 u27 27) u32 32),Z2203,Z2838⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2369,(R u57 Z3116 57)⟩,⟨⟨Z1001,Z4157,Z1001,Z1001⟩,(R (R Z1823 u44 44) u52 52),(R u121 (R u114 Z2516 114) 121),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3424,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),Z1879,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3665,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u121 (R u91 Z1246 91) 121),Z2043,Z2761⟩,⟨⟨(R u70 Z677 70),Z3873,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1452,Z2262,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u114 Z884 114),(R (R Z4090 u32 32) u96 96),(R u114 Z884 114),(R u114 Z884 114)⟩,Z1704,Z2414,Z3231⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R Z2644 u123 123)⟩,⟨⟨Z538,Z3749,Z538,Z538⟩,(R Z1293 u58 58),(R Z2086 u45 45),(R u114 Z2791 114)⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u109 Z2317 109),Z2911⟩,⟨⟨Z937,Z4110,Z937,Z937⟩,Z1751,(R (R Z2456 u44 44) u64 64),Z3295⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3566,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),(R u7 Z1965 7),(R u114 Z2687 114)⟩,⟨⟨Z578,Z3786,Z578,Z578⟩,(R u91 Z1362 91),(R (R Z2168 u105 105) u122 122),Z2817⟩,⟨⟨Z778,Z4037,Z778,Z778⟩,(R Z1530 u96 96),(R u109 Z2356 109),Z3095⟩,⟨⟨Z980,Z4130,Z980,Z980⟩,Z1786,Z2483,Z3321⟩⟩,⟨⟨⟨Z450,Z3620,Z450,Z450⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2004 71),Z2726⟩,⟨⟨(R u6 Z642 6),Z3831,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1409 91),(R (R Z2219 u105 105) u123 123),Z2843⟩,⟨⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,Z2381,Z3178⟩,⟨⟨Z1013,Z4161,Z1013,Z1013⟩,Z1827,(R u121 Z2525 121),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3434,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),(R u109 Z1886 109),Z2606⟩,⟨⟨(R u91 Z506 91),Z3696,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1255 91) 121),Z2051,(R Z2776 u50 50)⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,Z2266,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z898,(R (R Z4096 u32 32) u96 96),Z898,Z898⟩,(R u114 Z1722 114),(R u109 Z2419 109),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R u114 Z2675 114)⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1307,Z2135,(R u114 Z2796 114)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R (R u109 (R Z2327 u105 105) 109) u125 125),(R u57 Z2926 57)⟩,⟨⟨Z951,Z4115,Z951,Z951⟩,Z1763,(R (R Z2461 u44 44) u64 64),Z3302⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3583,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1146 71),(R u7 Z1976 7),Z2691⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,(R (R u91 Z1372 91) u123 123),Z2183,Z2821⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1549,(R u109 Z2360 109),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z988,Z4143,Z988,Z988⟩,(R Z1796 u67 67),Z2487,Z3327⟩⟩,⟨⟨⟨Z457,Z3642,Z457,Z457⟩,Z1196,Z2017,Z2738⟩,⟨⟨(R u6 Z650 6),Z3839,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2250,Z2847⟩,⟨⟨(R u65 Z837 65),Z4062,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1653 1),Z2389,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z1025 u5 5),Z4165,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1836,(R u121 Z2532 121),Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464014 ok2464014)
