import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2449359 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879686315) (lf 15101206733) (lf 17114710238)) (node (lf 927837191354318982) (lf 3825655833) (lf 139103053766861) (lf 13422862408)) (node (lf 50031738707987) (lf 8523341871) (lf 1062977070777794724) (lf 15033573472)) (node (lf 55528357437477) (lf 128107668906183) (lf 139104127639781) (lf 123157785346106))) (node (node (lf 1122437) (lf 11879702695) (lf 1761367) (lf 3162371)) (node (lf 1220629) (lf 136901614297257) (lf 123710025195727) (lf 17046741118)) (node (lf 6241361941) (lf 5033730115) (lf 66527500755045) (lf 109961363914776)) (node (lf 127005875314855) (lf 120410282221763) (lf 17114718439) (lf 119861129461846))) (node (node (lf 110512261243017) (lf 3557187619) (lf 123709622509721) (lf 3211535)) (node (lf 47832447049751) (lf 104466222637226) (lf 9371954918371161129118) (lf 14362402902)) (node (lf 12819112095) (lf 918844288368394372) (lf 136904835915977) (lf 125355600674856)) (node (lf 101716705222821) (lf 13758980293) (lf 130857723298000) (lf 126458870415456))) (node (node (lf 1679517) (lf 279253966913945622) (lf 122610245001371) (lf 3285391)) (node (lf 101715631349911) (lf 139100906021037) (lf 7181475939) (lf 17046757502)) (node (lf 725166411895472272) (lf 127007486189767) (lf 130857723322570) (lf 138550545711156)) (node (lf 102815948431523) (lf 14027448519) (lf 138555109966004) (lf 139653681234026)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 745555) (lf 140203706269886)) (node (lf 401425) (lf 3825639449) (lf 1008927827197264028) (lf 15033475168)) (node (lf 120407194837147) (lf 105015911309471) (lf 495453140528414758) (lf 15436226662)) (node (lf 8412526040113757855876) (lf 128107668971721) (lf 16980484301) (lf 136351925076026))) (node (node (lf 1105927) (lf 12819226795) (lf 47834259308566) (lf 3227907)) (node (lf 29139004497941) (lf 136901614182553) (lf 140202833862871) (lf 10201653272)) (node (lf 10805813397) (lf 13624713411) (lf 66527500754985) (lf 125354526933016)) (node (lf 127005875364007) (lf 129206509461699) (lf 17114718383) (lf 128657222615126))) (node (node (lf 237585) (lf 3691405331) (lf 136904298930377) (lf 3277079)) (node (lf 118208171548823) (lf 104466155389082) (lf 436900847076114464) (lf 15033491552)) (node (lf 14966579355) (lf 1630279) (lf 15638241481) (lf 138549740404776)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 130857454665904) (lf 139653010145376))) (node (node (lf 385041) (lf 105015777091735) (lf 120960977551514) (lf 3219847)) (node (lf 101715094446217) (lf 851282596235411612) (lf 1876069) (lf 11275477032)) (node (lf 2885984291) (lf 127008023044291) (lf 130857655943338) (lf 117659958689846)) (node (lf 129204361715875) (lf 14966972619) (lf 16711884985) (lf 129204361715875)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 5839151171) (lf 1040509)) (node (lf 1450129) (lf 66524279119897) (lf 53332690034775) (lf 15436128358)) (node (lf 120407194820755) (lf 140200551833775) (lf 128108608413863) (lf 16644186232)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 69826438324327) (lf 119860189937736))) (node (node (lf 581639) (lf 16040583343) (lf 122609976533143) (lf 3178761)) (node (lf 83417800140907063963435012) (lf 1116994424494424216) (lf 122610245099727) (lf 12080701492)) (node (lf 14832345237) (lf 4899512387) (lf 57731139051561) (lf 138548666662936)) (node (lf 22542605918217) (lf 1053955576194228418) (lf 140203773485231) (lf 123159932829786))) (node (node (lf 9887797121271134814212) (lf 29140480991253) (lf 1117015867454570696) (lf 3244321)) (node (lf 118209782210711) (lf 8389107771) (lf 123710025179297) (lf 15436144742)) (node (lf 8191210140627843104918) (lf 56630151028807) (lf 15638012073) (lf 109963242962996)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 679987) (lf 138553766936676))) (node (node (lf 1433745) (lf 855785096552431766) (lf 6241869901) (lf 1187845)) (node (lf 7969714099905612644488) (lf 1564735) (lf 486445941139456068) (lf 12215001142)) (node (lf 11476983971) (lf 8486466157489772093574) (lf 59930565189677) (lf 126456051843126)) (node (lf 1053937981860438178) (lf 16040845519) (lf 68726725247036) (lf 1053937981860438178)))) (node (node (node (lf 73733) (lf 4228259887) (lf 6174687300) (lf 8389599329)) (node (lf 1812127763) (lf 101717107974313) (lf 69825364451415) (lf 16644087928)) (node (lf 981871590655615122) (lf 1144019320927797406) (lf 127558852591782) (lf 17046839422)) (node (lf 100616656707747) (lf 58829979639883) (lf 16040943847) (lf 128656283091016))) (node (node (lf 1630343) (lf 11879686313) (lf 999917878962077846) (lf 3195149)) (node (lf 1237015) (lf 105016045559979) (lf 140202699612319) (lf 12483354682)) (node (lf 6375596059) (lf 55530505183301) (lf 128108608659625) (lf 102265856147496)) (node (lf 101716705222823) (lf 6241755205) (lf 16040960233) (lf 136354072559706))) (node (node (lf 1286277) (lf 252230719546621972) (lf 423388948615282714) (lf 3342663)) (node (lf 1253401) (lf 4094074909) (lf 1013431976714698912) (lf 16644104312)) (node (lf 87046200935750735069642768) (lf 98531217785703672605851654) (lf 495455339820105802) (lf 125356405981236)) (node (lf 58827831861283) (lf 7449747535) (lf 2039989) (lf 138553901154406))) (node (node (lf 1695879) (lf 31339772813353) (lf 105181121531399715726917660) (lf 11275378728)) (node (lf 7969822190145161560200) (lf 8523341883) (lf 486445941139210276) (lf 13422960712)) (node (lf 55528088969251) (lf 468414498119122952) (lf 15906726117) (lf 139650191573046)) (node (lf 7315234859) (lf 12396644407632502292496) (lf 139104060407996) (lf 7315234859))))) (node (node (node (node (lf 1204357) (lf 11611234469) (lf 15101206729) (lf 17114710206)) (node (lf 1187857) (lf 8120639543) (lf 139103053766813) (lf 14362386518)) (node (lf 10404224882845128286226) (lf 8523341855) (lf 1892455) (lf 15301640209)) (node (lf 55528894308389) (lf 128107132035269) (lf 16980484325) (lf 125356808634426))) (node (node (lf 1220741) (lf 12819243183) (lf 47834326425623) (lf 3187075)) (node (lf 29138736029715) (lf 136901614297241) (lf 140202833862875) (lf 1187847)) (node (lf 10805813403) (lf 6644392003) (lf 57731273498697) (lf 117657945423896)) (node (lf 100617059360931) (lf 129206375243971) (lf 16040911055) (lf 123159664394326))) (node (node (lf 6198790635083801870468) (lf 3557187603) (lf 136903762043081) (lf 3244303)) (node (lf 84023517438318590189256710) (lf 104466222637210) (lf 9371954918370892693662) (lf 14630469639)) (node (lf 14966595743) (lf 1026930679425286276) (lf 136904835915945) (lf 126455112319016)) (node (lf 128105521160357) (lf 14832738507) (lf 130857723297968) (lf 128657893703776))) (node (node (lf 1679533) (lf 252231819058266134) (lf 122060556427466) (lf 3342703)) (node (lf 119307817394327) (lf 139100906021021) (lf 6778806339) (lf 10200743953)) (node (lf 1008894837821505680) (lf 127008023060679) (lf 130857723322538) (lf 139650057355316)) (node (lf 129204227498147) (lf 14966989007) (lf 2039929) (lf 138555109113976)))) (node (node (node (lf 1335431) (lf 15906250925) (lf 680003) (lf 140203706269886)) (node (lf 663569) (lf 8120639541) (lf 1135028616763637916) (lf 15301640197)) (node (lf 102814874558611) (lf 140200551866551) (lf 468430992672604198) (lf 15704342545)) (node (lf 1368103) (lf 8560262142083443769540) (lf 16980484269) (lf 138550948364346))) (node (node (lf 73735) (lf 16040452267) (lf 51682885550102) (lf 3260675)) (node (lf 1946361877) (lf 833265998702641304) (lf 123710025162911) (lf 11274616839)) (node (lf 12684894365) (lf 13624729795) (lf 57731273269289) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 129207314800843) (lf 140203773485287) (lf 136353804124246))) (node (node (lf 368657) (lf 3959840803) (lf 123709622395033) (lf 3162395)) (node (lf 118209782161559) (lf 1548349) (lf 123710025212121) (lf 15301640199)) (node (lf 12819095703) (lf 47833655337027) (lf 15638241449) (lf 139649252048936)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 129757943038128) (lf 126459138850916))) (node (node (lf 647185) (lf 104465954168998) (lf 122060489179290) (lf 1105925)) (node (lf 101715631349897) (lf 1135011022429913260) (lf 57731139264549) (lf 12080021521)) (node (lf 3422871587) (lf 127008023109831) (lf 1941613) (lf 119858981978166)) (node (lf 129205167055019) (lf 16040714443) (lf 136904768684216) (lf 129205167055019)))) (node (node (node (lf 1597603) (lf 8707709976289488486564) (lf 5839151123) (lf 8523817057)) (node (lf 1712273) (lf 8120639529) (lf 69825498701915) (lf 15704342533)) (node (lf 120409073901723) (lf 140200551833759) (lf 130857454854342) (lf 16912449553)) (node (lf 56628540137507) (lf 8560262142083443753096) (lf 61030076833871) (lf 123158724870216))) (node (node (lf 1122439) (lf 3288703017) (lf 122060287959238) (lf 3211529)) (node (lf 86321931657363) (lf 1531963) (lf 140202699612375) (lf 12214255623)) (node (lf 14832607389) (lf 55530236715075) (lf 66527500509225) (lf 139648178307096)) (node (lf 3837174991453258285064) (lf 7315497035) (lf 140203773452495) (lf 125358956118106))) (node (node (lf 1286289) (lf 33538661720085) (lf 1117012018962432152) (lf 3195179)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 123709890961617) (lf 15704342535)) (node (lf 2214846489) (lf 56630687899719) (lf 136904835670185) (lf 117659824472116)) (node (lf 1400875) (lf 8707854109071898132676) (lf 6577340466) (lf 139653278580836))) (node (node (lf 1695889) (lf 104465886920854) (lf 8389369947) (lf 1089553)) (node (lf 7969822190145161576596) (lf 4228341815) (lf 486445941139456036) (lf 12482723857)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 68726792429645) (lf 128655075131446)) (node (lf 1053944579064430763) (lf 8781650092566125297862) (lf 16980484317) (lf 1053944579064430763)))) (node (node (node (lf 172037) (lf 4228243499) (lf 6174687252) (lf 1024121)) (node (lf 10134659219) (lf 101717107974297) (lf 52232909938719) (lf 16912449541)) (node (lf 1286173) (lf 516129) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 127004935774371) (lf 58829979607107) (lf 17114718443) (lf 136352864600136))) (node (node (lf 40134926082057) (lf 797232803100295312) (lf 122060220711062) (lf 3244301)) (node (lf 47830836387863) (lf 105016045559963) (lf 140202699579599) (lf 13422362631)) (node (lf 3468267126628559306774) (lf 6778593349) (lf 16712016103) (lf 109962437656616)) (node (lf 97318121824393) (lf 7315497029) (lf 16040960209) (lf 138553095848026))) (node (node (lf 1417349) (lf 270246767524872212) (lf 414381199000682522) (lf 3178833)) (node (lf 252215324504653832) (lf 8389107765) (lf 1013431976446263456) (lf 16912449543)) (node (lf 123705863954589) (lf 118210990497987) (lf 495455339820105770) (lf 126455917625396)) (node (lf 10994520702001000833058) (lf 5302214727) (lf 2072805) (lf 139653412798566))) (node (node (lf 1433759) (lf 31339772813337) (lf 123709890977997) (lf 12080685108)) (node (lf 1269787) (lf 4228309039) (lf 15906709733) (lf 14362484822)) (node (lf 29140078338083) (lf 468418346611163144) (lf 16980484331) (lf 109963645616186)) (node (lf 7315234853) (lf 123709085573321) (lf 2089087) (lf 7315234853))))) (node (node (node (node (lf 1335429) (lf 12684992683) (lf 8265082710607389065360) (lf 17114579134)) (node (lf 139273) (lf 66524279136297) (lf 139103322218701) (lf 14630469637)) (node (lf 10404368998033204142098) (lf 34638576148511) (lf 61029808136231) (lf 15302008932)) (node (lf 55528894341157) (lf 128107668906181) (lf 15906676941) (lf 126456320278586))) (node (node (lf 1351813) (lf 16040468655) (lf 51682885648454) (lf 3195139)) (node (lf 1677893651) (lf 136901614280873) (lf 123710025195679) (lf 1105937)) (node (lf 12684861595) (lf 3615931174303144902723) (lf 57731273498665) (lf 119856968712216)) (node (lf 127005338427555) (lf 129207314784459) (lf 16040911023) (lf 125358687682646))) (node (node (lf 7379382255801213173892) (lf 3959873587) (lf 119311441666201) (lf 3326223)) (node (lf 100615582834835) (lf 855787295844155546) (lf 9371950412022486253726) (lf 14630838362)) (node (lf 10671579287) (lf 1026932878448541828) (lf 128108608430249) (lf 128654135607336)) (node (lf 101716705222793) (lf 15906480331) (lf 1071986469257216176) (lf 136354475212896))) (node (node (lf 918828892453732484) (lf 279253966913847318) (lf 999920078253801626) (lf 3252619)) (node (lf 101715094462601) (lf 139100905971885) (lf 6778806307) (lf 10201735192)) (node (lf 1008894837821472912) (lf 118211393151171) (lf 1071986469458493610) (lf 102266795671606)) (node (lf 129205167038635) (lf 16040730831) (lf 16712016089) (lf 139654620758136)))) (node (node (node (lf 1597575) (lf 12684992677) (lf 679955) (lf 8523849849)) (node (lf 1187977) (lf 31339638497305) (lf 1135030266232406172) (lf 15301910628)) (node (lf 120409073885339) (lf 140200551866543) (lf 495453140528185382) (lf 15704662122)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 139650460008506))) (node (node (lf 188423) (lf 12819226791) (lf 122610110881991) (lf 3326211)) (node (lf 3556974613) (lf 1116994424628740264) (lf 140202833862863) (lf 11275395112)) (node (lf 14832378013) (lf 111063963566275) (lf 66527500738633) (lf 128653061865496)) (node (lf 8486285992611741450374) (lf 129207314768067) (lf 131407411994799) (lf 138552827412566))) (node (node (lf 630801) (lf 3959840787) (lf 136904298930329) (lf 3244315)) (node (lf 118208171532435) (lf 4094124085) (lf 123710025212113) (lf 15301927012)) (node (lf 14966579351) (lf 56629748359235) (lf 16712016073) (lf 100067638165556)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 811091) (lf 128658162139236))) (node (node (lf 9961593105864873607174) (lf 104465954168982) (lf 1810525) (lf 1089543)) (node (lf 119309428072601) (lf 1135011022429913244) (lf 55531981545509) (lf 12080783412)) (node (lf 6644129827) (lf 7896134315035445444742) (lf 68726792478821) (lf 123157516910646)) (node (lf 129205167022243) (lf 14966972615) (lf 2072701) (lf 129205167022243)))) (node (node (node (lf 873787397950718084) (lf 1433647) (lf 5570600981) (lf 1040505)) (node (lf 1812111379) (lf 8120639513) (lf 69825498701911) (lf 15704563818)) (node (lf 120409073868947) (lf 860289795624386718) (lf 130857454854310) (lf 16912621692)) (node (lf 56628540203047) (lf 1663051) (lf 61030076833839) (lf 125357748158536))) (node (node (lf 1237127) (lf 11879702701) (lf 122060287959190) (lf 3227913)) (node (lf 99516071190675) (lf 279256166205636650) (lf 122610245099679) (lf 12214919222)) (node (lf 1302559) (lf 6778560579) (lf 15638257893) (lf 98967321215016)) (node (lf 3837174995301750325256) (lf 5436448837) (lf 140203773452463) (lf 126458467762266))) (node (node (lf 1417361) (lf 270246767524986916) (lf 1794139) (lf 3260715)) (node (lf 7895918115861830975622) (lf 68723570860085) (lf 1013431976714764496) (lf 15704580202)) (node (lf 2214830105) (lf 56630687883331) (lf 9150634525732254580904) (lf 119858847760436)) (node (lf 58827026571307) (lf 1695823) (lf 2072825) (lf 128658296356966))) (node (node (lf 1302663) (lf 1515577) (lf 6241869853) (lf 1187973)) (node (lf 7969822186296669536392) (lf 4228341807) (lf 468429893160960036) (lf 12483436602)) (node (lf 1351717) (lf 1646665) (lf 68726792429613) (lf 136351656640566)) (node (lf 1417261) (lf 1712209) (lf 16980484285) (lf 1417261)))) (node (node (node (lf 303109) (lf 4228243495) (lf 5503483924) (lf 1024097)) (node (lf 10403111059) (lf 136901614297269) (lf 69825364418591) (lf 16912523388)) (node (lf 1946378261) (lf 279256166004293664) (lf 130857387475110) (lf 100065759117336)) (node (lf 100617059377319) (lf 120410416455883) (lf 16040943823) (lf 138551887888456))) (node (node (lf 79790579942186610048679940) (lf 3691421747) (lf 123709622509769) (lf 3326221)) (node (lf 47832447000599) (lf 103916399583387) (lf 140202699579551) (lf 13422878792)) (node (lf 10805829787) (lf 6778626117) (lf 15638257865) (lf 117659019165736)) (node (lf 128104984289447) (lf 7315628109) (lf 16040927409) (lf 139652607492186))) (node (node (lf 1679493) (lf 1499191) (lf 122610379350171) (lf 3342685)) (node (lf 252219172996694024) (lf 68723570810909) (lf 1013430876934635680) (lf 16912539772)) (node (lf 123705863954585) (lf 127007083520195) (lf 486447590205374506) (lf 128654940913716)) (node (lf 10994736874783114616866) (lf 7449862223) (lf 2072757) (lf 136355146301546))) (node (node (lf 1695903) (lf 66524279136309) (lf 139103322218715) (lf 12214902838)) (node (lf 50031738724379) (lf 4228309023) (lf 15638241477) (lf 14630920282)) (node (lf 55528894275619) (lf 468418346611146760) (lf 15906726093) (lf 117660227125306)) (node (lf 7315365933) (lf 14027448521) (lf 69826371108926) (lf 7315365933))))) (node (node (node (node (lf 1597573) (lf 11879686309) (lf 712787) (lf 140203706269886)) (node (lf 270353) (lf 3825639465) (lf 139103322218653) (lf 14630821978)) (node (lf 102815008792731) (lf 105015911309487) (lf 495453140528414790) (lf 15435874321)) (node (lf 99517145063587) (lf 128106595131529) (lf 15906676909) (lf 128655343566906))) (node (node (lf 1613957) (lf 11745452199) (lf 51682885648406) (lf 3219847)) (node (lf 3556941843) (lf 136901614280857) (lf 123710025162959) (lf 10200743943)) (node (lf 14832345243) (lf 13356277955) (lf 66527500755017) (lf 123155503644696)) (node (lf 127005875298467) (lf 120410416439491) (lf 17114718415) (lf 126458199326806))) (node (node (lf 7379454313395251101828) (lf 3691405347) (lf 136903762043033) (lf 3277077)) (node (lf 100615985504407) (lf 103366643761306) (lf 1843297) (lf 15033171975)) (node (lf 12819095707) (lf 1026932878649892996) (lf 16712016101) (lf 136350717116456)) (node (lf 128105521225897) (lf 14027432133) (lf 130857723101360) (lf 138553498501216))) (node (node (lf 253969) (lf 105015777091751) (lf 122060556427418) (lf 3187075)) (node (lf 119309428007063) (lf 139100905971869) (lf 7181492323) (lf 11274616849)) (node (lf 2617548835) (lf 127007486173379) (lf 129758144315562) (lf 109963377180726)) (node (lf 102816082649251) (lf 13893198023) (lf 16712016057) (lf 139654889193596)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 6107619411) (lf 8523849825)) (node (lf 1319057) (lf 66524279119913) (lf 1826911) (lf 15435874309)) (node (lf 102815008776339) (lf 140200551866527) (lf 131407277777063) (lf 16643981329)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 1957999) (lf 117661166649416))) (node (node (lf 319495) (lf 16040452263) (lf 122610110881943) (lf 3350935)) (node (lf 3557007381) (lf 1116994424628740248) (lf 140202833862815) (lf 12080021511)) (node (lf 12684861589) (lf 1613893) (lf 66527500738601) (lf 136349643374616)) (node (lf 1384489) (lf 981897982156300482) (lf 140203773485263) (lf 139652339056726))) (node (node (lf 630829) (lf 1482805) (lf 136903761928345) (lf 3211553)) (node (lf 118209782145171) (lf 4094124077) (lf 123710025179345) (lf 15435874311)) (node (lf 14966841503) (lf 47834058006599) (lf 16712016041) (lf 102266661453876)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 811059) (lf 136354743648356))) (node (node (lf 1302673) (lf 101167352037526) (lf 6510321755) (lf 1106053)) (node (lf 6789122479188201341064) (lf 1135011022027194524) (lf 59930162274341) (lf 12214255633)) (node (lf 11476967587) (lf 8486430125394151096454) (lf 59930565189709) (lf 125356540198966)) (node (lf 837765199746654370) (lf 16040714439) (lf 8389501021) (lf 837765199746654370)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 6241689621) (lf 1040481)) (node (lf 3422724115) (lf 66524279021593) (lf 52232909938767) (lf 16643981317)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 1071984270166769830) (lf 17046683665)) (node (lf 96218610196643) (lf 58829979623499) (lf 13503584176538449985582) (lf 126457259802696))) (node (node (lf 1368199) (lf 11879702697) (lf 118761685827734) (lf 3178765)) (node (lf 810733704834072708) (lf 279256166205636634) (lf 140202699612367) (lf 12482723847)) (node (lf 2080595991) (lf 5167980613) (lf 128108608659657) (lf 100066832859176)) (node (lf 3837174995301750308872) (lf 6241787981) (lf 9372022478413690945710) (lf 128657491050586))) (node (node (lf 1679505) (lf 270246767524986900) (lf 423388948615282762) (lf 3350935)) (node (lf 7896026205551422750854) (lf 4094074925) (lf 1013431976714764448) (lf 16643981319)) (node (lf 6509830169) (lf 56630687948871) (lf 1925227) (lf 123157382692916)) (node (lf 58827831877675) (lf 6376005711) (lf 2040037) (lf 136354877866086))) (node (node (lf 1433735) (lf 3825655861) (lf 8389402717) (lf 10201636888)) (node (lf 7969822190145161576584) (lf 4228341791) (lf 486444291670442020) (lf 13422362641)) (node (lf 29139809902627) (lf 468418346611163204) (lf 13429788191944845393964) (lf 138550679928886)) (node (lf 3020251173) (lf 12396576851988690042896) (lf 16980353213) (lf 3020251173)))) (node (node (node (lf 565253) (lf 11879702699) (lf 6174572564) (lf 991329)) (node (lf 84672462880915) (lf 101717107875993) (lf 123710025195735) (lf 17046683653)) (node (lf 4093878293) (lf 4765294659) (lf 1908841) (lf 102264782405656)) (node (lf 127005338443943) (lf 129206509478091) (lf 16040943791) (lf 139651399532616))) (node (node (lf 79791760605864921497911300) (lf 3959857203) (lf 136904298930391) (lf 3162383)) (node (lf 47832446984211) (lf 105015911211163) (lf 8265145767599913156766) (lf 14362001415)) (node (lf 10805829783) (lf 112713432342723) (lf 15638257833) (lf 119858042454056)) (node (lf 128105521160359) (lf 14027432139) (lf 15906709713) (lf 125359358771296))) (node (node (lf 1417373) (lf 279253966913945638) (lf 121510733373595) (lf 3342701)) (node (lf 252219172996677640) (lf 139100906021045) (lf 6913040483) (lf 17046683655)) (node (lf 123705863938201) (lf 118211393167559) (lf 495454789460115498) (lf 136351522422836)) (node (lf 102816082665643) (lf 14027448523) (lf 1876149) (lf 138554169589866))) (node (node (lf 1695919) (lf 3825655849) (lf 123709890977949) (lf 12483338298)) (node (lf 50031738740763) (lf 8523341879) (lf 128108474179749) (lf 15033171985)) (node (lf 29140078370853) (lf 128106595147973) (lf 15906726061) (lf 119859250413626)) (node (lf 3984766962290204688420) (lf 15101206735) (lf 140203773386943) (lf 3984766962290204688420))))))
set_option maxRecDepth 524288 in
private def p2449359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c26588b5095212cc24448cd830613d2465c0930122172245ac8b5103e22da464c23d0ba5231e0c18254917b176c38248b9819603da45ac4cb00ae014c246849f0915132e039806f116a1c6426184c5099611f445c87150c1a1c4245ac05700a622d424684a3091522d645a88bd118b22bc02a48c3880e224245ac6fb08da023c04684cb116a22ac05080f111831b9405685dd0dd922fe28f85c90b9616842c187090a421c1245ec8b90e2222ee30f870091731bec04688b5011e22e407b86e508da22ea45cc8b50df611b4047808d04ea176437688bb0dca03c415480a111721ba245dc5d911321bb245cc5d50bae1c5438282db0306096a45bc5d50e2122d624780b90df622ce2038426916302f421348af812602442cd857b0b8d22b620384189157101c20d48a9834e1462453c3b108c522961d8846a91470ec423448a18b22141a44fc24504c10ce619c84f0913b10443ff489b8ada17c2439c2f304c120fe205840d0ff51bd6270856f067a13c231cc2450ba5189633486248c4718e40364621817a10a2073c0ad107d015638688730baa17742ed87110dda1c1431080550e12188c38c86f501ce1ba237ac52109c2024c048806f00a6060c40b856b0b8e17e42c785090316064437882af0dea0c2c161860504e6027422e8118855f0a2c11f82cd04a9039e43985d50e22176c382870d09c2024c04880e70b1e171c2e4856b0aa2226a073c89d0c461c6443985dd0baa1c442ed87050c42015438485210e1a1384048808d0a12141c0c58349113e05d40e581c901ce228c45082ae914702440c5808d0e1a21cc2ed87050c42015438485d50e2214841a4889f02ea072c21d86fb06a60abe2a886f881cf039c13482ae913f1384049808d09ea206419786f90aa20e3244ec6230e3221cc2ea87110bb61c1431080550e12148438684e101260244046889d0a12141c0c5889f0396172c0ba856b102d227e2a886f91142181244ec58f0c05188e43985d50c2a1c4202ac0550a3e17543888623103f185438c46238126024440f40558bb61c142ee86ed0baa1c44145870d0122023444e81750306188c37480550a7e072a02ac07100aa062c0cd81a103e21bc412f82f105e60b0437a489d89c2024c04884f30ad62272310c8730bba1bb438685db0e0a138404980910bea188444ec89d0b95188e11e86f10ba20244046817503060944374841d0342072c19d85450df1188643985f50c42024c048807300e216dc2e3462190e6175438885dd0dda176c382828b0596015402982e90bea227c38686a30ce2020c311830b0de208f431046238c461c2443985d50e22177437685db0e0a0a2c16585f5113e1c34270809301221814301858f0a12141c2e5818b11421be42a886e90306064412d86f1015a09ac13980e70dc9228619d83530df612cc25486fd0e02102423784188c4721cc2ee86ed00aa014c1748623047a1bc4185883c8c4721cc2ea87110bba1bb42ed870505160b2c02a805305d217dc38684e100e6015c12a881503061bf4374883d0576119c23485ff094612cc1d8845106561514289462189c2174c12b8255081a102c20a80af02fa061400084f10c4215bc31186378c6e014244fc0930122147c2e5489d8a3e14f429f86f90dd2060c40c489b912e1be244cc407111d225e29688848fff188c3ff48958c1a1c62449c70911230d4c212487390e62234388488f815a106a446c61b0e29222e30d8710911302b412b48878ada2212439c0910baa17942eb8872910b0cec27841d983ae076422c845701fa04041cd83970ff50bb619483c106890bae176805f05d5220e2d281a50a2921861b5886091030f4403284870b1921fe1e6834090fb1efc21f87a490f721ec3c9843f0f1d21ee22184490f4521e61e6834490ef16942e44875811e024c37d8701087e136a439c05500ae024c2c685ca90e321c43cb85310e8521c629185250e752006241880087bf0fac1ef85c88c1316a4304486f8896136a436c3610a2521ae20184dc90d314f428a486788060e42432c5cb044a1702431c4a706be10e2430c5a30a25217e29f85148d271a4c2b6868a90bb166c300464586a6141a317c06d0c5e191242dc115059116162c280648fef16243fb485989be174a42bc4df0a0d21560d0851490a712ec428c5b30c01213e1b18512909b08b4040484b887a10d2424c49f0869192e333864a908f10fc21a484589521812421c2df05852106256880e907f101c20e483d8b42180a41dc1a104dd20e616682b4906f0a841374835875a11aa419c5a10c0120c614c826e905f12cc21d435186a2141a416c53d0b42146a415c5d1083920a61ab842507ba141a413c3490849209627385d29047007c00d88218812107240fc5a10b91207614e826e8cab198432a481b847a09e412c4819867613d240bc4df09e5205620485d290270fbc11880808abf13842af481187d6118a407c5a70c0120360c981950fe31fc4000480b822a119a404c0bd04c1201e19d8418900b064412f48038b36180a3fcc001030a1fe2400c48100c919062b1856904220f1403246398c82189e02886270c711ffe31080008ffb0eb42b347fb80021fe602886210cce18da3fbc58b00c91fd625b84628fe70d8c21947f180da189433486408fdf190403647ed865215823f5c0cb086d1fa6141828b0e99) (ReplayFast.packedGroup 6 0x7ba4aac4070f5d254e1798778916712544594951867610724a7c085011206da4a6c5db0f9d252e2fc8467128f0b2c4a34949881a029c20d494781f60ada4a2c4e10f51250e19d841e83c7078c2b142d3847e0b4c4a0c0af04ad24fe0068009006d06d601d81b4927b00ec1be493b87d22292058c65b0161248e23889229273176c3e9441584b2173420a84f4926f17543dc49358812223a499c40b081a1ffa32fc40908de201a2bbc57700a2197a498c5330f29055e0ab80dc925f032c21a492d8b061702495c0cb04d924a60ec82b4859f14d4289403d83020b3c11981d70079249e08087fa8dfb14ec289400188b2000422b46598dfa0034004800b0cad0f6e11f85d283ff07642ad4001884a109c00081370ba6040c12086290c9900f62b881fe8003137c272803107b600f40008658924b17543d64923867a1062490c2cd0d81247e1f183ed07211dce3b9856d0edd24763e9852f0e95246e115822f02e506960d2851c923318fc2b049178a7a144a48ac039006a10da489c3ed06e5239e47389118fc215b43e948eb8292045a473c7e10db21f4a370c6670ada13c236ec6a90cd21b6627084f08dab053406a408d829a035a023c08d008d1b46067826c8d9b08042b146c980c2045a362c039006e1472211c5d30a16108c13146c1847e0a1c46346bd8302205a00ac68300291ad633e86b48d3b1a7436446b98d121b12358c6990d791ab635086b88d531a5435846a58d021ab2343c67b0d5119be33b86a48cd71a4433546698d1a19a2332c6790cc9198633f86608caf1a1c32b40818cea0202329c6730ca500ce0108032805319b4014463d802e18f2023c021008d010e0108042808b00840224019810a006201fc085007d00660158018807f00ac01f40818cde0202006c00d0101002e00580808013002404040158d82005235ac6b500291b2636e80148d8b1b2400a46bd8db2005235cc6e100291ac636a80148d5b1af400a46a98d620052352c6a9002919ae36880148cd31b3400a46658d5a0052330c6b90029195e36280148ca71a9400a407780ee005203ac075002900e601c8014806f00dc00a403380660052014c029002918f6335801480f301e400a4035806a0052028c65700a1000632b80008c57198431546298cca18a231ac6650c6918ee334865280a318f4028462d8c760142000c62d000118ae31580008c5318a400048e589c22052471c52311c52036017880c87c300e41f04489801a122245ac4df11cd154e154855287f300e447543598a4a22d2061c02d018505660438158807b00c41ac4019803200f21fbc08b07f102c604583f6807f006401f401b803602c243fc09311c921e6013887e9027009c43c437380720dca1b6c03906d90dc601c837086df00e41b74343804e0d0a023c033008d10160498404816f008c05b423b812208ea0b0c08f02c105960478164808700cc0214045806601121a0c0391025034e01a80d281ab00d406a41ab806e06aa06bc03501ad06260138340804b00940c44163811e058a0d6c03703590d160138344868f009c1a348a587822292176c02705d9243e21f8432921b04cc246890b80c60bba484c35311f9241e2e183e50b9524160208390920709ec404490182920b0a31fc57d0afe0192036c63f00d923fe251860491fb1264312c40f08490f2e2e183cb0b9108663128000842f086410b825e91f707ac16045538aa6113c2f548f982e20b0247bc041072523d62a984430bd523ce0f682c091e3048c1614641880617222c3c2c90582049432045858b0e1612477c1a104d523b60d38272885702f421543e186da0f841f785c491d70c244094487890a121c03248e980c2018c17448e78a42142a472c3cb0809238e26f888491c309fc46fc24505e6097a426c0371099236e2d4830d0c05233611b85a90b91232e204880691830c4c30248bf847e08f43b248bd862612f430248af8db20202333c4df09c21f5231fc6670c7d229619483b0911b08fc12a4057861609ca029c0550996014c02b846d0baa12342ec86ed0126023c26d844d11321b9243ac5990a251a8e2d5860080ab015438885d50d45206e0c1881a8d47015438884cb0d46131c43a408389be149446640558df6020c02a87190c1a1c521c6c38d1195020e04186fb00aa1c6423e86130e010156265888d115e22fc41986010e12163c38685070692015421946a380a6015c246467180220274452448980220da4069843a8107132c049808f00a6015c04184db0911190e0c1825881071bf4029805708da236c04186fb087a122c37c840911790e362cc80548107020c388805700a6175424540838dfa236c265805300ae11b44608499092e126c38c808309150c7e27084f281071804041844b11b21be2052c64300d9020e2c785e3081e10843518093011a020c33886e508a622fc2d0870d0e1222ac20c88150a0e1424052832f063e0d240b58001071a18a42a886650dd2190c0c7806c91bb0d4c21448d98b1e168438687090a4e1912460c8c1103d22f620c833b1179230646d86fd081e132c23688dd1156230422588d90df1237602980570915236e02980570911236630085a11125235e2078491116122fe0498091117d235600881151149234e18586028e1b16842cd870909ce1c32468c23d04a9233e1788602916b060c40b44cb80ae)) (q (ReplayFast.packedGroup 6 0x180a32bc14501a916ee2dd84d88ca314fc42a44e38a62138a16bc2d7030a096a327c353081e12442124643896a10d231ac36f087504ee07f82f7027518ce2928353067625ca313c40313410d3601d834c85bb034413940a985ba02a412d451b822e119a27cc47308310de6207837889c7060c32185cf10310cce19984e309e90206040801686f31264213434d869a0de2276c683135d056600b830b0c0609ac302822f02b113ae20388dc881b11dc45643d7875616742b043b5880e174a1bec40708510dde05680588697001c00280030bae0ba4358408186220c4c04042fd845a06b20b5c16b02ce095210bc249081a174a0bfc5dd0d3905de23684d482b312b44da4017802e19ec0038005000617742ec869d0c361ac202cc40908e6106a011c19f0a35005e00b86890006001c00280590045016e11e827710e5016600b86890c3e0562011c61d0d39005e02c8677000e00140018017002a016c35084a9004626c430040238882008c010815d019203c202dc003000a001c02d86110d39016e02d86a10c2a05662ea869880bb08c418c405b80b219dc0018007000a005c00a844109521804302823100b6017407080c913b6136a02ec4410cea008c01080f1087205741a0405b80b219dc4dc89b0802f005c2ea8007000a000c34e82db002e001c002800300b219dc210844d00b60aa4332867d047a09dc2eb88c70d19005e33e8421098e016433b823d04ee001c00280030d6201742258681076a1a841a5825302f6005c17d821702fe056432786510c6a05da0bfc007000a000c18e82cd0cae19820bdc23d04ee0bf40608260802f19f413b823d000e001400186b10842016433b805d08960ed4350834b04a61a0420386730cda05ec31987ef069e109421483d7017e0ddc1bd833b066e0cc400c868d002e095416d85db0d39005e339866d002e05fc4ae417b8cfa09dc11e8007000a000c358842100b219dc02e844b076a1a841a582530d02101c339866d002e05dc318863500da0d3c212842907ae02fc1bb8337066218b410c82d702f60952129c2d9128105de2038673000e001400b800302ee0b6c16b869d0c4e0cdc20e80a704a613ac4e5434b8d02001c28f85270d221684289836d095a18020bbc25704aa029c339866d002e0d2c10c817702f600641be434b8ce6005c198834b115a0ddc1bc83b7139a00621dac007000a000c30a86b086fb189c1da896480bb001c00280030d62017434682e98bb6186c34e405d849e016433b842100b60ab4003800500061ac41be867d047a09dc02e825504b20b5c16c80a709d60ba419d868089d719cc3368017115a13e44b584f486fb001c00280030a5a0ba4352405d8cfa08f4203805d0ba50ba601380210aa226ea02ec17d030a06bc20380590ce619b40138021000e001400b800309da137c27184eb083a1a4405780a704321ffc319863700320ed41be86a50a8a26ea02dc0230042000c07a80f9027e035a02cc67d047a001c002800313aa1ac44ec8689114e11b4127805b00b2001c00280030c2a186c350869d00ba0ba432bc84111b6020418789c680bb001c002800300ba17e432b85db0af61a344728694914f001c0028003128624d432b405d894611f4003805d0bf218042bd85a7114d250e4ec868900060014003867d04ee08f44eb869d08fa02b406c80591112106c16684070cc2005424f8467022605844a186a5087a260a4a1c9431395276e1f2808093b3001c002800313aa187c35849d785b622224eac003000a001c2ea869d05b619f44e9c23d04ee22224e8c0ad0c85206e056881a939f169411385148dbb15b436e49cd82fe189a04ac0950205272e2ed868c930b175434e4683800e0014001843f089a1124341866f130a1a024d7c9af0bd5272627085d2938f12bc30249c5859617e24c6c0ad13190ed61da83b71159270e0c282d704a927060f58562937f0bfc12f49bd8b4614524ddc403072526e6011802102ba052c07749b78b52169c4dac4af010126c62d489b09367144c28c85a5035526be2a389af0d1926c62d38080935f001c00280030a9e231c33249ad867a0cd43fd49ab880e22c24d4c0c701dd0c7e0c2831e934f018402f858c934b14ac28549a386a618824d0c54d07250d5e1aa83570fe10b9e17282e700c9267e2bc85c0933b02b420e499b864e0dca4ccc2c3040a0b224cbc4f30b9e09524cac14302c1264e380800b00121ae24c8c46708d604cc1e180648ff305f43fc498f89ca09042e9498d85aa095a069c14501a50876130821d04c5028e051824304ad262e005800d006926262cc85148117103c2e94085811602141be86f683ef0c9c0c441dd881211620b4c16903ee077206dc0ad01b5261e1448888930b101c4a8c0ad12a10156047809300aa1362265c985011e024c26584dc930b023c04984da930711f424f84d693030d4c1bb497f86961044212497d81ea03dc094816292f7101c212497988861fca4bbc3e7076125c64b8846292eb1f7427087ce92e700ec1bc4971829211a24b7c1a90a3925b60d1826a92d7139427183bd0ff525a600c837a92cf074c2b145758aea1af24b2c33706f91bb63768009001a002c3434099826e02640824963801619924b0c00b0d61257e2c887d692bb05dc3fd495b8bae1f4a06fc447125d02ae05580de92b314f4427495782e2) (q (ReplayFast.packedGroup 6 0x1e0c0c18738922b11ac2318127022d240e02f848c91cb027408b48c580a6181444a86008cef014c0048676914f11dc23987b091270bb42358463024e0f34246467b833a09aa0b2c16302ca04a402080f48b0f014c0f585868bcf04bc17741ad8baa229c3e387d90bae1f4426f87130db617643b0867b0c0618141f885a9091e224c36a87ad029a050c25c8149080e1eec23788c30f3a23140d6888f115622b44a48731014202bc010844f04aa09d407941ad8baa1b540a4814d0bb21d8411e823f0eee1e2c2f3826d05420b240b881ac918b101c16582c307b61e2a33dc5d50f8e175c3e885d90ec2178c47287190cf6237411e84df059a1e2c18686d50b4e180425d83b50f5919ee2ec85d50ec2178c2eb87d10f8e239438c823d118a1f7c48a86010462169c36a814b04ee19ec3d68435088e240a48bc4df0769245626f814f122a1b5425d87ad0cf7101c33d4915891e08f417887130db61a6c46d878b076a1eb425987bb08de102449448c58bc6175c2ea87d10f8e239438c85d90ec221742cd814f118a1b5446d8914918b123c2ec85d50ec2175c3e888d907d21eb42b0856b1186231248ac85d029e166c11e8277062a01fc11485630ad60d643a4854f119a21fc2a9890391121cc2472c2f10baa1c4c36d869b0bb21d84189831106161b543c585a7059a228411f86010f5a123c25b83e9080e1eec2378929056a1f7c0e9856891a30c4446848dd861e0b343c548d9897616be2d78600912717543028893097a1b52468c5b10c0523163ce89ab0e62154c1ac8748917712ec1afc35f086522de11e8808914f17543ec88a7116e180411888bb0b4e1b5245dc8b70c02163c17885d5113e1eb42ec87610bae1f442f1831302820c3c38c88bf04ee22ec40487309177137c22684db08061e741a985230a0d22de2ea889f0f5a101c2eb87d109be17643b084ad029e1b54188830d117e174a453c5d50c06181425684af0b521b56029800b001a002434e45e780a6123c2ea87ad080e1f642eb826b04e60a842f485e70546010c36a889100221e741b9838f871e0e441e38344913f227c42248a18976203a44fc053087e12a421a8601086622560a58340912712ec302488b845e19d2440c0d1086919d6029867490e715b42cd87a88dc30a344e8431f8aae1b8210bc571063d00062078000803b173c10b4017803a005a010c01d00410d5e018835690db08fc4c648698512275a35ec5250d79215627388a08aeb14942ba46878b4a1a1a426c5ab0a39089e1138956811f0f9c04740d3813a034a335c05300160024006866a903f21b43fc480186c2245a32bc09d0cad1fe60298009001a002c31347f7829a09ca38cc7770baa1dd238ac74703421f5a388c053109919d600586748e1b09141314701848a209227dc2db012309dc468405380a61c0427d80908e130c2c13547058022045a37cc2ff0cf11ba629a851489f7175427d46e583da158a27dc4fb0e211a86179889e8d2b118416144e5847a098a0b3c4e502ce13ca27dc0531175132e2d08868871b08f448140d581aa0bf21b7c9a113360e42049c4df0a11024630e8714811f0cac1b740538d421c5402986110e3101be141826480ab18c44b4405380de015402984cb08961be41c6808f0e1214d4382833b1159023e1c680530996112c37c8695012101be35087150126023c236806f09b1024604880930b8e15ac47184fb0e091a5602984cb08961be402a8353071a147c2c7870d0a0d0e3602a805309961134388844b0df2024c04888d90b91014e35087151116132c34a84070126023c029844909b21be424786e5071a224a372c6950dca11242a3854f0a761be438286e90c661c2237dc17105911bc6140823d0de1127605d849d084d1a5637d87f70d2a1c423fbc6a10e2a015444a46f185fe2022362c3ad08c51a8645b881f118a132a0dfc52d103101ce13981bf04d901c62b684f280df01c4037807308ee11cc38084a30cb11a6608a84688d2b10fc26540558df612a402a409b81f203dc04d80d68d230e444cd839285fb09bc17e826c8d1b0f4409980648d13092c2e946878a7e1a0e0cf8514867315cc19c46818de2002c004800d0d6919fe30d86150fcd085e10b82470c5119f6372800b001a0024337467b847a216233cc23d04ee097a001c00313210b9e00182e68cef000c4c54675800624fa03bc00300ed1996001891880eb000c03a4035800600d203cc00300f100de00180368c7f000c48a4039800600e2313c0030d8916160018584890f000c24345878006161a276c0030c7d0d2e00188808303000c3fb415980062002032c00300c90206092811680430cf419a87f8802f06040bc87fa800f000c01b8035047a08fc35a80570cc100160be824104b1000e00380050006005c358861f0d1218543508841010218144db8602802f1754003800500061a7430d861d0d321a240108449002d008601080178d02001c0028003002e1a7430d869902b20a84332829d0d0e0a8c337827506961a34013c0ad09c500860018005000e1a7430e86890c361a6401380210c4d05660018005000e1a7430e86890c361a642ec868702b20a2414386770cf2113433a4159800a000c003869d0c361a642ec86870c3a1a2430886a102b219fc11f82db069613b43464675802e0a842a785ea8ce716b44e0466d8b56) (ReplayFast.packedGroup 6 0x128424785d91476183c5254a6b8dba0bb452b832f0a3e1fd44738a0100121b54306896094d3183435847f585da118a36ec2ed14ae0cbc28f87f5001a002436a86a90dba19a2533c28b04ee1dd2532c2ed14ae298418b82ed14ae1fd4364c469001a0024364834494c708fc1da460f8c1e1e4c3e088c30f45239e25088e68e0b17e42ee88e9024a1c141a24a61844608c452085c694bf1e7c3ed8a4d91861eba520c383078e0d1a1bfc37f064e0d0a27fc7d30ec61d2c3ed891106b11196216836c831310142e341559482004c0c4815509fe297c0058113029e119445283a51499297e11681e783ce05ca52ec30d061e002a0aaca4100260d1417683c708c6053c005822302a9296e15d85f894ab0aec234415582aa171a0c4c1890a92295252cc2310452158a52ac013068a0bb40308a548313004c0c480610782295652a8a57829e051c2324a55801e045c2344a4f86260c4400546138c261f9452787e694a703d407b8129016d1426273850894a3101c3be4a4f8c321f22526c5490311239e30988e694971f843f3831f0fa5292651b8a3e948f1f343d287cb0f2a21561a98854947f13d418f875d03061d12309c613147e1f8a309c60d0c261f1a33fca230cfd239e47387e692bf257c3ee4a458f9a16443e54a438a9a151c1a14a4189fa004c1a282ed0686018c1e3855100fe118c51ec3f1147928fe30787c4947b08ec2e34a3b8fa21f643a480830ec128e63f387ad092a1f1a51bc6670f9a139c3e5440d8f5e10343e44a358f5612543e24a3389c213d2518c4fd068928be406825e945b01941d2866494571f6423987b48367060c14381b2831f063c2ca8508945312ac2538a0180162802513c5dd0ec528962ce859f0ced288e30d86110fc92886456841908121e82437c40310dd287e12685d2943b10cc21a836b019219da493c5390a2903f607e89268a2f0d8c28b4a1b845a06aa50cc4a91065285e06282b0942b0c4c257860a840b05241648901040a07c2509c833097612f42d0860306221fe2508c0cb088210e4422860106260d02507c5a90c0528360ce827294170c44189800c86c316cc1b04a09886209ca063c0c704e1217e2d0885e940f0da401c4a0591161462501c2230b8d2806004800d0d5905561f8814f0462002a055c155015527fe33b826e93fb17242e0820b047527ee14c88ee93f30da41b58009007127de095816093eb0034004800b002927ce30f87a293e3186c3ec49ef853219ea28bc5450a2d27b611d83e093d7011c22880f493d3236c30185a70ced116e239845a93cf119c231810d074a01924f2c2a30542010a4cac4dd132a13520f4c1e90015278e2da860293c314dc40f49df85c60b84032468d8f8a11bc3dc405380a61a32001c05300050b9e02982e68ccb014c332400b80a6002a004c05300110036029800c8b0b014c2c243f980a60fe2243c053090d13b602984ec8697014c1a5418180a606020acc05302b1010e0298042808b014c022434180a60d02032c05300c927764ed87d10baa1f3a4edc5db0bae1f8a4ecc6410ebe177c3e741fd8a42061440b81fd04a90d861b0851693af014c33a8009001a002c01c851689971684265851306c21c4245cc29f117101c6270807093ab0a7c495496180a600344b048af80a612dc25c88ae93a3180c4458272939b014c03281590742118a4b1c053001a258a44ac05304de146444a851493970fac235882f08c6271e09388e49203053c48049c180a6002c004800d0cc126ee30a87dc8cff19fc3f149b18c2a1e224d2c1911349260e1f3832b075d0ea600983a903e123960a288e48dfb04341634139829e051c233409588b6115c09c80948be719043af85f30c361d822f9c9b10ec6176c3ac85f30dfa260c30082310b36168440786670dda051c187831308ce1d3c3a687551373091440a49838c821d7c4d887630dfa26e43a68983029e123c2ed87590c3e1d5c42084a90dda1c443a988db0e9e09142e984df09c210943ad875d069221324dcc14f06221bb430f84ad0ead1bf6320875f0dfa26de30f8756928315442e545f380a617cc2ed875913621d8c320875f0c3e1d5c420847d090e1d5420486fd136e180441985a90b3625024dbc4af099a17fc37689b5846a171a37ec9b10ec6181437e86029363190430a875e8127062c04949af880e18e2066c0cd00e9266e0a5809e932315ac1fa85c086df0dbc4c6c053038a010a2f2c5e509a9262e100823a9307101c204875309661d524b9c53b128519062ec89730c821d5c2ea861d0ec125ce2ec87630baa18443b0496b83521452320c5d9113e19043a94943829e1454289875187da1c4237ec3f1095e16a437646418bb217543b089430dfa1d444b5864107e21bb430885a90ec519062ec85d50ec218443b184ad0c061bb4111854d0c811bf64a1848f0bb2101c2ea87610bae1d644b988c30eb6209c37e49738676123c203897311221d6a4b9c3f10b4a1bb4252875508e622b24b5c4af12d5250e2ec85d50ec2250c4b5c6110ec525a61d58965875a0db22f7c33b080e137c29184f10bde10624aec35310ad0e464d08391064e204a4abc3530a46215a1c5c54d0715250e2038605128618021c5c4490715250e11885d90bae1d6442e85a10b4e250633386ed061e0c4c3a786390e9924fe3a782450e9924d61e183b09233)))) (q (q (ReplayFast.packedGroup 6 0x28fe086846a947b04342334a3188fa100c26c85f909aa04ac2258467022605824dac5dd0ebd26ae18483070d31258e004896292c30ef4278493b806200bc2854573867a15cc2784903889623ee09e812302c123ce201843d09a923ae2528466818b031401a438188760e0421a48a585aa08fc15a4893947a1f923f6c4b7101d1d6e2ed867e8e0b119c231810d0742019236ec11510162664161846b0c1204cc1e1848c8d73266400182c2871313641c484d68d3300244b046958c12279a31aca5911f5182623d8a7a8b0f296424444fd811e10ea244c59f0b0d0e9e00686770c690e161d3800c86cb018c4814329841a0bba109c46b022a07840ef803906ca0356006811308d50206219844109110056194808101aa181400a8213070711f43094213802a0f3410984fd002a0f341a28011068e0e1452082ed0102224c235847f0d2a035400a83cd09fa0d14040867f05da11ac08983830c12003234ac117027a136a30cc2f912a5142639e87a70f521da40c885088a1b18443f044058a1214341a987988707169c303408181020ca600a83cd0427151c10941558ef61cec3cb88e10ecd020600a815508fa184c00a815508fa056404084b709720e0c00685a9136902065398015802a02041948462867f1d243e886e10e61020600a8329067e02042a6854700220d1c03088eb08d10cfe04085d5002a0ca44b88405067e182e53787e70c3a1f22202c4b711b6003219fc0810baa005419484a5094200343f6849f010214ec2a7854d0a8e0cbc28f848f0bb228dc51d833f0ba228fc3ca87a511221f2a19fca37147e0ed43d24081802a0ca423180150652004419f815508d225c404085f886870bcc3c1433f802a0c9c19480d508d225c4086815509fa29042fc82e100ca0cfc30584050a7e0d0a202c4050c2718343f286170f89183630a861f0f911016247849f080a185452f460b896e283c00644058dba1f5a0aac1550cfd0f0616d88c686870d0c2d285c7044214721a1c00d047602da15fc1df058102de1f183f10b8d005652180d5057e005405b84fd05da0d0a05bc8f30bf20f0440586b10d3a183405b86ac878323cc34a869912e21ac434e80770c32184c25186b8868711a415e8566816f166c3054015857e1d6c27e8015078224ec4b880b70bf20b841a18a410aa2009420281e6816f02dc33f466f880e20920e1c19904d6070c0b940b7857e2294089801501aa02dc25b8a0f001502de06a8704802b0afc525893b0d321ac400a86150d59005615f84fd01aa292c49d86990eb611a40868079006600d44b8848f0966128c00a89d1068602dc35a89ab02c60e1433743c188c60f045184a7787da0fc428e4387870e1d22337c0f10cdd246e0f682c88eb729cc3ad838509fa0d0a3adc4fd068615343ad41e78016079c48d82210b8d299600581a303cd1d6e2ee8a850bba13f4520875b0cfd28f617f877483cf079c005475b894613523a1c7cb0e8624843ad42bf857e28f42a68342947b151c15f48e18322238251ac2d105b61d3a36ec6dd0f35285e11f882492a7254c3c64945946a1f920f4c1e902e524fe1458762857f13f415f48a588ce11a425b88a491cf1f04322879291631e9c458872a917f1d9c44887708feb09143ba41a58ff2069431347ed8ac208ac2b347058c16118c1f588a48d930bfc3b241e3821204440f180648bff09cc1358a170069078e0f18074896322fc49f42bf857e204c3fa82ed08d2052438242bf857e19fa202c07f14790fce18f87a8870f060c3b042bf81aa204c3028a0f05da12e425b86c882ab128c54240d581aa151c06a8155079a084e2a6834681ab13f453f83290bfe0554109815901aa03e60f2856681ab084c2ff8155090611f41e683470aa214f41c38385148229fc19383290962251450184050632004c008830902c6177405b80f905620352109c155079a0d1c29e85ff14fe0ca41938a41128a0e14236832f0a3e1fb4449846b08fe044c15f82bb00ca1ff451b8433042605d453b84f50f9d084e1098a030b7a0fcc00647ed8bfe29fc194832714822514197814f11ce29643f6859d0019239e0a7851f11ce280c0064945861a0c3c00684b70b4e0fca258c14f14c910e64a287a4880b101418c814b029e10e2202c309086612c40058404950312cc54083410c012a1654187c70c3e1f8a541c61b0c3a1f12540c4b3086529fe0aa8a7394e6204a53ec14b0ced2016142880494f711fc0324a79880e1eb253bca750c1a22b43d74a75915a1eb22ffc4fd0bfd29ce2a4887894e3052c0a3809f00e929be30886170f8d29b628e8a3694cb01f40a388a508d517fe0aa82ed1482204c0088a6508d617fc0a783171407088c11885c68bff053c2ff84b714060032532c127028e045a0aac4fd14ca05541768567057e11a2532c4fd14c929ae2b181d30569055627e81549497202c525846294d310ec219844701a529863d687d911861e72309c61309422804006800914d21b52134c7890ebe08fc15b40f981e209a407c4a5780fe0c5252ac5910bf9292e452832900f1246648c874e8c7f1d84307c7ad071a1cc2202c4b1001a002431f436d864e0db21e3c7df0b221f621c1c383078e10120aaca6505da183c0aa46dd91861eaa307ca550bf105560aa8a6114d61b741768a57065e147c2a6854f0a760d0c00684630962) (ReplayFast.packedGroup 6 0xc7e48b84b1048a0a943b3831f0e6d0a36319800306861e0c2f584490ef60cec21f877d089a1b8438f4027851a009a1a1c633000617ac226843f08921b041a187cb0e561e9c3cb833b0dc3039c32043438bd6113426386e110fa1dbc39480bd048a0d0c14082608dc317ac226843f08921b8437ec61112aa1e7c3d7873313461de2370c5eb089a10fc22488ff0c0216a4320831505a2051c356846708da17c444c88728d83000c2f5844d087e1124320851b0dc21b0430887da8dc318443e946c18cb60a24356c7210bde1c8a32dc23f0cb5146e47f885d0c021fb418883130a3513f617984fc8cb70b4444486110e6513f6122828110110e9e22183a7028e052c27e846a8c67182c30085a910ba1fb43028641035a146c0a3846708da187416d87bf11361f0a28dc009001a24544dd80610786146a2f7c4df0676148c4ae898109e2163c4c845bf8a4a01c22c8c23f10d1142628487d28a8f1e8c44c872682ab14ac3a04003800617540aa45098f3e25544034477801219a219fc7af11321cca10fc33b0f3d070e004821e82ab05540e180030a8e153c142c7430f090556001854702aa217414287d309be1e342a6833f073a25542ec83db0ec50cfe001854702aa217414287d30a9a1e7c19d87e70f1a153c3a587c908ee070c3b1823f05aa1b8446388ad0e6609e43d780df0ef10a1600185470c221f4426f80030a8e15343c5854f03861d84284823f080e0cfc3d68447050914261ed8760870b1cf43608752863f18cc470871c850b0e1421a41c38bb2000a0aac1c302aa182a0e1c0030a8e153428f81c30006151c0aa854d0a3e0e7414287ad0fce1e743e88353078e215a142c2850c221e7a142c285063e17bc3d44461867629221fbc65b07ed108e15e85d2873b10fc42483858866023c4e342bd847e1902142ca470fa506263cc85910f3d056652287d282ab000c30085a90b1e1fb40c486050a8e153428f81550626293c505866b13ea002423041558a8e163c51b854f0a9a147c0ac8155038728dc3ea85bf0fb105662c7850882ab19140aa400382b221740014159800605642a48385050a05642a48a370006070c0c482bd13e6177421143898c3e1e020acc28502b2176c2aa41598aa2000c2a58159070b1f3c356860482b3000c14281c302b20af637e880f0c0a187c1898a0b132505660018285038606244f98003050a070c2a58a370a3e0e141ce81590b1e187c47342858712147c0018189057a205c380878b0f5a1f643ef8777050a1d2215ec61b0579205e2a58a370006062438082bd12951c0630d83888b7f1f2c443879687131f7400181890f561f5c2738789080e16fc2d38817071116fe2df87010ee9271e23189c708d500860578020939702fc13049bb87d60ec24b0c07d14ad0ee61dc896087df0fbc1f5832d00f119c61f789ca813b0274338846b0786119a4d7c141029603da4a5c78b0f5a26bc3bb45bf8b7e180a32ec65d0fad205e37e860506261a6237ec3110c090a1627382848d7b0f0c235445d88ba2662358c57b14b11ab600185bf0eea06243eb84df0f56101c31c878887af13b41eb465d91c21dd22dfc31306221fb434c442389620ed2142c2850322091421145b9861627a44e8421f8016003433441898966062410f44818ae21af223cc01107610e063ce833b14e9070e23e83848313070c1c087ed0c0a16a453e415982b2162c0c444618d4a2574334439d80fa01fc2d383150c0d0e163f686010c0a16e42d485f90bba23a42318139070a0ec210fc4b303861fb430285a9043e0e9a15ec7ed05790e0e2d482df8622180a15ec6010c0a16a418986d4843f12cc0a5814708d60e0427e418982b2120411c818883cf230c3ec41c389661802010c0a70041065e26f8817004213c209ec11500f10146028865d08f1000e0cb81c30aa21e7c00187db0c26123c09e41c38eb6065c001867f0c261d2c3e987db0942129450085dd0ec611f41ac89210ad61e3410f85f8827b127c52640159266287c3ff40038eb6065c3e987db09be19fc23080030f1a0e0c30985dd0ec608fc2338463024a239409e808f087625542e9400388c20b2c33f81970eb60b844ef82e305be05644e685890ec6202c00a86ad0c261004518800307a6155415e82bb02260e740e181e70ef205d404844618cfe290c309432586aa0c920cbc6150fae19fc37e8197091e0b2c30985dd094212943af8699043e1e2417c823f08c229544dd44618af6167c535421f88fa277c2fa8401002a280c1e98461059208ac10f85c6832f1bf433f86150eb6184c23e81970f120be435885bf14820602358c5dd0ebe1e2411f847d1295065e3e7847d0fae137c28f82e113be0b8c40585f5139a000c2318a310d620af4089839d0aaa1e6c0058197150e05ca37ec67f0eb618543e787d709be1bf2521c47d0bf216fc52181808dfb184c23e85dd0bf21d7c2df81811486127c25084a50f561a6420386fd07b61e2237ec6fd021a2a4611482c2948711f45214a8f88da17c2546c3b50f552a2e1ca855895131e241c4c6390ee904f6201838909aa04f42258160950f05d440c4a7f801a264a20ac4150ba5021619d808494f7277c2fc4a738efa08fc3a94a4b8f0208fc3ab483f84a2107218fc33b063d107e20f8419015e20fa521c4d90246119a520c12b09b1266e36e899b0011)) (q (ReplayFast.packedGroup 6 0x17a426d84d704e6100422f81a3068e0cb401b418986e6175407c839d0b020eac18382a312da0bf413580b90316175c0aa85d50bb2178c1ef818902aa11843d284eb0f950f7e51b89dd0fb20e1c47343ab8daa18445004373873a16042eb854f0cf60c7c1a1827f07fe0dcc08a88fb0cae136441b847b0c1206641a3823907de17221b9c46708d6182411c83de85db1ae432b826c84ff19dc47540f98bae17642ea839d07562734244869503ca15fc07c87fd0b0e0bb41b9838b13a20c7c48b861104fd0c7e2a7831e93a30eac378875b05e2266e17f84058c221012244c5d70bb20e742448581001a19dc33a8373068a23ac137838b0546266a33dc2a10cf52736031847b13cd08ae51284ed0ac907162a68553038a1bc42e485cb045626464d382110581017602e8991063121c62a68553038a1bc42cf85c88c7f139c2ad44058f5e1de43b1838d0e650bfe3f3877705fe18fa0aac8710f2a05543e541898f2e1e3c0c4840493770bfc3b9427f8fa61de43b1874b05b609fc11e88c69303260422684d4933719f44b181c30d4a009c37649938476080410482c08e0b1824382432984220afa0e5c07b00fe08ac44582c90582072c08683289323088c2e4498189b223ec23346f193ea2804340867d0de21bb2475c2a1106e1c44136475b8eb6044c36e891b00e91d6e03d807d0eb51606089830913321824475439d8b021dc425980030baa17644c0839d150218124c0c07d0261257633a89fe92b7060c20a468b845e15a2311c68b0d961c0c3114035807200d421d48af81960a8c457892a929b2a441634489860e12224a4c5cb0b82089411d49358e621d843e88749004e1e7248bc7d10f3a0cec51d49138ada1d72482ca6908d5239e3e8879d0a462062458c433086a023c45848c58f021c9c43d8756916711ac49a84668e6b0a8447a467b860e19ea13fc27704fe1cd2458c0d308d50836106802485df10cc04784628423084417748af8e2209ba44ec035006e09ba44dc7ed0da9015e33a867700ae1a0243fc99903e1205e25c830f0c0916062eb858088ef0c3452e830f001a11da3adc3ad01a9179e48089990bce027a1ebc02104a90eae1d58a3f07ad16062ea85810c1514ae11e83b4826301ec089846708d60f0c4868365091a0b1c098852b0eb60ec400981f08eb70eb40f680748b0319042ea85e30a36236c0d687ed0b02123c25c80090cd6003400589f50066001c40b891311861a942a6844f071d160646d8605061e187453f451b8b02146c3af86fd8bba2a122c0c6410a371c6c37e851b09461e243d584070fae0f6c26f875b0f9d146e38d87d70a36139c3ee84df0f9e1bf430988af150a160452c88028a371c6c28d46b18d62283a38dc6fd0e3621fc2ea84a311361f6c30887d89137128c26f895b0bae18443e848898a9e0a1243fc6fd0e36128c43f878d0baa221e308878a90ff175443f486b889221aa43fc6fd0e36128c53187af0c221eb243dc2cd130d21ce4c3873290cb153420188648e371c6c2ea88730fb218743e048738baa137c2eb87d10c3a1efa437c5c910fe170a42bc009001a002c2eb8668902f19f443486d48d4b0024006800b0d491c6e38d87718baa182a2bcc57914b11c6e38d81ac8e8725240cb471b8e361cf630e87808e3708fc38d47398c3a1c9a38dc3b50c3a1e8a37ec0030fae1c6c37e84df12991c7e225815d09ad1c6e00187d70dfa139c3ee885d0cfd1c06225840312091bf6001851b8a361e22370c0af083508160a7820488b7102422d46c18b56180425184ad0c06053c388851d0ff208a42b48a59078a260a130c261018202fc517452b822a266a040c3690101081603d8204869b14ac1a64483890628f20c7c4e7031d132e29e84ca8cb712a4508438b88060e2a30cc2b30c310a3624f828c8c67128c300446587da11922c8c4a914510ea603f83a880a70844029451b847e2a321f9ca370ba50f0605e88b2874f22c43b8433f867e1d8a001c5d50bae000a1cec6010c0a1fb42d483a687231d8c3f3878d0b221cca1c2c41311390c7e2268284854f113415385ea850b0aa42f5428184ee0a0438d40038c660a1421f843500060e7414ec403053a17aa142c2850c66000c18f87ad0fa21f641a185ef0f390dbe2ec8760868711242f5839106dd0c7e14281ac851b10fc21a88c5121d0a16146863300060a1421f8435073a100c14ec39109b61354096813f02c10a16319828d00060a1414e82a105460c7c3c1874f0e721c7c013877b0892146c1b7431f851a0a14151863304ea190428d865a850b18cc1468275050a1e0c5288765063e0a9c154874f09620f0439c431f8efa1e14001871f13461dec224840306de136c47f86010fda05042d489c0850b0a3413a831f0ee21e9c179824510121cac15382a905090c7e146831f0ede0bcc1228343055223843a0434384ea1e944048728863f18cc1468343063e0b441f982a705520e121f9c0030d821e3c1f986110f5d1b06201836f09b623fc30087ed028216a44fa431f89be101c18f82a70d5b12c42e94391880621bc26a80eb07210c7e00186ad063e0dbe20184db09aa04b4304816100fa01ec1b785cb0b9215fc2db46ad91fe18042d48641062a050426b84db08da100c44c86ac868718cc14684c7089211341a1887b0dfa0fce291833b10ba0fca1a1c449089a) (q (ReplayFast.packedGroup 6 0x22ca164c08d094611f4408863282730234251860508fa04e213fc08d094616a430041238b6a1802046c08d04fe000c33685ab0c02048c164427f84fe023442e84b70972117213fca850d62023604684b30c02181411883e10fda00d2046c08d000609fc1d581cb097220ca1d5c9e30b6a0d1e4b98600811b2a14046809b068e000c13f828d03950d1e046809b0fda0e0c22e409b89722302046c5d508be177404688330a36176c30f809a811b177422f808d0a36176c4f984b10795026e3e183ab0ead023625b84b908ba16a44f1822d05e2123c28e84cb10be0d24156809b011a0d1c30f83ee88bf083c23088170fda117c3024461841e12dc25c88db08b9117e186845d8d32187c53f44059066000a08bc00911662454004811707610fbe3d1876d09fa1c9a1f0c14b028e0bf44174035801200d21ebc3d708310f7e270852a84070c4c5058009113907c610181f0879728dc1da43c98342249a1d5c7a30f021efc2038360873b00c4016837d0d7d0e360cd89bc87031e6c19d87ce86e7078c4a543718b36267a1b2c5df0dd908ae376883112c5058e2d087f88253150c1154123800616c425c84b7096608b41148189109a15a42a0896481372944212877c811b011c2598451097212dc04d8163024604a4030812d13d611a423c808c837f1dec48c84e1037d0d8627083da8047151401143478ebe1eac397877514ce22da1a1c1a106c10bf617e846a865b299c3f4875e86530c4450642fd87ce0cac459411780c20e8403a811683c71f7c27087d082131b142318467074a042427681e285df198c2cb4111822222ca176c5b50d050b2625b84b90ff10b163ee87cf0ada1f8a161c52d0a5e1cea155c19f124d0a764e383b111660184472428d8622278a13fc4b710a1072e29d81ca845716b4341422583420a84109c89511dd08462d68568841f00dc40b8037000614ec46d87ed039716844eb41ab861a278a029c883001500de02980030a7617540ef80370026220c00584a50226053c480891b0bb2243410788a2806f000c029853b03be17542ec82110b3221d40d38a2d021a06ac25281cb006e0eb44b8890d120106ae0c481ab13ad08460018053042201ec089814f0389084629d85d903be17540c48211006e00244e7885a842314ec0ef8189001a16944e781310bae26442e141df87da0fc428941cb829a053c2f341c590fe0b220d5c5ad03d615a442d83ad007104c611282210a29014e098800300a614ec2d183ff01be17242e0820b0c12118a09ec7a50ede0e3439440d586d6243a029c131000614ec0e580530026220c00581131165014e09880030a76072c09e80370e0a014c0e280d5065606aa0e2c53b00f6077c0c482c08357014c001853b0262072c09e81710baa176428980f90a32169408981ab0585014e001853b0262072c09e81c5006e1c140b885d50bb2082402985c30b4a003406a811306561ae428c81ab85e20c240d5831f1335072e2cc8695034f07942bf856282e3281c487413d822a072c4054131800614ec0b8813d110604c403e89bd034e0c62107c061121504f6001853b0262168c06f851308d60d9c09e41318baa05c4001853b026206220e8c1e1058d072e35e88d482631764098418981f21c441a0851482e3000c29d817110c206220b8c5d50dba000c29d818900fa01fc2d189bd103e144c1b38079033605c447c82c9021a14ec4c983e10bb208420e1ca39084a1eb20c4c0030a760624441800b02261ae20c4c5d50dba000c29d8189006e07140e1832b01aa11ac2d2810d0a2a123411083d10792171201bc037007214620e2c46308ce044c07c832b0071062636e81890b3213b4313810d1069070e2ea8365000614ec28c85130b4a222c0f881130bb224341624035801a002c01a41a58eb208f43b741a38f3e07143b141898dba1d6c339800d001600e40bbca05034903e628c888b0a25037e1f583e70a25000e1ce80df051a128c47f8003061a0c3c32085d90bae06b43f6885d14ba00340e180090cd603e4354831f0ada0d644b140f9861e0c3417886ed00ae27d41c6867c81bf0e742f1864101be1c6c24f800281bf0e7407c849f087e10d42eb80df0a9a0a7206fc0f9073a127c487843f086a175c2ec85d505de023c23f860908d6084c08980df11620c7c115818881bf0e7407c849f121e023c2358113087e0bbc304821308fe0d2421a85d70c82175406f81610456136c51b83ff02ee05540d186110f3e07163e9874b004e1cca0d1c7d90fce0f1c28340f98bae17642ea839d01f2128425281cb034611242a684030bd61a4402e81c5055603ac435845d0c1107162a6805d10e207120e5c39d01f212840d184490a9a100c2f589e50d21068e07c848f14be17543088a6082ef19ec13f40f98bae17642ea839d01f2068c0bb8189922e184427f417782ee0e742eb81a30baa03e42ec85e30a9e0c7c022818903960bc420241cb863e153c2eb85d90baa1ae4089810d11f6072c37883ff1302136c30485e9047207441078906839708dc0e585c307960ca42c6418993ba1e743d685ef0fb105de1ce85d703460dcc0c483ff02ee0bb423686110a110bb61ff807f08c617941f589fc82ef175c2ec85d50bc624d4176844d02ed0bb61c089dc834715341a141898baa175c1ce858107560c1c36e86b906e2062417688fb0cae) (ReplayFast.packedGroup 6 0x71412d821305421f943b181a10a7e146428a89bd03120fe414d878c855f0bf43de429b84ea0aba109c1a10a7e084a12dc1a10a7e096a0e2c1a10a7e071412dc299112a27ea0e2c7d30ec614fc0d0851906d214540818687002605940e240c7853e031a0e2c7e109c207143c6848307b507161fc8273028a071212cc59d0b3e0022002c2d704b2001412d824305b226b212ac141027e09ca006c07d001909262b18569078a0eba0fcc2c70582051c18c41ef861e0c3400441c9897a002207cc8e310f901e61b48433094e01de21b80f9086501d603a807900ee00220bfc08d081905e62cc857d0b8a0efc2b0417788e628820bac57d080217020b6c67f0fca166429f857b0ac615842e0822b077e183424385f913be089c4c44165834214fc4c4416388e61ee2081c5a50205047626c84d70806114a08bc4990f75040e2d1800881bb0adc15a84570be205b419183b303f203f2011c4bb097a0d8c011800881370a6c49540978b42256202cc31106260d0c0044057808224bc06588b902860592003c4bd0976001a01fc02d005e13943594039801200ce25685ae80530c4c004401d8906174a00dc9610c060fc4302400d80fe0c62005c33b0e4100261c78a01000e058c335400782ee1a6400386151401001e01a865908120034005800902ee1a64019866909be00d432c80070daa174c00d89630aea14a4329863d005211cc02c857308320cd400e817909de025c2f8401d806a1964006800b001200cc33481770d32006c4b1852909be15cc02c85750ca618f401485bf09e6045c2b5859b0ac2158c1ca83af08b6018c08e81ef0c5a007402b4007801a002c00480330cd2137c0bb86990036258c29485dd0dda0a3c003895a806705dc34c800d00160024174401b871e280401a8659001a002c33a80090812006c239869d02fe1bb400385db0cd2217c42c866a80370034004800b071e006c35a81af013605dc33b8675106200cc22e81750b2227d44558899014219f414f8a5309a203ba00dc38f140200d432c840902ee1a64005800d0012194c014825d0506006c3308315048a186c22e869d108a27d42ee86ed059a22ac17483d70cd1006e0bb8699050607241c78a01006a196420481af001a002c004863d00520acc01c80070492091c20d841906ca116422b8669023a0c8419d801d0c561ffc32686470c62040c00d803f02a604dc06e417f82ee1a64006800b0012186c0bf403982ee1a6427c838f140200d432c840900720e3c50080350cb200340e68117006a15ec2cd86030ac6158415c83af078617e20e6c409104907261c78a01006a1964204800d0016002424783c10d3a20cc2ee866b0dda001c2ed88590cd105d61c78a01001a002c004800702ee1a6414580330cea1ad402b86610c020b344c382550cfa05d414f81cd0b7a072227cc61b0da900e633580390ba50f060bb861b0d310e3e0bb86150d3100e6005800d001200e433a884d0a32045c29c84e10cd105de27f81770d0227d4005800d001200e401984f90d4a130c53f838f089e0f0433e438f801600340048039006613e4352854d071d13fe27c86a50a9a002c0068009007200cc28443c18782280401a88d70cb113e6005800d001213e429d80030cb2175c33484ff130913e6005800d0012175c334833b0a36196420485d509f21b5228dc00b001a002401c86750a32000a284c443071f175c1c744ff881213b6239880689d714ec43a41778016003400484ed12ba0a8433b8675103a1bb4275867d015a0a2401c803302ee27d427f80030a12130c22184c1086514264b186770cea207437686a509c6215a27fc00b001a002401c86750a7614620bbc00b001a0024275867d0cee19d440e86ed007213fc29d817689ff002c00680090006196444c84731309130e22484c289db19dc33a881d0dda13ac33e8289001a002c00481cb0b72198443681ac89d70034005800905462272261c54d10cd123624687c6826704cc24540f98862053407c44bf88860d8c2a0843303be03e40a68436855f099c17882af059a08fc0ba82b504ae074c050817314e112e6348807d123e04b626a84db025a058225bc3990b261562259c479006a11aa249c7e709261eea251c3271365123630b87e68913101c3d1448392aa00d40cc447f92a61864364447b8ee61dda23cc9110fcd11ae3d987bb0ada1eda230c79d06761f4222fc40112911016098887687f712ac42343ef914e1eec23787c687cb08f440a42258a8608921f0c2270d150f2e0a683ab897e00d426141998812101c3d04187830e06640e6411f87ca0fc426d4097812e047c3fd434188121ef213fc5eb054a1d8c1508779047a0aa439985d510d21f9a10fc4731131023610f87d2806b02342518405006908ae2bf86cd0b8500d604684a310ba00d209cc3fb11ed026e33b8675045500d63f6803504fe0234251869901360f84422409b806a09fc34c88170f12026c3ba82450f56101c3ee8139104a1f5a01ac61b00690b261858604822f0034004800b0d5100d613f808d0946045c422860107c200d41a083eb150219c4417846b08820c2c06941178fda045c164827f02721f7c3ec84e70daa026c4a542c984fe045c40b889a827302342518832822f04e413f808d09460b24420800d0016045a164c139011a128c302847d05920034241818114b6))))) (q (q (q (ReplayFast.packedGroup 6 0x37e04e830d061e0c6204ec13101be11242ea80f9013a1f7c3ea87990bae1f3405188e2813b03e404e844d006a048c3da86410baa1f6410f872a8247139c05485fb087e120c211409d81be10fc22484c70f1e03e43d381230bae02720acc19111bd04c646d8364824710fc49240f993c60d9207ac43f006a1e84224878f098e11cc2eb887d0676288204ec09d01f1036609181ab0389031620d8604814717b430d82c50262028c06283a7034a15b428640a38bda186c16280a3088a03141d3844f0262153451b803508d617ac3208409054612ea062c5ed078a036405184450bda186c162854d026215ac30e845b0806112444f85cb0bd6263425c40b581f60772020c041030e100c225870107260c9c05a80c501e905562558880814717b41e1809d814602742ec85ed08f6109c16d8376813b134409881a506760a3409881a50a46027422c8447146e13d40c1888905f9028e0aa80a280c3018420083cd1329055604e8459087e128a051c09d08b20dd40518889125e0a8c06587eb008e03dc1f68143115d028e2ec84270bda028c0e5846a813b17b404e846b014704c4001409d8bda027423d828d06a604c451b80a3134a0bf2051c0a308b6103c2f6809d08f60a341a9831f0c420e9a051c5ed051a0d4c0518624813b027432040a3892a1244259409d8946028c15085ed063e0e9c144861110da02a404e847881470a341ba8131146e17b417e841502aa13bc017818d08420e9c05187cd02b2116c42a8479006a11ac20785d3047e02a4164c8db038a0b220acc28d026228dc2f6864f08d600d40ac864481470b6c14686930ada060c38580a2884304c421081a5026217b40018199100e11cc23544ef82620dd40aa828d06a628dc28544bb919211ea0e4c4bb039112be2018940851b0a34098c5ed095e04c21bbc9d3074d072e1bb83a6826317b430d82c50bb2109c0e5847b026211e429d89bb0a2a062c33c44d18bb2109a098c4a30bda186c162853b0ad6170c09884bc8983236c25ec1c50c01072e2f681cb07890f9e1f683e708c5072e2b585ed03960f0a25bc4a70956002225ac5a3100112be2d083c48947187422d43c38c360b12146c7cb0ada1f520e5c53b051a1684419883d0b820c4c1f181ca834b178c0d283c30bda0f1630884788787000c1e187cb0f9a176421383c5142e02a20d2c5ed058a000c1e187cb0f9a17640d2882488bb0a7c065883a88b71efc2b687c288b31ea42b687a4888b1e642b68794882b111420a8748888b0bf420ac293050e1052213c9130eb1105632082c4874f1cb42b68728872307143034389848a272219cc53d07fa1702199c239128108ae44a826a844f16644c4822b044d0c86427836306421fca140c61b0f150976054878905021e2c1c489b10f1a0c5412e42818152186c3c441cf87d20aba054c5d50f16073c14086110f19028e29284df06720ccc2ba80a901461fea0f9c17d03e6263a12ec7870bb61e0c27085dd0722097414043918e9e00d43bf83e50ec90e362a888cc862b0e3c2cd857b100629641a1831486e70684139428185021d941c181c50c0a180418985a713810a0639e8280853b0a8c03b8447019624ac0018437125e0fb40a784c085031e2c2ea83890f11015e14f844500ad07ce2e685d1082900e601c88d106c9073e0e7878d006a1dfc2ea878b0c3a1e0444f877d081e175c32087831192137c27087850d821e1a0e7c8870baa26c20e1c441125d07062fd81c282e310840b840138026128a0cfca4b1189062611e89ca8233139c25b410b806a09fa03ac10b00e9043e0878074819f033c03a40b3816601d205ac0b500e9045608a8074801f003c08c40d7801e035a0b9c7bb0f8e12443d64171874e22fc2138891017a1c8201cc8d1062600e206fc6050c0616c40e240d5887a218a04ec7090616181430184af095a222a03bc2a3088e24bc3f5809d0da201da04ec4470fd60dac497814f115d01de503843111d9014e0a78188808b0a0438e82890e99004600880350baa0c7c3054037888e032432140118006037c03b801112f2145c25a81028023000c06f82250a86011411b8011008a0dcc0e08237006a00dc11c81f300ee05ca022c04500ee000c06f8543039e0274009838d00a612d401a80370bd20a7421a409d8006067c21f849f109205c406a809c833f00d43b840778006037c11285430336067c008c003006a17540088861140e044403b4373806a000c06f85430baa17ac088c43f0c15037e2ec8003006a00dc2ea80df044a18441b940df806a00dc1c84011801e004400489f903be037a008c4b50021037e06f89048023004403e811088a70da428941238c0a2144091841b861e0022206c4a90c010fe6447841900161ca2138c0e304e1080e5278202878b0b24151830b04da05344f443c388121eca1e0c7630fa61e341dfc9210e950ece3a687370e3a009c3b343af80fa01ec2db438f90820e3c014c3830051027e04f8074871f283c1b2c1c50c090d0e301814f0c010c8e3c6823f0ec50c861f880768633210400442fd8e8a15b43a042e98896137216cc8d911a20ae645e8008855f053c1d5429b840e08ea12dc5a70011071625681c484270fc41d541c5895e00220a2c3ed029a0022068c53f02ca06840e282730172146428a8349020603440a2814d0f5e10a420782ae838b) (ReplayFast.packedGroup 6 0xac018854b00ae1aec293893b06f6139c1fa83710da5039e01780e680df043c35386d701921afc30a86df005e00b432d801d0d661adc179806e821f1b5c14a8111021e1b1a088c02b005a055a087c0c90d7e1b5c30a86df108a1b5c30a86df01921afc178810f0d660c4c18881c9101e0022087c6d7052a00bc016826481cf00b427280e6820f129c0e140f7852200ac01680da81d3177436d40e78bbe1aba066c4df0bae1b2a064c02d00620df2059c5df0d95022629e8404810f07b40f2810f020e0e8c032408580f601f401281f88107201c3cd4075822e1eb201bc54310ea175403a82250bb219040218543006e020c4c4818b010a083c17f86f90ed21c7410f876a810b02a423f805f0c1e1dda041c36906d604a400480750a8626240cd85d5019a0fec3054037869201d409485430552166428a819b063e020c22989f9088e00dc06484350292050c04f80f7016606ec33281791305020e2ea80430c2229e40e040758a8616ac09d406b8f5a05cc4bd406983922872020c04101061c3a024c15d09b9010630f86ff0c2a1c5c02486ef0082007437980e90dd60b34043401d8982236c2d3801c80cf01d4032406184d601841394049809218541c78716809b129c1af404b8342217a020c0410093187c37f404180820a0c377404180820a54371404184ea010414586ea8083010402580e680830124373855100920104373404b8dee14b4042404981061c3c024861b0e25012604486eb01061c3c147804b00d60134034804900ce176c31181830a5e253a041c0830baa1c4a079c5a10275022604480e98c36177438940e78bbe1c0a044c5d90e1d021e044808705e60c72021c0430ee2112407440438bae1dc402187af087e03a2021c08d0ee2010c18f85d90e66039c3b140e581ca017c51140ef81de03cc225804681d709642b140e585aa03942b585f1006a017c30d816281cb017c11f80eb01ca168430d87d7104a00d420487b882171b5c34b87f08213186c3dc40e581d6039402f823f0566103407a861b006a1ee43d5840f104a174c3eb84e1107a1f3c300801b029e1c4437440eb80be0b5411f80eb0b36158c0e988cf056903ae30d87dc81cb2a0c02fc61101ca017c074c0430a9e09fa02fc05f0bae0b542f6800b07de17c42b580a30b36180c17889671149039630885d700be039416a800b047e03a422389870e7103a616a86110bae017c07285ed00160fbc2f8856b014621742cd860305e2053c45283ab03a60fa42b240e58f7a0d04239888f08321ccc227808c80bf175c30882d5006a010c0018543021600d402180110252150c02f80d10b3221d43bc83e713a6280439989710212113c1d6846480a7077c02940838106187437f40838016184438b405f806a010c02f846d0baa153c3f385d90216020c226844f088e05fa041c0350baa010c2a7810b02220cfa030c29f0cad017e01a85d70fca176c30d87e680bb032c13981a9001211040aa40438ee21d2c021805d0c82175c3e981830a7617ac00985d90baa1f9c0d182a309f61de202ec5d90ec61f6c009874b0bae1f4c04680828087004c22685d90bae068a012c2c106120c1c00440138a9a100c012801300c60f3c4a44013804a010c224854d0bd6100c009886b09aa03ac0ae815f123e130c004832710ca16141a24013804a11242a685eb00860a8c15384030baa002c2eb881300260c9c00184c302660394075843709b6018403f811f13f9009602184490a9a17ac20185d50716268407584dd09b60fb42eb8159004a10144fe80090b321294245805f134e2522012c54d080611242f58043134203ac26e81590bae0e2c26d83ed01ca03a415182a70baa002c00189830266122c02f8127129200944d3806106b612ac04f800900ba246c1f081e880c3123c262807b120227f41e0858f00c1056603183d11291018623f85fc8087100c2a684490086130c1c9832700c2175c1a2413b8c0604c64a18600817702ec09d412389d2178c48e852102da1f6a06fc4970936029200ec1c50189002e2eb85d9003a168400e80dd035a181400e82310016169c42e80090146050418784d7146a2a3a06ec5a9038902761188a7c803b176426080a9013a00d42fd80df02461754320889f035a180c300848305aa0bc4247801d09be1b3c34787070f6a28ac06e401d8bf60072091c4c109620b2415e80a881eb180416f81c481bf0d1c301409d813a037c18881c50c02027406f83110626096a06fc09d0c0a0e0c0e2409d813a04c426085a708ed02762ea87d10bb200d43d987590016227c00d87a5043e1ca4444809d0a7620f40298832813b1d0405487590ede09dc0ac87ca80171764091809d00160c4418981c510a20022005c0df013a112421f85d70baa19040c380f5001609ec0bb40f5887e03d43d641878bf6120c01a85e30ece1dac3b784ed0e31002e2fd843f0906112422680350e4a1ca4005841908e61754398417789620bc44044123887e048c226872301be02a42ec875314e621ea091c09d024605c618883130631048e2eb843f0bf6120c224844d02461e543e5876f13461ca2091c43f01be02a42fd8483089200d42ea817109be061c091876b0eee0cec0bb4123887e113422480df015217ec241824502460fca0c3c6390ecd05c62ea85fb090600d43cb8a2b100d048e42e848f02e1)) (q (ReplayFast.packedGroup 6 0x20e0e687d6800f004c309803f150a180c302859b0b4e084c1e581491086001c035c2050df609ca003c75f0eea08f400340138c262a0c542878900d61bf43af82cd0106004c3ee80c5019e139c3eb40138af6004a067c61300d600d43dc8409151103163ee87890eea0bcc01680350f72102434686971066123c06d4083810600b4546408380e2276c4ba40718af6166c0bb8600800f20f43eb86050c06283c003859b0f5619bc3ee406b8c260e0c03588a1057101ae541806b13b901b62d08535125901ae30980350f721024346806b106620f4025802907c605fc041406b8f12031430980350f721a343d5840f02ba2a143e287d71186115c1ca806b0fba15ec2cd856080d7115c038806b05ee0e64036407189be1a5c06d806b03ba115c038824d049603fc1cc839b01fa01042b885950ab5031654282cd136901b618d82f500da132204dc3631059024e0ca82fb04bd01d621e807480f30a5c0da407586c614f44548079019e10da035c39708e2115a02fc06308bd015e2b1898b0b8d002e19d85310db1000e001800b030d00fe46d88a103920312009c59b00dd000e30e8013007e110c2a685d70c820c843df80030f82137c0bc840900ae004c01f805f0bda182a02fc44311760e0c15c403f80261534244803f00061f0445385d70c821efc26f8547089e17ac151805791921db201fc0130a9a00fc07987c8807f17b453740138026083c054805f0c81004e2eb87bf0f2605e445388ca802306ac008806b0bb200fc02b8013097e089417f406b807e004432084490a9a17ac0d5800302e610242eb87d10fb2137c00982a111921dda01fc1ab0c1500c619e847111590046018806b0546024c0238011088e032c49587eb125e09bc4d78750802300fc008879d03561f9c3d68075118625ec3ec834909d5024e01882250fb201ac00880310f3a06ac18f87c70926230c14e87ac807f17643ce85d70fa2024c3a485310fbe0e1c01f40938062089401882a10bae06ac00881730f3a1f443f387d9078e148c48487ad00d6032c049406b8bae06ac2ec8761002205cc2048461133a1cc201bc3ef119500462eb87d1006200443a485d9041e02a449087608023000c0b2801080631764035820f0006026c0d684470bae1f443ce80370e9214c41c380310b3214ec113887512d215a2035c09b035a11340d5844714721eb42eb87d10f3a00dc3a4853100d6230c1a487d90bb214ec1c38875006100de0d5848d035e00dc04d85d7087e06cc0cb87ba83671cc43bb87ad017a06ac1bc87e6835f00dc39885d708c206ca01bc09b0f3a06ac22684470f5a28e40f3809b089a111c2eb846114f200dc2eb801107de106204dc1ad035e070404d8748838306bc3bb85d70f3a1f44298836f030600c429d8989031609e411e81ab137e1f9a0d7c1ad035e1d240d5800302e610242eb87d10f3a201c18f83ee835f175c23081af0bb228ea0d6c5d708c21cc40d681b386de02b40d941ad86de1ddc39885d70fa2206c3a481970bae1cc405681ab08c206b20d9c1ab000606b64108172835706b429d80f2834b18ec05941a3805218120cbc037002106363dc8615071e1ef20bfc53d0b4202244fe417382e605fa0c3c611008505fe02186110f7505e62ea87bb0c22010c005861d0f6105de30181cf0ac105ce2f18936812f025c17740b18b1217e2036c06d0161058e430810312d60022049c09304dd05763e287ab128a124401a87b882b328d446e41578f6a22443c8410b819201da06fc06d00ed0106020810a805700ac02080de828700ac0208742800b01040158004827700ac02089ac8267010401583d682530104130412780560e1208fc0410aed0056015801480430104015802080a301040284117808200ac0cb4111808200ac20f40fd8056010407e410f805601040ff40178056010400b40f780820d5a074c02b1265039e015821881b701040158928819b00ac31440c980561ffa059c02b00821fba052c02b00820292036c041005601b204bc02b008218ba03bc0410c6d0006015800080e300ac02081d880d301044064057863e004a022c2c312621d0201fc07100631f440f1846109e900be2e38a03047500b63fa8788805700b436f802b0c2a1b5a016c0350d86102401f86af005e00b406486bf0062025c367403f808a1aac06486bf00561b5c01886cf051e284c01f404580ae1b1c01a86c308de00ac36b80450d5e032435f840900621b3c44786a708ba1acc13e803e80af00c4367853f01921afc02286af00621b3c01586d700ae03dc353405788820bb4034404581921afc01886cf012e00bc01a86c3081200b635d802d083100be01a86c308e603a2016c33b016500ae1ce85d900561aac01886cf097e1aec2eb86cb0a62015a015c02f0d4e00c4367802b005a176411286af008a036a017c0310d9e00bc0168077088e176435986af047a026c355827904c5026e2a1828480af1abc017802b036500c601880c90d7e026c02b86cb0a46149435d86ab0e6a154c47a82a50c82011401f409b8062033449d406f8c06180452c81c880af175c018c10f0d4e1b5c30a86df01921afc018827505060a2c14986b30d5e1aac065809b0652080c0e4880e8063043c35386d701921afc30a86df005e00c403788b50d96039c35980570d5614a449d84e705b21b4a02bc0c90d7e) (q (ReplayFast.packedGroup 6 0x1c0d184cd091e11b409b81470ad6088c0ec84a9096e12ac204815d090e07d411a85c7020603cc27385db016a01ba111c091000e0e3c09b80070346123c1118109080e11b40a3804303f2121c2ed81f500de065c05ac56f0169088e06781cf042707e402141f181220e3c00341a3812207c40d18042802b1a2400a41f1842607c20fcc611024d07c60f88109080e11b40488007026e051c0c6806f032e0e3c0e784870ade15c40218499016b07e40488187016a26620f8c091000e15ac111818d071e08a424381f102aa0ebc269843d0b82171c11c803883e3070c0e7840900de11b402d81f08453073c204846d00ea08960c884188447176c04881a302b9087e29a816281cb039405442119212042a04cc11303be07a2048c137013204a4003856b042204140cc823d043e06340378197039e15bc2b885f90596094c11e814700ee024407485d2843f02640678043042718444ed40998132084c093409981321844021409981320074003421b865625da10cc1d9035a07a409288e5109610ec195808f06d60ec204cc211020a02a404c80e5024d02660548211020a0b340cc8129005a04dc2f6821313ba15bc2b88099043102460be80908433095c08240998152041416682f3028e02bc03b864b0d4202640b54215820a0f6c2ed81968427084408285db081204a40cb88c88423177c2ee818c841f251c0f442058cde0422062c21b018901ae038806b11a5080e17c85fc83ff1774082416f820a05bc1438651029507e605180a883e3201c08540a381460e6c22b40f586aa25ea051c5d303ba092c07e40378be61774009883d005216cc42883ed01ea0b3c2b580cf01461f440e080370f3906be0d7807083db139c2c9835082bf14f41154153839e00241ff84d902be06042fc81e904da0aec18b40bb82a602ea033c6e500cd07ae22a84c4801f1154007401988d200620f4c4670031045608a8018821b043400c4113822600620f3c3a10031077e252801883b7128400c41d9893e00620e7c47d003104ce1d28018803f04cc12b4005803e001201bc455006d02ee24d80ba80f314cc03c41cb8a6624f209dc01f027504e6225813880db016403641c18b460ce202cc54500b1013621e804c8247048c021416d802605b20dac93f008506ce48e8042836305044fb41af870607220d6c463003106ae14589b6834b070c25b819d0337032c14f826e8007000c4af419980060cb2016c003005901060018040832f000c4ba411d800604720b6c00302d906460018380831b000c1624187800626aa0bcc0030cb905de001889282e7000c309416f8006299a0b5c00304d1059e00185fe82cb000c38a415d800619fa0acc00308a1055e00182b08297000c3a3414980061f120a3c0030d2d04de00187dc825b000c156412980061dd2093c0030fc5042e001879a8213000c3d5410580061d7a07fc0030e5d03ce00187d680df000c3e740398006155201ac4df07c900ce00185e08027000c0198013150900ce2bd80130b36180403781768027166c01980130c0500ce00e83148027007400180130b3600e44b0803313e21f5a019c0350d46053c0e2871104522134108832b0491004e001859b081a00e40798035003200cc0f78013006607bc18a82810b3600cc0f78315081a03fc0798039006607bc18a80350032103c08282450c3621643e841058c361dda009c02d0f56004c3e740ff8c361eb2079c0f30b36200c2bc84bc81e7176c06d40078006001a06ec003003a2a12033c0670ac5036e0018a8480231d744908744800717540018010819f00d400c40c982de07c2062c1a503b5030611f80ff056d02fe1ca832f07a502a605487888087010c3f240a787360e5c08540a58c6a159c2b181f907d60092050c28b138500660bc87b90032187c3d840878486033200cc179003206343b54083883a094427a405b880610f4096401980321d540bc8082803305e43dc828300321a1430d86150f761ef441987b5003a1dfc18a87b709ce0bcc166823d04a6016c46f825702d60adc0538137020a174c326840b01990156201817e8033031402a87a1010e0064247883d0332055a043c0870ed605e43dc8283038a100c1c680890e7e1ed40c888df003a1dfa043c1c5010e0b7a02ac1790f7212a40504019819e0bc40bc87b9018a0c44186876b0efe091400c879108060e34044873f100a1ed200cc1790f72021c06780c509521e8406e87b3061a1dfc188876b048a0a0c111821505e2123c34283750a5a237c27e86a112fe030405f8019014a1cfc29f87b502ae255c1a981290326049c1ec8054814b05e43bf89210eaa020e2ee80da803325fc2e185c90ad60fd404180c9019a18c4052834f084a0dec2e68019036213ca06ec17906221dac186877f045a088c37487b511c21cfc2a585c30b06036e08487ba819f0714062c1790f72028630a87bc810f021c0bc86150f71021e06e87bc80cf15840f581e5010e00241cf83a900cd027e25b81c28107059c123825e80e31814407802880d70c2c2d3821307960524035406d8b42177c49385370a260aac4f0814b0bb6175c196814706ba01b4050830f096217cc0ac825680db066c04f401389be022a003c613150a004c003830b061e0c3400480710bba00d43dc87dd0eea10243af823d010620cc1f1806d12ea174a038c03f00e1) (ReplayFast.packedGroup 6 0x23c00f80310c2a1de43f0878d08120e2449c40318bba073c0ec806703d2024410d80310865024647480b0811f007c2ee86150ef21f843b1823d011e02040e687da811f18543f085db0fa613842ee87630ef2007c1f2800c8103073c0ec806703d223cc0478091006310ec22080d2801b073c0ec809903d202040868115001a100426a84d90882058200fc5db019217740cc85570bda00c423f84b10c2a1a7c3e984830f5e1de43c68763059a048c0c4801f04a60284490874b02da1f6c26f81170772047a018c0c90bba066402b800f0be6185434f87d309061ebc3bc87db0246137c11e81fd0062094c414817b0126037a076c57b039e17e4107825c801f15ec0e7800f14f5038e1df876280af16642bd8673034e121c2fc89df080205d429f80568193176c2ee80c88197135426c890303d102660e78098819318543e987af0ef21f841ef8762813f2754183809e8123076421940658212101c032408787760ef4456408583b6002203dc4091245019e0ec807a80cb127407f4007800e187c3df4059907a006402c802907fa05fa011c241010d006e41985a1003214fc42981c9004608dc4374019907a20cc00d82ae801f04cc0338018801b01944ef81e1001e0b040ec800d076206b2007c1e103a20214007407d8aae010406480f30bb601bc03e853f0a7a052c005810a80fb155c2ed819701c6032c05480c901e6073c20484870b1611b4020814700fa02440a58229047204242e184990b1e043a03ec5db01c6032c05480c901e6121c2c581cf0b82163c114807d02110246201809081c7176c06581cf081200b42ab81970ba5032e06481cf0812155c2ed85dd032e041406588c90251032e243858b0bb612144ef80f3039e102423680cb04490176083818700b9032e29e84030382172c10080248193121c2c580cb08060ccc0a585db00de155c02080c881c3176c471806e81ab08fc05440cb8bb6042c03785230aae0104273819109e103262ee83590209027653181088123010409b810b001601ba033c11304b2019a03fc0dd0f1501f624c820280f7073c0d640418082176c06a406382e21812020c06301e6010404880070ad606341c785f9008601ec03f807d03b60fc425380b5013901f61ff807f00fa0e3c02184d909aa27dc07180ed020e112c0a9809d8422042203dc18d0bba018c2b58007031a01042fc807b01220e3c2db809d016b100c2e385c10412154411d409d80c60244003818d071e01ec2db80090086000c2b58041026e01bc2fc80f30216148c064809d016a100447485c10612071c0de826a816b082416589df00ca0384078815b025e03fc0dc81bb135102762b5800700c6063402085f900de03cc085852301220e3c03d85b70086000c09b82cb09ce171c20089df01c203fc04f80ee80f7018c0488007031a0e3c02180030ad601042fc806f01e604dc06280c90bba08dc0ce856b018a042c04e807b0bf20b2c08280cb01e2277c1718187080201cc05a826b091e0a7c4618995085e0422078c4e701c203fc0cd80ef8c8a0422070c105015208fc4c340cb82160b2c2e585c3080208c44ef80a9047e17bc08489d501f50326037814b0072017c4ef82e70152248408240c58806280c06484af0b8e08bc06240c98806280c11b8221018b100c2ee827304d6055c07082e8813b1494291814b021608dc257406380c615ac0038091013a063429a80c500f60324077812700fa13a44ec802501c90316081865112d600241ff829b0b89018e04e818d0a6a02442b5850101e2087c0658063018903c60488007024a285407841258b4203c6021809d03f103be04e818d0bbe0bac06e8212819714d408182cf12d6207c0fb40c58a6a040c32882cf12d6207c1b6836713d902de004810312dd0276020856b000e17e4048809d0812101c08481d903d2070c47d84d90802277c10c409d808215ac2fc809d05c20b9410a80a8813b15ac02080070bf2028c04882cb0bda02dc200806513be0b9c092812b025e02a4082823f018a02740a5828701dd027608280cb11de027432840cb847e0532062c105047e100c08585ed018a032c13780f1029b0a7c07dc98701fd03c613a8105029603be46389dc8197041428181650342099c07785db01fe009c03740c584e609b40d481a102ae002402380f1099e054205bc56b0082001c04880b70b8e172c081850f04aa13640a787f6816f15ac00380410bf2028c04880b7046e0024062814f029a0dca062c4d9027e05041b940b78ad6001c02085f9014602441c781370296252411d85350a7a16f403d8a03035201bc085856f0ae202d405b8a0912dd02de2f684c7028e07ac2ee810502de201c271812100a102d626c84d513ee03b413840a380fe0ffc2d185c70b82082429f823a80830244003856b08da02d41ff80d5039e102402081a303820892020c007012202d406a80f3026e028c0f88043039e121c00180410932042406584090bda277408585dd020e04144a880fe8083139c20481f50bda0f542e982030bba27740828243048217f41808303008203141cd855e814704dc07984e7000e03540e7848703ea02d4236856b091e02dc10082090bb601bc2b78409028e028c0ee80a901f60b1a0d1c07f00fa168c29a89e1059e0f242e283670476081c43c850081ab07c40ae40cb80fa0354065805a816b)))) (q (q (ReplayFast.packedGroup 6 0x33c04788230812004c0d780710cce01ac24785d3047e292c1218a730f0a11bc32f80f50001001600680070006003c2ee800d035617cc0678013035e168402588d300b2208c047804500c20014008400f8006004c00180cf0bf617742f9800d0032003c2048a370ba600fc258400f890628dc00740198006033c00c84090bba00342f9883d0b4220cc01f801b11420d0c258812d0e22026c02385d314da10b4218897d033e11bc1fc4019801a000c00c80030bba17cc00681ab003e173c41e883305e207bc1878053096a29dc29f81590316286c096804701ae25f409e825f0765007e00185fb090617742f9800f9192187c3b6400d80060e3c0018013001a177400180cf146e003c2588814801f000c01f800d146e177400185fb09060074356400d8006286400180cf08121b0406c85dd096203e44b085a110660d0c24787110ba610e44138a6c801712b40e2802913dd000e001817280130f7404b4005800a085c27081f301d2174c121813b083a094451940058dea024a001c00d0042010c00185db0bba01bc0828005001202a411f82cd001624840a581a501f5002e2ee8105015203cc26f809c801300840218003000a176c2bd800d0b0e002c00485f913be100402684b7038600e426c89f70362095409f807304da06e42e5400b800615ec0284009821215ec2c3800f000a03cc2ee81050bf20b2c4ef8401042202d42c78259026a00242258048801303fc4c381090932051c12182410bfa0c0405140058bba041402b80a905f208fc01640038042010c09b807d00820014054800901e6000c0058203091e126408488f301c2042a005c13701e6139c00180410bba04140058a8b00cd002e11f820501e500260108005015204dc004800b004210242f6836113b9002e01081fe801300840548043026e01f400685dd020a02442ed806f001207640f481c31242086447d814b0bf216ec32840098042176c0cb85dd013a0412002c021008604dc03e8041001a17b42ed89dd032e0014079800300160024026810b0a462212004c4090bba04142ed81970bda277409b807d008204244ab810b0806007c2fc89df001202fc2ac401f8bba04142ed81970bda27740c085f50236010408489570216102409b8147039a263c00483590c7e0464121832f066a04ec0a581d303aa039c2a88025016604e4032400b81e617b44ee85db0102007c0428099021617e4200803912ae04240ec809f13ee1362002c0210bba04142ed81970bda2774021813700fa0104006800b006a00140a585f9050e060c16589df00be147c4cb400b8a0601d4085805d01fe009c442814b02ca147c01889bd030d00262e9883f09ed00162fa85db0bba04140cb85ed13ba04dc03e8041006a052c1438183001613cc27b810b0a3e001420184b5015a101400480ff12021c7a010c02b0c2a176c3e981230bba1d8c0da869f0af6155c00685ed00461e3419182cd05a6248443980a10e9603440d287db0f5e0084043811e804700ac2ee8615036a176c3e981230ec61a7c2bd85570bda0acc02b800f0fb6102403d808f09be008408f81f501420b5c0c28487103213d42fc879f065e0cd420b89df0806008c1e9864d072a0252010c4df09e613c408b81430042090c23689c504ad014624385f703ca0292015c5db005500be204803b015601440e58419069a0edc0174051866e0cc4017c01500ed00ae30a87e10fa600bc3ed80510bba020a00bc4810a421bd420484e1005613d420e84190242138400b80a7064900ae19a813b019a03f423a802b03b9020e3c6852109c21a7c0da83230ec6174c0f986f5042e0b4c074807680a318543e9802f0fb614843f084e10bba06d43b186f5042e01442048825011e07cc121813b010501462ee8763036a1f4c34f800d098e17b4040879f011a20640be811100a2094c057882a805f18543e9800d01a21d2c017878d1242289a017c00d0c2a03443a581b30fa61f8401785dd0ec6060c20484e113920904121821709ea023c09d404d887a0554201804d00120c1c05884dd018a06042fa88f08163121c2fb82be814703dc47e4093842e01da047c40908ea1b82042c1cf003e29ea01cc03900bd02060e7801f0bf2277c20080990196076c062800880c306fc3c340358ca200d41848102806b14fc32881a10d0e040c28c8273018e018412a81451332121c08e40318a7e068416e8162805f17740e780990206194400f85f905c2277c051820d0802017c53280b7005e14441bf816703ce0f4a00fc099039e06042fa810d129a02140f4400d803e010c0bb800d0bb604a42ee8105047a06642bd8557005a03cc01a80a9059a05e40a5808111be1a844e980c1032a05ac15a8031111a040406181690caa1922040c0a902521774082823d0af60ad407681d303be03aa01ac06f09be1774082823d102a003a018c499121217f4085858f080615442e0402d8bba04142bd859900ae158c05481d3107100362ed801f032e003400f81290bba041411e802d02122054040402d803e04a42ee852b0209003600f8197001a00b401a8109102a00c201ac02d0769003600f819702521774082823d006a042440a800c806b1774082823d032e0ed200fc01f0bba023c04085db0c2a1de43ed8763006a1f4a047c08f0bba15ec2cc80570ac6176c12e82270a7e185407187d2811f) (ReplayFast.packedGroup 4 0x4400b801b007a00ba00bc011003e003c2948013004e00a406780330032103c00b83f2803b007430d801f008a003c016802b001a011c4708024808f00442948013004e00a4067865b0032073400bc24b049a005a022c02d0c36007c0158013004e139c00680cf008a26e401240458006002e0058062808702f43504033895200ca00bc18f002d00fe11981fb036d00762ef80028013091405e85d308261044404870d043a0c140c9806901ee141c21585930011001e12780038056000c01185f3003a00b2001c02d000e00ac2d08003007314d409880f8806b168402a840300da02241c84007805617cc30d8013004e001c06740338806016c01981411089001e00f84e70812001a019c4ab087a136a00ec01d01c9000600080dc806300040f1402d8002036a015c00102b900a6000869a804f00043ef402580021dda011c001024d00860008730803f00043ec401b80021e7200cc0010f59004600087d0801f00043a4400d80021e2a003c00107b601fa002c5a1002614f42258403011217242e081c504160d2c26a4003806600062ed80010006004c09b800501e600342ee85f3019e001c0d7806b01aa0732003c0f3025208f40e6400580060034000806f107a16841a180cf0292197c265810a80030034003800d000a003c00185dd0be6)) (q (ReplayFast.packedGroup 3 0x1e149800e800b00ac30d80170032002400685a1000a006c0168039000e004c06780110062022c1228025006e225a002c02d006a015400280150042010c0124017805600242d0840d0059005600181a10532057a004c02b019e004c30d801f001a009c01684c7008a003c00e8021002e002400d803b0a52139c0148409005e07b402781d7046600fc31f80790aba14141cd837b002a0fda004c021001e14a4009802709ce00a406785fb080600cc2a4801909060734004824b049a009405d818f01ee142c28384290316163c05c8273062227f200bc61b003a008400f8045001e00b40158013004e139c0068029019e) (q (ReplayFast.packedGroup 1 0x33c0208005000202a2002c00508e60b442f840058046000e0158001000a000c30d800680070014001861b0011000e001802d001600aa004c2830049) (ReplayFast.packedGroup 0 0x1580130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449359 : (runProg 6 (evenMask 217) (s2449359,get4 s2449359 0) p2449359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h44 h58 h59 h61 h64 h96 h120 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449359 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u70 Z1086 70),(R u120 Z2051 120),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1381 32),Z2363,Z3916⟩,⟨Z599,(R u32 Z1543 32),(R Z2590 u113 113),Z4000⟩,⟨Z858,Z1833,Z2784,Z4082⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u71 Z1142 71),Z2170,Z3317⟩,⟨Z421,Z1410,Z2410,Z3938⟩,⟨(R u6 Z651 6),(R u1 Z1647 1),Z2649,Z4020⟩,⟨Z933,Z1883,(R u120 Z2837 120),Z4123⟩⟩,⟨⟨Z187,(R u57 Z1225 57),Z2256,Z3384⟩,⟨Z493,(R (R Z1476 u89 89) u125 125),Z2432,Z3960⟩,⟨(R u71 Z720 71),(R Z1741 u106 106),Z2681,Z4041⟩,⟨Z988,(R u70 Z1938 70),(R (R u120 Z2906 120) u128 128),Z4141⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1345 u59 59) u155 155),Z2317,Z3823⟩,⟨Z559,Z1516,(R u57 Z2493 57),Z3978⟩,⟨(R Z786 u96 96),Z1778,(R (R Z2747 u113 113) u125 125),Z4061⟩,⟨Z1035,(R u71 Z1991 71),(R u122 (R Z2998 u106 106) 122),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u70 Z1097 70),(R u57 (R u42 Z2070 42) 57),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1387 32),(R Z2377 u106 106),Z3924⟩,⟨Z610,Z1572,(R (R Z2616 u59 59) u179 179),Z4004⟩,⟨Z897,Z1842,(R u120 Z2793 120),Z4087⟩⟩,⟨⟨Z88,(R u71 Z1150 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3321⟩,⟨Z433,Z1421,Z2414,Z3944⟩,⟨(R u70 Z670 70),(R u65 Z1673 65),Z2656,Z4025⟩,⟨Z942,Z1890,(R u120 Z2841 120),Z4127⟩⟩,⟨⟨(R u6 Z255 6),(R u57 Z1232 57),Z2266,Z3427⟩,⟨Z507,(R (R Z1480 u89 89) u125 125),(R (R Z2457 u44 44) u176 176),Z3964⟩,⟨(R u71 Z727 71),Z1746,(R u120 Z2685 120),Z4046⟩,⟨Z998,(R u70 Z1946 70),(R (R u120 Z2910 120) u128 128),Z4146⟩⟩,⟨⟨(R u7 Z286 7),Z1354,(R (R Z2327 u105 105) u125 125),Z3868⟩,⟨Z567,(R Z1528 u96 96),Z2541,Z3982⟩,⟨(R u1 Z798 1),Z1786,(R (R Z2752 u113 113) u125 125),Z4067⟩,⟨Z1043,(R u71 Z1999 71),(R u122 Z3094 122),Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1103 70),(R u57 Z2078 57),(R u64 (R u32 Z3268 32) 64)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1391,Z2383,Z3928⟩,⟨Z619,Z1578,Z2630,Z4010⟩,⟨Z907,Z1850,Z2817,Z4104⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1156 71),Z2214,Z3351⟩,⟨Z442,(R Z1427 u96 96),Z2419,Z3948⟩,⟨(R u70 Z677 70),(R u42 Z1695 42),Z2663,Z4030⟩,⟨Z954,(R Z1901 u69 69),Z2847,Z4132⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1277,(R Z2270 u106 106),Z3471⟩,⟨Z519,(R u32 Z1485 32),Z2468,Z3968⟩,⟨Z735,Z1752,(R u120 Z2692 120),Z4051⟩,⟨Z1003,(R u70 Z1951 70),(R u57 Z2928 57),Z4151⟩⟩,⟨⟨(R u71 Z302 71),(R Z1373 u123 123),(R u42 Z2334 42),Z3900⟩,⟨Z575,Z1534,(R (R Z2562 u58 58) u178 178),Z3986⟩,⟨(R u65 Z830 65),Z1797,Z2760,Z4071⟩,⟨(R Z1053 u69 69),(R u71 Z2004 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1118 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u64 Z3276 64)⟩,⟨(R u1 Z379 1),Z1403,Z2394,Z3934⟩,⟨(R Z628 u69 69),(R Z1585 u96 96),(R (R Z2644 u113 113) u123 123),Z4014⟩,⟨Z926,Z1866,(R u120 Z2833 120),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z1202 120),(R Z2221 u123 123),Z3373⟩,⟨Z474,Z1456,Z2424,Z3952⟩,⟨(R u7 Z701 7),Z1705,Z2677,Z4034⟩,⟨Z982,(R u6 Z1923 6),(R u120 Z2886 120),Z4137⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1293 u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3651⟩,⟨Z527,(R u32 Z1493 32),(R Z2485 u128 128),Z3974⟩,⟨Z761,Z1769,(R (R Z2721 u61 61) u181 181),Z4056⟩,⟨Z1022,(R u7 Z1968 7),(R u122 (R u121 Z2976 121) 122),Z4156⟩⟩,⟨⟨(R u71 Z310 71),Z1377,Z2353,Z3906⟩,⟨Z579,(R u32 Z1538 32),(R (R Z2567 u58 58) u178 178),Z3992⟩,⟨Z849,(R (R Z1823 u44 44) u164 164),(R u120 Z2780 120),Z4076⟩,⟨(R u6 Z1067 6),(R Z2035 u56 56),(R (R Z3208 u125 125) u128 128),(R u6 Z1067 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u70 Z1089 70),(R u120 Z2054 120),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z315,(R u32 Z1382 32),Z2365,Z3920⟩,⟨(R Z601 u5 5),(R u32 Z1544 32),Z2594,Z4001⟩,⟨Z860,Z1837,(R u120 Z2790 120),Z4083⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u71 Z1144 71),Z2185,Z3318⟩,⟨Z424,Z1411,Z2411,Z3940⟩,⟨(R u70 Z661 70),(R u1 Z1659 1),Z2650,Z4022⟩,⟨Z935,Z1884,(R u120 Z2838 120),Z4124⟩⟩,⟨⟨Z188,(R u57 Z1226 57),Z2257,Z3385⟩,⟨Z496,(R (R Z1477 u89 89) u125 125),Z2433,Z3961⟩,⟨(R u71 Z721 71),(R Z1743 u106 106),Z2682,Z4042⟩,⟨Z992,(R u70 Z1940 70),(R (R u120 Z2907 120) u128 128),Z4142⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1346 u59 59) u155 155),(R (R Z2323 u105 105) u125 125),Z3825⟩,⟨Z560,Z1517,(R u57 Z2496 57),Z3979⟩,⟨(R Z789 u96 96),Z1780,(R (R Z2748 u113 113) u125 125),Z4062⟩,⟨Z1037,(R u71 Z1993 71),Z3052,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1099 70),(R u57 (R u42 Z2072 42) 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1388 32),(R Z2380 u106 106),Z3925⟩,⟨Z612,Z1573,(R (R Z2618 u59 59) u179 179),Z4005⟩,⟨Z898,Z1846,(R u120 Z2794 120),Z4088⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1152 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u42 Z434 42),(R Z1422 u96 96),Z2415,Z3945⟩,⟨(R u70 Z673 70),(R u65 Z1679 65),Z2657,Z4026⟩,⟨Z945,Z1892,Z2843,Z4129⟩⟩,⟨⟨(R u6 Z256 6),(R u57 Z1234 57),Z2267,Z3441⟩,⟨Z510,Z1481,Z2462,Z3965⟩,⟨(R u71 Z729 71),Z1748,(R u120 Z2686 120),Z4047⟩,⟨Z1000,(R u70 Z1947 70),(R (R u120 Z2911 120) u128 128),Z4147⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1370 u89 89) u123 123),(R (R Z2328 u105 105) u125 125),Z3896⟩,⟨Z570,(R Z1529 u96 96),Z2545,Z3983⟩,⟨(R u1 Z806 1),Z1789,Z2753,Z4068⟩,⟨Z1045,(R u71 Z2000 71),(R (R Z3103 u123 123) u128 128),Z1045⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1105,(R u57 Z2080 57),(R u64 Z3270 64)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u32 Z1393 32),Z2385,Z3929⟩,⟨Z622,Z1579,(R (R Z2641 u113 113) u123 123),Z4011⟩,⟨Z913,Z1851,Z2818,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1174 32),(R (R Z2217 u105 105) u123 123),Z3352⟩,⟨Z448,Z1428,Z2420,Z3949⟩,⟨(R u70 Z679 70),Z1696,Z2667,Z4031⟩,⟨(R Z975 u148 148),(R u6 Z1915 6),Z2849,Z4133⟩⟩,⟨⟨(R u70 Z271 70),Z1286,(R Z2273 u106 106),Z3519⟩,⟨Z521,Z1487,Z2472,Z3969⟩,⟨(R u32 Z745 32),Z1754,Z2693,Z4053⟩,⟨Z1004,Z1952,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4152⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1374 u89 89) u123 123),(R u42 Z2335 42),Z3901⟩,⟨Z576,(R u32 Z1535 32),(R (R Z2563 u58 58) u178 178),Z3987⟩,⟨(R (R Z840 u89 89) u113 113),Z1798,Z2770,Z4072⟩,⟨(R Z1054 u69 69),Z2005,(R u122 Z3201 122),(R Z1054 u69 69)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u7 Z1124 7),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u64 (R u32 Z3277 32) 64)⟩,⟨(R u65 Z396 65),Z1404,Z2395,Z3935⟩,⟨Z633,(R u64 (R u32 Z1597 32) 64),(R Z2645 u123 123),Z4016⟩,⟨Z928,Z1869,(R u120 Z2834 120),Z4110⟩⟩,⟨⟨Z161,(R Z1210 u96 96),(R (R Z2222 u105 105) u123 123),Z3375⟩,⟨Z481,Z1457,Z2425,Z3955⟩,⟨(R Z709 u143 143),(R u42 Z1707 42),(R u120 Z2678 120),Z4036⟩,⟨Z983,(R u6 Z1924 6),(R u120 Z2888 120),Z4138⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z1295 u58 58) u154 154),(R (R Z2301 u61 61) u173 173),Z3689⟩,⟨(R (R Z551 u44 44) u140 140),(R u32 Z1494 32),(R Z2486 u128 128),Z3975⟩,⟨Z769,Z1774,(R (R Z2722 u61 61) u181 181),Z4057⟩,⟨(R Z1025 u5 5),(R u7 Z1971 7),(R u122 (R u121 Z2977 121) 122),Z4157⟩⟩,⟨⟨(R u71 Z311 71),Z1378,Z2357,Z3908⟩,⟨Z580,(R u32 Z1539 32),(R u122 Z2578 122),Z3996⟩,⟨Z850,(R (R Z1824 u44 44) u164 164),(R u120 Z2781 120),Z4078⟩,⟨(R u6 Z1076 6),Z2042,Z3211,(R u6 Z1076 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u70 Z1091 70),Z2059,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u7 (R u6 Z316 6) 7),Z1384,Z2369,Z3921⟩,⟨(R Z602 u5 5),Z1546,Z2613,Z4002⟩,⟨Z863,Z1839,(R u120 Z2791 120),Z4084⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u71 Z1146 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u42 Z425 42),Z1416,Z2412,Z3941⟩,⟨(R u70 Z667 70),(R Z1661 u161 161),Z2651,Z4023⟩,⟨Z937,Z1886,(R u120 Z2839 120),Z4125⟩⟩,⟨⟨Z189,(R u57 Z1229 57),Z2258,Z3390⟩,⟨Z503,(R Z1478 u125 125),Z2434,Z3962⟩,⟨(R u71 Z723 71),(R Z1744 u106 106),Z2683,Z4043⟩,⟨Z994,(R u70 Z1941 70),(R u120 Z2908 120),Z4144⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1347 u59 59) u155 155),(R Z2324 u105 105),Z3854⟩,⟨Z561,Z1525,(R u57 Z2497 57),Z3980⟩,⟨(R Z790 u96 96),Z1783,(R Z2750 u125 125),Z4063⟩,⟨Z1039,(R u71 Z1994 71),(R u122 Z3092 122),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1100 70),(R u57 (R u42 Z2074 42) 57),(R u64 Z3265 64)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1389,(R Z2381 u106 106),Z3926⟩,⟨Z616,Z1575,(R (R Z2619 u59 59) u179 179),Z4006⟩,⟨Z902,Z1848,Z2804,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1153 71),Z2201,Z3327⟩,⟨(R u42 Z437 42),(R Z1423 u96 96),Z2416,Z3946⟩,⟨(R u70 Z674 70),(R (R Z1687 u105 105) u113 113),Z2661,Z4027⟩,⟨Z947,Z1895,Z2845,Z4130⟩⟩,⟨⟨(R u6 Z257 6),(R u57 Z1235 57),Z2268,Z3445⟩,⟨Z513,(R u32 Z1482 32),Z2463,Z3966⟩,⟨(R u71 Z730 71),Z1749,(R u120 Z2690 120),Z4048⟩,⟨Z1001,(R u70 Z1949 70),(R u57 Z2926 57),Z4148⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1371 u89 89) u123 123),Z2329,Z3897⟩,⟨Z572,(R Z1530 u96 96),Z2551,Z3984⟩,⟨(R u1 Z811 1),Z1794,Z2758,Z4069⟩,⟨Z1048,(R u71 Z2002 71),Z3158,Z1048⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1110,(R u42 Z2126 42),(R u64 (R u32 Z3271 32) 64)⟩,⟨(R u1 Z373 1),(R u32 Z1394 32),Z2388,Z3930⟩,⟨Z625,(R Z1581 u96 96),(R (R Z2642 u113 113) u123 123),Z4012⟩,⟨Z916,Z1852,Z2819,Z4106⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z1193 120),(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨Z450,(R (R Z1450 u61 61) u157 157),Z2421,Z3950⟩,⟨Z686,(R u42 Z1701 42),(R u120 Z2674 120),Z4032⟩,⟨(R Z976 u148 148),(R u6 Z1918 6),Z2850,Z4134⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1291 u58 58) u154 154),Z2276,Z3522⟩,⟨Z522,Z1488,(R Z2482 u128 128),Z3970⟩,⟨(R u32 Z751 32),Z1760,Z2697,Z4054⟩,⟨Z1008,Z1958,(R u122 (R u121 Z2973 121) 122),Z4153⟩⟩,⟨⟨(R u71 Z308 71),Z1375,(R u42 Z2336 42),Z3902⟩,⟨Z577,(R u32 Z1536 32),(R (R Z2565 u58 58) u178 178),Z3988⟩,⟨Z845,Z1799,Z2771,Z4074⟩,⟨Z1057,Z2011,(R u122 Z3202 122),Z1057⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u7 Z1127 7),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u64 (R u32 Z3280 32) 64)⟩,⟨(R u65 Z405 65),Z1405,Z2401,Z3936⟩,⟨(R u6 Z638 6),(R (R u32 Z1608 32) u160 160),(R (R Z2646 u113 113) u123 123),Z4017⟩,⟨Z929,Z1880,(R u120 Z2835 120),Z4111⟩⟩,⟨⟨Z162,(R u57 Z1220 57),Z2254,Z3380⟩,⟨Z484,Z1462,Z2427,Z3956⟩,⟨(R u71 Z714 71),(R u42 Z1710 42),(R u120 Z2679 120),Z4038⟩,⟨Z984,(R u6 Z1925 6),(R u120 Z2892 120),Z4139⟩⟩,⟨⟨(R u70 Z276 70),Z1322,Z2306,Z3749⟩,⟨(R (R Z552 u44 44) u140 140),Z1500,(R Z2487 u128 128),Z3976⟩,⟨Z772,Z1775,(R (R Z2725 u61 61) u181 181),Z4058⟩,⟨(R Z1027 u5 5),(R u7 Z1978 7),(R u122 (R u121 Z2979 121) 122),Z4159⟩⟩,⟨⟨(R u71 Z312 71),Z1379,Z2358,Z3910⟩,⟨Z590,(R u32 Z1540 32),(R u122 Z2581 122),Z3998⟩,⟨Z854,(R (R Z1825 u44 44) u164 164),(R u120 Z2782 120),Z4080⟩,⟨(R u6 Z1077 6),(R u120 Z2043 120),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z1077 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u70 Z1095 70),(R u57 (R u42 Z2067 42) 57),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1386 32),Z2371,Z3922⟩,⟨Z609,Z1571,(R (R Z2615 u59 59) u179 179),Z4003⟩,⟨Z873,Z1841,(R u120 Z2792 120),Z4085⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u71 Z1148 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3320⟩,⟨(R u42 Z431 42),Z1417,Z2413,Z3943⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),Z2655,Z4024⟩,⟨Z939,Z1889,(R u120 Z2840 120),Z4126⟩⟩,⟨⟨Z190,(R u57 Z1231 57),Z2259,Z3417⟩,⟨Z506,(R (R Z1479 u89 89) u125 125),Z2435,Z3963⟩,⟨(R u71 Z726 71),(R Z1745 u106 106),(R u120 Z2684 120),Z4045⟩,⟨Z995,(R u70 Z1944 70),(R (R u120 Z2909 120) u128 128),Z4145⟩⟩,⟨⟨(R u7 Z285 7),Z1353,(R (R Z2325 u105 105) u125 125),Z3866⟩,⟨Z563,Z1526,(R u57 Z2499 57),Z3981⟩,⟨(R u1 Z795 1),Z1784,(R (R Z2751 u113 113) u125 125),Z4065⟩,⟨Z1041,(R u71 Z1997 71),(R u122 Z3093 122),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1102 70),(R u57 Z2076 57),(R u64 Z3267 64)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1390,Z2382,Z3927⟩,⟨Z618,Z1576,Z2627,Z4009⟩,⟨Z905,Z1849,Z2806,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1155 71),Z2203,Z3328⟩,⟨(R u42 Z440 42),(R Z1424 u96 96),Z2418,Z3947⟩,⟨(R u70 Z676 70),Z1693,Z2662,Z4029⟩,⟨Z951,(R Z1900 u69 69),Z2846,Z4131⟩⟩,⟨⟨(R u6 Z263 6),Z1269,Z2269,Z3470⟩,⟨Z516,(R u32 Z1483 32),Z2466,Z3967⟩,⟨(R u71 Z732 71),Z1751,(R u120 Z2691 120),Z4049⟩,⟨Z1002,(R u70 Z1950 70),(R u57 Z2927 57),Z4150⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1372 u89 89) u123 123),(R u42 Z2330 42),Z3898⟩,⟨Z574,(R Z1533 u96 96),Z2560,Z3985⟩,⟨(R u65 Z824 65),Z1795,Z2759,Z4070⟩,⟨(R Z1051 u69 69),(R u71 Z2003 71),(R u64 Z3172 64),(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1116 7),(R u42 Z2135 42),(R u64 (R u32 Z3274 32) 64)⟩,⟨(R u1 Z376 1),Z1395,Z2393,Z3933⟩,⟨(R Z627 u69 69),(R Z1584 u96 96),(R Z2643 u113 113),Z4013⟩,⟨Z925,Z1860,(R Z2830 u56 56),Z4107⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1196 120),(R (R Z2220 u105 105) u123 123),Z3372⟩,⟨(R Z472 u106 106),(R (R Z1451 u61 61) u157 157),Z2422,Z3951⟩,⟨(R u7 Z697 7),(R u42 Z1704 42),Z2676,Z4033⟩,⟨(R Z977 u148 148),(R u6 Z1920 6),Z2858,Z4135⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1292 u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3613⟩,⟨Z526,(R u32 Z1492 32),(R Z2484 u128 128),Z3973⟩,⟨(R u32 Z758 32),Z1763,Z2700,Z4055⟩,⟨Z1013,(R u7 Z1967 7),(R u122 (R u121 Z2974 121) 122),Z4155⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1376 32),(R u42 Z2341 42),Z3904⟩,⟨Z578,(R u32 Z1537 32),(R (R Z2566 u58 58) u178 178),Z3991⟩,⟨Z847,(R (R Z1820 u44 44) u164 164),(R Z2777 u56 56),Z4075⟩,⟨(R u6 Z1063 6),(R Z2034 u56 56),(R u122 Z3203 122),(R u6 Z1063 6)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1139 71),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u64 (R u32 Z3283 32) 64)⟩,⟨(R (R Z417 u89 89) u105 105),Z1409,Z2409,Z3937⟩,⟨(R u6 Z650 6),(R u1 Z1644 1),Z2647,Z4018⟩,⟨Z931,Z1881,(R u120 Z2836 120),Z4112⟩⟩,⟨⟨Z164,(R u57 Z1223 57),Z2255,Z3382⟩,⟨Z490,Z1468,Z2430,Z3959⟩,⟨(R u71 Z717 71),Z1720,(R u120 Z2680 120),Z4039⟩,⟨Z986,(R u70 Z1935 70),(R u120 Z2897 120),Z4140⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1344 u59 59) u155 155),Z2311,Z3817⟩,⟨(R (R Z553 u44 44) u140 140),Z1514,(R u57 Z2490 57),Z3977⟩,⟨Z778,Z1777,(R (R Z2726 u61 61) u181 181),Z4060⟩,⟨Z1032,(R u71 Z1988 71),(R u122 (R u121 Z2981 121) 122),Z4160⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1380 32),Z2359,Z3912⟩,⟨Z596,(R u32 Z1541 32),Z2583,Z3999⟩,⟨Z856,Z1828,(R u120 Z2783 120),Z4081⟩,⟨(R Z1079 u150 150),(R u120 Z2045 120),Z3257,(R Z1079 u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449359 ok2449359)
