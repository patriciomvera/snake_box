import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (lf 12550791339) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 954862087519248530) (lf 3309933) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170899) (lf 6107586579) (lf 9298240007367613317292)) (node (node (lf 14832345243) (lf 1474612) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 53332555817037) (lf 2023635)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 1153045214564942032) (lf 1153061708849987774))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 14027432133) (lf 16175145189)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 120960574963908) (lf 132507192058063)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 121510733455565) (lf 141303956299961)) (node (lf 96218610196643) (lf 15235342531) (lf 15369789603) (lf 1157564758855909600))) (node (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 14027448519) (lf 16040878251)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 991329) (lf 62129722695761)) (node (node (lf 123156108132504) (lf 1785946) (lf 123156108132504) (lf 123156108132504)) (lf 68723570860077) (lf 1826911) (lf 1711436586065690716)) (node (lf 26940786663461) (lf 15369674949) (lf 128108474179749) (lf 3211529))) (node (node (node (lf 29139004497941) (lf 3277149) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 16174948559) (lf 16175177957)) (node (node (lf 837756402579759250) (lf 139648178307096) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 122610379350219) (lf 141303419347121)) (node (node (lf 1351717) (lf 123159932829786) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 140202699612367) (lf 1720444884832075838)) (node (lf 101716705222793) (lf 14027366537) (lf 131407277777063) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 981897982156300482) (lf 66527500738601)) (node (node (lf 3691192343) (lf 3441009) (lf 3691192343) (lf 3691192343)) (lf 12550824099) (lf 14698569923) (lf 62129856897071)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (lf 1116994424628641944) (lf 68725718605901) (lf 1728691)) (node (node (lf 1026919682631049378) (lf 138553901154406) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019320927797406) (lf 1153045214564843680) (lf 141304359002353))) (node (node (node (lf 385055) (lf 3391803) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 15906480325) (lf 15638241449)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163571364) (lf 990909030104334484) (lf 17114718439)) (node (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 139103053766813) (lf 1153058410315186360)) (node (lf 127005338443943) (lf 1613893) (lf 1859779) (lf 3195139))) (node (node (node (lf 12013707411) (lf 3342673) (lf 12013707411) (lf 12013707411)) (lf 16040452267) (lf 14966972619) (lf 130857723248810)) (node (node (lf 10404224882845128286226) (lf 98966247473176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 8120868889) (lf 13577312605488510795824)) (node (node (lf 2886000675) (lf 1966192) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 69825498701903) (lf 1711436585126035516)) (node (lf 57728185999397) (lf 6912794691) (lf 1044961022799544484) (lf 3244301))) (node (node (node (lf 99516071190675) (lf 3162467) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 132506252353741) (lf 16980484325)) (node (node (lf 2214830107) (lf 1376296) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 55528894308389) (lf 136354072559706) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 1144037465621479582) (lf 141304358953199)) (node (lf 8560118005452542083208) (lf 114362498449544) (lf 131407143297191) (lf 3195163)))) (node (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 5436448837) (lf 128108608659625)) (node (node (lf 87421443301523) (lf 3391859) (lf 87421443301523) (lf 87421443301523)) (lf 33538661834789) (lf 51132995624981) (lf 69826438291503)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 68725987057693) (lf 16712130743)) (node (node (lf 56627600613411) (lf 139654083887216) (lf 56627600613411) (lf 56627600613411)) (lf 6644359235) (lf 6778806339) (lf 141304358904033))) (node (node (node (lf 1433759) (lf 3178813) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 6376005711) (lf 16712016041)) (node (node (lf 88520954912905) (lf 3441021) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 778311) (lf 17114718383)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 139103322218701) (lf 8523849851)) (node (lf 127005875298467) (lf 1459221259950268482) (lf 13134568226422340206660) (lf 3285391))) (node (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715651750) (lf 16040845519) (lf 1941613)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651925142) (lf 52233044189211) (lf 141303419363565)) (node (node (lf 12013838499) (lf 119860995244116) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 69825364451359) (lf 140754468831452)) (node (lf 89464347826474012186542088) (lf 15503777987) (lf 61029942616163) (lf 3162383))) (node (node (node (lf 117110136283283) (lf 3391845) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 696403) (lf 16980484269)) (node (node (lf 2214830101) (lf 125355600674856) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 120410684874907) (lf 9445818464106941382832)) (node (node (lf 99517145063587) (lf 126458870415456) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719070832476190) (lf 6510338141) (lf 141304358887615)) (node (lf 1342097980676988962) (lf 1663051) (lf 9076843046387410583718) (lf 3178785)))) (node (node (node (node (lf 368669) (lf 3424565) (lf 368669) (lf 368669)) (lf 12684992683) (lf 14027432139) (lf 16712016103)) (node (node (lf 86871620378770) (lf 3252619) (lf 86871620378770) (lf 86871620378770)) (lf 11363464594523139899412) (lf 121510330785989) (lf 17114734831)) (node (node (lf 4228112407) (lf 116560447045686) (lf 4228112407) (lf 4228112407)) (lf 94905178124557991190806554) (lf 123709890978005) (lf 1144050661371723958)) (node (lf 56628540137507) (lf 14161584323) (lf 13060754226330580041762) (lf 141303956250849))) (node (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 7449731143) (lf 15906660555)) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437233557518980268054) (lf 1540282755110715414) (lf 1974385)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 8265136760400524181660) (lf 8523833403)) (node (lf 1035927981128999074) (lf 125907840311491) (lf 130307766132963) (lf 3482023))) (node (node (node (lf 1220629) (lf 3359067) (lf 1220629) (lf 1220629)) (lf 1369121227842879528) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 104576584825608357357895706) (lf 132507192074417)) (node (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 140202833862875) (lf 1153060608667254972)) (node (lf 128105521160359) (lf 14027382981) (lf 13208364209916567371814) (lf 3293455))) (node (node (node (lf 117110136348821) (lf 3359079) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 745555) (lf 139104396091597)) (node (node (lf 85837127663781805736280084) (lf 138549740404776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614297241) (lf 990912328639266970) (lf 811091)) (node (node (lf 125906229436579) (lf 139653010145376) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 141302345490641) (lf 140204310257855)) (node (lf 11611234467) (lf 113813212455107) (lf 62129454243941) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3522857) (lf 548883) (lf 548883)) (lf 12550758563) (lf 13893198019) (lf 66527500754985)) (node (node (lf 954862087519273109) (lf 3285391) (lf 954862087519273109) (lf 954862087519273109)) (lf 12550856883) (lf 14698586323) (lf 1957999)) (node (node (lf 10805813397) (lf 116560312827956) (lf 10805813397) (lf 10805813397)) (lf 833265998702641304) (lf 68725987057755) (lf 2023603)) (node (node (lf 810742502202319010) (lf 139653278580836) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019321196298414) (lf 1013431976714698912) (lf 1153061708313116862))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 14832771277) (lf 132506789388457)) (node (node (lf 1677893641) (lf 3473785) (lf 1677893641) (lf 1677893641)) (lf 103916265447573) (lf 990909030104334484) (lf 132507192058031)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 139103053766869) (lf 136905775456441)) (node (lf 100616656707747) (lf 14161633475) (lf 1892579) (lf 1157563659344281824))) (node (node (node (lf 5570256915) (lf 3457359) (lf 5570256915) (lf 5570256915)) (lf 16040468655) (lf 14966989007) (lf 16040681643)) (node (node (lf 50031738724379) (lf 3506559) (lf 50031738724379) (lf 50031738724379)) (lf 135802505339063) (lf 794649) (lf 62129722499121)) (node (node (lf 1335331) (lf 1835104) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 6510338139) (lf 1711436586065690684)) (node (lf 31338833174565) (lf 125908377247941) (lf 130307497435301) (lf 3227913))) (node (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849705) (lf 132506252353743) (lf 16980517101)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 122610379350171) (lf 141303419314385)) (node (node (lf 29139809902627) (lf 125358956118106) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022027194524) (lf 140202699612319) (lf 1720444884831944766)) (node (lf 6789194545579406164104) (lf 15637979273) (lf 135805324288167) (lf 3211543)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 1679437) (lf 66528037642281)) (node (node (lf 3691175955) (lf 3457393) (lf 3691175955) (lf 3691175955)) (lf 12550824083) (lf 14698569875) (lf 69826572574799)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 1116994424494424216) (lf 68725718605853) (lf 135255098540210)) (node (node (lf 1026919682631073957) (lf 139653412798566) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1597507) (lf 1153045214430625952) (lf 141304359002337))) (node (node (node (lf 647199) (lf 3440955) (lf 647199) (lf 647199)) (lf 1433647) (lf 15906611405) (lf 16712081641)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 120960574849172) (lf 16040911055)) (node (node (lf 14966579355) (lf 1523770) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 123709890928845) (lf 140754200477880)) (node (lf 127005875314855) (lf 55531042021443) (lf 1859747) (lf 3219847))) (node (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 16040714443) (lf 130857723052202)) (node (node (lf 10404368998033204142098) (lf 100065759117336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802505322663) (lf 8120967193) (lf 13577312605488242360368)) (node (node (lf 6644129827) (lf 2031736) (lf 6644129827) (lf 6644129827)) (lf 11658900734477227884572) (lf 69825498701855) (lf 141304224653533)) (node (lf 57728186064937) (lf 6912860231) (lf 1062975421309026468) (lf 3260685))) (node (node (node (lf 117108257235091) (lf 3195235) (lf 117108257235091) (lf 117108257235091)) (lf 131953275027628) (lf 16175079633) (lf 15906676941)) (node (node (lf 1946378261) (lf 116559507521576) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 122610245066955) (lf 9445818464107210014896)) (node (node (lf 55528894341157) (lf 138553095848026) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 1144037465621381278) (lf 141304358953183)) (node (lf 8560118009301034123400) (lf 127556637982856) (lf 9076870068535266394310) (lf 3244315)))) (node (node (node (node (lf 17716936713) (lf 3309873) (lf 17716936713) (lf 17716936713)) (lf 7315365933) (lf 6241787981) (lf 136905372803303)) (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 6241820693) (lf 13503521126143398363182)) (node (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 68725718556749) (lf 17114783975)) (node (node (lf 30239724216359) (lf 138555109113976) (lf 30239724216359) (lf 30239724216359)) (lf 6644392003) (lf 6778806307) (lf 141304224751857))) (node (node (node (lf 1695903) (lf 3277117) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 7449747535) (lf 9150666052579048063144)) (node (node (lf 101715631349909) (lf 3473789) (lf 101715631349909) (lf 101715631349909)) (lf 1499191) (lf 581655) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 139103322218653) (lf 8389615707)) (node (lf 127005875364007) (lf 14295802051) (lf 13134568226422340206628) (lf 3293443))) (node (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (lf 9076626847213796245654) (lf 51133398278171) (lf 132507192107217)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 8523604047) (lf 140754468831420)) (node (lf 89464347826477860678582280) (lf 15503843527) (lf 61029808365607) (lf 3211535))) (node (node (node (lf 99516339658901) (lf 3424613) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 6107603027) (lf 139104396091621)) (node (node (lf 4093878293) (lf 126455112319016) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 999920078253867210) (lf 9445818463007429755056)) (node (node (lf 125905424130211) (lf 131956428636256) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309487) (lf 53332690051153) (lf 141304358756543)) (node (lf 102816082665643) (lf 50032947060803) (lf 9076870068535266164902) (lf 3227941)))) (node (node (node (node (lf 630813) (lf 3473717) (lf 630813) (lf 630813)) (lf 15906218155) (lf 13758980293) (lf 136904835915945)) (node (node (lf 100065759912082) (lf 3375481) (lf 100065759912082) (lf 100065759912082)) (lf 11363464596172608667668) (lf 121510330785941) (lf 16175194319)) (node (node (lf 6375596055) (lf 119858981978166) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 123709890977997) (lf 2039929)) (node (lf 56628540203047) (lf 15235326147) (lf 15504023779) (lf 1157564759124410608))) (node (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 7449862223) (lf 15906660523)) (node (node (lf 828746454143238280) (lf 3383707) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835849238) (lf 794709) (lf 62129856946281)) (node (node (lf 123705863938201) (lf 138550948364346) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 9298167940976811278492) (lf 8255135803)) (node (lf 1035927981531660455) (lf 125908377182403) (lf 128108474425541) (lf 3547567))) (node (node (node (lf 29138736029715) (lf 3391835) (lf 29138736029715) (lf 29138736029715)) (lf 1369155862660497452) (lf 1513262256791076940) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 131951596797976) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 104576584816600607743361050) (lf 141303419363537)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 851282596235411612) (lf 123710025195679) (lf 2089087)) (node (lf 101716168319113) (lf 15637995717) (lf 13208337187768711561254) (lf 3178773))) (node (node (node (lf 810733705035423890) (lf 3408231) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282405043) (lf 680003) (lf 139104396091565)) (node (node (lf 10805813403) (lf 139649252048936) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 999919527894007962) (lf 811059)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 141302345490593) (lf 140203773386943)) (node (lf 12550774955) (lf 13893214411) (lf 66527500755045) (lf 3375401))))) (node (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 14698537163) (lf 66528037642341)) (node (node (lf 1237015) (lf 3309935) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 14295916739) (lf 69826572574823)) (node (node (lf 12684894365) (lf 119858847760436) (lf 12684894365) (lf 12684894365)) (lf 1116994424628740264) (lf 53332555816989) (lf 1859795)) (node (node (lf 1026915284316102818) (lf 131956831289446) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019321196298398) (lf 1153045214564941984) (lf 1148553160883421374))) (node (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 15906513101) (lf 16712016101)) (node (node (lf 3825410069) (lf 3539321) (lf 3825410069) (lf 3825410069)) (lf 101716973625493) (lf 120960574963860) (lf 140203907735759)) (node (node (lf 14966595743) (lf 136351656640566) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 121510733455517) (lf 141303956185273)) (node (lf 127004935774371) (lf 15235375299) (lf 15504007363) (lf 3162371))) (node (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 16040730831) (lf 15235375275)) (node (node (lf 50031738740763) (lf 3539327) (lf 50031738740763) (lf 50031738740763)) (lf 135802102669479) (lf 991257) (lf 13577312605488510992464)) (node (node (lf 2885984291) (lf 1867876) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 69825498701915) (lf 1711436586065559612)) (node (lf 31339370061861) (lf 1026937276964839618) (lf 1062977070778040516) (lf 3178765))) (node (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 15101206733) (lf 16175177933)) (node (node (lf 981886983818403986) (lf 100066832859176) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136281) (lf 121510733439179) (lf 141303419314353)) (node (node (lf 55528894275619) (lf 126458467762266) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 1144037465621479630) (lf 1720444884026638398)) (node (lf 8560118009301034123428) (lf 15638077577) (lf 128108608413863) (lf 3277079)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 5167996997) (lf 136904835916005)) (node (node (lf 3691241495) (lf 3482023) (lf 3691241495) (lf 3691241495)) (lf 1482805) (lf 981901281160872082) (lf 69826572574767)) (node (node (lf 14832607389) (lf 131953475846196) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 68725987057749) (lf 17114800375)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 1859683) (lf 141304358969585))) (node (node (node (lf 647215) (lf 3506491) (lf 647215) (lf 647215)) (lf 3288719399) (lf 8707854109071898132676) (lf 136905372803241)) (node (node (lf 101715631349911) (lf 3391869) (lf 101715631349911) (lf 101715631349911)) (lf 828761849185206420) (lf 778323) (lf 16040911023)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 139103322218709) (lf 136905708339384)) (node (lf 100617059360931) (lf 55531042086981) (lf 1876069) (lf 3227907))) (node (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 14966972615) (lf 129757540335786)) (node (node (lf 87421711769747) (lf 102264782405656) (lf 87421711769747) (lf 87421711769747)) (lf 7010591510958326464662) (lf 1549304248956256280) (lf 13577312604388730732592)) (node (node (lf 11208532131) (lf 2064508) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 8523604059) (lf 141304224653501)) (node (lf 89462576903014139050622984) (lf 1468229558850871362) (lf 1062977070777794724) (lf 3293453))) (node (node (node (lf 99516339626131) (lf 3309923) (lf 99516339626131) (lf 99516339626131)) (lf 131953275027624) (lf 1080987069898670284) (lf 15906676909)) (node (node (lf 4093878299) (lf 119858042454056) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 122610245066907) (lf 8892402629997261095088)) (node (node (lf 10773348923201055662114) (lf 139652607492186) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216672815) (lf 1144036915530023070) (lf 141304358953151)) (node (lf 8560118009301034107016) (lf 127557309087880) (lf 9076870068535266394278) (lf 3277083)))) (node (node (node (node (lf 11342651529) (lf 3375413) (lf 11342651529) (lf 11342651529)) (lf 11879686315) (lf 6241755205) (lf 16175145191)) (node (node (lf 100615985504407) (lf 3473779) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608782356) (lf 5704818709) (lf 13503584176538181550126)) (node (node (lf 4228112411) (lf 102266795671606) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665754) (lf 68725718556701) (lf 17114783927)) (node (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 6913024067) (lf 141304224751841))) (node (node (node (lf 1695919) (lf 3277119) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 7449731147) (lf 16040960203)) (node (node (lf 101715094446217) (lf 3506557) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835947558) (lf 5570617367) (lf 140203773452463)) (node (node (lf 1297054836638056472) (lf 126456320278586) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 846779546229620890) (lf 139103053717709) (lf 8389615675)) (node (lf 819750800968704162) (lf 15369543875) (lf 13134550210374361710628) (lf 3416479))) (node (node (node (lf 14161240211) (lf 3227993) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 1712209) (lf 62129722662989)) (node (node (lf 120407060603027) (lf 123155503644696) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651826838) (lf 104576584825608357357961290) (lf 132507192107185)) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 8523603999) (lf 140754468700348)) (node (lf 89464347826477860678565896) (lf 127007486173379) (lf 56631493189671) (lf 3244303))) (node (node (node (lf 117108525703317) (lf 3457381) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 5704933443) (lf 132507057823949)) (node (node (lf 6241361941) (lf 131952670539816) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 999920078253867162) (lf 1007715)) (node (node (lf 99517413499043) (lf 136354475212896) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 12986944728738600452128) (lf 140204310388959)) (node (lf 11745468587) (lf 50033081278531) (lf 9076870067985174806694) (lf 3309861)))) (node (node (node (node (lf 630829) (lf 3522869) (lf 630829) (lf 630829)) (lf 11879686309) (lf 14832738507) (lf 15638257833)) (node (node (lf 100066162573463) (lf 3408249) (lf 100066162573463) (lf 100066162573463)) (lf 101716973740181) (lf 117112149942421) (lf 16175194287)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 139103322218715) (lf 206716307046456)) (node (lf 10846928735012546469922) (lf 13624729795) (lf 1876195) (lf 1157564759124410592))) (node (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 11879702699) (lf 100949364644900102929465414) (lf 15906463915)) (node (node (lf 828750302635278472) (lf 3408255) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579116744491030) (lf 991317) (lf 62129856946257)) (node (node (lf 88521290514584) (lf 139650460008506) (lf 88521290514584) (lf 88521290514584)) (lf 33539064504349) (lf 9298154428528259072156) (lf 2072701)) (node (lf 1035927981531652258) (lf 14295867589) (lf 130307766132933) (lf 3383707))) (node (node (node (lf 29139004465171) (lf 3440987) (lf 29139004465171) (lf 29139004465171)) (lf 1369155862660481064) (lf 14027448525) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 136349643374616) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 104576584825607806998102042) (lf 141303419347177)) (node (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 1135011022429913260) (lf 140202833862863) (lf 69826438225983)) (node (lf 128105521160357) (lf 13356277897) (lf 13208364209916567142438) (lf 3195157))) (node (node (node (lf 954848893111279762) (lf 3424615) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550840499) (lf 679955) (lf 139104127590605)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 1810525) (lf 1666398938913718322)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 141302345474257) (lf 1153061708850118878)) (node (lf 102816082649251) (lf 13758980291) (lf 57731273498665) (lf 3408169))))) (node (node (node (node (node (lf 141841429446674) (lf 3195179) (lf 141841429446674) (lf 141841429446674)) (lf 3020251173) (lf 14698504387) (lf 62129454227497)) (node (node (lf 30238650343447) (lf 3408241) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 14295916691) (lf 62129856897103)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 1116994424628740248) (lf 68725718605909) (lf 1859763)) (node (node (lf 1026919682362613922) (lf 136354877866086) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019321196232862) (lf 9445746397716005126304) (lf 141304359002361))) (node (node (node (lf 13691617436) (lf 3359035) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 14832738501) (lf 136904835899561)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 117112082825364) (lf 140203907735727)) (node (node (lf 10671579287) (lf 138550679928886) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 139103053766861) (lf 140754200477928)) (node (lf 100617059377319) (lf 8338874188302428700867) (lf 15504007331) (lf 3187075))) (node (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 13893198023) (lf 130857723248842)) (node (node (lf 50031738707987) (lf 92369177608216) (lf 50031738707987) (lf 50031738707987)) (lf 135802102669463) (lf 6510256153) (lf 13577312605488510992432)) (node (node (lf 6644080675) (lf 1884262) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 8523620447) (lf 14020088513050138345532)) (node (lf 57727649128485) (lf 1630279) (lf 1062977070778040484) (lf 3195149))) (node (node (node (lf 10182981046451145187346) (lf 3514795) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318457409704) (lf 16174948557) (lf 16175177901)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 121510733439131) (lf 141303419117745)) (node (node (lf 29140078370853) (lf 131956025983066) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 1008928926708908190) (lf 14093884496544365527102)) (node (lf 8560081976655523119240) (lf 127557309087940) (lf 135805726941351) (lf 3162395)))) (node (node (node (node (lf 13020446866) (lf 3178801) (lf 13020446866) (lf 13020446866)) (lf 4094009381) (lf 7315497035) (lf 15638257893)) (node (node (lf 10256632915856673923090) (lf 3359091) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 33538930286643) (lf 1744981) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 68725987057741) (lf 16712130791)) (node (node (lf 30239321546787) (lf 138554572243056) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 6913040483) (lf 141304358969569))) (node (node (node (lf 148439304618014) (lf 3522875) (lf 148439304618014) (lf 148439304618014)) (lf 4228259887) (lf 5436465223) (lf 16175145129)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (lf 846776247694688404) (lf 680007) (lf 17114718415)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 123709890928797) (lf 140754200363192)) (node (lf 127005338427555) (lf 1459212463857246274) (lf 59930162520101) (lf 3260675))) (node (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 16040714439) (lf 130857051963562)) (node (node (lf 102815008792731) (lf 1245208) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925158) (lf 1794139) (lf 132507192107241)) (node (node (lf 11476967587) (lf 2080894) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 69825364451407) (lf 141304224522429)) (node (lf 89464347826477860678582308) (lf 13893165251) (lf 1892455) (lf 3326221))) (node (node (node (lf 117108525670547) (lf 3375461) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 1728595) (lf 16980484301)) (node (node (lf 6241361947) (lf 123156577386536) (lf 6241361947) (lf 6241361947)) (lf 101717107974313) (lf 122610245001371) (lf 9445818464107209818288)) (node (node (lf 95119098552483) (lf 125359358771296) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672799) (lf 1843297) (lf 141304358887647)) (node (lf 1400875) (lf 127557309071496) (lf 8781695141208057757862) (lf 3490077)))) (node (node (node (node (lf 11275534473) (lf 3391797) (lf 11275534473) (lf 11275534473)) (lf 11611234469) (lf 7315628109) (lf 132506789404841)) (node (node (lf 100615985488019) (lf 3539315) (lf 100615985488019) (lf 100615985488019)) (lf 11363446580124630417428) (lf 12544200348022960848916) (lf 16175194343)) (node (node (lf 6375596059) (lf 1490998) (lf 6375596059) (lf 6375596059)) (lf 94905178115550791936065562) (lf 105180088500219139439820828) (lf 16577781943)) (node (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (lf 13624713411) (lf 6913024035) (lf 141304224686305))) (node (node (node (lf 13825851550) (lf 3350935) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 6375989319) (lf 16040960171)) (node (node (lf 101715631349897) (lf 3539325) (lf 101715631349897) (lf 101715631349897)) (lf 11437260579666835947542) (lf 6375923735) (lf 9372026984762097385646)) (node (node (lf 123705863954589) (lf 131953878499386) (lf 123705863954589) (lf 123705863954589)) (lf 855786745484361882) (lf 139103053717661) (lf 8523833435)) (node (lf 1035923583082487970) (lf 117111747289283) (lf 13134568226422339960868) (lf 3449251))) (node (node (node (lf 7748434236364146507923) (lf 3293529) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 62128917192783) (lf 68727060930637)) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (lf 9076653868811560468630) (lf 104576584825608357357961242) (lf 141303419363561)) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 123710025195727) (lf 139104060407996)) (node (lf 101716168335497) (lf 126457663250626) (lf 13208364209916567371846) (lf 3260687))) (node (node (node (lf 117110136316053) (lf 3539301) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5704933395) (lf 132507057823917)) (node (node (lf 6241624093) (lf 136350717116456) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 999920078253801626) (lf 1007667)) (node (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 141302345490653) (lf 140204310388927)) (node (lf 102815948431523) (lf 1486230763086635074) (lf 1908841) (lf 3227943)))) (node (node (node (node (lf 147339658756124) (lf 3359031) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 15906480331) (lf 136905372803301)) (node (node (lf 100066162565266) (lf 3424633) (lf 100066162565266) (lf 100066162565266)) (lf 103915996995733) (lf 121510330671253) (lf 140203907735783)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 123709890977949) (lf 141303956300009)) (node (lf 10847144912193109418018) (lf 14161600707) (lf 15369789635) (lf 1157564759124345056))) (node (node (node (lf 5570207763) (lf 3227975) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 14027448523) (lf 16040878283)) (node (node (lf 828750302635262088) (lf 3441023) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015777091751) (lf 696345) (lf 62129856946225)) (node (node (lf 123156108132508) (lf 1736788) (lf 123156108132508) (lf 123156108132508)) (lf 68723570860085) (lf 9298167940976408625308) (lf 68726792364093)) (node (lf 1384489) (lf 15369609413) (lf 130307766132901) (lf 3178761))) (node (node (node (lf 46732801122323) (lf 3490139) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 15101206735) (lf 13429734148748914294828)) (node (node (lf 120409073868947) (lf 138548666662936) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 122610379350227) (lf 132507057856721)) (node (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022429913244) (lf 140202833862815) (lf 1720444884832075870)) (node (lf 128104447385737) (lf 15638077637) (lf 135805726957799) (lf 3227925))) (node (node (node (lf 954862087250813074) (lf 3457383) (lf 954862087250813074) (lf 954862087250813074)) (lf 12148170915) (lf 6107586627) (lf 139104127590573)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 53332555817045) (lf 2023651)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 141302345375905) (lf 1153061708850118846)) (node (lf 11745452195) (lf 14698520779) (lf 66528037642343) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42403e489191221bf2353c6a706f21dfa5a6c2630d4e1bc25a5c21f06b52d2613982711229291e0b48a47154d1f4645387d0948f291c1494aa58bae2a942d84b47821229ca5a2c7a30ef92d0e28e899a8fcb00bc04787d711061f925a0c27305252cd63c38b3494ab1c3452a4b3f8e622b4a59ec65116771cc43a04b398bf216c259bc2a50b912cd6386877c909b22844264b338d521df2439c8a110e52cb659688c09663191427d4af18b1e17f45784b2f8e62194c5418b070e81209641c8824965b21fc2eb4b2b8c8a0cda029c05301c12ca613d870a964f0a0c3854b258d061922591c169052d290e521875e94ef1c3c53b4b218e1e18643934b1f8bf22a0c5718762963b1c3c58dc6190e592c660d285ec962f0d941674b1584fa2a82589c60d0bd92c4646086cb111722344454b0f8c422a1a246c009001a12323eac7d5005d21964338864961b1c2420389d5065a13ea585c6530b612c2639a833f0e891dd63ba864693970ddc3bf47f1800e272c3f847a7935a194c3d34b0790f222aa582c6b70c8d2c0e13e8330960301dc05f4aff95561d1257ec74115561d7a57dc7a70e39288e2d58a2295f3030426b4af786ca1dfa4f2c05913c92bd603882ae95e70c1403b8308954f05a4516481f954e207a578c1690b692bbe320833695db07043634aeb8ca216c250bca17005d2ba60cb85d88f6b065c37e85d90f6a2242573c2b515cb22fc411c8a110452b8e45f887d914221f2570c5a30c8d29d63888a7495bf0ce41494add8916038256dca190b652b660d885f495af14743aa4ad58f121d42569c5470ebd26d64da887295a319443ab47a991521ea24ecc9d9005d26de0308294913f18742f547c58f8a007a3d3c9b7113d1e963d387a4959f018c14a4693805e1a4c3ec886311090d7e1cb841b07890d761af802106b92b3624184f491731d543a9853714e51ef6398874511561ef445c89be959706ac0f54ac9884a10842e24ac78d462b160d785ec9587286c2044ac1884e0f1255fc6a30de12af62cd85c893eb14a44fa4abb87a617aa55cc0750a5e12aa40ec8a30e391eee40e87bb0e392ade37982430dd12ad6112802695670f042554ab18446009a557c2ff0e552ab63a08aab948222aa554c69914392a9e45d886e90a72284429484f9176213a552c87910dd20d63eb888310692a8e0bf86230b8d2a862ce870a953f05fc311859d0cc2171a418c43110612a7624f82ae8f771eec4524a9b8e221caa54cc33f06292a5e3838648952b037c27d4a9384e20a5a548c2f30e592a3e1a88756951b037c19b46758cea009a401c7bb10052a2e347875e8fff22843ff4a89950a1d12543c3c10b8929ce33c8a72950b26d440c4a838d0a163c2eb4a818b1e176a53fc58f0d0a17e42ec4a7d85060ddc1984a7b8a8e1d8a53cc24b006d29de309872694eb0bcc395483188661d7a1a5c8310695205e457881690e322bc4384a738cf6009a538c62b0e4d29be2958a6d877a12823dbc7b7113d1f9e45387e6949318c45244a6b8ec610ec3b047d3805e032c3e987e991521fa2534c6530bf228b2533c40709f129961a8833094c7228c43f85d894c30f0c01348018e2209ec17982d08f731ee44004a5f876e128252ec67f004d296e40a87bd11721d7a34fc69f0efd29663a28a57913a22b645788ac94ab1e3439347b58f6a21ea529c46b0b11293e2418a4e94a3101c27d4a4f8a3213d2526c7bb1039292e44e88af102e0a5a425c8af1095292617e872c948f21d440d4a458a5a1282521c89b148322ec45c47b18f62032a51fc5030e8928f63d3880503e11fde44c87f694770c4c413c7bd104d28e63068726946f19a43a94a178faa20fe44c883e8f5700bc3e987ab100e07c2405ca17102d1ec63f687b1101607c251ac27b0e220bcc1694a338f321c9a518c273067e0a4a43cc8bb10f128be2138026945b163c2d94a2b821a14ec20e842b0c99286e20e8a1a945317242e384290cee009a513c44f143d289635a844f006d288e101864e94431c3c3854a1f849e00da50ec70d0f1a1df23fdc87911761fea50dc41f0ea10c8e384832309e928664388a17915e227243fc88d10fd2856027870a942704341984a11866204c427a4a0f81be13d243ac7b910e9283604482b69417065c15a4a098ac6281e2b08036940b1c4c501c5a30e15280637f864693ff18c439349fd8b9617143138182939b001c0b589cc93f713e44fcc48b13ef122400749f58a4e009a4f9c355138527c61aa89ef86a6009a4f6c28913d70a2c00749e98c92193c11389e7883e009a4f2c3a9094d278e06b89c293c31c343c3878093bf0ffc01349dd8d62276e357803693b31f4c4ebc01f0f8f1eac3e347a58f4a001a4eac5a9080e19324e9c5a913a316ac00749cf800e273600f87a5114e1f124e5c8a70f49272615a89c79136271645d881e938719c43378026938310142b084f2935f1c1c38189ae937f0d9c3b049bd800e00bc3d488a90fa526ee3e9802e93731bf43298893136f1d044dac7b7116126ce1cd83970c8d26c62ff871c935f06ac2f849ad8c0a1c724d5c3bb094d26a603b84a6934f0f0425049a585b20aa44d1c91705be24024d0c9a112fe261c2fc898c934326844bd85ff12f926862fd86051309267e260896e9337266c4cec4bd0982254a4cdc95b097625d24ccc0fd004d) (ReplayFast.packedGroup 6 0x60a632c33b02ce0a4a61cc6691872318e5ab875098b7120423f80c5137930e633f859d0ea6088c10c85cb0c9219341dd844b15852fd65fa8c3918b631864ae84bb12ed316e62d899a98bf25e425d895e98b7189462cc59d0cd21d443a985c5084e043429c4c3997ea307461c8c4518b6244447c89970c4a2c8462c8989124e31765f8836705b6065c572cae51835316e1e086250e4e1bfc38085c90b8a2f3c33e8ab498b31c443934c578196019c3ef87ea98ab0d9c15b4c53917a1d7a628c59b0c1a1c3c2f54c4f932a13044bc4c4d8982250a625c59b0b892fd64a28bf5188931264bb84c11325311e1b5836913b131164a18c438982252a5facc1d128211e4621890709862324590890b0b1e285c4898c3911fa2fd413c8c2a988711e44a184c3129e09cc61c8c3f17ea22fc421858f18832c844a34bf598722fd261fc7110e560be44674a178e220be439543cd86d21d7c21c8a17079930f6139885a98771c343c04c29926212ec49640c99852032261cc7390e7625b261bcc2f127d30d62cb83cc98670da43f24c31850a06da617c4bb128530b65f88c2b90b622f2613c591184d30a63f489ba984f164c4de4c2591d20ba44804c2398460b8c17488fc9847238c16f88e498431ce439b892e983f1ce45fc4c1d983a151c2a68960983b25e42a1896c983709e415a4c1983ea192a60bc9750a0625a260ac443089a0fb2609c20316d1116626088ee88af116422b89d89823304447282ed1195304617282e3118d303e380849f072e13e2606c3c30b95302e124824d02bd30260d785f4980f080c5d08648980b2e843234c03806a1124600c64f10da08125ffc6150bd52ff6097809c97f711341eb4bf997ea24aa5fbc367122d2fd65f8891697e704ac0704bf186ce1d8a5f7c4510d6e00c42b545698b5609fc38545658ad200cc2b24bed8dae1b743234beb8e6a1cc449e4be9890a16a43854be7825e02625f2c3bd07d12f8e1d983e891772f5445d4be18b4a17aa5efc6070c1625fa5eec2ab056209fc0c24bdb890616741dd84070952191c43684f90cd626625ecc8f71272243c454897e92c725bc281896297af247c44c88fc97ab130426288d497a72f3c29d84a097a30eec0074bcf894e042c2504bc98502121c38548958a4222525afc7330e6a24ba541c397076e229a449c0090502224a523c73516121d043298908917725d426188dc915f241c260890e91530cfc39a865311322a143a144b58b1e065c42d85db096a0ae2453c64710da1a02435c14f10d52286305871c913305a451848978bf223ca44ac4e10a4a21b4013489380e2224615682ab04460612447c1690525223620383a691071894396486d8c8e086c327486b842e060a434c5fd148d219e2fc8a8290c71c5c5af4837847a2f2200fc837003d00be431802e800f218c003485790c6215a3e5c8830f951ece44187b28f5f220c3d747ad91321eb242ac89910a91fce44c87f28fbf22643ef47c391321f0a2ccc8a90b3121064548840900f22a440347dd91521f723ebc8a70fad2016453880490872284421485b915e224242cc8af10b520a645788288fdf22ec3f7483991762162417c839105d03e643380f890bf219c42f443d911a10f237ec8970df9210e44986fc8fdf223c37e47d9912a1bf22ccc86b0b311f5e43485988f9f21b42cc443d908610f207cc7ef01f100be3ec802e8f971f5c017401f8f9e007a3e4c7c9003d1ece3e5801e800f1ecc00347af8f5e001a3d6c7ad000d2f362ff85f70c0623d40bf83c10b921c142cf85a1001e01c42548707055e04342e682270856009a597c5f9165d0dc63428370954b163c5524ba58b3a2e925c4c30117111a7e389869e870b183c1c24b5f850a2d7a5c1c30117052d9638b8b6494cb09f45324aa78bfa2a9a563c5a7158d26fe39c89be97971cc43b04b87842e2e1a5e4c21504d52f1e086853f178b00941b14bc3880a13ca5e0c4050c992efe316872e977b10143234bbb88a2110c3784bb98dd611143794bb7880a168c3558646976b186c3964bb3802a0fb25d8c40508a52ebe00a80be975b18f427c4819914220625d5c17d0b8d2ea6386877e974f19ac1df85cc974b19ac323841b0b892e8e0958330974319943338026973f270c3a94b9d83f60cba3e8c7d1005d2e6e1fd8646973314445cbc3470e892e5611d823905690186030834705292e4e07a82948f9b007c43187cc97231edc38e4b8f8a0625425c6c7310e851ea63d480068f8f096400f87c710212a5e54b832e907b226441e4b8b845e08b415a483b915220ea5c4c6310e5d2e1e0a78188886710cc3664b8582ae05541974b83802a02f25c0c7330a061d025bfc6290e592df6387872c906b06642cb85d886e31a1c344802f106a0dc25bdc1fb06652de6101832e96ef09f41974b75898a23425b9c7310ca61d0a5b8c6310e592dbe23c895096db1b1c3a18887915a221a5b5c3bf0b892da619b832f01fe27a233ac6770ce92d9e2d985b70b220eba5b2c1ab059d2d8e13c836706292d864df891696bf06c416b4b5d8906148c3aa8acd16b713cc11380ff1436009a1c2c59b07070f4c2f842d5870a00c41c142cd85aa1c0c1664b2d8dee1bec596876096b3202c1494b578a6e14d40134b558a6214cc01341db83ba076c1f74b53804600941ad4b5182620e1a5a7c2ad0552)) (q (ReplayFast.packedGroup 6 0x26ec3ea8c330f5220fc61a84b8971f14345c748c791d2231c4a14c438b362a1a607c3c115792bc641485d2918f059c1868bf517d6231c3d88940918f231c52688b7161228ee2818940918f143c621836704e60cfc14a89410a8a130c02c8899187e31c45eb87011995218608380be8f63140c2a28b0915561d8a287c4bb127d059e0b388fb0a1e0b6c17482e71252265450b88e08083044c02080ca8a1f30bc0b3895f090623ec1398bf5067e143c4588819052a22644c180591996257a287c95f11f6120c2878995067e2c243d8881b10ea13f44af84a10752269c590898315e2262a3e9c58f0bfa16d23d8c4fd0f61152608a8cc48a1f257c139833f0f76260c2a4833f0f76260c287895e8f6309cc64045d3807a0c5c2b8c23303e1059e0b389428a9709cc19f8b090e86105c2e9851701de03d418a8295103220aa28bc5170f6621822a4c8b110320a5402c8cca8a1f2c24103c4fd134d059e61784cf04e62fd419f830d17d6059c3d888eb040e0b642a38763117e22f440c88ad10522c2418a831309fa03040f784c111ee143c46382dd1921143e241872b094a128437f87030e1e1c446078ccc840f09cc19f8a3b0a921d8c45f88bd103222b44148b41052a2c2418a8313040e051401e850f0f9a1ecc40687ed18fe032a2a4ca3b04e60cfc2a585490ae222c44558819104e290414a831506261d8401e87d28f6309cc19f830d17d624fc3d882d905b60ba417385470ec622fc45e881910520c5418988ad03de03042418273067e0c345f58b0917321d0c27e850f041232343958c3f094a128437f87030e1e303c4658ccd80b201ac56684f90532003c22481610ad6057c01881ba991b120c3e487df134e25fc0b48299007a019a3d8c93f0906133c139833f14761ec4641c273067e2c2427e857119061d8a51dc273067e28ea3d8c8b1115620644138a411682319414a831506261d843b18163007a08d42a587b098ff00a40f845718ae22c2251dcb99116222ac40c88271919174e1398a3a82cf059c47441cd828a081c0f8416786ce30bc1868bf517d6073416c82e718fe174c3958c3f0e5e1c3c49081670a8e22ac520862b0ebe1a1449141678bee151c1b3848306d20dac139833f16122e6427e850f094a0164666875f117e206443e829902ce070c4eb85dd079626ea666c6850c56248a2e9c1cd05ce0d9c2e94c7f97ea0c345f58c2f191207323e7c7cb0f9e1f84000806697b731fc14c47c182ce0a62106c95b090625fc661859d17b601d403584a10c92003c1e181f9004d07360e6820d09860cfc1398819052a01641b385d30906129c61f83c117ad174e61f8918841b133c41588b1117e1f04584881b102a15c43dc84c306ce1d7c267820d15161a2c61f892314ee24822e8c16303e108361b4836b0f9626ec3f68b090a1e0cfc3a18b9906d609cc4eb81670412197410683170196010c00080030fde16642e885d3039d1f0645887c0839b0cfc13981cd1162206414a8059113213046664ccf87821732666c95b12fe120c665c3c1094d1f3e64589ba839b09cc19f8b09173213f428781cd10321edc5a08c65052a22640b187cd0f6601643f08cc30996019c001803f0f9e210a661c95b1023120c25247cf8e3a180c3e741cd839a028445d47c190562c242878b9906d20dac139833f1682319466281630f9a330c18b41cd917e2cfc34185471612143c27e833f0e862e641b4836706d60c344cd84c1090624944d3897f17b205a444c865d1036275c3dc87c1102226ec009825b151607540e689870bee063438b85a30bd933265a08c6502c6273a663c3bb094133161398c65052a1ecc01e87ed0195330e40681f0998309cc45888ab1032210c41383150626052c0f8801902ce032c65fc05f053132e6139833f197a29ac45f88bd103222b44148c8f18ca2c2418a851319721f9c3e24cbd84e60cfc3e587d10fda32f458487430a2614543e28a3b98ca082451d8814997b09cc45888ab1032209c65c831494f7143458488ab148229ea65dc065053132e61398c8f052a017c0654cb783e20c5a65ac70f0be932ce4868685121532c63aa87530cfe27d2657c5930b221ea2656c593033d2fd65fa894288eb11d423b87a8995716742e34ae5832e2b943b04ca982aa0812619c36b1865329e3fe81ce97eb12ec5fa4ca58fde21bc2d94ca3850a08e6143800e846308c411c81ce99330b6c1738c98994319a44a24c9f8d0a251a64ec94518de187c3428948993718943934c99987e245a51eca3d0f89071e36281c70d91325e36386c504aa115a64ac9c3192716ac0fc864899232a6c4724c8f84e60cf40328294991b0a54075831498cf17242e2814d18cd322e3f4880703e20c5c01e80ca8aeb167433685ca826b04d42ba4c8985d2252a3ddc1690c121eec5a04c8782121292642c1690b6d320e45f881919030a5463fc05909492fd65fa894d18fe24fa3e9c2350fa52d6e3aa875116b613d263fc30d16bb148c3aa8751044e120c5ae8c7d0212009c50d84f9008e2fca63ec4830a46129263dc6970bd531e61748c6584e6319263bc2870e1531d634289be98e711d423b87a498e31c9c61f8c6f18bb317448b4c6f928a18344a3448189021eb2636c7530eaa14dc4e149e582d221c440b85b513ca0a5a635c47f10b5290e521871c98d317242e28c67844a) (ReplayFast.packedGroup 6 0x17b2679c4bd12b1310e29683c1188612ac33e867f19e301d40134ced89922562656ccad0f3633b44a44c35986a29344528cf2986b15342a08273128230d46784cf39142252a678c94b19df12f449f4ced92960ba4305871d113a205c2a082730a9a12f44a08c35127d33ae3dd897d0a9a12f44b38959197f146465f4cad8e7232b43b188bf0f6e252c1748cea995b32b445f87b712963094675c8a1129132b61b4836706d61ce4139875f0d0625344a58c251292182c342868b0e3a251c48d87d5113a228c28087c30fee21c440b87b9128a31e40b487bb067a311c6758655002616cc65681d099d705a432a82970b66016c6574ce98e1e184c3964b118d1a09545884c7f850a31fa673c34119cb19643a14aed94fe194c5768a2c992b32544804b1196221d82669c197183506462cb81910bb114062d186690c1e14043244ccd98e212a2660c2d9110532fe24189a6992b04d44a74c918a461282641c58f13152b3e11781d2826b04d44a14a7b829607c23e5c81905291ec61b583690fa221142898515188e196412b845b0d9115260b48cbf195d11de2898515188e124c19d44758f9a203419f82730a9108d619f8739102a293452088b70ebe2c243a1868b0a26145432c8c4682cf167424184a509421c2c035828517a104d64748135188a1ce40b387b1159e29ec49f402f84e622ac4138313046a0c544588819005e1f2c4dd880d0fda330423b84750196058c65d4b1b8c4a171a542ca8516112b3e19f873d04e61e7c49f8bf70a1a2c24458881916360b9c56745d1950a0a522a4ca310a9217423d8c1350e7a31140b3879f0a8e1ec2640c48318391ec619f873904e6130c64087b10ec622fc45e8819115a2504584848309fa320c25282d905b6016448b82990e2205a4396861f128932065fb8b1b919e1c4417c8a3d8c561cb2440c001007a0cec0f8465f838a1b2a2a2c2570cb21b1a1e6c5f70c02064c39641c18e721d8c1b58bf1079a30cc25c40f18d1a28f2074c8810cbd006600c827301e203a42e8829883271c3c3888920826b23a428781c1129a31140b384c319021e4c45f88191292208c39c82731282233c58d8bf7122e0b6c15a8c65031e151445e8859117e1ce423c8843032604d258dc71105f21cb458d8625128e251423c858f108532060b38c450f2625242618739061a250446785450ebe2fe4342871105f22c6c4a34c77888211b2613c1b115a31c2c5f489b7890e003a0e0c1c112991f0615b8926838326dc2418c450e7209cc0b387930a46309c3b088bf118221cc40c8823111625246698c77119e129425080590f82245c16d82b5052e0a540e0833915a21b1a3e0c3a90e220be43968c810f820a6419c87570ca216f4642894498ef09cc17385230906129402c8297052a05a419c8b931289309e2918167188a1e4c241873904e61a0c6488c77192a22fc40c88cf122e0b6c252805900ea309a64ac4830a461d8c2a084f3159a1294250841b072e31c403a806b133232540074c77861a31da64bcbf309f132460b38c450f260c34050894918ee1a141818b1d128d31de63b8948936f31140b38c91117e230440c888b136e25341b5848304e60c343c9852317ee25246698711094a0164666833b0f820a6419c833d0eae194464b47c185b205a44418944867709cc19d87c0999b1a0c66649b782ce311464888c1111622fc40c89b71299336619c8294936f0dac24182730f26148c5fb89490e2226dc46782f9094a1284396805919030a5414b833902d21d5c2de8944936f120c2918cd318ca09cc18689b718ee325c328875706723202669c607134e251263bc7110a46120c3418c76999b1a14669894699231ce418685471922148c4a64c918ebe1a0c241894d17f21e4c388894918ef1a144a385a31999295e64884f290cb19842e247f194ae2c22282c5cb10d61932280c86b0b8d115e2458c768327141466c413588f2230c43288bd10b222fc41188c10e720d9c15a82b7032612cc045808d08ae338c28084d5026a0e4c3f84ce393ae1f144dd87a50d160fd421e4ce186ce283266fc28519bb16ac3854cdb98e2129266cc0c309ad335e1fb84dc99ab216426e4cd38e2e168c2418523199b334c3858287050a33340074cd38e2e168c24185230e1613cc143828519a3101c0074ccd9806101c2b58c91825613e209ac457026932360d985f498ff06b41674c7181fa011c03d4c5581fa12a24e3c603032e1c744e38c1a986b120c29184a5159a016407e8c27852a0ce45fac9c30ead2a6e1398a9a8ba3174418b4b938cd21d5a54dc33d172526de139833d136d272618b81ef0c9125d61a0874304120c4a48dc36b06d226ea0b3c1671201231e13c8c54907f180c0cb89c90e390c4645888ab1072135c26a80c7062210d4613884282cf059c4a7445987e613520b3c167061a2fd45f588c705b220fc47788ed0f620d9c4728459153623da41fc8c702ce2fd416d82e905ce20fc4ba830d17d61ec448d8968907f231c17382e905b620fc4bac91d12ea285c46a483f918e0b9c16d82d902ce09cc1868bf517d620fc48d8503161222c461f872b0e5e11e43878843124218942c7891e9237246c50b88d2907f231c16d82e905ce2fd40b3854706d20dac139830d17d625a460b8b09116222ac429883914821d7c23c884309aa135c21a8393018e))) (q (q (ReplayFast.packedGroup 6 0x32c02f8299038607142ee842f0d95052616c873904e615bc28b80f501de0f3407486850ebe22fc45e881910fa20a414c8191062e05243d540e983260b64074414982c60b9c38d873904e615bc345875f117a20a418b81f1101a215c26640e998de1cb2051c36906d60cfc39c8273014622c44558819104e20e45208a31052a31943af81630d1626ec40381f1062e03ac01e89d719161ea42848c5b08b1028e39c833f0e86195c5848ce706ce0da413980e9188e1ecc3e487cd0d161f843fb880d0ebe22fc45e88c10ffe20644148a31052a11d40b18af10a0e1eb4033847f07ea210c1c88595087a067c36086c30146074a074c36906d61ce41398a9b01de206c40a87b9104e290418b875f0d161afc35d87ab02c605240e74061867a32540748060867715442a7833f0e7209cc5848ce709a21424285831513ae20bc4dd88c514b903c619f873904e6209c520831514ba29ac08b8cbc81d303a4078894a8393311c65d81c90cbd08ae1b4836b0fa230d200dc7e904e6006c208849700be322c065814b062d072e36281cb0d91083632986c481e30cfc39c827305d2228444e889b115a205c4148a4116121d0c673829314ba2a6c32b8163041a0c4c0788760841b2a6c139833f0e721f1423a880509a232da074c0e913190706139833f09260a52074c2e9067e33aa062c417011f1f340744061992a0cf43dd833f0e7209cc2b7806105d20b9c16d81c10ec622fc45e8853115a20a4584874319ce0c4c18a86510cae194c0f780ef13ae1f144bf87e30fce20142ce808f0a2e010432484710972193422588430722052c3eb81f10b9e08ac35b408f90a611e406280c71086023c0a584b907221e920e0c06105d20b9c46e833f0e72070440a8a4d046a290445b875f16121d0c67386830d1613f4328865307e608344b441c186d2018417482e705b60cfc39c82730726256c23881c1117e22f44608853115a20a44458b0919ce0e3428a85130d161ecc3e687ed101a124c283829904e607240b181c503e21b2c18b842f008212e20e0c4710e7209cc3af86850d160cec02f8c33071a22c4429884309720e440e0438d8e722c2467384768677246c19f873904e60cec14c816302d211dc58488b1109a210c24b838d0b3111de28a8513188d0e4e03082e905ce0cfc39c82730ade123c1c9896908f211dc45f88bd108622b4414858d16121d0c67385090a16194432987c50f6625fc40287e10d7a0a6403380010ba51af60b083c10b9511de1b4836b0e721d7c34587d510aa13321f9c5090a16311a1c9c2e91882016414c8169197e25fa030c33f0e7209cc1c9829500c20fcc3b188bf117a1edc45688a11612124c4ad43f388ee11e41f988bf117a1edc45688a11612141c4ad43f38e721d7c3458a3102c63194139833f052a22a448d86bd1142256c647805f0a0e311c3d48b0907e61fc6455883909a91af639c875f0d16246c403868506d20dac139833f052a227445188ad10b62c243a1859907222a6c28486bd15e2338a23bc36918ca1ce423b88bf117a1edc456882911422c244ad85150a2611d223bc7390ebe1a2c1b4836b1462058c6328273067e0a5448d87f1113a22844ad8c8f08ee322c584882d905e22da3f8c273067e0a54456882916122a6c6454393867e1ce4139830d102a29344138a41116e22943b1875f16121d0c67388a10d061a2c328865717b2167462380ef1391018619f873904e60c3414a8059188201843b188bf117a1edc456882911422c243a18313062a2f644b484fd1536142432881ef018e134c25284ab1992210c3828485078616543268649130e1aac204406184e60cfc14a8059061a018445f88bd0f6e22b44508b0917b213f4559406186d228c40b18c6504e60cfc14a848f11521ce43af86850d1601843f8847912361f7440381f117220c5c415882d1086217c2cc839309b92e4606380c300cd1fc6518816318ca09cc19f829512d22e444508a9b0fe1018639c875f0d160da41b58a3102c63194139833f052a018402d8b9108f232b445588390faa311c3d6850908b132b613980610d1631945848509188d2e461b4836b0e7225a4450891b113a20a464547bb931a33cc174833f0f7625f45c882e90e7220545268a41116e22943af8b090e3a1a0c27e860319ea26125c8c2e9067e1eec4be827314620a540b08059078212ac25384fd0e0a2c242e488b10bee2e4219ec33d11d130fe3ca852d095612942c5870107be1c9a19ec33d192a30fc4a687950a820c3462e8c898a9a250262ec51d0b0a1d443aa8105044e0d6a588c7391376246c5884c41890614642524c3f867a32544a687950e720c3462e894502d2310461f8bf9122e22fc16d881916820ce463ccb9f0a661d52620c94918ba25140b487950e7209cc1738c41117e20645a082970672018c636893e98831e543af8685188131763ca873916421894393871118ba251a51cc70f14710cf619e88e8986b211422d47d990ea1f6252ec73906d2195634687608a0319f452e433d995a2534644833d186a252219ec94b19121ce44a4860b1142227444d8871102e290463c87630ebe1a0c342868b128e14044a287bb06720cf46368c470caa24fa67cc52d0ea91efe3df801299ef116c00f8848997709cc19e8cba8cab0eb432a8c8499eb0f044d3859b0c1e2af46348701029a) (ReplayFast.packedGroup 6 0x19223f4c2010c9d1f8e12783888fbb08041bc83368fb318b41814255832e09523ebc6ff0e4d17462e887428f9f20c422d436f886a137208dc36f056e046c3b147bb8cb6321420a87408f630d1467247ab890612a2364c7010ef90d263d9883306911b0e2b184f28d831c743f7889a8d7f065c1718a63114109a612182688d7b1e2c3be46bb8d061d9232fc5590f0119661b68b950ec1174e10086488b3318240b48adb0e391646098812b0665154e2c885930f49152e180872a824302fc05d8121027d15261f58c7707dd13463f788aa899b112427c44ad824a04fa24ac66d0cd6009a23bc1970b2a0ae404587ac88eb0bfc22cc077055510f631583ee87970e7c22083d687930f241e589bc87eb0d5c1ac8026879b1d4c3a8835706b228ba1c9c7530ea2171c0868ab0871b0d4c1aa838c8723209437e438d96ae009c214875086e32d7429187550ea20d4c1aa8429004d0cf606b84f8867712fc470431188d60fb213ac39507ad095e23c884284ab21ec2ec42358662086419b422b84e217e42c78aa7032e21bc43c89c50bb20ae415a811906e1074e08f8582839705fc2e341c990e620642d986fb0525070e29687510eaa089c0e18027038f10940e2c5810b16049409e41c3820a042461f41c185e60bc445d419386ee0cba0b3c7d90b61058e0b289cc8297168c63d4149868a19743a1411d8b2609d442d401f8e62194c2c785f90d0a04743af81490bae2a94597887b10fa105443888ad111228b43a186c501ee083c00f88310ae6212422d41498d0a1cc408e84b10ebd051e17982ce823b1a142fc858f0e62194c45f88bd118221cc43e88ad111628b42d88a7f15da1d043a186c7041e105411680f70f8d045e4eb843701f304744dd40f1894a129c0868a6081d318a400a83ea81871c1c60040a38a9e2a2a032c6970bd90186235858a80bb1e5c3a8402f8f2e1d52016c00311d100ae4058294803b1814478401b828e05b200cc4bd11d5000e19e8c9500c2028c4a4801900360b6416d801d067e1ce4139800302d2181c3298743116221cc40c85b7092a0a62001c01b05b20b6c00e833f0e7209cc00188ab104e290418a876114d6045c2a6802e8007006c16d82d9003a0cfc39c82730ade2c24673833b0a2614543d9801f13ae1f143f688490aaa154c23889bb0d1a095452e88bf117a2304421882911160c4c18a81d30196000c3eb86010389007619f873904e615bc01588bd14ba1d84535801d02d2181c3298743116222ac4398819104e16cc14c8313062a052c2c88117007a26f2015c33f0e7209cc456882916121d0c673833b062a195c0778516803b1a140c98c9d0e59006e00d833f0e7209cc015801d0036017440a802c80bb2c2428380f0805b006c0e08b0880571ce4015802d0a9e32e200dc33f0e7209cc2b7801b01d2007645888ab1032209c5208a3118ca0c4c18a8a5d02c6045c3d5401b8e72153c5358aab0a950066051894900ba0cfc0a488b1103222ac52088271166222c45a816706d21ce42b7801d0cae19640e1801b0a9e246c623880700ca006406180f8803715bc0b38149116222cc44588ab104e290400e86590cae20643ae8553003607220e1c75d0ade154c3d8401d8eba1ce40e588310a9a006e1b5836904e60cfc3ae87b11236213439c8471108608ac00e801a82cf1d741b4833f0e7209cc0a488b1116622ac40c888b104e29046478a31052a31940b18167038e195c623854f08e9059e1b4836b0e7220c448d854d191505262a9838c80bb252405181490eba0cfc39c827302ce05a430386530e862db445888b31156095c4398819111629042d98c850532072c41884111236275c02e8cae82cf0b9c467893f0a9a250428c894517ee1c440b341498146252419f8273127e05244588819052a01646208c8882930da419f873904e615bc584874319ce195c0a48a9b01de205441383170aa6246c40381f1029612b43f741498a2e153c62340e98e7215342a540a3867e1ce4139856f1292028c3b188bf117a230440c88ad1052222c584874319ce0c4c18a86510cae194c07787b30f9a275c3e281490fda203442380e90a0e070c0e981f118e600a442180cb00061f5c300845b1621074e40c816302960a642488842838700ac0168881019503a616d80ef0f8a21f439c82730ade03a428b86010d0a06440e14149903209cc19f8a3102c6058407787390ade1f344eb880d108e07c4014802d0d1a095466284d3108616340a485f7038b116c36541498b8e2512051c9490292071439c88ab14821d7c3458273067e22c440c887306d20dac4dd80a302d2181c32985490b65028e0a48739115629043af868501460d9c07441c58e7222ac520875f0d161a1405182e706d20d9c1b5833f01d2194c45888730c0e05a42d985910df2321440c8273053222ac41c8827137607143ee884106222e4420a8cd6838b21cc30381690b661644642881904e60a644dd883b195e01743e7801d075d052605182d906d20d9c19f873904e62c243a18ce70cae194c0a4850b07e61f343e2868b101a1d7c1e680e9117e22f443e8829032207c418b81c3818e134c3d28595108505261b38739067e1d0c329865719ce2c24051836906d6052428a8477046a1ecc3e687ed101a1ce4345875f1182222c45e8829117e21f416c8273079a03a40c881f1062e)) (q (ReplayFast.packedGroup 6 0x17ba6ecc58f0bf616c26ebc5250a42009a6eac709090a121c1568171001d374e03b8105020e116438484a49ba308941574dcf8ac600da6e6c705085210ac2544dcb82fe072c2e48429197535ce48e819712e12e8e37f87011b612a96111810d06c1272611382250561221e30c83e690f3270c324487786aa0d4c18f802713ea0ffc27b48038da2272221cc71705a617c46b985ec8697221c362429782622e8a079c2db032e17f42c781690b6a21bc43b8879138a200c5268d350bb60ad415c8aa5039e0a4c14b84390232082c07987d106952f8638187070be22f846e4c24d0369371e295852f004d37163b28ae31a6934f63428d3d14fd370e29084f89b8337044cb873312d93706398873712d536fe25d89309b7b19343238249040936de3238db70c9536ee37f87770c8d254625d89509b731a64602864b0efe36de2d58db5848e08126d9c5270a520fd45cf4c7798ee1d426d8c3c1134e17142e48bcf08562ad25dac70f176936be223839d081136b61ff80270a3e034427a4dab82e6302a6d4c289001d1ad635a87849b03049c6c04da7820604f26d2c5071675368e30785ec9b43035c19a4d9f83f61922675c62f19d5367609680569a6f34dc0f080169b370c045d742bd86ce09e415e4d998122003a57ec73115f9365e00f890c9b2b085413341b3836617b26c9c85b117a1d9a349c5550ec6046425c4435948220e43b1875f09aa08ec21a86929b2318ac1f34d8f91fe09e447e44d189a21d026c6c9371266239c49a822b1229362e499816911cd2f5e5eb88e49b1304b41c04d8789f613cc08080e09b0b008429f4d83926e194c4994d81809a03826bfc58f1afd2ce62c78b389aff175c2fe85f911e92e3e5c789530a0e258221fc43f083211b26bec35f09f613cc08084270a7d35ee08483629af30bdc19b8155036d35d61be8d749aef1abc3be4d758d621dfa6b9c12d144d35c600a81ec99d700540f545f3849a00da263c4c7119512d62fe84b4800706fc001402d8eb600b209ac28d02690fe62d483f88bdf17cc2f740038eb6000a35fc6030d7d00b6146802c92eb1cd44ba41358eb604d21fcc3f919d51666174859895070e6c5414c1f861a307a5b0c73916c1339e39a8ce6980711446014d5d8e6a3572051c737014530262d38c0897e31ce45f84b638e722d8a66bc5ab19ad2bb63548aec83270a0c0c94d6f8e1a253a53dc20914f532a61228ca896db053c5b6444187d611041f74abb957600da4e6c04d139935b603580569ad71c4417c88829ad30a243854d6780b60a5a6b2c71505060ddc1674d63801201ea6b0c735067e17426afc07705f60ab26aec33f0e85356e1418aa09ab3055c0da4b7d8c1a2df26abc30116e135560a781849aa7080c3244d5180ee0aba6a7c875103935360d182ce9a9700240404d4985f601dc5d7422b8ca608aa6a3c63107dd351613882b89a871a445e582371a6935061d485b09a7f002c03d4d3d95c61d9269dcaff0ec134e62868b3a9a6f10f413a83ec8537205c14d4a918e222a4269ac58f0bb134ce17c80989a6309ec0a34d2f829a0612696c6630ea134ae0de81e29a5309f43854d2784e20a52692c50b0a12275a541c3bb1505348e28a87449a430ea424b4d1f85f21cb2618c2d118620b3268ec38902aa0cda68dc4890e15283e2458a0e9a3305e41574431886210ec3624d17880e13ca1ccc3990e1534561568045169d344e1d083d69a231e2c3aa4d0f85ae07641684d0d81be0cd2682c6531a0a16c2685c87d0bad34261cd83c49a0f037c27c4d0590ea22cc3a04d0385b621a2680c85b10422832615c4791856231250ac051142933fe2428cc699fb02fc05e8045013d17ce37f85f299f701dc2524cf5834a079a679c3ed04ea0fba675c66b0772191c22783a699cb0bdc3944b7786a22dda517c713145d2126169884905a1338e005807c99af080c3264cbb855a0aa40848cba999309f41548cc5869a0d3c0134cbd84fe168415682a90b8e172408484291977089c0134cb984020cbc12786488cab08bc32a4cb78e821d1432b83430f8932b63818331066e043410c802691870bf417f801690bf217c461448188560434013447f88fe120264ec27d08b1323e63d853316aa29cc645c3530ea5032626e84d5022a03bc0644c7b8eaa1d441aa8a7298ef270c1ac875498e712a42e182ae98cb06a42f64c5b8e2e17b42f583d10362003a61fc07100f2038a266c483099a2b325f3c05117cd30d63848701059e0b4c096809887970fbc1e583ea9867012c03f4c01821a0404199422b85b608aa5ecc7370a9a1d7a5dfc41b08112e4607f80e080bb14b402e4b6d842e08125acc217055d2cbe08080e296230b7c1388b590e3903e621880f895e3168c38b85f495db168c38985f495b70aac15782fd03092ac623683e8875b1e2c3a84163875a0eac0b14aa5832a08c42ec4a8585ee2efa53bc62d1465298e5428a3094c3168c35685d2945f1aa43bf49cd824e02624e4c6d30b0d26f63ca8726923715443b147f7836e09343fb48c58e6e15343b148b78b2a22d62cb87ac914b13cc444c4510c8d220635785610f09215e120826a90ab1e1436b87809093092c0db483b849a06da419c7350e8520c62358580905f0d4415748278a0e1ccc3a2481b8f3229da405c201066d201e3f9816c8fff10dc2eb47f7848a) (ReplayFast.packedGroup 6 0x252432989449de308ac4c84e638bee1e6c3178e791296397c44d8a411cc63bbe26288e09ddb325c6db8ec3941e3b0a76bcdb7192e0d7c7478d071dae3b947738eeb88a200da774c62b0c321ada773c6470c961c1419584f89dcb093c4d9800e9daf13cc27b8705065619326dbcdb70b763a5464b8ed71dc7300c770c131006d3b5e6db85bb1d2a325c68b8ed5001e2f0e2458bc3006d3b56094800f091613d2761cd17001d36de7618c971b6e3a841c38c971b6e3a847618483138200da758c4831d6213d2761cc971b6e3a842418035049e091c1208e951da626cc37f87070b460ffc00783df1bc61294746807100de2b342a08ed50ad63b5c3188187038a1e547614ed789061294022807100b2092c1b285f71dae1d5c3a8879706720b5416982d91dbe252a3e5c7cb117d3b7e76d871d113a226c40b8a410ec61bdc39c8edd852a23fa76dc93d1316264448989b104e600aa76bced705a93b664bf89951d47264c75189869daf01140388241048e092c1698ec303ba0c2a76ac0710906378c12082470ee615643a88ec3030e18c445d4db786be3a3c769803713f213cc60184511a1200946db4ed3849e30646db4ed1806e1124683c48b1a0d3b3e4ca8eb70e392bd61408af49c7f09cc71f4ecd9d023b1a765c557006d3b2649a8685126d3b1e49c8995005a243a762cc250e393b0e038806f06ba08a40134ec19276265c01689109d7f0ed40074ebd898a2332160c0b9058202fa75dc03507013ae613d82ac9b17362c47f4eb792520b7c4894eb580e2003a759c04d01313ac674684a49d5f0bec15546e58dca18bc0c3835d0451382e70584f91d5b037c0074b278e222c9a755c9a312953aa638f870a9d1b011c7464ea780623a9601a856a9d47007c4c64e6d897a257272ec023004a0d8264bce5d192e3a8473680369d4304c40948acc9d3f0b0474ec79f0e5539b62d58e94992f397464b8e6d0b4217047498e9b0406192430786210d6d3a6e144824b1d3307f40af4e9386f20dec01b4e6d9cda325a46ec4bf11b9397e172871c992f00340048e5f0e0a16ec1e2835f0046325c2794e5f9cba0f7c74986251d2a00dc72f899a9d2f2fac39c893a9ceb1d8c3b08e730d0a39d274ac24f048e1922749ce5d06be3a3c01b824f0c8d3a4625e895e9d1f04c409484f69ccf399c64a893d126624d400f89369d1b03f40704e67992a24ea72ece671cba00cc00484cd01c203f44084a9984e62a62745c70b02be1c540dd4e67880a399a744c2a9055e0bc46d34e85817602f408180809ae711c44ac48ef9ae623ba741c7151689399e74185c10b422c6c72e8e671d093a1e238892c9d0b00cc00484f701c203ec1ef858313353a0e72e80350066003400483c506be008c07083870ac213da740cc230e3939fe26089769cfb099c3ce86ee85971c2c0af82cb0e3129ae17e8a6a9cf70bf41544e799302262447c8927122203ce13880f29cef265c2a389769ceb151c4b8422b91f6260c4c58913045624a2739c9910a8e25ca738c5a7144139be0dd815e9cdb0d7c66b499f933e25fa2f1c5a702ea178a735c7a10ea139a60d1815e9ccf155c4cd4e658e321c2a2f1c15f0bc61c2a731c7310ec5254e73188d10986254a731c4bb097e2352730c355004d397e2ad81230b0539762028cd69cb7104c28b4e5981ae042419a4e57804e0ffc6024da1998a368272ac12d024e0cda729c24b07113946093804d013d393e4c4850712c9345e2448d169c9b1084213858a9c970d5c33d8752905f09f44174e498d521e12723c707055939162cd86110bd937d62cd8df49c870dfc2af87849c8323bc30589729c7f0cfc6ae882d062938f61be8e3b86fe00da71cc4a7179e01ea4d7c61d07a226ba71bc57709411af62ae86bc9bb71acc6ed4e3584821bba50fc4510262287a351c6a10d4600da719c6f10dd2088413347f38fe61f22718c4071b7938be13d82ef16c938b6082813c9c57182c4794e298f461e02713c1eb03d208741354e258d5e1e12711c02707861282710cdc70949387e0bc82ac9c3b0df41674e1b86ee1e126d6c55b1b59386634e82630dd9385e140827f001d0576325864702ba081270ac0730555384e0d5871705a5384637286dd0451277e4ef84f49c1f120c56689df89e6035c4ef4e0d8e0a193c4368ca89c17122c0074e0985f20bdc00b4b9d86a62e72688c52d1a21381e3188e0585ee1cb2701c2ef04f632ea172c8cf05ca245a52ac62b14a938063a987510a6a0fd26ffc1730b913496335860d18a217b46d781550c9d29ae0b882a88cf31d543a8867907e929760bc85ca87e71cec44e889b115a290452e8a6b07e61a2c2a7875e87e70dac673873b07e61f4465b4a6b9136290452e889d115a339c39d876314d615443e889bb1a4a32da6fec1ff006d37ee29683ac981b37ec1ab8359181937ee38482af1bee126c28087568dc7160c37185849bf30cd409480e29bef1c2403c82ae9beb183c55d44998e0a172c1e184991be727c43ab4c0d8e0a009c2808c0c9be31c14511864913e6089c20f86809bdf01642554ded855237ae57982ae991f1e5c6474de981c6009c094835303ee0cba6f3c69b1bcb1a7401b4a3f899e2d7c51f4de380d612926f0cde111e2180c4bd4de18bf61824479434984260d226efc335065e2cbe0948b2e9bbb18543508ddb87a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc256870717da19241af815b094a1b96024800e895b070442a85630c5e1b941ef8a0307c61c2c2d58f1b095a3c841828ef49e4339e478fc3c506be009472e84f9030a3c7674682ae9e37008c1e284a51e3301bc00746e59946070438a88550ac61a643bf862f13821c2c2d58d8f1e320ef425280271d1a13e475a86450dc93c661af80370c9613e41228d8105ad363e01183c5094a01d403c806f06163c5a5a4cb491b1d2f9e384870105ae0b3c1788be69e2f0b3c00781ad006d3c561b389189e273a444ca4f1182563a32787cae30ecd3c0e49d8367124d3bb61ef85809dd720a440b8bd71e122d8a73cccfb1175325e0b48910952b148c5604a038ab21e442c082398a322b020e0c2391406070454a85bb0b822c6a54acc97084e07043158239061a13f41b283a907b60f1424185190a46375c1ef86310c3207ec7818ed30e0e16ac54a840509d20cd419c8cc51cf23b3e1ba8373006d39e673c8ef10e622bfc73a4a958c96093c7748451152a003a751c247048208a20e0c2390382280e1cd83970912193474a89b3065613ec0988eea8f83247c16f8908858307ec32641c185820f0464b82c11e1e109c0e0862f093e08e41d485f707c6187429185191bae14942418eed14063b4c2d5858d0e0e1f041c4812d01ba3c123e0c3650062093c60c800f027e13a402b8085013a2ebc16c87c11d9e1c7475147c1913a226c4388a41138a2c2c73a86f70e621f02585c98313222c2c4cb4eed8a3214947764ea39d4625fa0e0c2c10782325c11c82c11bae0704241863303f6168c32485df1dc727b43854a0384fa331476b821702ea3b8a14fc7171405070616083c1192e109c30a83df07c63c3c1608dd70a46127c2928519090608e43ce8e3503823bb438c8389025a037436c870b053e0a240c346d98e0e16ac782429f83f61c2c32486d9053d3bb61ba8eec838314646eb827d198a0aac76b8217066a03740e083889e1f08e41ed83df1e070dec1bc8037176315843578bb09dc73ab419a4ed784fa3b5a160cc970472109c56085bb0c1e1884160899b0a3e009c769ce9503f6334e324864d138f101435b4777825a00da161c9f506a632c2160cc971582188431485c10b7608e4213837904da266c28f802703f60a7c324864d0eee1394550429f864e0c6c1144239992e0b042dd8e95053e189411c429f801a3b8c7314239858216ec64b84270472120c272864d13f207e4013851f133508e67698c9704720b042dd8e950b82109c1ef860f0c5218843b6899b0a3e1474013829f0e323c1c77c429f9df20a7c161476d89c2191c22886b685872ca41618eb885971c647834239858216ec64b82cb0c4a08e2165c4e10ef6191a11cc2c10b76325c21384fd0bee398c787851f0a32147401383df0c1e18a411c848b09ca19340fc800e8473009c74a83650eda08e477e89c719a622c416584bd125a2c2448142cb92722c2448742399d2a0dfc38a82cb04721c2a3b6cf030702048c783876d0b113c3e1608f0d8782266a731c4891cc520fe171883e9e0f1c2c2b48281001d3c0e38a8b289cc7002c2038e629df7147c0134ef99b6e12f47634ef7821604341574ee785de3ae2769c3c10581369e127877c853f1e6c2c481231b4e0e1c1258247048208a41ae829f00d23a7e0af800e9b6f24b44af802d1205237646e895a97830bc475c42c1992e0b042708ed302620e1c0988a06905b1cd468242c1992e0f8c1ef8ee709061464292849f0a46375c1d9882d05820b546db8eed1782324c1c387111d2a3b4c0078e9f1e0d36de01980311dee0a142d58c931b6e1c2a5e0c24f070d0b2e0fc80370b562f02160cdd70a461464241862b0c2a18bc16a8ef902463bdc16081f9050a16ac1658175192a24c446684cb12713bde0968129001e0a1c02b482d992e3b9c1d9849f07be0f8c1ed8efb09063c0c77b870d0c621864416824f0ee20e046c4872b024604a405c830309f615a431f8f0b9792003a416c70d1bae148c2928519090613f41b28c930efa1c94785812d0252003c02b88930e0e09bc32481ef129a24046c6833f16121cd441683129e1704fc1c080bf1d2a3b4c007809d1e0f1c1c27480569def375c291851909061e8c783824f1ded3c2619f89009e0f324c3be86ff0e0636ec74a84e91b123c1602b800e9e070dfc1be89db176200da780c7351dff163c6824efb992e0f7c1f1842707b613f41d4869913660f1428c849f0a46375c5d88699143a38f477d8ef78702362477b4efd984a252a77dc62f0c2a1a641b285f7048e090474a86ef0b1a1c1c2d5800f0dca224c16c8cd31162271c77d86f70e6a245449a8939107e239a4e3c93b124e26244c989c711f13bee3a28339055e05844a285b510ea228c38e894a99a7208c3db871d127223dc4c38cd312493be61c3879d1c6b093c71a4ef7824602e445d4ef599fa22ea776c13f058222ea773c35f158212240058e639cc613ea772c95d097a264a731c101025203826dbc5df0d6d325e73185bb1d2a36dc64b8eed02623b4475f4ed7998a0aba731ced71d4236dc7768e631da2325c1d9800e9cc73bb42a08ed71d42120c6db830d192e0d941d48035049e0de412383731d2a29847728ee70e0e037c1ff833507be378c19c8cc5094a01bc013856b06a60714731862b0c6239e477887310ec622f445687431de7) (ReplayFast.packedGroup 6 0x37941de84a51bc63c94038806f0c7e1914013825f04a2069c585871d176213144644de59d2212f44aa8de512b9320e01b823907523cac1af80371e560ffc76c84a51e6e1a0c126824319061c7416c81e31e76009c0b7800f008a01241668e649e77040c3cd858a9e6f3cac1ff82610c9207d47944f2b8c8e09243264d8383b22fc42ab82391e260ef45f9c0370b461ab4130864903ea3ca42524bf183b208e42798eb106bd2ec616f82eb1195177e11c855909e613d41ef835f0b06047c75841d980f6177c30e81d917622fcc5f88033006204bc09586b71b06003c79587071ada22ea795c76d095b12b42524d83877a16ac649876d004e3cac2524bf180f6177c30e81d917622fcc1d485f717de15ac01a84050c8e192c2c687070b562db4102800f04322fc424f8f2497e33b6473f8beb0a82129415784fd09c6015c62788bb133e22bc0498d051b0624dc49188bd17e12c2e44e889b190621c45208b0b1e633cc4342892317e224da798c93517e22482641c89d113621c45208b0b1d2e1d7a585c98319062c2a5f9cac1078a0d7c011802509f2295c5f9800917de15ac325803504092ec61ed81d90ac60f7c5d8899b1e621c1c79d8f371bad3cee0ec83db07be2ec44cd8f310e0e0ef42b184a51e563ce60138f37976e00da798c1d907b60f7c5d8899b0ac63cc479acdd709c200dc799c6b118313cc62ef83db07be2ec40ec856313360ef42528f2b004e22ec6f1800f0b5637f40b780370342057a796c91f1e5a2422797c923121a3cb616f82949e5701d445d4f2784c2003a0ecc07b0bbe18740ec8ea5189d3c8e260891c9e4305bc0af4f1f80621adc1654f1b89e610142528eb11dea38a601886b683b301ec2ef861d1afa07041d485f703b213f424f8dd7140638a438187151e3639fc501899f115e360c44e8eab0e39360e43888ad1b062c243298dd912693c6e0bd82ad05f622ea6c1c937161224325dbc6b103ea19225acc0db001d280e49c897f1326261c780898c8bc7194c6ae41d989ea13cc2ef807b1afa0ef41f181c1094a3ac477a8999008e047c09386430c7e003c0b78e290e06057c0ec80bd1175177e03d81c1075218cc1ed8f131406127c6eb85df176e39222efc6330b4617dc6c185e3001e0a045e485df0c9208645ac4e498e263922501c07b0c660f6c78983bd03820ea42fb8f1b176e360c2d184a51e0e01c403c85df14052ede2d18bb7145e158c3b78aed0c92091401b4d839d823254763893311ce362c47f89371b0616dc1748a1911413c6e27a807b0c663c4c1de81c1075217dc2528eb11dea011c093800f0bbe1aa443185691d9a3b0464a889d1b0624cc6c588710b6d3c4e2d18bb715820f141af80250c9a295c6fe8dbc9dfb13dc2c1811f01c13ace75980369dd716c44dac9b51ab93ace0d382cf05ae0bd47594ecb923e007c4914ea5928e3a1e4a2894d1cfb007c4a44de592b2007c4ab45e384fe178c0ba8d8f84320aba56ac55b1d9505763d1877e80f701ec54a815d0e0a120c696835f17d9057603d8a9515aa34b43ab86d70f2e05741de8c7d07ea04241ad8c93001e12b603588ba82bb2a541e2835f004a13cc52b8ea502b901ee03d870509062b041e2835f004a191c3268bed1b7a1a6c6fe899b0ab63bb2162c33f062d09862d58dfd0c9101ee25683a90bee01ec2138ac1093e375c11c862f07be185413080311bca1a0c73e84e90c7e190c6c78f07058a1c0c00780571122025c0488308858b09fc0ba815f055a0b140dd4e7d9cf2003c06d84fb0a8204bc796828100ad39e62d581f90c993796130879d0596324c377800f042a087410f86490e0e1b641578097192a2534790893884c31e746f386ef042a09843258c31880a00da03dc62f00f52bce79284a48597034406d8a0280f712b430a83e30bee30c473c8de50d06295c1af863f094a2bcc03d85410ab60b2c796407b89ea03f40238d81023e02f438c8f0700f5379673c861507be12b473e83bd1bca129273ec031078a0d7c01284f30ab639f273ccde70c2a12b461881c11cf20ef42528f25080a3cac2d586451e3600dc0dc802704c2094273cc94d17d60f141af802309e613e432385410182014c2c685ab1e3e3c4c5a48bf9117e22f477e88431dd63a1a618c4ad0c2a07042fb8f23077a12946188de50d061b5c79385410ab639e4796cc95127224ec49e8c2517d6290a793c5f71dda39e464a8939127624c449e8c2517d6151c5214ad3929e250c74b8ad29bcb0ea42fb8ef50ab63c9c6c7cc95127224cc4738d8b126a309438e8a190fa530c625686151946070479184a51e4a10141de83df1d6215ac6f28f271e560d7437f85ab0c8a363c0c380271c2208a42c581c504c2029c0598c309e5719246fe8f2903ea00da794cf19004d3c9e03c80711407280c0134f2589e63c4427c4f23878a0d7c011802509e613e40958bf300a636040048de71b7a192c37f8ca905ad12b625683db07be2ec434c8ac11bae3c8c1ed83df1762070434c8ac11bae324c11c849f10aa1e0c37f870317da192427481f5006e003c02b809111753c8e2b184e1183200da790cc231d02227443888171e4224cc4738d8b0fa624d2790c94511d2226448044ad8c5e0f7c34c84ad0dfe191c32483ff06be129477a876b0dde08f46ca4ef589ea26640238a039926003a256c1c10d32)) (q (ReplayFast.packedGroup 6 0x253c74b8f510b1a2514682894898ff054c1de8483094a01e4013807117e23bac78d800f17de324a5f8c07b0c3201ec3158bf100f618c41ef815318823d0c11c8eeb0382253c732807500de040c2c585830e3e1c942ab855b006e003c63f8d809ccb3bac7a1807b0c622fc44a78153077a0f7c6208239090607047328de5006e3d247818f131dfd3d263888f4d1d3e31fc3838f45990621225f8c07b02a63104038807909063d0c11c8cfb07be071438f8f4e82a73d0c775807b0c5618c430c815317e2399a585c6190c563cac58286471b7a19342458ee900662c2a6c0cb491e063d5c77f4bf182a601ec7a186190c6218ac1e2802500460d7c1ef8ac11dd607041d485f71b022d247ac8bf11b6e3a5c2c6870509e611c42a08843117e2fe25f8cb050c8e36f4326848b17e22c2a6c0c7111e9a014c1688edf1b0213dc27c855709163c5a0a9c07b1e8618c41e2802500460d7c5608e5d1e8a3d240a981849e8b2b041af83c5004a008c72e8f451e913d664c1893d132e262c4c889290b1e194c5f582791dba059a781cb49127626244c788f91222249c78181970d0a26fc16d8ae69eaf00b4486890b11c6232447e81970d0a0b841b38ae7137d3d56381872305593d4e4718ae911f93a7e3888e9e960b3cac4528b049ea32f247a7c569001d3d3639282f903893d260298f41055e122c7924eeb80f63d2430c8eea95e7120c5794f4980f61e1c5ae87510ea62b044fa82230b762c6a780c9770986237a77fcd8d11fd3bae4a6807b1e023d0c3158eff075224ac4a389490bee24044a2858f0ca63baa77fc94d075217dc4958f4909fa251c4a487351dfe251275cc27b05e63ae43858f4b82a622427a4c4830e1a12947a3c5691d693c060e0807b075217dc7a1862b0cbe3d1c6148c2f12aa25744ab8f0112b13d1e32f893f128614344a64f45830a053c3264f438c4a01ea7a0c2af05520bfc03e40538e1213e452b80528cbf1c343c7865e9e7f148c4cd4f3d8a462d0a79dcbeb0e893c365f58f1e8b8312f4496407b80f617047864f1f8e8a1bd6784892a8b8317044a5851919dd1b0e37a873511ce24d449b86bf1229170603d86c30b823c7c3ab4f398e723cde64f875e9e3f0f0431483bf0c420fd477c4f13805a2402783c4bd1b6d3bf616780ab05ad3bd649b802d12190136026800e9ddf1c0452b4edf825e049c27b4edd88e2257a2e0c07b0c4201ec30785c09db7156c27b811f0b0d3b6603a84a49d9b009c03a8e20914b10144524ebd85023be22e0c07b0782266c361807b0b8218a44a6879b0b7617dc77685410ab6155c38c8ed90e16385c766889b14823af276cc4eb1d133cac01b4889880a222264fcc9f1291343e13d82ef0551170668786c300f617041ef83c10c52266c3cd858b0b02156c77c827b1d11343e03d860f1a1d3af65f58bf9129d3ace01380791c41343e361879b1a1e01ec1e0899b00f60f7c1ae86c30b763bb42c581050e320d8410c864d09d63c1a74fcca30e1539966f2855b1e3e13d26f2c4050aae13ca6c1c6490be63a7a687c07b1e1a1b0c3cd807b06ba17042dd81c107be3bb42c5855b0aae04141b081c504322f041788649014e17cc1664c09862604540654775806e274c00746c38eea158c361848313360f7c2c1813911bb23745bac4bd16e915c618b857106292fce0688026858b1cd416246c383821dd42b1807b1c9200c42e085bb0d8613d420d80db0596003c3218bf30e0618a47454bf38eea158c27a80db01a201ec093811f0b763c1c1e0808107c60f7c05c858311751f2e01b80d5176e009a3bac07b078201ec2e085bb0382266c2ac87750e02122c3c287cb17e613dc225803697e7038407d83df0b051dd64cd855900f616ec27a83df0b0603ec02987750e15274e3848701035a0b5a3e5c709181627e23bac5bb13820efc27a87750ed2098479c80d5001d1dd64e081c10f0612b6358803683b31dd4279407b83b22a5403d848b09060f7c1af83c5004612b45f8899a895b01ec24183c5004a008c1af848b0e0a076454a86470c9a2c2c6de41d3806e3024007407b83b22a5403d84ad07be1d443e587a10ab6074c27a47cb83b22a542568a5706be31f402c875107fe1d5c19c83e307ea17dc2b184f51dea047c0938c710c7e1da448080bd0e160b6413786f78056252a2efc08b079100ae015871c895b076454a807b038217dc25685df1b061d5c75883390a82155c62080591e4a04241ff802707ea0f8c10f822304322fcc3198de504c221e464186ff0e0e343c5a486f7127226544878c1f1d561f2a37bc9d31bc60b9437b8edf1db62fdc7644de58d0617cc0f182d912961bde76d871d1486227437b8739102e3b725f9c1d9152a360c2568eb118823c941ff855717e5360e25685df03b22a5403d81c10bee0f141af8f13004600941f184f309f23c94319805301c236042a08557001236f437f87511d6615ec05c88dd1b06226c72f4d8394823af460f8eee895b076454a807b133631f43a88eb11d1a1e84266876f04c212b40074c83808a003a0ecc1d90e0a120c2458ac1078a0f7c1af8023004a191c3268dbd16162ec45f8c55b1df92ec6241899a961703846fe845109ed07660ec82391616156c27a83df03a52c2e03d81d90bbe08e40e083a90bee2fc42a085571b0618cc76c803707c60f7c64185ab001e) (ReplayFast.packedGroup 6 0x1afc38e86fb1146226c43f8a41138a12da4d4c48313512cfe2dc86210c523b0459f8c95197e3be259fc5f70c522cfa0d6c7f71ee206b46694b3f9dea24d434288e711fe0ba438e889b14822cfc4988cbf1e0d12de49a88e7122a1a140cb875f057212dc2ee42c789ea2ca4036810d00ae0b1c1554b43890601e47b24b2589062d0a062c0f5018920ae41588bf06261d840f78b249ee305543fb4f6f867e09cc18944778b2e11da567c195159d3db6241851919f53d8647382e312293d762de89e08b7317dc16186510b7e19ac24a866d01ae3db42dc82830c523d747b0833912963b144a7889d115a2e344a64f5d8a4a3d727b6c0d704fa331477b8f61866a18f47b645b98586125433686210b7218a44a586510bee3a0444d8a411ede253c06b879b1eaa15044ef84f71ece1c2431a863d020a2da47b083651cee1cc473a4f6f9d02227445684fd129e2cec4a64f6d9a0e13e43848489066a3dae101800e9ecf277c27b87090c7a0cd27aacf3717df1cc44a64ac189061282444cdd715990aee0cb82ba8587014c444859d0b963b841618f551da22b044fa8b9306aa009c1ff8bee958316741118ed315822e4a7aac59d0c461b5c435864885870b0c3a84f4f8eae32c428e87a09a1b0a2c6864ee1951e06044fa488980a618842ce8ee111113b462448f68911322247684ee18b3a0a2466b82031ece0ffc202864902ee009c35b80d71d2a31fa768c9f91ed23d54007488991123b4474a8ee09da3222403d840709d613841ff8ed11e9d3d5614580df1ec6283c27d8ed31d2a0ffc20280271eaa00da7b4c407074e191c227807a9ecf335c101815f080a192412686b6955b2ab43b04f659bae12a27b1c0df141e08d419884fb1bae3a24086841d0a7d3d8674485849ebb3a244cd41c190d607040c14f55825a042c02b4efb9d12277a2e9c69d0ba53a2628d8efa9b0b101434d86469afb08d46eb4d098fa2203c12d4bed8906014c5a1c519094127460128d848737088c1b141c184460cca029c9e10c3227841cd81c11c92014a2ddc489006e037427d405393a23cf44f0839b13a216ec7ae8053001612241cb84fb0202038408f861507660f7c6be879b0b11280e25e891893c30e6c0e08a03168627845018b4307363a244e884270b760f14244862b06be13ec294800b1a123d541cd8e8913a2109c2dd83c509122d0c501851d06be13ec29489f507c634241a980dd164e1d4c09f8e510e4a02f44a94b439d1227445a18a0393a2109c74485bb078a12241cd81c114062fb432f8d7c94073a242dd89d1084e0f14244800b07be0d7c1cd84fd075217dc6be84fb0a3e2fb47ae80e1023e16243c88cef14052fb64e884271d1216ec1e28489073635f428f835f09f6002c1ef8d091eba0384019811f0b122fb403d4f5d9d12274421385bb1a120d7c1e28489073635f428f8f5c9e872fdc4a745bb8b760ed47a14f5f8e12139c11a4f5d8582009a7adccc504fa3d022ddc39b13a2109c0e085bb004e035c08683310e120a241458cd109f516ee0e089d10b760ed45604f5991d6065c48c4f5581c200cc03d4f519dae09f410b8f509d4f06847904ac195820b02744c3b313a207040298dd703f63a2438385ab1d5a08d2744cdd70c9a2b062748ac09cdf07ec6eb4a6391ea263c4be8937121a236c0b482e714c5137e50b895287370e6c2b1856113a213842138e6f1eb23424744439b9eaa137c4e884271eb20e6c7538e6f1a1218643b6439b9eb22744270823907363cac56a4f598c4a137a560cac113d608d27aac62b09bf137c1cd89d109c23cac56a899b1cdf0ecc26f4ac1851207dc19b44df93a207040298f5513d6109c2718cad09be0cdc73781fb1bae2b02698c7111a613d5e2ad80369e3b256425f88da97232e4478e4c8d8e2e32324f7c757076e27ba4e8c9d1072e0e6c4524f51998a0cba7a6c4c5119d3d2e48b82e311d122962448a57114a3a22737c5bb0e1536065938e6e93a3360402981c113a23d547a58f511e9a106c7684f4b8382014c4e88f551c16070402989d11e963d5666b84ef18fd3d467058b2b8e0e13bc5954b7985122de27a5c4ef13d60cc2768cf4d09de31fc4f5833703f608040138109001e3d2c7684f4f80f613bc4f68330990f321c0134f4d89f20c96192864c98ff0a2463f4f4b825e015a6c1c5630516037c3ee8ed093a3360402981c109e613d44ef840503f627444f6832e93a307ec06e8a0f0646088c4e88d829e9330945214f1b806e037419b4f0386a61d5a775c00f1dbf0a2c3854ea9889a11442fa4e998512169c38f81af006d399e0fb815e992f325c47c4e6594c200da6c0c48b001e014c0e08cd70e1213c463fc203066d2fbe68380f296a703742ad84f6961712f44ab471f9d3200da0a9c6991cad03ce66b800e80f7191c79586b680a70ea403d8eeb1e86054c39e8a950ea21d5c38f87250f261e540298b53078a120c63e86310c323c940848f1b0892009c5858901192a24cc473893501e62452585cbef0ad6324c651812f1091014e0a98f43152a01ec3ab835907ea106c02983570ea21c94775863116163aa47928f4b1c8d2c2e3828b0a82a701ec30c815297e33b7c04c415380f618ac03d86311dd62fc47a18e671dd601ec0a98f4318fe13f424f8dd71cca253424183a90bee3602732c7030e463d5411182aa9b03))) (q (q (ReplayFast.packedGroup 6 0x54e0a98573004d28b62b18782908b122442247798e021de438a8ced09e911a6234899a8ae71bfc1ff8db888d3004c2ac879108d215cc3c886990ab21df438a86ff0d921e0c6dd8e950c92101c6768a2d09e933b6165832b070128b6744821508d61bba2ebc075102108b643f888b0d1234d411686c6885f275400740138026253a00ccf250f55004e00980191289058e2c781628823270c294816b93e61d520b1ca2d02c616c2009c94b128e3cf45ea80131e9e175c79e8e6b0ca2270c07389010bee15bc676816b0e3a0bac467416b8d0a22744518871111621fc5168dd90d8a219c0b58411085d33b62c785f711b60bac38e889d10e215145928cec885f10bc67b44c991b213244ab4e6b80263d3c79e80531f1639ac59288dc9f173cf47a7851d17a93e2621f846d088a191a7c3c1fb1a193e1629389f10ea53e0e12281550379314e39c8c3d18a53dee560899a987b1ce461e4f3d9e7a252a7bcc5270ea13cf67a78f3d1ef63de44e18109102233ba7bcc0131ef21e8479e87511e9d3de67a78f831ef2270a7c1c053164a33ba7c0ca411eff2d844954f7d87fe27c27bdcf3d1e9e004c7bd87a10ea93dee79e8f4f17ea3de66778f7780ea310279ecf3d1e9d097e338883704be21e4326844b0d6d2eb606b8bad1821175e7a780130bae1e8479f87510eaa0fd421484308baf3d3c7bb8c4100f2175a7bbcf4f0032004c31988dd1eee175e28e89c300a6175c3ab4f7785f601cc09d8bae8baf147463b83f50e9a11942eb4f758eae3abc03989c29b6736cc63b4f7390da280a4e4c9c91bad3d3e7a7894e93c3120c67d8077135227846eb4f71803e25ca7b2c58307be2c927b1c20302bd3d8626089709e9f004c00c8ea49e93040c08282aa9e8b256400f895c968f2d1c3a840138026253a4f0c9c913c1399e1448e669e630a2419a4f07848e0cc274bc2730fdd2b762798add09ed07ce0f9832e9cef148c696429b85362272730cba10d3a30626a6c35303f60b043838334802718bc009475d850a3532234c4690eb915ce36f85729433286427d4e31869a05ec13e82a89c1f19741a08b8c9c0705243e24d558b5636146aa4da1801a16a47184d9d801e355601b869d04c124c64988b09120d348e0b781f90451343e2d4840710d9161e06b8e891ece04142c34cd387fe335a648c365066d31d61458f631b3a00da609cc1107fe1932608c27d1b42009a5f6c3f50ea92f2e2d5828918252bae1458f628027004c4a54a1999ae3ab2501cdd71c1d004e00c894519de120c00985230cc61b5e02984a0802733bc35c86d71406199c36e86df1742375c5758947168617dc2c780131d8a28642a24b7591fe16644734b439bae120c59fc07909492bae2c581031881280e4a38cef17da014c36b86b90bee004e4748bef0dc63b146128f49113a228c3488871115a1ee44a18901129a05a45cc87bb0292004a371c9a917a9119e33283ff08ce0ef4290842c8daf33bc2a0888d0906146452788310dc6379468b86dd0dae03ec08f8053027a098425189c780d6003a118c231173a39823e1c3f50ead08de662827d04630cc419780d70f8508be1188bcb045e08dc0e7475d8cca014c3ae488d8a8e250a422c5a9111906560ca86911a691f3e20b85b08f8707ec013475d8cca0ffc28d842c8eb322b4438865b1bb2105459d46bf93ea277a2ebc3ff085916e61a38d228ae716043338e888a8b17dc1d48aeb13c1132e10b8d54896f1e5c3ac42c3823e03ec09e41d58a3220c2009c7cd0f92204c3e1825b03aa132c00941df9c06397468741dd896e15ca00cc94b1eba0064334859d0b960b0c2a2817302fa077c0ee8dbd13ea0ffc5c98027021204143d580bf11b915167ae80190cd216742e58621058615122b9c18113ea2e4a2a2c6691e9e088c4fa87510f4232fc78384b7844619a42ce817907ea0ffc6de441389063242161c0190cd20b0a00cc019129d0b1e28a85130f89045e27d8101092900664a58629022e2cfc00c827b0b7218847ae85f7058e1c7416c8431197e2dd42ce8319082612dc0c081791d2a36d46de89c70c9112de2ce8ed1082606b40bc82cd0877024c0074431933626a445d441384f6172c15686ff0b3e16847a242c79d2e226c52082c71312263c342875f1cee32fc73642c7993e167444d8a4104f63d742fb87610ebe0da41b585411292104c3288ed10b9606040bc8dbd07fe009c00780d509160b1a209c89d115a228c445889b14822cec3628431082615cc3e787d11089045e2dc892a80332cfc2dc8e970c423d742fb8629096e045c38e8c111352280c7ae85f713521c741718018863316fc3358cba822f3a5c44d8a41022e26244c78c75124d045e44d8a41022e3cc421d875d0632248c342892086331a0c44d89c51482227441488ad04f225d418c8651092a19b459d80e716861514342868d11e6255c1718513023627622a2c8f5107e261218cc2791136271444e88290f6e167476885cb0c92191c415818102f207bc1ff8339063227e4007802701820a0403680570556021416c88c6822f226c52088a310fe222c44e88ad137e1d843af88e5124624841b485450322045c5c68b3b0d8a10c41a18413188d045e49089230b3a194432b8ed10b9606040bc8dbd001e0ffc01c802701ce1f2408b87ad0b2a175a25bc935126e239c48a8f610d0a) (ReplayFast.packedGroup 6 0x36da2edc1170c5625220a3c1170c62045c0ce8add028e176a56ec7950a3a2b5c3a883f5083e109476d8adc9b8b1e5453a4147822e06745538db30e4a1e540a3892b128617dc4a78945122e23a464f8bf70a8e065c6e241479b662a9c13d8e8d0e0a122c2448147001e19bc4e1874d19760aac0a6807318692a9e3c98e4b13ea19e20cec19d128d176e4ab84bb12e1067608b86250339095625f88de833b25344a28eb104aa045c31889490ca6067477f890108ce22c4439822d954e23a20ceceb104aa252449582b30ca6163c2fb873508ce22c4459887310fa08b4534890104e62a9c0b2884308f611f400387f9033a12bc2ed4e9d85b622a2714cef5132134ae5c381f5106e34aa6c1c0331c5135ce68188de960f10ac34049318ca624c214ec33b12bd095608b8625022e18c412a81171d620a7438684830ad22c1c02983bd07661a04113822515ea003a583c70d090615a425084a709fa01c40078e63108a1e141e38683129a25146b98d7f160e360a14ec2551d62120c08b829d00a60ef41d98681044e089457a800f04fe15a43918cba853b3ac408b8483164a26a425084a7002e14846eb8071053a1bfc38187231d3a0aa465d82191f123b4432683e9080a0f5a74ec22502ea3b44007429d8906129c0388b250ad2003c5f4829d1d39095608b862504a93c5610e821f055d09564a68945022e18c461b8eb1022e17dc78a870d0cbe1e3c53a877d0d061ac41c081230b0a162427e84551256163c39a82550ca60d2e1a587409e2b3ac4776c9491d77007c4a7414784f61c440d68a35028e20ce09683879d2a0e1a12ac8f5124620cc12a4eb18c56045a746c7111cd539e60a6800e9cd70bcc2b4827b1d721c2c42485a9190538fe4588b8c9c373c544964e118906148c5ad4dbb8cfa3de26dcc2db121d045e08b894a9aeb27d427286711cf12d6668b8b5909e9355633f81770b95322e28087570b96088c1ad4bbd82fe3b9a5d8c0331d751b2638a837d0f091006019800b0802038427d41d9972613d411180ff004d045e08b801303b21e2c28e85850d921abc3588c8b09ee18d41d646c98a3a1e2c3648b5a83b32ec40ec8bbd09e618d40298f7a977b3cfc08b44c7923a131c48c47cf882a1f3a5a1c9090b1e242a0ecc1171336120c29184f51d62345c27980d107fe270c1654117822e076465f8cee840f125431a851f040d1eae3578bbc8d873a246d684f2840f034427b41538276160a08bc99b1cfe004c0ec8f5d0b3a1eac35786b10c521a0c0a985f7006e045c38a8d550d8622744568d750b962db432683ff040e06045a142078906081c78f41178d5e1ac401b811709061674341870b19463554361889d115a35d42e58151001e012425341178906045c33685751b13085c4ea4d758ca2125431a874101a213f427b4117880e345c08b8da08f57266c009815303b23d743d187830efa1eac37f85251bae12542ba82170c9135562188e8093c3101443646d7960e34d20eccd550dae33bc28c8a4f1dda161408f81d88daf39fc4cd80131aea1c544f08d751b721c040a98d8909fa1b5c2794db98026054c6ba87151aaa1e0c6dc89e18bee1c7472f82d913c23aaa6dcc89d115a25146dc8129159a13f46b98d829b733ac427e8d889aeb266c00981531aaa1e043be824f0bee120c357803702520dfc56684fb09fa18d40298d891ae935566aa8cee9b3b048c09680bc9b1322744568d731b0b25146c1c7411afb194c4a44d738e6a24aa419cd731066248a6bac71d086222bc16f8f229aab355428c8a4f1aea047c7b24d758a323ac26aac1530f451b5e31a86d683b3120c28c81d9149d342e39a8e3e95bb008c2158adc9a0712fc4ae41538c42054a67bc37b001e2bae2458aea99db16746c24c8b823e00da5eac92d1eb2306c48c4b758e6a3dba3d5cacd0f5604a4746467b93ea19ec6454b319a1622c2516c4051ee524c613c833f1a05054e0a9894a906709e442d478986ca1e0a3bcc2e911311b7e2718d7c8dbb1c5470d4587806600d435283810f0511a61be877e82a7054c3338ba10dbe1b7400984690ef215642c347799336054c5d0846901ae004c34c86670906149450189c109f2158c6c18407006e128e1bc8bcb001d11a60a986630ca211a42fb862f1d8a227445684a308ce2532371c7151ae9128e49989350b1e2dd2233cf091065076674684a882a733bc2338e770dc6004c2348cef08ce1de459885630ac2014c31780371aaa061c4528483001e0764251815283b30d7434c81d91d461dfa3bcc01308ce28b434c8cef09061df43c186ff0e061c5474a8dbb0c920e046c484070ef20b2c28c8dd71926003c6b68bd488cf004c3c484690dc60d7467780530c5e24c42b085631aaa061c59888a5006e119c241800f19da009c251c06f094533b60fa8e109663158c2b08f34926333bc23386e30906014c00986991262345c27a82cb1d1a1eaa498c0130f1211a4371862f09fa17dc762889d115a1e444a684c112611b8e677848300261b8c6eb89df1b0622944e085631b3928b6011802502a522962d484071149215638280df166234320ecc699004a1bfc38081d91b0a19245db84070ef228b401b46e380261a640fd86490c96101474986ff16562152234c46909061b8c5d08b3f8a4a2cfa5a1cb43004d1b8e2348053164a1b8a2b9c7030555)) (q (ReplayFast.packedGroup 6 0x15de2bb851d0f2a1d444a3858f194115de4a385410ab224fc146835d0df616342ab855b1b46253c79c802d117e22f43188819115a36ac2bd85771b022534146833f08ce19442e285c7077e0ed40b0817d02e60a64013800f00b2370e06a810e9b572e244b84da39b0236463308ab7006d36062c789448bbf177c4a347fb8c5a3cf22efc92b1a9a30dc2ac85410ff61e5428e87510eaa089c146835b020a04246c08795127e19446c884710bbd364639c894e8bbf09cc3f7885b10de22f42ef894f1b46285c7a18d911291368e1468d9b0c4a08b44a24d9b8e4e1cbc38883028bbf366c2ef894f1e863c746c8c6850ecd36063ca851d0eaa0a343a8822706b6041403047fb9a9a30dc2ac85570ab615043fd4ce5802e33ca3fdc93f08e209cc146894d0e6a1fbc4558467006e194455b87fb129d2ade3cc862b08d62ada2efc71119c9066e0cd81990bbd1fee3fd8f3899cb18c46724d6d884a11b24e9c037050a38f44e9870a9ac304e42c248318f2e20c26aac51f09292ece2358bb29a9b01044a54ced851233b265bcce7196d350e3ad8e748f971c3c3e547ab81b61eaa695c7111d71039600480e498571cdc61541c38f2a070a621c60f188534963388d4c8db316a436c4ad98e2e2b6233cc7971c962d5433c4cb58d521c343c7877d0ab2168c2ae877f026229e465a8037048e193c74a841f1b5d10d639b843499db39c46c04cb78e6a32da5d6cbad004d31d606f8c7495a71d6c56947cb8b4e34923d5c7ab0f9503966f480e4997b33ec4804cb1840637c2655c5fb1a85000e1468002840f156c10341958bfa065262cc0251ea130e60988ed48db31c1436c471f85121c7a5f0c00d17c1301e1398d6097ef30e462c45d78a4a175a5dfc0211cc1128e35884a2858b09cc1624b639cc6345a54cc735153129ae13f8a6a96c31c547214b5b890e378a56cc5a715b12b762cd8da2954f16846d54a95890e35b2466c4831b851ad638986b4905711ac6c844c78b56301a240c5a11aa910be1468eaa872709fc70f435f8e22381a12fc397177d0776113848083b319a465541d78d0e26ea057c66119d9020e01e85708083004402080830f2a147405740838106010400881d91b6607744a982ff03ae1cb44fa874f0e961c0c2b982a900d2085c0ba842e83b3394402080830022254c0ec8add1c5107762ce866903ba171a0ecc3010e5a1bfc380825f0cd217142e383bf02fa27d40ec425f86021cb438886ff002a2e240eb85270a5227d43a7874b04be348c7c48d2b07de0d7c32641d78e5a1c04279843f1961045e3ca8952815f2d6c38087268107394402080110f262a9c696851d015e020c5428116815f16741c940838cc61e4c3a98d2d13ea08644ea821f17720f5c375869d04462a540418b8903761c9c39783eb0dfe1c0438180af016a19340af84e91e09020e3c98d2d0cc61d4c4fa821913aa2a545538b490a3a087c5dc83d704460ce42948083119a3d0c39386ff0c9a13a464a87030e021bfc4ea872f05b20fac0eb815f001e015c042829d0e7220ac41182b7098d19ce26188c8872736ec3398392965324ac23388b110460adc48b49bf8b3a2ca207ec179197901064a6801100822a44495801101fa30dc0208b631e7e251c4a48917129e327c4df88bf104621f45b088e90c02065c15e84b30bb92d862ce82fd1b961c0c52447bd85fe1cba020c011008206743de88cd919a12fc49647bd9ca20044020819d1e8a1ef448184bf11911ef6388819d053a381401640419e8a39444958beb099e3c244a38949127e245c480894f193e11c45fb8b610f7a22fc45e85150a2622b441487b11aba1f143f3880500813d1661b80fd1e7f004479a4f3d86021cba79ac79908d61c9c39785890b021bfc614813b1d1228a433a821d0de5051e79581469e471e7c5c489529deb0bfc4414edb85e6220a768c3ed07de09d42278bb10f093aee2cf85c49d630c0444140fd81fa2532529c7990e5e294c6144e51986e2d8e0088d3681fb03f44a24041904609e45b188430626010453d819b057936fe38882f30e5108e62be823907dd2e0e38084f309ea0d7c7288015170615fc1f740fd81fa251a69bc70d0f1e1c9a07ecc3701fa34dc3c78eec9a6f03f4008872712921c3475d4cb186be0f9c1ce844707ad30f66be8466986b004439340fd986e03f40088c3514a71e642358a530b0202dc21e823987da0e5411c4c35802230a63cc846b0b1216040838e89027a00cc69b8b4f8cce1bca07ecc370f3203f24bcc2dd119d25c625f88ce92df25dc4b789711ee225e259acf4512a91fee61e88bc89bf09ec2458489186a39e45a741d186021cb20cec7111a3d051e5b6864c822f325461440fd8e5e00460ce80110906148c2528acd094203f44e180528023045c3128117033a051c3c38cb10022147456b83ad044e0d6c07f81d08023045c318819d022e051c3c384df18762cd41278381025200440e8c787166a1d4431a84f68023045c0ce81470f0e1c3439582d919623ac426f8b3518762ec434185f70a4e398c23683d7152a0fa40088901128e251448b88e90b1e065c0b481d10ff62ba226fc147033a045c3c384de9963051c0ce81170f0e36ca0a3c1170c4a051a62eccb11b760fd22edc1050b09051e08b86310bb6051c08b819d15ba1e5462e4add95ba32546df4add8d72) (q (ReplayFast.packedGroup 6 0x33141a6851b08ca34bc68a82ad014e160c2ab8775006d08e60d6827d186e18c4524835f05fa1bfc380872f1db61e5411c827d0676147412782410496091c0f2864f02f60ffc340451d871200cc2ad80dd0d6e3e247c686c286773a5476983891d12156c4ef4239835a0d7c61b827d14921bfc76d863105fa1cbc3ca8b3504721c0411b8fa10a3637945c18de3067508e631882fd0e5e1e545248701046e3e8428d8de5170609520d6cc37035a147411c8b8519da0c3478b8aa6847308e4676c51d035a30dc6dd894d129e16741b2873119da093c1238e950c9e194424a840701ae34cc6864ced8e6216741b283890066156c06e86b719da19443368e891ece34ce19c8d329a1b3c1c6868da89a672e344558a41193e1d82676c55b1da63a247cb4b85802a0c046ce8389006a2e0a28ecc37170a14745b48b8506be005c0d6837306ea1c443128883057e0a0c2ce8aa1178e115c1e5859d006e003c202820302be170c66b4b85986e35ac50b879516d3253438fcde3129d0a7673e8946835b1c7c0d68239986e147414e41ad847200c401a81ad0e3e0c3461b8b69154e2e0e31880151e7a0c04679857f19f92da678b8c36847308e461b851d0e3e0a766b98de3053908e60d6871f061a30dc78b8239154f25346f18ef0847330dc31880151e7a0c0411c872d15aa2e0a0d6cc37035a1dd6018803505061c441008bc7066e037c3ba8cdd001d14763ca851d0eaa0d544f88465038906b61af82830e2206b478b8b05006e155c22f8aeb013235e416b80d7058606dc5c2814d02aa0d8c2c181591ebe33b20d6c35f05061c4450b82f90f2a0b3c1688b05036e2e140498d3302b2035c7a281ac8e3f30dc3128dbb154e2da4018871e97e3117c2c14b058ab62fc2553cc3716d2080455389f9160a2a340074b058b3a101c1da8f691aaa2c12553c289154e2f2a5b4cc371b7639d238fc0350b3a08045b4824d0e3e3984546c28b15191c7e38f8b789cc33afc6344b69840216745b4828b1f491c7e1448e610e3d3e96100859d1796193c6348397001d36ee28e8dba9ceb3e8401b8557080a39d428f8f3f1d1139864358e6107353e8e3428ae69f43156c70f431f998a0c7c0ee841f09ed3e7e13e8b03065e035c06f84cb1e813e7619c8f9b8e621d8c5558b8c9f331c0c37f820116d13d6e1128f5a9f2f03745078b5309ea353438286489a771cc469d4f9584ce085410f832e9f2708940c44f9185fa1cba7c7c2410de13cfe2ce81fb092a193278bc795082136ee3ca8dbb0ea9279e7c589e70b8923663988aac803f236446d801f11ad39d668b8a0f01e63cfc27b4d3385060cdc0fe81551af234cc73a4de39bc6251a3bac7091e2e1dd417c89cc9f1b3b4c0fd81dd06693e2e2e482250b893e262dd80dd141e3a3c27a8c391a9a1c24658833498bb24a462e8920919712fc4654e1f8b7603745758c7f001d16ee01880330b752fc606e803105060dd46bc8337046a2bac04a8e891a9a2fc256bc7950a3a2b5c70f89f1084a16027c2c72507dd365e4c886531305244648589131222365c4844f7b804600843404f7984c6069c0f54f73832e23a26b4c5a11ad13c1e78383349ee31bcc374824304cd3c26784864a99bb0a2466e442187da0fac210846c9a7b386c4aa8f591a793dbe463892a9ed7307c4954bab8a5227d42808baa9ecb0dd401b4f5d8446062a7a8c22503153d3e39e873115fe3d527a2c22706c52c162ce8b051e7e13e2669ce8705812b9e57387608edb334c3b64f3f81ae12523b6c9f90ed9334e3358cd29cf705fc73d475d86ee1d7242ac0df0e0a215478484fa97df2fbc3af4f2b80d2024402b4cf799ee00da5d6c351175a3e1c0074bad93ea2a3c3378bac966b2cd44ab4f0987fe3312776c59d04fa05e47b14ee1804206045144a1985fe3b523b6c59d0cd60ffc795807b160a1db41fc8a189db7189c17e8dca9dab09f46628cc90556060403980269d9716743348ee11d73172c02985c69d0f13a41994dab894622046d580369ceb1c4414182ce96ff1c4417b8b7e9cc7187c4324e6181ae0cda728c37b0f01392e3868e4a9b7736ec4f84e4b9d62254a721cd6b12a510462088e1f9f0a1d42703c0371be30dec6d547dd806e128e251828b01be1f726d5c0dd18fe33de018856319ee16ee20385ba89471ac410084a30b5231ee203864e93a32744583467b8f2619ec63d4da385160a5c11a8d7b00ad35e6388828305a235e416b4d1b8ec61d7c1b2868317952f1e2d48d1a8a7f00c406e84f509f610745e3853f066a042c63a8d4d880e3daa62ececb124d2cd659a895e8bab24ac4808da318ba17544a34c5d8f2a31722eace071a9a37c40208dab127e15644a68f430a823ce445e8829115a22fc42988230df625d42cb8595122e25242ea808b0f4a1eb465b85130a2a1f222eac6f90972175415e4d4d9a9a381e3888eda9a9b01042a08dab1a9a24fa6f8c0410aae187c6f4c79908d61cbc4618cf29b5701042ac894e9b47251c4808da30a3a1e5463b4da39b02368a4cbc7350e72265a6d1cda31d0e36aa6f1ce7d128936ae0208559132e3bb44c14da3927e01042ac85410f3229d44a78d4d88e2245c616c73904f230b211fc17f01fa07b40f4823f037921962ce8864937f0bf45bf45df937e3a322bbcd4d186e177c2bb892a994314743ca86690ea1) (ReplayFast.packedGroup 6 0x24046ab88e905b622a44a286250471272603584a68ef7120c67d807705fe272417f89a900a61cb2256c0a10f1e044a208c8b100b221cc6a084a68473120c4d383c11b621484689846d07cd028638689ff0141044e46780eb8986250a050c70d01421b8c07587811102373a075c70d0dc60dfc07589db0ef903ae1bf8a0681431c3405084111b5608e43be85611d25028638680a10ab230d2050c70d095a1c343bd8a5516ba24044a68b49091e133c1b28c9b0e5636344a482d9060602844a286531a16301c59480eb007a044c62b477b8e1a12b43bd88c30e5512b63c0877f1102158c256477b89061c342b48b5d14aa2ec439380110ac61dec1c0824713be12842528a831d69277e6eb852109c22254236864b0e0e344c1f489d183ba089454e488d85fa38c243bc4831c710dc61b884128ff70a0451046f18d5a319235ac70f0c363812359c489080e361a33dc971127d199e356864e880313ec279810108010f56020814b07aa158c1bd8e4887ab052c1ea85610fb913b617f8b1c87ab052c02084ed0cce18641ea46678082052c276848b01be00dc20284fa89db0de435a43d587aa00dc020870f0b4e052c3598aba87ab052c020870f0b46003c1ea876d0d6a00da1eac6b307aa17aa192ccb50081052e02085a3029507f63988aff0ebd052e07980410e1e07f4309832302962b1c01b80dd13a1052e020870f01e607f430983230cf627e438d86970296147472b80d7064a22341e8800e864b1db437880368647113422885ea83fb03cc020866706460a2473884ed03f90c8e020870f064a27dc020870f0ff60c9433380f310ee0374098800f0646299a43bc0f31e2e15aa3fdc66701e6010443b870909da1fec0fec1fd13a304c463f41fd8e1e00dc0fe83370c321db243bc0410d7e1fee020861910ee1fea446c12f0262368a43bc0410cce03cc387855b0eda3d5c378c6ad0402193c5468cd08493091412485ec8ccf03cc020870f006a3aa422684510bd6186c333870b164e3562333c03500661c244fc84ed03623472079c0410b4603ca29fc175133106b605b801681e701040d680f310ee101435589e113f23a2427941ad80821c3c0d68613146603ca28ec1fb0cce19220d6c0410c3201040798ad7035a14fc10182890e1e14743b680dd066a0ce43788683111a0d944a68945129e1cc43b088bd129222b45b9488d80821c3c56b853f0eda048c1038cd70b8e1714272814d0b060f642f846f184060a243878ad70a7e1db406e83350246288c2f585ed196213940a68abd0cbf0f642c1453f9c3e197a28ec9d1035b010430c80f315ae010438789f9035a3bec28e876d15d61bc4007866d080e00dc35688a68a3b010438789f90b763baa079c0410b4603ca118c023178903ce07982890a3a19ec020823106ca1a5c10184c70c92035c32883350672317c630888d1f3503ce020851d0c261c3c4fc80f30d420cec2f584fb07aa3ab2079c51d0cf608c4020870f0c261db4096837501ba1c6c29f84fb0516003c1ce8be101e6254a43bc40510ed27461448e71008121de3558a2290ab112c2238ad8908b07dc19a451d8082186428e87fb80821c3c3bac79f0e4d14fe020871b0a7d1db626f8a79144e17b2294cf0718e9147602085a30462010428e82891ce20a2443b8d7504061d5c4f183348a3b1c3c19289f70e1e0c94385832909ea14a428e800e864b122c76f423184620104309870f0b460c9401980350d422aea192c0410c261c3c3b682890d2e0c923b6c67b00822bac3788ba1001e035c4fc8a508e3709f451046bf851239c2118c04104621c1c2d285a7001e037c5758a0f046a27d2118c23100821c3c01a80330c320c7e3558aba846308c418f80410d7e2744378ce1f1cc91afe1188aeb0082387c68b800f0cbf2f2c2eac6ad006d149e1e88be0864b17b40d781551e3508c602085a304620c8e29389f113ea14a44e181fb19a508c6020870f06461c24118866f07fe1d5c19284f686471c2c35f83230aef19c43ab451d93862c3226fc5f10be617aa18fc31f0f3e137a273c3d1076a211226fca3900810cee22584470bd50c7e020860d0b360cec76584110cd2076418f874f10d63a1c326433b8b362eac18fc669172617141df89f08083029c61b85590082197c386878f0efa08e63578e9283c31e643fd41ad804a146c4ef40f3802a0c0474240a7986e1c6c05385770ba902be00f88de814f30dc05387990c561cbc0578de90f7a155c61440af986e029c31587990e4e1c4423580f3015e294c2ad87e31f1e0e22057c62b1e6a156c05740f3986e029c31587990e4e1cbc647846b1f4202bc529855719e603cc6cd80b700c2146c2718cac81e718ac0f080370d3a1bc2057c0af1b21029e0d680a701e630dc78b831f04720cec662868100423e1c7ad433b8a360ffc5a98d070fc60e245118247001e16a4327423984fa08e42d585a9001e037c42a85570ab600dc3f182471e123c1a18fc59d0eda08e43368e891822080431e8b53071108e674a8ed30676304c1c48e89091635345a940f3847206b40798f9f06a22da2079c1ad0eda08da053c239035a30dc6e2871105e62c14441851d1d9e117c61b855705e61c4413e8e8d178e101424584df13f203cc101831f05520cd4155814d09ce28d405385828a3b1c4461b82f3110609f416782d11f3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15143288875114622cc38e82df124e357448a45b1802a33ca208c7851846104454e44e38c1223d2208cb49113a226c40b89c50572104449344ad94f21db41ed85f48127011404988ba844323e432988f48127011405483c1034215840708563006e1ac425183bd0752175c5ad802709c6138444a8f330b1a1bfc38385a30ca207741128a9513421f74042809316921e8c4d2877f0e3a0d9444e889b10e227142d882b7123d068602280e10a46299a070c1a101c2074e24184ad15e5038602288bb090602a41d98221001e27340708df10342074c02286328fbb26344bf89930ca6207237bcbf3111118ce00883c113420ef41d484830bae108401380150f0a3a0444e88a310e222b443f8401085e1a0c3198059102213f4359c6b30b1e3d4c2da81691b16325c52388f48c673a0444e8817169218cc56b89088c673a04451887f113a21c46118b490b1e3d4c2da802b1b160cfc64b442f8b56324c3288dd9121224cc51389808443263c05483bd0bae009c02283c101c206840e989a107660ea424187dd0022108400780150b5600dc4e68785176e3a04328889d10e222b42008dd9133d038602280a90342074c1d984830a4613d407080dd01a2003c4e189cd0eae2d2419c8cdb0906148c1e089a1102232f402c842f0ded038624181a10a4613d405483bd01c200842eb89de81c3009c50780e083a70ecc24187130c7239242d186a913823a843b683db03a5068605483b3131e068400785630ac216ac01b86b11129068602280a907520f041d9898915fe2c144d085630ac20ef424185d71022009c02c81a10842003c00a85ab006e27343c28bb71d02308c328889d10e222b42008dd9121224cc6038980834302a41de85d7004e01141d483c10766262457f8b050ac6158402983e30c6619441128221034220764c6890f127225fc4c98987136a2ce20d0c9a1133e003c7b08037034237640f1887505b22072582c4a314112bfe02280a91176148c1d985630ac2175c4e187510ede3c9a4c4c5630ac21c4c35481d31412003c1ed8988886307746e840a9886202a2560c6530b1e2cc43a049c98e2a115a054c045090602a44e488ba8153120c0548e38939b1c5466f46b392fa24cc52389808153273456086b30c72148c2908dd7008a120c25388770022278c0548af3806610146c340a9934200442368cf307ce02a400a80b5078e0f5c689800d080e2d8c0db886d059a1a0c3c28e8111463d844cf887f1afd1e163c2898c95af24cc4c0833f1e5921de2568e068d6718e42908035094611b400886b300162b5a359c0350062128c43b80110906129c1f3806b0d660f5a575c0310946038256bc3d707cd2736560898f14121ac444a85ab139907d600781f50b5609fc7534ac7804600844538681080e3c9a562c6291bfd2aee22f84470b0602c41f44aa78c1e166c7c54a4b94961c724c7c045117524364c7890d067e24da54ec71d09823902218c045086126263898a631589057638a837d02b910062008988951b0f441d34a6796b622ea531c5a50b4e003a529c51d140510064c2890b126a178c4bd40c39926120c01a84050802003c32580c300e22db46c74575830215d251cc0db09f528b62ce8f8a895b1abc2028a230959289e6ae8b090ca213f43238d1709ea0ffc1654a0f8a4619c47814a0785e20b424fac5a102ee171a47fc26503da0894376488185f6372a41dc38d0ea918e635487130efa011431c45bd8b7a014a416c78b1c211e164bf899311ee24e44928e9d121d18e629187a28bdf166c1dd8d691dd5013e0d48e44808b1c3402286190e4e1e3c24185a30d5228142f585ed07a20f4c0ab800f0092013c25384a507ba22547248a79024602e4089441197ae2452143c1a90bdd08e613e8ed7069a085c19a413f827e33f2050c2851ce1011620880a10f1a1e1c3c7870d09060d7c11c88811cd6011416c82f90e4a382414383a90842270427e8a63129a18e449589450ee722a44744639921624242fc88fe884309d421042878822011470480a10e4a0be4386878f0f1a08e41af84831cd6337c0c38e390f0a0fac0058bfa808b02843c3870d0f1e1e34208823909060d7c7358cdf11021cb441d85630ee61dbc09f89f5008a0ecc029800f08ae163431c8af309fa298c4a683a90bee24ac4168944808b129c71c8287008a0b424fac9cd07660f8c007806b017d273624184a1094e225403585a9001d08e644186250782382422082389263273416b483b80221b745938d6502b220ea47fc8ff168620b4484478593be120c38680a10f0e1044440835d0f1a129c71c8c7108ae13ec31f86390c8a1e14114837d04d922061bb84a319ba220467b4411882202843c3870d090633746d58e93095b120c256477b90e629a2256c5610d5e101451684fb0b523ab209fc13f0206041c2524411882212b4008870d0e5a0c04050878d0f0e1dec480894d13ea3bfc4a48947122e251449888e893ef181c682443f8bf23412208c0a10f0e1e3c78084ad002202843c6870d09061cb416c89f5087e25145248947129224ac2c786530bf224042338411180d27d625680110906278e2ce8db093bf120c4448dd719b510fe256801101421e343c7870d0906005c768843f09e614842368bb11101276e26188ce895b02843c687870f1e1c342b084ad0ef625344a4892b122e) (ReplayFast.packedGroup 6 0x22f442c827d06a20bfc15580730552135c06083350996085c7ba8027084e108c00a8d46902309f41a882a90556224c26580790f7f37e45bb45dd86a20bf433785628bb30d4451b45058ca62e0221bca8b0d1e10dc2ee43c98f160eb43198752832319a42ce85048233226c4e2819705c6228c43f86030bb21bec15c82b5023216542ee81910f72022404583c90f4a1efc56744db90221f72207c4db081e1d0256bc46b0c5e0fb2408c9f310212b1e3158d570e1e04fa55ac52d1a592a7679f8026952b1acc44143118c560c42533c075027602e252ccd110a5a089c1d64a4f88ca2f92523c52d094928e629689a68dcf19b46cf42878e561cb4316879e827f00546ab8b8906021c0409f8033006233cc3738ceb03db0a1c0f64837821a14f20f1cb87106e078a513c27b1b952826387859b18a237242f84a0782fe170c4f0c01707dd277e381870100f231ca4e6c427055e3bdc24f8538939322fc3b349c199e600cc60a813d8b021624083813c936f296438e49b5890a0eec25481dd0b9507260e48e3e921b33a448682ff13b52696010853a93471d8c3af8bf906ca1a0c13e85a31796267e5f48f0a931f377401b490d8c2624324c4cedd002211c24c3c651171925de19a832f02521f8a4b5c365065e24de7a1892a88e311c45b74933979e009a493c94d0a0e24fa48acf431835243638787270f32250a477cc07125522be11a8d7b066121de296883a908b3dac45f887d10ee1ce44224877926e24cc4338934908b3d0c4a38945163e2522416cf0707112076144884484af25b46e0825690231d543388b548db7129c1f78705090e1b6c62d83ca89ff2e3c4b5897709fe25723eec7530ea20d4c5aa47ab83ba38023c2c47500ee1d3c1fa8771877a12aa2b5c0270a022daa1d3c7070e120e9a2b3c567002215aa009c01100251dbe0b881a303d11dae005809e8ed30bac13b8d668def166c30785c48dc31d44212858a8d97111422885888d9305e4361c485136d1ace3128ba2817f01e417f8dd3017d18e63ca87530ea218ce29883f48c230c045da456384fa0aac6648079156915863878adc8ab31c24663454582ae1c0c3848707070617b4356863514ae00da286c76f0ee204ca277c59d092a172c0c081791b7a107401344c19a220eb40848500864b36246d041a19d2200460d084c100220c92260c4c11295138e0c085c689bf1c4c59944c1802233ba256c6b10d911006724837d0801072e30881ca85db23a417688ce89473bd44a944699dee3d02102c4050dfe1c044f0864f15e60024102442f8196051418b42c799ce0b1c65b441182aa06d2200ce3b1c910b2e0fd864a850f05340de425381960c5a11ec5a7112107d613d8095140d075600e898d09c625f200ecbdf003a23da0e9c60d0b36137a0d0cc2f002224fa0aec50d1e3d050638a8468808b18741434011802201142ac879103a901160228c4481c300c401a87131c92168c3b640db9bfa193a061c6e1047a1922054c29511c5024e6f0871c812306ac6ed406b835200540f3401180221564527806b008e3102035c4830022156428c84f307fe011465f882d149e345c4e080911eda2c941d4806b001e3a8408f8569139a39242c2876913420b2c32889471296397c44e88711bb22512035c06b006d02460088559149e32fc41684830a32270468b806b01220ea401b800f1d42047c724858307c200442ac882d090614644e08df1149e047c1ae858308aa011465f87dd1342049c36184f3094a273402c8c711692268c05e871d060a22744518871115a205c4458401085e1a0c31a8d2304a61b2c4868f2e81232c94008406b80621ac4575800f0b562b1a008c045090602a41e083bd002201ac04982810122130407081410186036c79588ba818700dc5e186af0186375a0a0c0a907820ef4008809300d6024407080450d62151420840e181c21a02048c0090906148c5ac809081270114054806b095a00441de83b30906024c0a0800f0dee16ac13f81f902ea3a2c6af88ba828302a4008806b0126074c01b409387660ef404981d30782120c01884a30d62003c130827f0d02089c1128b91055e127c27a4093808a120c29187c307ea33ec4e1800f00f209fc4e682af055605c4184406b802202a41de8045090615842b1806b050201c401b86b1012205740498b5b17fa015c27780d5004e3064070c227044a2bd2049cdd709c210c460c409180e2148c3e183f516b605046e189c280d7282405483b3077a004403585630ac20f0402284830d62003c130827f139a1a041138225197607d46f5406b890636cc007876b0ad100460d0809301c20114241806b00223a0c4e486af0c7e28e401b401180d601140548093095a0ea41e081a101c213043ee80111342120c04886830d5e00dc06d84f509fa10843198015117518ce740889d114621c4456887f0d661002048c06b03420114054809301c222ec1de80450bae2d6c01380910a8b1bfc5a24091877a0f0402289e1114e00dc2748091152a1c0c5a2406b808a01ac45d44118f562edc444406b81520f0435883bd034201140498b450dfe229c3818e83006a11b425680e10982120c5ad806b09d2015c0428411128913062518876895b120c38986391c92168c35489c11d4212b2208c3a90fba26844578f610b1e1514679801508221304477454580a6)) (q (ReplayFast.packedGroup 6 0x27c410f86f308d61d9a447c54d12c90ee65a483b9128d1d9e3c986eb0d061c445a4870d126e1c0458d8539183a1cbc25382d91ade01646108767117e206414a890081532d244a3888f141602a2447c8fd123e223c4724b1b8f2639dc61b4a3b8f261c9a3ebc7930fad12de29684b68fe331dc63c81dd0c7106460c887f090c301cc4304a3790be13522b5c6251dea1bfc3818a3b0ad60d64401467f8f2a18e433f83590a0117662d08182875b2d541d644ef80221e2c29c43cd8bb219a463b8a37079a0434277467f8ea61d5433f8b54955701b40074a3b8cfe138a3a4c55d0e9127ae2468d6893cf1bfc3818eda90070bfc70a47f18b3a19a451b8751021a009c1118b1a832319bc3a88a1b084e06422b5c6250ad51d262af80368e5318344f3415b9a1a3c1c0ad89ea8da3113409780368d9f097c22586488d3b03fc63f428b8b3a33745508c6905162f422f7c5ef18d11a6e396872b0c561e7a27fc00d001239e42f085c688cf1e5450b43058fe21d0208bc033022d06f633181bd1299095e13e8334837b06f434c894e837b1a6434b86631742198431a869d0d3600dc12b8467024604c409486d50da21b3c31b86830ca20d94398894705aa2ccc19a81bd0e121c0c13e84fb1f260c143948761155a22fc27e87b7021e200c27f8c17128a01d42fd8e5e860b1c0c3938731060a0c1c55681e709fa02d4087439184f20e4460d446788ce0dd44954467929a253c1ba8beb0d0619441b287490ec22aac233474986ea2fac091813102521a0c3288365155a13f40878e8f100601e45c74257824604c436886cf0d0619441b2833903ba3a3c4018dc104ae0dd41ae8dbf0e921d0c6244749915629043b08c4e84af0ce412b834f05a9095e1b28943129a28ec69d87491306244c4c589291162163c138825696bb1c14324844b0c992d6e324864f083e10225acc427094d202e1b9880a8c6731dc3198c7896a70cd4197812907112d163428bd8968712347384b378a4a010258fcb1f094a331c78c4b358e2209ec1798849006204b40db8d3094a312245284b3384063cc2348c69106d21d82562c59518d5121e2438485001e1c141e08ac496630f441d983e6965f131446d4251806e06bc6fe86ad04a12ca62d381af181617b258fcdc71c452c3603c8b058a5e129257fc487090a003c0bc8c0e95eb00dc0da8ea895e723847cd88de830b08940c245d58d561752575c70909412b5e06884f895632e6c01b4a8f80f212a2531c7170356185c03249cd92b6141c4b449a387a62ffa032c5a300c925464aa860512b1224e00a8ad6911b01dc523482f99f620462538427021a14ea3b2c7390e761c964a786bb80222502048c37d06fe024401b423f85f60054314817f110203f411f8abd05023afa00ccdd7003108ee3af823b0ec517763148a868ac700dc2ae8d7688d315344d144238c4a2a541e086b31936230c1f7857d134e12ac3828b36884314cc5cf43a58c9627a437783a508c610221dccd8110850e861d686490c9614c42d48408842f2ec43bf84510f01052e21484a0822f00d41c4407d85e60aaa038c14b022e01f41a8848700e22bd40c08b570949045e1dc81170ec9052e3b287950f0e052c03e83b906a2085c1d0414b80fa002c00487650f0e052c2418bac874301f4004827d06a229940238c5915b5085e4a9800b001209f40388af505562b6c1798025044a085c11c897701b20e2401a821b8812192a03ec76500fa1e541dc895280fb01f4547821b0a0201e441783998b8612aa10dc21b00fa2a3c13e835107320e84013807904062b6a1d0c765077210a421284130bba005c7c2881087331d9410d807d151e1e4c3c3879504fa0d445bb833502520e641558563187e10a4209439984fa0cd409482f311861c9439089770712394c01a8d6d07321c142f68cf28733128425284291331086e03e8a8f0eca1e4c3c38795077209f41a880250042086c446856316ee0cd4211801705e61c9439080dd0906104c1c4870b006a298c210407d8eca1e4c3c38795077209f41a8874b12a2377c03e8b570a6e223429a821703ee005c15482af139a003c179872109361aec385803307422ac203ec469029e085c007807d02161efc155859f0e4a1c841cc85c480fb003c03e802705562b6c21387251d751d961a8875511261d94567c01112a3148c0a5489386a21d542ec827d00122e7c3dfc02102162b6a3b2c3510ea61d5421585d904fa377c10d8b57004e11a4085814f15b50ee613e835105fe327415482ab07aa01cc0348423042e009c1dc875308561d521dcc27d06a20bfc1558073193a0f5403484230552053c10b878707721aec01889c3001e16a401380330f260ff432386b7176a2df426546bb84fa038c78383891605108e13e83510f7d0ee63c3879506a20bfc64e8c5f04fa0d4417f82ab00e60aa464e83d500d21aec10b80270e22053c00787950f0e307421183b9099616a44e18f7507fa191c341889316060d943b24893965e07d407146bb84fa0d445bb833506ea038a1dcc71104fa0d4417f82ab00d201cc64e83d505523b5473d81790a02003c547859f077210742e2860d109202540718b0306ca1aec323442385fe0d4464e87951c861e544a182ff06a232741ea879508e21e1c60e889312a21cdc211489384fa0d4417f82ab00e613f44e18a8e8847) (ReplayFast.packedGroup 6 0x682027c04f04fa06bc102c2f306322a420d7c59d009e09f476d866b1432005c66280190cda125433486610ca206bc102839906ca25ac58182011332033c01b8ed70b8616fc22f83ee8733370478e8383929e251c3428761117a22b44a689411b4a24fa07dc0fb026e20b2102c0790a5e0e6476b41af8b3a013c3358cc501a228640d7870112a62f244f241af8cd6013c50c8cc504fa125455081af160604044ef8952835f013c13e8aa10cd628642ce86611db6005c08b8d6d035e33243918cf2835f16fc4f1895281a309f42ce820302f22de474d8b52809f013c06886690cc2108c3cf8c9a809f034433480190cc2194431289bf009e1cb20d0c3190e59013e6e082d905e624dc4a7894d01aa068402785071281013e7ac804e8343393c4ab40d5993e2ab2068c6690032370424a86610ca21c04381871101a213f477b85c3126e253c5e78949129a03545568685111d034638187010032125433586690cc219440688cbb0b862a3c3818f4913ce1c4449b894f129a03542a0888f183a160c22a89490d0a3dfc460888b0d8a03ce30088e881ab1c0c7cd8339100619ea068c9e70e221c043348019092a198432882d905fe230c3918721126e253c0688b0d1e3a253406a8455138103564a386851efe22fc45e88c1104622b44458bd50d8a369430088ec81a319a4330894f126e00646e086511e02350c45f88bd104622b44a189471a72278c5ea407f8e2e115c66f800e80df1e7c590406d8de20c7a00cc66d0032120c6eb89a6803330dc65f80490cc201b4024894b0092006433480df092a19b458580111d12015c26781a10ade194403f806f1cd901fe34285ff116622ac4458a410d8a1d7c46e84550a82054a037c5c10ca21d04673806f0a2624fa037c0e7097a145a036c959097a263202bc99717d624ea027c92d12b2257c3eb891912ae265c13c8fa28033198402480df0b3a00640278057080a18f431a806d006e06bc0088add0e06057c0bc81731df101b602b8635003219b474484950b3a04dc2ad8dad0e022b740a6860f157a197c2f54057803219b474480df0b3a015c036864f195201bc0198557040a37d2037c0371dde2b72036c6ab040e00da02bc1ff0ccd013e00c866d1d1212542ce84831bca013c56b83f8809f19b474484831bca00646d6863d006e06bc250859d0b7a170c2a2815e803319b406f8495009e0064007806f18810066241840707760062027c04f09ce003a027c66d1d12122c6f2849501aa012427c86350cd2198406f86510b3a0354744848b09ea156c0088541009e1c0c38b807f00da015c04e813b021e24dc19c80d113263e6c4ca40d18a820044511895c80ff3b9403f84bd121e265449c80d1124901fe496890312be1f5c03f40d186ce01fe19f8f9a809f00dc008848b0e16013c75e40498cda3a2406f84950cd2167403f80090916035427a8b1f00821c3c3fd870b164201242bd835d021d01fe3368e890b3a01fc00784891a2e101c56a8b1f00821c3c30682490ccd01fe06f8011092a19ac068807f04fe05e465d82ff05e60b54079804100f23102079c17904fe16743878a210c1a2ca4275809b063e04dc09940d18cda3a2406f84950cd616744cc80d118820104387860d0a8a1c2c27883f90d5638341c1407f8cda3a2424a859d00fe1c0424180410c1a13ac27b84050c6a2c4c62880f3029a00dc55e81370cbd13ae2ad855709d60fe601b8dfd0ccd01fe3368e89092a13e46f28dad0c6a00dc07980411eee01fc62040f3835e158203fc66d1d12269c03f40df81be03cc1ea40df81be125406b80110cda176c744855b0aae00dc1008529080e27b472c83f9132a12f4620895e87f3037c2ed855b0aae125406b866d1d1200dc294840713da080472c86690a820fe44c9895d897a31044ae45298a5227ea511cf9b1d21176e079899a8a5331fc50f8a2287f31944203863d13da0cdc19a810b86ca3e72079c49501ae19b42418dd709f2101c31e89ed066a396407840df892a035c008866d111203cc4cd849501ae037c599810d002219a4330866d111203cc3cd85da81bf125406b8a5113da19b43348ec301be003c0ee810b091614a206fcec313f2101427d810101be009c1fc800e863f0c7c01b49678ade150c4b38e72970b19f41e185350859259e008896693cb121400747fd80ee2f0221bc2710b1e0b6c2fe89e4832b17f40cb87fd104221ec45e81cf0236065421b8d08970731b41a989f318c52dde1ac8bdc96e7148c63e807517e92dbe138816919492bd638785a30d5228bc65a84df11ce1d4c1bc8af50ace11245114a8995120a4a5b5c1310ed92d8e17c8b1c824301dc09040af898602ba47ec8fd122d2d1e008894e96371e545904a3b8212088c153835a91c3092c0dd40af815e2382173c8cf12020b9c47447d98e4e1f643954979819e0cda47ec979120105764a68beb127e05744a148e78b4628bc35484df0262159c10b8c03089a2b6245ccc9511cd029e31580a68faf386c4af43a58432087c1d24793917214b45a38a468ecf1c0425247538efe04c43be4097812e003a053c663014d14e617e82aa814f1e4c3a88753021a1f5c51d870d0e1e1d9c21380270432087c3798bb9014e39dc12f864c814f109c053846b0a711d9e3c987510ece14c429a8c368ecf28ec3c987510ea6043419c802707ea))) (q (q (ReplayFast.packedGroup 6 0x24aa170c92b04433c4c4a741d79eaa22fc41182b91ee6251a0b1c50b0f91002e170800a815b1a240eb400b82c60e6400540a986720cfc197892a8017058c1c8824f06ca02b43c7870d0eb634dc3958b210c6a0b6411088df091224ac3628c7907020c0c19c81231ac21624299852d07ca262405c80590016352c372804b0e1616343b28b4910b61fbc410881501510886244878f0e1a1cac16c863516422514362822112990e463c78c3a815b058c3c7870d015a1e04116c24f0eed02b60b1878f0e1a00cc22f86cb027a02b4395416382c62514386878f0efe29d469b872b05fa186416c82210fe22532110c011125608841b283f884432d7c4748941128e245c0cb84790b1e0e420b1c78f0e1a1cac31a8915044213dc3a986bd006e0c0c65a824706ca0b6469b85f712322514008875b18f20e8419c865113860774073813b0212162c1ef83e5095602e44c4893f010a1dac04f8ac30072193c2c68163045a2594485892112062dba116c8691201058e47988e311ca0adc40f8162844318d469b862b0f1e1c3439582d9123232d43bf894500222524480891f11e623e447682210b1e2d7c23c822c923f1c343c7877f1256247c4a6833f10d2251a48fc653129908b63f7886f04592466386878f0efe24545a4477f8efe1df41bc8748922b1e3c36241418d7a1d4c0a08036921f27c425580b30dc1240e39d84891255237e3c787f0879b09fc5a14191879a064246ecf131255218e2d18283164e29843618cd70406215476780371caa218a469c2fb02411dbe00a876f08d62ecc1f7839500d210ec05d48d185e21162447c27102d2065442d846f086d21164e380ba9063142c5cb480b8f221a9c3a4877c8fff325449547838e921e0a093c7ff024e00223ffc04d024e038a347ca8b0d1e1ffa401c797156910e621c82ce82370b7c138811a8523163c43888ad10b629a41488742864b006403f83250b8d18ce3ca86328ff70c0c58e407f8b4601fa3d5c2f304f61c3c0d887aa814309ec38780a10e16169475a47ab859e28d43d4c12d01311d0668b84831e8e3102391c14d03051c863008a0b0df62ba2378c0f30d9316743128a868d8b1c4414083f88bb3187c51945cd878235b42368a870b9a00942ec46b18d66326a07eca27177a03f434ec59f1d691a4663687ab18ed197e179869a850f0bdc14345d78f321cba209c5d706022dcc2098c7d138628ec1ad8053043e35c231ac70d0f1e27fa2a2c62f16990eb638a8544874331e40088751075a14cc10c83a110f21bfc35e43a58022198c34c8d2d0a662d5429883a518f1176e08489c28b7f1ce4495457b9c2e0aba2b1c6c9181915863ac8cab13b115163c582810dc61d243c04529923e181449143b18762125a04bc097019a3c12289c4a519fe271a27bc787175113ae3ad884488ef1bec23b44d183c22b1a260c6c3163d122e159891486331b0c18c445584f23382121c7390d21030e12180c2870714b4418436d8a5a13021a5c283101503663548ae081a726bc651400f81a6003a066c0cd001d020606c800e80d301a4007405580aa003a025c04b001d011e023800e80a3014400740398072003a005c00b0101038e00580e28013002407140998012026204fc009013d09ae46888d3104e237a0f6c927128106be26288de833b01d42978ab2829f125433686690cc200ec079814f0c4e19ec180819d0276005467e803104d607b471341518cc219a401d80f3029e189c69b414f9c963c8a07cc9ed154103ce01d8627009f121c4f1403b8076122c02740d58ebe3ce4764404f8cd22534027890101aa00ec0d78661127e251c4a480190cd21984328859d005a053c0798d6b002e03e20a7c46f08e62c9c49740f98d0a18946b58dc1119e250403185071b4a0d2c4588455109a34841f740d5835e253a01dc661035e19a40278019092a194427580d5075225240a7894d120237044a789470d0a250449f88e9122e11c44938da50c020db4138819705b62bf4268834b1162165c2ca80f9109a208c3d48497007635120a7c6610cd2013c0d7849509d6252400c8dc10ca20e0a06ac66112921984334804f035e1254328801909d603542ce862518d217240a8814f09ee0d9434e896a89ef194433480191b820e0a06ac0d51c5113ae1e086b3152a326c1818ab90f3d03564a7894d0dea24dc6e08db70e86035472788ab0d0a3e020d7c1af05c230da273ce51006d06be24581ae8947033c63f448b9ad618941e0801708af0f2c4f141af85c21c340278019092a19ac330859d0c4a2a541e089e3060631a42e4848500ea053c25581dd02022ccc0d783e71b5e0f5c227864e8137285404d437f80ea02e2140c6e306fe158a027c04f05c20a0218cc52f163d0b863128d368503068413f8281001e1c2424a82e100f226aa170c04f0e1a128a102c8cf11d20b8448b41a1809e1c34335859d1db608140d08319198a122424584570b3a05e47768bcb1d3606ea245c6b10d5e18dc01b837b065d1226386878f07f20dec1bc85628633189418c4457933e254a1fcc78f0e1a30ec3bf83998d621d2218cc04f1a6e167476d81a1040a013c386866b0cc206bc18c8bb119c90c66330866b009e1c3410281af0b3a3b6c0d080170632305467943198b3a3b6c0d08017009e1c347128cf2835f11b42218bb11c490686027870d05fe) (ReplayFast.packedGroup 6 0x1a0c27e8d7311b234ec32b834880f7167401d86250b8e17140c0817900f60efc01383b5022e081c662800f1605081e0ab81d90b3a00ec31285c70b8a06040bc807b002e081c324844f088a0fb203dc04104be01ea103c92b008237044a78ca91b6a34c4102893703a723a448b8947193e2b920abc6250b3a055c276803b0082171c2e283bf076a28640eb814716da00d412f415783b2167431284e70e1e01bc0ab845f06460cec1e986ab08a5055e2738d6b0e1e167431281571626319c4a788dd0b3a0f544f5825f0fd206d20abc4e70c4a35ac0ec806f02ae0f44387859d0d5a00dc09c82e107aa03e4246804b18d236641ee80b882af1c3c2ce8a090be231440e9815709fe081c5a144e78b3a189401d8041070314142e341d98c4a139c1c0859d03b219a4282c86b0b8a1b3c326438189ce32841c044e78ad619fc4a9444d808227e4510443d85061b6c1f78c7108c222bc1a58f64878b0f1428244218bd2221a1f5c27b0a4e385a1e2c77b11610ee624284a5094201d44e189ee81e301dc0784371832e0b6c0b48437194d0a5e32887468497271c25241ad8e222c9c1418be90d86080c0eb8b5d035906463ca8190845704a4004422184fa267c10189e91665075e324864d089610220d6c231030504f610a892b0016088205bc215027a1c9c05b87dd0c72113205bcb21042a002c05b80410d622da205bc00b129e08544a482151642327c4a0894d0e4e1c4438086ff164204f405b845f08ca1cbc16c81ad12020bfc46181d705fe19ea0ebc2150016108c5868c5d003e009c2a68bd908f2022445f81d710a609e425c892b078e0fac12f82c0835b002c10a87270e221c0c37f8b21027a1cbc16c81ad0d623a920d6c28d0a9a2f6445f882310fa3a940f688e9122e251c2e38f4f0e4221ac19c896a83430cbc4bb8b53049617b209ec215027a1ef459087271ade00ec75283e511b906161b88040827b02dc2328215001604f45908d9b17da00ec5b441839d9e0cba09ec017016e117c10a8b210e4e366c381813d07d60f5c01d800d03ba002c3df8185055e338c2968b68827b1c0c59081dd08ca04f40d08c79078a2744583413d83ba00341da83b30f7e061467182ae816f02dc00b843d027a00cc1dc40b7964208544a4872f05f21ef405b800b030625340a782e1061a3a9411541838e5e060c2c0858b035a10f20c1c0b703ba108205bc72f030602dc2c08589020e009c0d683ed0e4e0ee437f8447089e21b205bc72f087a005c46180b70b162c8410a8297137a1f74226c8dd1add0a5e10a800b052e11243658a010e4d0a5e4a684fd0a821c9c37f87031ade3d5439888bd115a3c343a2833919720a5c01b41838e5e0854005844d07de005c4618e09016e25242c58531083a2c84170894d061a060c6b78c9b0455060e0128cd71d4a060c5d3444d80461cbc2138e4d0b02071405b843d982a0ee65908cf2842b18ac3cc846b087a085401284291ee1085621e82150a6618ac3cc872f08d60ee40308581016e04e409d8c15062200dc1ca8ab70cea0f121dcc43d042a18ac3cc872f0a660be43de846b014e002c40d8a7100821bfc38188370a7a008409d8f710b1219846e083c50772003460180351776045c7ca43b98a8211c42b68031052e38cc4a78683077110f6415879908d618ac3978533087a02dc2c4844d0a82162c10a82f90f7a029c005881b14e201045fd8d130e0635bc6e084710ada00340188131025631a471986830772139c3328cac877324dc1dc89c8842b14cc31587990e5e11ac5388701042a129c05a843c842b1e6453887010dfe18ac40d85330e5e11ac00583b3077a14e418880b5016e31047108589042a00d4018856c842b38cc3658409169e1b5410a864c8a7309d401a844f1c6514ce23587990c56005c40d89c089cf11ac3cc8ab71f2a1bca26dc79f0d6102460488e2e85bb24744b0890705ba2352244c7950e5614b443b8cf9121e070a16ec47905ba09c468041219282140c4a640bf85fe02fc09040a1814234aa1fcc71105062f1c2418711164e337c7618ead069613e4266803718722caa1f2c79509b50f7e3068c4a857b0af478384f509f2112401b42bd81ba284215dc61d15950ac663888ae81e30ac40c080f1094e0aac1dd8e1685630ab41ef82b0846f150c2a387248107019c000808283ef1cdc345854f1485014e020848300a6245c548835f0c4a3a32029c2b303ee014c45f41f78022253c0fb80711ed507de008894f00822534398823707f1014e0208053164a250c4d489da80a721cc15989470022253c02083a900a613f424f85190a46250c4a685470e620f041d989451d4a385c11b88bd115a1d1419c8539055e23a40b087d280a7251c020848319f60aec41182b3090600444a788cf01120ef41d98027094a385c75a81f702ea24ac1f28455057a0aa465d8205031a087c02981e48577120c59f41f780220aec66281f701ae2cca15dc4290836335a0fbc27d05663314013847514d607dc46788e9040a25ac04482ba846f120c5fc87631a360d9411b83ff0cca148427c88a51d590fe679b894e87cb0b6417f8455119d01f613d807c87bf1c1c4da8e1687332d5c1ab83988743168434e43998a6e2d5c280818107320abc3838e170776172a1cccb57030214dc280849f0b96120434e43918e92139a1c0cc9507aa)) (q (ReplayFast.packedGroup 6 0x1ec420b8255091e09ac285800316820a643d987cd0fc220340528082800709ac41488ad067e055c35c87350f621d146ae84170a161f34406823309a61fd4139885b0036000c4a7426b84aa123c4568735067e055c3a28d5d082e1ec440b828d054209ac0df82e9192a2a6c2b7851684d70a8413588ad1aba194c39a833f0e8a1ec441482b2854322b40b58d5d0ca2194c39a833f0e8a13f412a848f102e09cc4b4897f02ee330a12ac8ad02d60a940ab86b912b60b1c40287e70e6a16e44ca8255067e1d146ae8829102e09cc00182a10532124402f820710b6094c18a42a584aa22b40ab86b91aba194c39a87b1067e1d14414826b054a257c00182b3854203bc1628233028a201c40442a1915a35743298735067e1d1420b87b1105209cc3d987cd04761fb43fa880d10b605b4119804305410a9613588ad1aba194c39a833f0e8a105c3d88829102e09cc2dc82c70f9a1f9c40287f50466081c14a82e902da0004150c1451811081e45687350b720cfc3a28d5d105209cc248805f10b6032c08a820684d722b439a833f02ae1d1427e8d5d082e19443d88829102e09cc1468b4105320b6417580f5184a1ecc3e687c90fda1f8440680830922017c42d820706ca094c4b68eb7114a328c5b288b71315094e1b4836b14f6094a103cb751532081c53d4255915a1cd419f816b02ae1ae43a28d5d082e1ec4414881704e6133c413850b139a257c3d987cd0f921f84406800303de2d0414c82eb010507be4568735067e1d142858d5d082e20a4139826b04a9055e4568735067e1cf4008874502ae07b20e6c1cd16e9055e0f78949115a1cd419f81ef102e004413082a104e63574518829500b20584329815684671cd419f8273062a0b1411981cc82af055c4a242a18e6a0cfc3a28d5d0ca21cf41468c25129207b432989450b3a1772130c16b1295095611d885a84932564329895483df0a844568735067e357432882490f2220a4139885b0b1a1a6432481ef04aa1e24189425584e60cfc39a882904921e444568d5d0ca21a643a2801104aa1cf40f684fd0aba157c130825f0d861282150c011052f11e44a0426b89a611fc0a282c4849300444568735067e1cf4124896102421d1212ac64b0c8e07bc37f8af706250926456833f061a28fc4a1423b84221fcc00d420586462daa0f8c1ef02aa2c5c189416b82ba22b439a833f0e7a253c5a38745001604844a1415d840a05740b58817067e09cc3cc823b128a187c39782d914620a540b0805903e108ee0b5815d1036251c3cc88170e6a0cfc139858f10b608ec4748c99113108ee3cc828d03c22a1447e829508f20164620894083e3187c2ec86ff0e022c14514416b928608140f8815d067e09cc2d688ad0e6a1d146ae841717320c3451f86b91052023c4ba83671282398c1dd848302d6245a0f8c945115a0cfc1868a3f128222b439a833f0e8a13f40ae881704e6120c5ed88ad1aba194439a833f0e8a13f4452815d0906052420b8b99061a28fc414827302ca16bc3e687b3101a1fb42b880c109ea150411d89170e22337c01c80cb00520dac0f88b7484770d9c6168b75008608ea102c8ad040a178c4a4423b839a081e01480ca840b22b46ae865102ba1b244a2416b8b3a3a7a0aec20500821d6c40b88ad067e1cf4139828d061a057449f82070bc6252430987990e5e0b6414a889900c623a40b588ce840f010438785cf102e22b419f894518de166c6ae86510b8e05846608b40840b22b439e81ed16110766388828682ef016414c81610b3a3ae20b5c1e11879006e2d7801a82af0f0425384ab0e0a13f414b85ca829f142c4db41478c1e004a00cc59d00323ae209bc16b0ea1043e4fc810d02122b5c2038f0481f7146406e855b1599039e4e384a681a300342d581d6819b088c0848026816f27e475684f91efa0af202bc05709da19ea03dcc890ebd015e0248b6880ab2cec18288ab1072135c3298b3b11562904458884d0ebe1d8c11d868b022a26ec4208055081a0eac1fb405593ee125c01e8cae809737041ea805680930154388804902ae0764312859d009601041ea8019064a0d7475c86f7186627e44358177028e0efc324802709e21394356810f00de04dc18f404b8092253c46e81d91b82167402a87110566055c0248625129e2c9c141848d009631a4328814f092a0ed4007803900a20d2c18f811106ea0cdc1988637067204146288133078e150449f847100f61d7c11d82550e8622c442984bf11b612e434587e480f722f445687431a0609aa02ac04902ae18944a78901060600b449583d500962df40a7404b8b3a0e02024c62503b22a4403d870f0eea1894548807b009618942ce81790b8e01241e6404b8c4a0764548804b126e24ac0ab801701f601ec3878883016e0fac2ce894f089a28241e883d31b5e034407382af00aa060401380cd006e1ab41248b130c920634328894d03da081449f8b3b1162208c24588ca81cf16741528aab092a171a02ac01701f60fac02a40d18b3a253c19c82a1106e17242e383d90ca2125408285830a823e6c6818af280ab16741578181028e009c503857d0afe043a025c62502ae005c07d81d9152201ec387859d129e1c6c66280d114120f44025805501cd03ee23283bf07dd039e18683eb051a331411c8f070662009c0da836501f6039c56e8f1d021e) (ReplayFast.packedGroup 6 0x18cc64f890104e2364c2c7867b128a2e240c841e18e1a253c2a68737030a00a4030847106321c3c37f894d03da066c4808271097e233c18b8949193e3a947a78afd1b2618940248347068a194432b85970b2a17142e387c50f4a0ed40b9803883370184386894f0e1e1c0c37f819b1d4a3b6c02b419b8f3218ac7c88214830b1c3c4a3408992fa029c4c040618d66018404481850c5a0bf42eb4185842a0182044c061062e1c3c4a38d810e2223f40448dc709fa0184053870d0052370418c894f0e06061448088cf0a9a11e41388d0110860d9449b885d15f208d2044c061062e1c3c388870d063200a403080a71b821c042528059030a11e463889471202251447e88cf04e2163c04486fd063209c4386894f0e0629344128295056e231c19c8365066224aa0c2c02912810186386894f0e1e1acc0308ea48297163c615413f8e02371c0a5802680c31c0452387950a5a1d442ed875480a73c3c69a402980c200a4029870f030a1c343878b6880c31c3c359804080a71c3c02981e100c1014e18b870f00822c9418a87011bca09d400b831080531c3c014833b00a502be057896e80531c3c020833f0d660c64386894f0e221c0418f813f014e148c63e802912562d2449b8f2508261ce46a1840511fa31c445f84f5104615042b382b7056a251c2758111033504fe18f870f00821acc386813f12de1e7c5c480ae827f1c3c3888041063e18c409f8112863f1c3c02086b30e1a253c19185231d4a1c3c02083231bae1c342918c95125607ec59b84fd129e1c4438187010dfe2e8428e831f0ba627543418de712ee138427481bb1caa0ce41cd8e1f1cce0d9478289c71a763c02191c70f00820cfc359870d129e1c441928ea5005224ac49b87391a86240418c870d0e1e1c0445e8947128a10dc45c40298e1e01040148322864b1c043878041094a1c3438180a7192a24ac1928de701ba3a84457433f8e021484536433b846e250a192c70f00821c0c38086ff14a6147444a8e5701ae0af4084876680530d543818701159e00a2191ca0f004d0c7e38186ff0c9a193c5d081bd12f2379a18cc711122d0c5e0f08214862b1464020431399ae10740684107820e1622163c6ef1c6a099a162c2d30f520b3a140c7150d321b8c1408782856738f416742a58c9e11245ad406d8c3a168c03642a18c06261214cc4bd11d6182c4ac40558a0e11cc398865300a9045670b870900ee04520c2c795030901863cc80410a32310423580610206071205dc0771a9205dc00a82fb0272385c13d876b017509ae38285a10b3e039a130c5f70b8a2682067c20303f6020406783fd004d060e018803303062d4a075c611119e002c0754255804a32a2129c713046508ee1cc84a907860eec1fa857a84671e4440586a70d4a0e42108c487134d08261d084a8840f27c468841f1801e009a0f7c2ef0c5203f20bbc177039b357c0b886c282ef01dc6af817b1c41058e65183b315d505161d984a0822b0ecc25340ef8caa0962065c55b09e903162ce84e2814b3ad425240838b52101c45282c11d11016e3808a6e8087009c6e38a6c8053035c15e401b8b8a171c1e1817302fa0c64013400782e605f42604003880e27b2000c157129e22b439a8003037e001c2dc8000800709844568735067e1d1440b828d184a04d40018082800f22b439a833f0e8a3574328801b1052205c13981bf00021444077850b058a25040a2893f1286001c0528944800322b46ae8735067e1d1420b801b042220a413987b304761fb442d804306d6016c0148001085d010e4568735067e1d1400d882916ea2a640a284d30053006c4568d5d04221cd419f8745082e1f3440687b30fda20a413985710086032c0148115039902960bb8c40800f084441487350b5e15c442d880d08fa11ec003408395361cd4139801b115a0cfc3a28d5d082e08ec42d82110ade205c14a849100b6145a001c01b115a35741088735067e1d1420b8003102e1de41748a9b011d016e00d88ad1aba084439a833f0e8a105c0f78162807f1b0c710401b902e09cc19f8299000622b439a8d5d0e8a105c07a805b0b5a023c40b8273067e0a6445687350e8a124c40b8273067e0a6439a8829115a35741048317018200fc02d865103e201645a082d9051a020c16f82eb10b630942c68917127e188c00d85c70b8a05cc1dd8ca31e0a10ec467408382d6256c0f888ad1aba194402d80678b3a2c3a01fc05b102e09cc19f8299115a1cd43a280f509fa357402c8b41000605ac4148491007e020c1048975062e045426980cb0fd61f7c03382eb198625a2041c5ad0189016e40b8273067e0a6445687350e8a03d45a0805b092200fc04180a500cd020e4568735067e1d146ae841702ae20a413987db0fc21f9c3d98149041225d44c1831706d6134c065405b902e09cc19f8299115a1cd43a280f51aba105c5a0816b10b6020c175805b12fe154c70140838e6a09cc42d88ad1aba205c19f82990e8a03d420b81f11682000c0ab816b10520a34041897f1306023c3e0820912ea3094531831712f600f42cb85950f5e001c3f687e1101a094c4138066810722b439a833f0e8a03d46ae8417105209cc0a4811d0f661f343f687e1101a020c2b88507040d07c6001894880371c1438087090d8605cc0f88e68800720a440b88ad0e6a0cfc1398d5d0e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x6e005894f128e01a43988917003623a416d80f30d720adc4a2858f032a0d1444740f3922e006c47482db128e065c138800b129e01a4398828d00c21cf47528c9f005a2b9c4958365012a03cc2ce80bd0d862b4407c8559077614bc6e385cb03f607043248d8301c502f61018b790462034200dc0690016253c39e80bd00363a9205ec06114ed006e31380f30b3a006a04ac06104ea2c92034c049127d018e2d385a500d208f202bc2011921015609c80950179012e03087990fb10126617800b009601842ec848f049a0122025cc2f00c210bc39e848f185e002c02b89010e7a123c617800b00ae015437a892b00c20f546ab88cf129209cc0318c2f0016253c39e848f00963a944a286b50ca623f42e843d5925600b44a7405580c20154126cd5712e10156617800b129e123c12683d5128225244a2854d00aa23a202bc0611492015a126c061085d06e60dc81bb11c209345e543e587e2335a1e2c949128a0f144a3413d929a1e540538061163626f43128631027a2abc2338949128a002c4a7890111d21e54030872b05b205a448b8947032e09c453f887b102e2b7c63c413d929a11046e28061137a18c41f2813c88831e54030872b137a18c43f88302886f163c3da442f8f3229c21a5cba103f63ab4325834b18610ebe1d785b4882f19d413544118022168c35485ed0bd60f4c1e88b5b06b70914208433d86ee2f2a13fc27f1a3106d635f80610b3618342f740e18b3a018430686a91c9203846288b13174a36bc323886d0c9e1f2c6da86dd036906461f184aa827f259c4b941258082120c03085de8007120c2918bf501ae0cf4001819081631d342968109044e009c37084250b02049421484a1090a04fc7168581024a0424013807701620d6c527877f144a2fea209c413189a14b43ab4413898a270c03a88ce879b005467a405d989a0f340848a390a020db438284830d86158c24e805d1ac617142fb871d0536226c48289131482310c6598bd8879b31342968b9285370c4402c87050936172c3ab816106720a6c38e40e58a6a2d5c29189f101ca2072135c3c104d62c3a174c2e90799103638284a487ef1b0c25243eb857212cc54043d9802a0bec17e886111a50f3630481691495087600a82f5079a009c22083b303d2068c21d884483d307a410e81ea879b0ef422e83ee87970bd45d743ab8c5e1dba149cf990f0506560b4827105b60a4c43488170cba06520e8c06103a10c06180806116e105ce5c587c681d71674030862701d603cc2e385c502e60eec4f68ad0874301843128883073738241b443938f3201241c8c62506d100ee2ce803b03590e061d389ec86e312342b442c58272366405c4285850a0b121b4c3c108ad0d9e030827d04062b421aec061155e04543c242b587822a544d38625079612ac24382b486ab3bf425543498d8612a219fc02513490c960b88ee6864709ec468431f86ee24c453e40f180ee03c41c986c2814302843d586c286331d2c76c89c283e73a8c0f9431580c2159c01b8da718750c4625584a716ae120436142fd80ee0bec6ea8cfa85c7169454641cd8e12073215ec2bd0c0e225a15ec8f50bfa261215bc0610bb10ad605a8016852f1c5c2f640fd8c460bbc07e42958e0a297436142359476172a105c621199d043e2cf85a100d103ee26288d681bf03dc28b40298052120c2dd84070b52295c6eb81fb0582089c2c840af89fa0512014c0dd021e2b34444801113da08d40fd8183044607741ba8029015e1bfc32480df02be179c38c40df81ba043c44481fb159a00444f682350306077405786ff0c921a0c0148523067203ec096836509fa120c78289c700223c0469d8c4e815f03740878acd0a4603ec4f68889046a0044014879d03f6060c10f81dd025a120c27d80df19ba1c2c78285a30c7e271c00986eb015d00a606e810f159a148c444801113da08d40fd8183067203ec096836509fa120c014894f19ba3c144e38f010e62051e3a288ab14820cec3b1410f93da120c098812f0dbe043c52b40df81ba120c105814701be27b411a8dd71112295c097810f81ba0cc411a83ff18fe043c01340df81be275473788a48417120c014820b1bae295c20380f884eb120c13a420b8052120c1058275877603e2105c6251459051e2418147094e03740988889025a120c2de83bb01be27b44fa8f04828f03740988acd1112127c0a38a2c80a70b4c168818d00a50786651822302ea05ec1788069087615cc424419b984623dc6dc89248323120c15e41218df6226c4e282e3023211dc5ca87d480c3066c4a680611286143c014819b02421c3c4a382750e1a370418c894f0e221c040f0890104e2064435c86b309a22514474816905b617f41b88437032a082c54441e184ea066c03080290e061c040f0427580c2044a0f6c5031285078623a8077105d066e18c819b04f224ac03882711201066e3868029129e066c39b89408337018461b80a703231c340148061183a253c3878f37117e0a5c42189470b1e1acc4a2418588f22412054c62517ed014e1b2805280c3018449f802912820184014870d129e1c4438787030dfe06141b28c89126e0f944a681ed0336240425f88cf062e327c7528f4f15fa189402483390152194400a830119723e0c71341858e1a253c39b81850052018423883190e1e15340f080a70f2a) (ReplayFast.packedGroup 6 0xe030848319ba000c4a6802900220d9400f811707121f8c01d8acd09f2101c07c8ee300a6168c026801b00962442026c0290acd00ee008894f00c2120c66e8003129a1cc427e85191bae343c0ad8339028d007e030828304d2007c0088483129e2fa41fc807f1542148c0798ea4803f040400f806106ee0a0c01d82f705a209a43ae86c300162fa40268c8314fa20442524101803e0394134403b803e09a401d80e58f0e2e0a01dc26901ca1b0c01d801f06ee002c1418061067e040408681371a622004093810b066d04061bb8283032629f4080812705ae042e122829f036d039601d801f06ee002c134828301ca042a09bc10d06c5042e5bc85ab040628aa01dc01f06ee0a0c09b803b067a2de463f820313ba03fc72a8801017b3d1405e403b84d2007c030828317d204dc1bb800b0d86014c5028aa11cd600ea029c6c30495007e00f894d00a6042c134828300e2029c1af818704a20d4c33881fb045207cc136410b84d20184141805315a2166c1d04053803e2534134828301ca014c02e82b480a70d7c02982690506007c4a680e500e202860378f5d0aee062a037c5ab0155014e00f894d014e04f44a0894f0e6e09a41418061036205640aa81a30e1611bc640806f0112346c10888bd13e621645bc8b3305920afc06084dd07e2193c341894700a62512044c94d014e0af4044897b0c0223c2037c01f04d20a0c4a681b101ca0ad200fc06f01421cf44a781c1021625bc3cf8a170986007a085c26902160ef40e4873d014209a4030869b0c560be4704843d0e4d042e13481c90e7a042c0d6870500c20a0c050862b0d360d7c68f8e0900760dd41b98de7006e11841f686ed1b5e0b2c133410b8142253c4a087370ca22e8408588ab148209a4030828317d2253c19d8d1b0ec62b4400783650c760cda0e4c0a10e7a018432f41c18e7a028413484db00de09a430f839b152901be134828300c201bc30980650b46309a085cb81128501be39e806f01430284085894500ba09a2085c10b038209a2085c9450143253c4a081c90f32252414e82690d6a194c2d6894f0506153414487050d8606c41458901014234c408588d0851706c42d68269051a218c7a880aa839316b4134873d129e01843958a750e4e0b6417b89010bee23a400d81691036252432981c906720a24361886316f22ccc7bd822a85130a0c14f426984d20a1e034894c84eb0e7c2f2805105ad09a639e813d186d04de3c3813684a32d5c0e8423b895208ec1e185c30f85019e3308066849b16ac6a942098e0a0e641e18208847f01dc757423d97061d2c54b81fb16ad039629b80e4846f270c3a68df682572de463f812b01fe0022116ccc50786172c0bc82a70691085617880f0807f09fc01f41d18d8605140e840a58d86051405242059a2237ec0588a4683e309c432c41c388d6188437440cf840207ec067803707f6100c0f841418e2a05020cdc0770ee105fe3618a5f0149043e2c7868f0ac10336314817f021e289c11f40b59dc23dc2059c7490f45013e314804e81570a247b1405d8c1e166c6d883c1154e183c55e859b150e1c042438aff09061c8c4358add0d06017418884ab1b8e10ac29d86a90e12194427e8dc703ba04046408c95066a24f457e893a80bb183c2cd8a87045a1c24307859b150e121c38083c1154e2af457f872315ba02ac02e821500b20e1443586c3002e358c63883ef02120cd42e680b303860c2a059c2d90ca208dc4a640ab878219d4369807513c1017638084870782183c55e8aff10d61c242cd8a87015604d433e87fb002e31c42a4819b019a0cdc1b6805d1d8d02ae3078aff090e166c5438205152a0c0c05a80b301560dfc24a420587822a9c24387010c1e2af457f872315ba09a402c83850d861c242cd8a870ca2066c0668205092a09442518ec1046f23bc48042058c1e1042066c49b090e0f04553860f157a2bfc3918add070a166c54382050eda03341f78017045b01d424a40cd824604a4116886b15921b4c23680cd0b0a0cd428682d4842b183c2cd87170872183c2cd81b10d8636c2108c64d0c92360c22585f283cf1a5c37641d18d86128425283bd1e51029636180a4816f00540f3806b034a00dc4e382c480072e0c291800313da02da0bec50902f9000e29180030e9a22920cac62d03a105f6399885d1162103a087c10f1c8d05ae31083c108d602541f7817d002d04d628080750621025631083c108d6371c10889e080770ac425284a7084e14ec0808a12805b1cf400d8061005a295434d894300760be44ed403b8036012449f802d14aa253c4a18237026a24ac39e80610d360b64398828d122e09c404a88e9060605ac68d86c3007505ae024893f14aa253c3988947117e22f4411887d115a12d44a282b504d613f459e4135929e1cc439e828d00c20c3464a816b050e22f45fc40f3850600a4241806119ba379c1fc8be9166e0d2c6eb403b8036251c4a7813512561cc4474802d0d72012449f828d01e625140ca8345007503ce030861f051500ee16d858f111d00b600d8943005a253c0088941007625141e2816911d2250c04ac0611aae276a01dc0490de224fa016c73d009224fc00d875b09b63a9200dc28d0e7a002c4a78069003603cc7528b7f005a24ac04a803a83832dfc005806111061ac4704839281e7006c3cc8a850429)) (q (ReplayFast.packedGroup 6 0x1c4014894101362fa413e826f0b520e2c341801f00b234fc04180e1129a0cec399805303f6190c013840b076e0e0425089fd078e13f404586990d5225240168909121617e4560408b878e1a0c4a7891708f225343998bef117e22f457e81fd10a6210c42c8213128a12e426b8593011603b44e740538b520ccc3268a2b00a500a601489d481c32e0c1dc874f16f62d5a041c06117d200ec341808301a325040308489001637044a7854d14b604f413e826f003e245c480801b0c2206d4474894505b62c8a04dc061000600ec03883b3179d01c64f68aef1dc501be38389ed072e0b0201dc03b00de27b43838003179607ec36180710c8e26cc1fe893280e300ec037832d064227b4383806100062f2c01482010d86007c070803701a20e54038848909ee08f44e1856509520ee4081809b026501c603789ed01a20e540018bcb0d86128403789ed01a20e5401d870700c2000c5e5802903f61b0c6e3807081c301bc4f683cf01a300ec31e806f13da0ecc1d3407189422f4c215841d0c8d01be0018bcb007607ec0e8800300de0cc45e586c3007607ec0868027084e129c01d806100062f2c0fd8b5700de1b0c5f48f47115d01be01d806100062f2c3618be903f6003c023802716b201840018bcb15a22fa4026c047081900a610081fb0052280c6eb803708921334705832d178d00ee0018bcb00c200ec026870718f627b2026cbe91d5a0cda01dc0031796018401d804d17d2011c19b404d809a000c5e586c30e0e27b43278053872e1282026c03b1282000c27e8c01093e014c013804d044e270c197894d0a761c1c13e800b0c9e253c0388900809b2f2c54b8649198a27c438385a9008e22ba01dc04d0076014e215841d0c9500ee001804d180200ea026c00317960fda01dc00317961b0c030802700763b8c43c851d1506129a01dc003004e316400f87070b4616745ce840d0a76002c0254003803e01840018329065604a45f4803b1d5a011c568800f009a103402980e5138614d408b821a80a7000c195803b00c20ca45f4804715a2007c094804d081a003c7568053022e002c29d83fb1b9a192a029c01f00060cac030832917d200ec3618ead008e003c094804d00a6253456885a315423a4c38f40539742192c029840904be10742544053822e112450e403b80060cac0308cdd09060ca45f485ab0456008c0eb8129003e01345ad82a5022e2aa407280e080070184001803b00a633742d582031666027407580d119ae093474a8b5d083610647498231014e1adc1ef806f08420282037c061034a186c39681db00dd03ae0298b3313e6194419c82030b56003401d800306ca3d1407981011d261abc1528aa901c33dec0a880eb01c104064a6833b1f36253a079c053166627cc01d8f450006080c2d5800d003e002c08b8b5b009a06f46c1805d1ef5027610181dd0625014e030805317d20c9c18d85a9000625041b2809d09122e0c0728c1d129e1cdc3b188bd10b203cc27e874b0c9a0fc423c84d481e72fd4057c02104a10276030805317d20c9c2d486c306ca007c4a6809d0c9e1934341804d0ca20dec4a780af11b102764a6806100a62fa42d486c30076000c1b283fd072e100c749894f15d62f4c5e784fd07e225043998071030a153451b88c480e30fc4399801b10361ca44a289490ca611e42a6830480a71b0c01d800312820d9400f806113da03e4771858d0b4601c4322833500a6253407982310e66002c1bd840908922aa404e4053867201843618ee30b4616344a0801f122e029c2448b8301ca27c43a7894f0836014c39b8d43095223f416e88bf00b219cc40c8d2680e301843618ee30b46163407c89ed0076000c4a08365003e042c005837b01ca253439980710f1a027604e84fd0a06014c16e409d92822534399800b0b1a02744e38100813b25044a687330b1a1b0c7828949013a039c1d4802d121610fc48440718006250408580e5129a1ccc1bd8379006e002c03880610d863b8c2c680f913da00ec1b2801f0efa110c091833503f618ec09684fd026e3c1404e80e70a961c9c1d482c7024d04de03089c70e5627fc181412d9282253439986c300c2014c04e82dd1e0a140c78c8027085a0ea43ec8727024f25242fb8d051289048e08580e506f601c44f686c30076007c18e864b1e8a077478c8053013a3c12085c07100c21b0c77189ed003e045c0798d2516ae042c01b812d0db23c644e18bf5063a192a085c2471e0e27cc32540f3803e01843618ee30b46163407c803b00060d944a6804b01e625044a7873702030b74016867281e727b4361801f138e014c782833f025a04dc416404b929a006c4888317009501c603086c31dc6168c2c689ed0076000c1b2801f0d061904026833506f604b436c8d830672253c4e380a7129a012c4a0873705ba140c69d403b80062504038894d0e66018413e8be906ca007c01d870508de1b0c1b38b33067233141a782210d06287c127804d0066048c1bd894f0ec222f4456885900fe0c4c66b822d07e2106c20c8583067613542818963171a194c4b9890d07ae3ba41f3407f930e253201dc06104fa2fa400f8cdd1a522c547a38f05025a00ec026807f03f60c7456d407f84ae192c6e68cc4809b27743f1403b8c8a095c662841d083612a2001c01f002200a41c48003048e095c66283ff1199) (ReplayFast.packedGroup 6 0x251c2ff82d9013a253c64f8013059a0b3c37f8701097a24fc0278ea503c614b452384a100ea0ecc0218f210875004e1b28241165a07ac00986291282052c4a2409d8e2a387204dccef009e2bac2968ea48117240417588cf189a309400182d9002a01540d580150115022600a861d0111022e30e80891ef2263a044c1ab01a60aec0f4885716c9020e39c87628007000c75540818006075203fc00304c10076001801c8027000c009407d800637b203dc003061101ce001879a80e3000c3d0406f80060c1a034c0031249018e00187a280c3000c4ad405380061c62026c00312fd012e00189a08053000c1ec88ba803f313401640078006001c4a5400b8e26239a003cc4d000600a434c80111282007c3c8804b0012001c00587830d3e251c4a5892b128a245c13c858f0bf611e442d882110f611ac2a28f4b11d2065c1f5404b8f220e92003c0070096094c4a3404b800e1e4400f86991762251c024c0110b46137c098874914f2091c5768667073a2d6a003c003000e252a019c5fb1289001e0198e93125600a400f879106ca00cc1d28011128211e423580090b9e245c13c89450b1e216c410800700923d2c50588e8809318bc2d8404180060b944a540338f22157423185810d32007c3c8855d0b0e1df437f851d191e118c6e381070d32004429e841d180900a601487910d3219840e14029800622ec0018029133500b6001894a80531984135401f8f220a0200dc58b1899006632480cf0c8d005e0018a2f01663922007c7151395002e3c882930465002600489410e662532004c011129a1cc44a7400780063d344a54003803e276c180802904d2001c02e8007000624ac00c800b001e252448b890111d2251416d88a900362532003c9470016173c00b800f122e173c001892b0022250439d800b000e2d24030873d0f0e002410b8089062a1d4c34188e9128a11e421b401b8f0e2bd200bc94d005a2402004c011000e0022007c26906be006c00b8a170016001c001892b120200b4007894c802f006c00580031256005c1738765128e24044748273005a2534014801112821e1c23c8391128a163c0b486fd18da293456f401b803600a6001892b000e002c64a401b8032002c001892b16c62c8402e82e70f0e25344a489450ee6240200cc0a7129a29544a78019032a00a4005801f000e000c495833b0ce6006c60f4029800e076200cc00714aa0064005c02900c20bfc00580330e561e1c03b82ff00c21cb400380bf000604541f18459055a2a942554033801601845578787050d002e0308ef500c2355c17f803300060184020812500160d740248e6b06e2270c38287f7166a0e1c698400b929a002c034404185fe01840208a3d000e01843cf8aae8083000c019894f000e007c053835d1292010460e84bb1a7a255a024c02100e62dda01dc70700c500ce276802993b6007e00389428037000445e401980061ffa007c7871929002e0308d1f000e000c05f80770ffa01f4552819080131e1c0544007827a012449f8061085e00240308a490012002c4a7813d000624ac003800f06be2ed43088917126e2d2416c80190c2201842418c410a3231c4065806c800f0024005894f027a000c495806116fe3ac448b8937169223f400380199282231445f88bd1046057450688c8800f14640038018801304f439e800b129e002400d82d9003d006e004813d0e7a002c4a7801b003f2c74752401b80360024001892b027a1cd4005894f00c20bcc17f8917126e233c0e984551042208c45688bf1b0a11a460f84fd128215043a0401b8016000c170400f827a1cf4005801b1221002609e842300ba006c4804003801204f40248003127d002661b8003800600ec341800f08de120c4a086c316f231fc07f80c10096002407289c3129e320466b873700f60fc466a88bc8013000c00786c3090600a4025894d0676003c24189410e66000c3618c7f16f2030419c812b08de00ec341806100121e044a78bef117a22b442c807f07ca1372004c003001e1b0c5bc8cc50096120c63f809d01fe1c1401d801f00c200245d084290f3e1aa425582a7015629240dc40098006003c3618c7f0906335c5bc80ff001200cc12f8705013a00c401d801f00c212ac15182a70e5a02ac2f08a490375012e001800f0d8631fc2418b7901fe002408f809d02560184244858300523314212841919ad00a663f8b7901fe02f2007c03b0d06000c00f806119ba014c01489ed01f23b8c00780471d5a02042d1864113ba0cbc026806f0912371c62c804a80df13f419c894f183a01bc29a81fd129901be4f8853a809b018466e805300520134771402980a6000c0308be90b520cb4037864d072e00a46008c548053014c0308be9065a16a4037864d072e0ff41f88cdd0052030403884a1128200ec34184fd0a7603944a78c1d0e6e136442f875e80e3014c0308be9065a16a4037864d072e09f42538059010634fa037c05300c22fa4196803b0d06000c3288145180210ac4e18071129a13f4037800b1882253c6448afc80e3000c029806117d20cb40a28c0104fa270c215865100761a0c02c8d3f093e01bc59280d080df253427e833b0a762bf45a3405380c200ec001807100a618dc199822703ba12841db8c8680a70184001803b00e22fa404d8053094e0edc037802680a7018466e80030076))) (q (q (ReplayFast.packedGroup 6 0x1e5c017c46b038a162c082802e804700b400b8003004628e402e83c10b3a19a403fc07f05362402011c94f002e00a444d8023148214b404889371189024639b8071094a1b0c2a68d1a80e331c4038810906a6358c128407197ea2ccc0574023948214b400b80f90942291c1d98c71026604b40838541024a00dc0118f6b129d008e01189ed1e0d00a672f804d0c0a2cba011c0f90a5a27c408f8a1b071a3334099401780520fd429a819b0052005c011811280430204048804a802f044c010827b00520fd429a835906ae0ef4021805b02fe12ac3828be90cf219bc151801703620554108402182260084014802387ea14d41ac878b038e0f22010c11300520d4449b83f50a6a052c0168023100600844a788c5117e01343db89ad129100861fa853506a203e408080210a6a03a2014c02d005214b462640298052045403b82af02c208fc068802d00461d5c25586510cc60ea40ab4029805214b4089402982a22fd403c87570cc619445c98691005a008c0388a470956029411b802907520c940b081578102054e4a28d4f0b6d0546688811280531c2436180291bed052e1fa83510ac619f41e18209046a12a20a3c17f004d00a6155817100f5008e0168c4d028e14b40cd81470046009416c8029005a0bb40978042828f00b4014827b05b20fd419182ab055201e4013817b05d904be38086c3039a04860d182848053010409081cd111a00a2090cf4b0059047e07c80e918e204cc096841b1c6d03a607c84a481c30ecc17140d98c5e0792066c0d70182131c09540c1820616a432340b78b4e2c6205ac473158a0ec2055c68d04b100ee01d80fb028d027e08580f9134d026e314805d002a0da2031caa308d6188405a405188d61bbc374821f0c5e099a024c2f11da900ee086811f004d00860988f110265006623f87c8802f0a1402882d2801f169c2d2827b05e210ec709803a8017194438a890104f6168c3548649001603041be8c8d03fe09d414f400b8ca21aa42d18007002e002c007837700322994031400b8b461aa432480d9000e1c5413d86bb0016018c38583a3004238f4200813704aa2f9a010c5a30d52192406c871504f6112471283fb10aa36d43e1899f004213ba00bc6510b461aa432480d9000e1c5413d804916c21d2400b80370dba111c42a8db516da17d410c82bf0551012635487130f161af40248a2e812b02540ce8416812b05ac04a86770415023604681208077166c01d408b8e2e169c0d8843880d700b40538c4d098a017423588cf112600540a083ef077a01546e380270276299c03a83cb0b0604bc368809f04c60624035405591260f4c00a846b1662099405b822502de1bb44e382c50d4500466268003184a022c48082eb119e004416c862f002a224c2358cf3089e0f3c5fd88ff014e08746e38152802703e4070401192020bac4678c250006022c62682d90026004400a8055006e03a41d4814b01360f04053409b928e25242ff8945015603344a7809b02a2048a066c947129217fc4a280ab0e921abc06640ab8b1e112c224810702a2253c36e80ab125600244a682730ca6059a0a8c86715c62d120a5c46f08f2029c08581478246041c09840e988be0fa41f7844f079e111c5fd8629019a11bc23c80a702161282066c947128a163c4a4809b129e1b74055892b129a054432988ab1ab9026e4a389451292219c43f88c1168a029c07c810b0261004e0018c4d12020bac46782d9184a005402a808b128e25241e381470136029c52784af02960fa4074845f006e069c00981e3129e3a9429684a1019a12ac3828f2119e1052e0458947014e0f044a2858f0752240417588cf184a005462683c7149e2524258814b167221bc43a8a41116605444958157001225343f7828f0e85055e296820713e220ec4a78757168a03e418c41518eca3a5a0a5c9470b1e252448086510ca625342968dfb0eae253c4f88c9f18a624aa04dcc4d00063094045894712020bac467894905b2005402a83c7028e026c053800d07662f8c361845f006e069c04e894f148a3a920a3c26f0506328c495809b0eca25142c780a702c614b427e810b129a11e44dc40ef81de0972058c0b11bf505162248aba81cb1c540724019849a0062068c56301a1050605d83d8827b133c2b640e3899e038a09bc4cf081104ce27c8940826313cc4a0412d89ea2502095cead128104a62908940824f14944a040d781ae250206ec0dd128104962ad89408247155c4a0411f8a3e2502086c51b1281042e28c8940820f10144a04103880e2502080c3ff128103ee4fc894081f3120c4a040f38e7a00243a240ed8e7a00243d340eb85be07c2058c0b11a21039e38a89d281cb0a0c18f40e18f2e1e4a068c3990475025e6518096819f1c5415940cd8d86039a065c2f1075501ae30e806a818b009411c40918c3a0242060c717036502fe35089a2805300a461b40bd85f60332026c0fb009902ce33680c481571e2c0a040698a5201a2030c95100c102a62cd81ca814f33bc016409b876a03a2009c003184a240417588cf189a069c00a82d90dc612b404e857919462f8c6774011800630944808c4d034e022c16c8013050624ac04d894f002225041be83ad095a11e4166894d0a8202140ab88510971026e651809b076633ba009c003184a240417588cf189a25240d380150116) (ReplayFast.packedGroup 6 0x2260048d1a80ff00246c240738026077a037c01315a501b60098e5c80d700243d8406980121b0202bc00910b500f600980728033004c1b0401780261a0200ac0090e8500164a28c4d000a029c247856f1202251c2fd8015012200644a44015800e004c2b78005014e123c04880150096244400b80191bc6264200cc0090b1e1c7444e88ad029221c432980ed052229a43a187cf02ca03dc00c80de802f378c4c540158122029c01e894f001217ec38e889b1482227400a80f902162404000892b00d2005c09681330a82048c0818763006e27b402b4015801217ec38e889b1482228c43f858f0d1e22744278015120100f600289468073002432e8743041e16ca00ec0090bf61c7444d8a41114621fc44e801d0686053a00ec009115a383c2fd858f0d1e1d642b08c4712350056004858f08f2216c13b807e800b2514004800512021aec05380390c0a26b444e88ad0122194c076804500021ec4418874309fa0ce44d6889b138a228c445889d10e218143ad85cf12560054474803d003a245a01ec1ab1aca0bd40724039800a001c4a44005800a253a00ec271003a05cc363401d8f9a22145ca87c708661a5200acc85007a1662002cc4d128a004c00480150b4615bc00e81bf0122001435c8901014e123c302865301da26b444e88a3113621c4456888b14821ec43a1808b068e037c72d840b082a083436685b70d061a3434580ef02c2229c4078103020e1f442a9811100723a6437a401d989a02440538015000a240424789450ade00743298088802b005462640458012195c2848afa802b15bc0028901014e123c04889450c0a002438e889d115a1ec441888a3111621c40fb865301da14243e689d70f92204c423883d08b62d9c10686cd02d202aa002c94f129201ac00280a1189a02a405380f9021601a43518617002a11ac0368123006e06a41318045157e298c03781eb07ba38da054c0a70dea185c00a846b14c624dc0368541024a048c7cd80370ca23862036c10b01f201b42c140a18142004c73f40a1800a01ac0538013002a06ba035c94512920014626856f1202029c247809100d60284044c0090e3a2bec44e8871115a05243a188e90f76037a035c65100ab168c34b86490c2a11ac04486ed0186365201ec6fb0079001600289490c2e01aa002c945000a253a01ec3a91bde0ba2002c901014e015404880a10b9e123c474800915f6142c38e889d10e2142445681490f9220f43e688130ff21f144eb889b138a290445187b910b2205c0b48599000a08bc37c855302362a4c4dd803d0a9e0dbc52140559202029c247809100aa028630488e880ab173c004865d0cb61c7444e88ad10621f2441e87cd10261fe444d89c51482228c3dc887111d2001407580548123004c4a640558012197438e889d115a20c432d87cd1026096c3e4883d0ff2275c44d89c51482228c3dc887102d200140e78b110236063c39f89bb08fe153c21a400582d208bc12d81cf033e00142c983ae802b11ac07c8617002a01541f783bd1d99022e07b85b30f9e083c28b408988d618543744075801211cc03a40858012043a03fc009023a32ac45681490eb2000442c854d106223143e2856101921e941c78692805700241a389b701ea00aa00bc0d71742005a004c0130011008e07c802280eb2b1445a885a80e3167438986a9015219241ad8adc80db0b0c096406981ba0494096402f88ca0efc01740518b461c5c30e81ab01a610e2009c013014d00be080842c8047040c0704013805a004c6264017819a03746f3401380460eb400b802f00261e5c296838308d6162c09d813914e604f425b803508a20142017c0170f2e14b40174017804614b400b816300da1c1438086c300d20f04255848100e2067409a8c8b004e1264232814d170a3bf40a28ece80e314b403483c1095601b436180171ac604245c94069805a005c03686c301f21c0438280230a5a01c47a6894f0b7e1534042854d02c606c403f8089184a3b14521889b0d0629045788297118a0f6c034407180da01d44a780170d8603e4011852d0e6e153468d88bf0f6e022c02580708117005c0d880a101130bd4044407f8bee020417a808a80eb01b436180f90046005c4a7870100ea01fc44d8a4100b101fe59789ad009901d616c8121184901b60168017004601b429684a10766291c51c8163129e01fc03a89c700860a7c5fa89c30b5607e451d821102bd01fe00b80230b7e024414f804b0a9a01fa048c5bf148e005c63880230a5a04b414f8541010b012c03fc0d5117e1edc038c0110e3901b62968a4701a201c2034c36506a901662a687371a35008e011878b0a5a296468886bb04a2081405884ab081a003438083bd071a085c0138137020a16142af89dd01b5008e296802300b21e5c235858b027629cc3a84059805a253c0118017000614b403f80af01d22d2449b80590e0203e446288bf1032208c3db871d012201a402580811ede00540368085027202e202cc52d002e291c53684a100b201d401383b317ea088c4e38339169600ac2fb804b079a0202074c01700060ee44f680d10e0a1c0407c86c30e6e15341018d1b117e20643db871d0bee01a402581a104e227c4048877081a32e0c53683191be502be00b890080ff005c0018a3900ba0f040ce85010e0a01fa048c05919b2104a011c52d0046)) (q (ReplayFast.packedGroup 6 0xc053801380021ff41918223069e014a002c003014e000403b80f919f6129c09381290766009c76b817502560312001cf4d014e00040018017014e000400d80031e9609ec00282d900ee1ff4191889102ea34bc0098019013a033c7a48c4d0e922fc200dc01b014e02ec000401b80020f644ce401785b203c2002c0a70002000c00b8f4b05da0c8c3fe8223003204140098077000a00f416c8b0109560f8400d4017802e19ec0008003002e01040f78003002e01040028051015e253a00bc017014d00764a486051289005e0a08000801717fc71540058006005c00182d9000a298c0058c4c800b000c0028017803e029c000804101763d2a002c00305b23134002800b85da029c000827b00ee0c8c3fe8215112201b41118013029a3884013870101f204ec23582cf0b0600c45a840058122001433d800101963132002c00101fa251c0198c4d128e000400182d901fa04bc13d8177009a002c00b80050c5e11ac02184fd055201cc132833901b21bb479d818d0d061b5a00bc001025e002c0528043000a068c13280d88007000c048400d800201dc13f80c8801700045868c4c801301c400040038012000c02e80a68007008c35d8035000600bc01440038002000c01180090d52168c01a80570102251438e889d115a01fc27e8011001a385c6be8015067201f426581750c92193c20f80168007000c0008009006a008c35486bb0016008438e889d115a005401b833916c20074000827b0d52168c389899f06462b6404c83d301cd008e01180a680531c7425e80608047000402d8937006a008c7a6814101021c74027889a80470004004805b006a03e40118e17005202044a2871d113a226c4568a4100fe13f467d807b1292253c3298f6b002a150419c8131025a01f415581010a7e011a014c0010012008c02d8035028200a444e889b115a290403f894f09fa3dfc3418c4d0c3a00ec008405b814e0004004803500a2020438e889d115a016c00a833906463d3202dc009006a0144040871d113a22b403f84fd002206c42d387170ca2016c59786530099016e000827b05e20b3c41982d280a30004177805080af000430e87130b461aa444f80b707a23c2a022c081017100d602280a6806300d4018813c809f253c52088c4808b31340048045009d014e0008dc70336009a027c04f00aa000434b85a308d61854598866517422c343808065017e04dc706404f800203e45868ba100a901160048c4d000211ac30a8b311c2e1a5c01d80111d6a371c78a843103cd00ee00085a31c2e069405b81710e02016c0af81f91d6500260488009014d00be44e88ad014201fa004c001001231341e0802f134e12ac14a8079092900be00085751b8d002600486bb005e012c38e889d115a01fc285850909fa00440a1803b128a25244958ce70f92251c48b847f0b1e09e4034403b805e012c38e889d115a01fc27e80091e9a0004008800d1c2e1ff467d82fd0336078417884cb029a005c5ae80ce807300041e08077199612ac361829503ba09fa01bc1ed00fd00be0038008803b028405c40098122253c000802f003a002401b8935130a0fcc06880bd009d00de017801d125625241f989b0805f253c4a380010d72007400485ad153e00e4495893f11d202842398603015202e438e83410686227444d87b7011e29040be80a3011a090c063830f00ea1f5200ec00901a6251c6778001001200745e6871d11362904058809f027e1a14037401d80020024626801d131624f40178929126e09e441f8a9f11f50076000803700a601140048a9f00761a0c7bf88bf104612f400e403b800219842ce80c11c2e1c2c07d81790c42171a01bcc4d001200be000846b0c421674330802f10ca02cc03185c7076a009c0bc8aab01f600ec04b8037018602d2022c0ad001100e60048095189900ae15088f4803b255c3eb8bd4801302444a78945128e163c2fd871d113a228c44d8871115a21fc5208039003a17040418085001224fa00ec0010bf61c7444d8a410b1e228c43f889d10e222b401c892b003a03e40418085068602a427e8cfb1e9900460528000801314541a180f2800b00040bd81711b8e051a001c28d000300b40538011000a01740168001000600142d680d512021aec0338091128e252448b85ff136209c4022889d0056212c456806b0f9220f402b893f014201d402f800880af0354480809100ce25240008003128e26c444e88ad00d6226c4e288a310fe205c2ff891704e200ac35d80ab008a00142d6847900ae23a4043809b119d000601680d51202004400280670122251c4a489b1113a000449580a705060ddc38a86bb17d20334361833d16f231fc357808b01fe04dc54e40d5805a253c05380670022001400f89471292035404f40c98d86144a017c10d0cd600ba046c36b0191015e0cb889d1136046402b89c50d0e023415c40d59362226c5208b4481a73a44056c09f1899021e13889d70bfe021c05640d1914226c4479404f809e1322041c55506d6020a056c7cd0f921fd405640cd8e2a356a056c16d0ed21eb2043c199106a0ae404380ac80cf00b40088066816b19846f386ec80cf029c03380b48193154404140b5800a00b2004c009016902e60048afa8027004c55240b180120352057c0131d4902ae0048ac4815300244db40a18026249a045c0130461) (q (ReplayFast.packedGroup 4 0x14007859b002200247484011804200440128019004d004601a8dc70075003e0018007001600143288d97003600aa002c0a70002008c329800500163134001801f004200c47a5871d113629042d189450a9a2f6404486830d861b9c71040018006002c38b8011001e1944009800114c217545584013802600da011c0071291006e389801f0b461aa41268ad0801733bc00d800b007e000c010802f00663d2c05c84fd001a12ac1e18022805f008400d800b007e000c00f8013005e3d2c27e8093095622741d488ad002a0ce401e804182c2054a005c0070016012a01fc0a70072001c7794013989a004c0014037800e00ae25e8248801700dc005802a805f001c7a5804480230dd40174007800e0042000c0490001003e0078000807b3544000403b845a000201bc0bd000100d601f800080670854000403182ee0002017c1f5000100a64408000804f3b5c0004023998a0002010c0770001007e13e8000803306040004011802200e40534011814e006c00b8005189a0064008894e8033000403b801b002e3134001827d0c2a00646e3843100a90066000807704fa066c67d840d198a3b5c38084cb034100460008f4b000609f4049889b148200446e3852f0a560d340fd832f16a6060c19a8117177e038c09b4011800601640084017989a) (ReplayFast.packedGroup 2 0x168f4d0122001400085f70016001c001801f0012166c014829880130004003801c800b000462680070006007c018803901010006677801700023134001801f004200c47a5871d0172227427e88ad095600541d48339007a003402040018016313400186510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h58 h59 h64 h96 h100 h107 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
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
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1045 117),Z1889,Z2654⟩,⟨⟨(R Z472 u66 66),Z3816,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1252 121),(R u57 Z2083 57),Z2805⟩,⟨⟨(R u70 Z668 70),(R (R Z4050 u32 32) u96 96),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,Z2331,(R u121 Z2937 121)⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,(R Z1581 u96 96),(R Z2482 u108 108),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R u70 Z1944 70),(R u100 Z2685 100)⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,Z1306,(R (R Z2164 u108 108) u122 122),Z2838⟩,⟨⟨(R u71 Z717 71),Z4071,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1459,Z2360,Z3085⟩,⟨Z925,(R u65 Z1682 65),(R u121 Z2523 121),(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3663,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),(R u71 Z1991 71),(R u117 Z2739 117)⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,Z1354,(R u44 (R u43 Z2229 43) 44),Z2871⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1490,Z2382,(R (R Z3179 u58 58) u64 64)⟩,⟨Z952,(R u100 Z1733 100),Z2583,Z3352⟩⟩,⟨⟨⟨Z433,Z3746,Z433,Z433⟩,Z1193,(R u100 Z2043 100),(R u117 Z2780 117)⟩,⟨⟨(R Z627 u69 69),Z4031,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,Z2304,Z2900⟩,⟨⟨Z845,Z4132,Z845,Z845⟩,(R Z1531 u96 96),Z2422,(R (R Z3233 u59 59) u64 64)⟩,⟨Z994,(R u100 Z1838 100),Z2627,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),(R Z1900 u69 69),Z2662⟩,⟨⟨(R u43 Z484 43),Z3828,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u121 Z1260 121),(R u121 Z2107 121),Z2813⟩,⟨⟨(R u70 Z676 70),Z4056,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u96 96),Z2337,(R u121 Z2944 121)⟩,⟨⟨(R Z896 u66 66),Z4156,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1585 u96 96),(R Z2486 u108 108),Z3292⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3591,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R u70 Z1950 70),(R u100 Z2689 100)⟩,⟨⟨Z555,Z3868,Z555,Z555⟩,(R Z1317 u122 122),(R Z2168 u122 122),(R u117 Z2843 117)⟩,⟨⟨(R u71 Z726 71),Z4076,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,Z2365,(R Z3100 u122 122)⟩,⟨Z931,Z1693,(R u121 (R u117 Z2531 117) 121),Z3319⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3696,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4016,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u44 Z2239 44),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z804 1),(R (R Z4098 u32 32) u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2390,(R (R Z3184 u58 58) u64 64)⟩,⟨Z966,(R u43 Z1760 43),(R Z2591 u122 122),Z3375⟩⟩,⟨⟨⟨Z450,Z3765,Z450,Z450⟩,(R Z1212 u72 72),Z2051,(R u117 Z2784 117)⟩,⟨⟨(R u6 Z635 6),(R (R Z4035 u32 32) u96 96),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,Z2311,Z2906⟩,⟨⟨Z860,Z4137,Z860,Z860⟩,Z1549,(R Z2431 u107 107),Z3242⟩,⟨Z1001,(R (R u100 Z1847 100) u108 108),Z2639,Z3443⟩⟩⟩,⟨⟨⟨⟨Z141,Z3546,Z141,Z141⟩,(R u6 Z1076 6),(R u6 Z1918 6),Z2677⟩,⟨⟨Z501,Z3835,Z501,Z501⟩,Z1274,Z2124,Z2824⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1440,Z2345,(R u121 Z3029 121)⟩,⟨⟨Z902,Z4164,Z902,Z902⟩,(R u1 Z1656 1),(R u57 Z2496 57),Z3298⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3598,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u7 Z1967 7),(R u100 Z2693 100)⟩,⟨⟨Z564,Z3876,Z564,Z564⟩,(R Z1321 u122 122),(R u44 (R u43 Z2175 43) 44),(R u117 Z2847 117)⟩,⟨⟨(R u71 Z732 71),Z4082,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2369,(R u57 Z3106 57)⟩,⟨Z939,(R (R Z1716 u2 2) u36 36),(R Z2562 u58 58),Z3324⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3718,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1158,(R u71 Z2004 71),Z2753⟩,⟨⟨Z610,Z4021,Z610,Z610⟩,Z1371,Z2280,Z2887⟩,⟨⟨(R u65 Z826 65),Z4114,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2398,(R (R Z3205 u122 122) u125 125)⟩,⟨Z975,(R u100 Z1775 100),Z2595,Z3382⟩⟩,⟨⟨⟨Z457,Z3776,Z457,Z457⟩,(R u57 Z1220 57),(R u57 (R u43 Z2067 43) 57),(R u117 Z2788 117)⟩,⟨⟨(R u6 Z644 6),Z4041,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2320,Z2910⟩,⟨⟨Z873,Z4141,Z873,Z873⟩,(R Z1558 u32 32),(R u44 Z2436 44),Z3246⟩,⟨(R (R Z1027 u5 5) u53 53),Z1852,Z2644,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3566,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3854,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1294 u58 58),Z2148,(R u117 Z2834 117)⟩,⟨⟨(R u7 Z703 7),Z4066,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1454,Z2356,(R Z3050 u107 107)⟩,⟨Z913,(R u65 Z1675 65),(R Z2511 u53 53),Z3307⟩⟩,⟨⟨⟨Z368,Z3620,Z368,Z368⟩,(R u7 Z1129 7),(R u7 Z1977 7),(R u117 Z2732 117)⟩,⟨⟨(R Z575 u108 108),Z3880,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1346 u59 59),(R (R u43 Z2196 43) u59 59),Z2859⟩,⟨⟨Z772,Z4087,Z772,Z772⟩,Z1481,Z2377,(R u57 Z3118 57)⟩,⟨(R Z948 u67 67),Z1725,Z2568,Z3335⟩⟩,⟨⟨⟨Z421,Z3733,Z421,Z421⟩,(R (R Z1184 u8 8) u32 32),Z2025,Z2768⟩,⟨⟨Z618,Z4026,Z618,Z618⟩,Z1375,Z2300,Z2892⟩,⟨⟨(R u65 Z834 65),Z4119,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1526,Z2411,(R Z3210 u122 122)⟩,⟨Z986,(R u100 Z1826 100),(R Z2616 u59 59),Z3388⟩⟩,⟨⟨⟨Z466,Z3784,Z466,Z466⟩,(R u57 Z1229 57),(R u57 (R u43 Z2076 43) 57),Z2793⟩,⟨⟨Z656,Z4046,Z656,Z656⟩,Z1411,(R Z2327 u125 125),(R u57 Z2926 57)⟩,⟨⟨Z880,Z4146,Z880,Z880⟩,Z1575,Z2469,Z3256⟩,⟨(R u117 Z1037 117),Z1879,Z2648,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1048 117),(R u117 Z1890 117),Z2656⟩,⟨⟨(R Z473 u66 66),Z3823,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u121 Z1255 121),(R u121 Z2096 121),Z2806⟩,⟨⟨(R u70 Z670 70),Z4052,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1422 u96 96),Z2332,(R u121 Z2938 121)⟩,⟨⟨(R Z892 u66 66),Z4152,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1582 u96 96),(R Z2483 u108 108),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R u70 Z1946 70),Z2686⟩,⟨⟨(R u44 Z542 44),Z3862,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1307,(R Z2165 u108 108),Z2839⟩,⟨⟨(R u71 Z720 71),Z4073,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,Z2361,Z3087⟩,⟨Z926,(R u65 Z1684 65),(R u121 (R u117 Z2525 117) 121),(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3684,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R u117 Z2742 117)⟩,⟨⟨Z590,Z3885,Z590,Z590⟩,Z1355,(R u44 (R u43 Z2230 43) 44),Z2875⟩,⟨⟨Z792,(R (R Z4094 u32 32) u96 96),Z792,Z792⟩,Z1491,(R u43 Z2383 43),(R (R Z3180 u58 58) u64 64)⟩,⟨Z953,Z1736,Z2586,Z3353⟩⟩,⟨⟨⟨Z437,Z3756,Z437,Z437⟩,Z1196,Z2045,(R u117 Z2781 117)⟩,⟨⟨(R Z628 u69 69),Z4032,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,Z2306,Z2902⟩,⟨⟨Z847,Z4133,Z847,Z847⟩,(R Z1533 u96 96),Z2424,(R (R Z3234 u59 59) u64 64)⟩,⟨Z998,(R u100 Z1841 100),Z2629,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),Z1905,Z2665⟩,⟨⟨(R u43 Z490 43),Z3829,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u121 Z1261 121),(R u121 Z2109 121),Z2814⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1427 u96 96),Z2339,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z897 u66 66),Z4157,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1640,(R Z2487 u108 108),Z3293⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3593,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u70 Z1951 70),(R u100 Z2690 100)⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,(R Z1318 u122 122),(R (R Z2169 u108 108) u122 122),(R u117 Z2844 117)⟩,⟨⟨(R u71 Z727 71),(R (R Z4077 u32 32) u96 96),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2366,(R (R Z3101 u108 108) u122 122)⟩,⟨Z933,Z1701,(R u121 (R u117 Z2532 117) 121),Z3320⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3708,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4017,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1366,(R u44 Z2242 44),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z811 1),(R (R Z4099 u32 32) u96 96),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1505 u32 32),Z2392,Z3198⟩,⟨Z969,(R u43 Z1763 43),(R Z2592 u122 122),Z3376⟩⟩,⟨⟨⟨Z451,Z3767,Z451,Z451⟩,(R (R Z1213 u72 72) u96 96),(R u100 Z2054 100),(R u117 Z2785 117)⟩,⟨⟨(R u6 Z638 6),Z4037,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,Z2313,Z2907⟩,⟨⟨Z863,Z4138,Z863,Z863⟩,Z1550,(R Z2433 u107 107),Z3243⟩,⟨Z1002,(R (R u100 Z1849 100) u108 108),Z2641,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3550,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1077 6),(R u6 Z1920 6),Z2678⟩,⟨⟨Z503,Z3837,Z503,Z503⟩,(R Z1291 u58 58),(R u44 Z2130 44),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z697 7),Z4062,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1450,Z2346,(R u121 Z3036 121)⟩,⟨⟨Z903,Z4165,Z903,Z903⟩,(R u1 Z1659 1),(R u57 Z2497 57),Z3301⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3602,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u7 Z1968 7),Z2695⟩,⟨⟨Z565,Z3877,Z565,Z565⟩,Z1322,(R u44 (R u43 Z2179 43) 44),Z2849⟩,⟨⟨Z735,Z4083,Z735,Z735⟩,(R Z1478 u125 125),Z2371,(R u57 Z3111 57)⟩,⟨Z942,(R u100 Z1721 100),(R Z2563 u58 58),Z3325⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3719,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,Z2005,Z2764⟩,⟨⟨Z612,Z4023,Z612,Z612⟩,Z1372,Z2283,Z2888⟩,⟨⟨(R u65 Z828 65),Z4115,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,(R u43 Z2399 43),(R (R Z3206 u122 122) u125 125)⟩,⟨Z976,(R u100 Z1778 100),Z2607,Z3384⟩⟩,⟨⟨⟨Z459,Z3778,Z459,Z459⟩,(R u57 Z1223 57),(R u57 Z2070 57),Z2790⟩,⟨⟨(R u6 Z650 6),Z4042,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,(R Z2323 u125 125),Z2911⟩,⟨⟨Z875,Z4143,Z875,Z875⟩,Z1571,Z2437,Z3247⟩,⟨Z1032,Z1857,Z2645,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3568,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2682⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3858,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1295 u58 58),Z2150,(R u117 Z2835 117)⟩,⟨⟨(R u7 Z704 7),Z4068,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,Z2357,Z3052⟩,⟨Z916,(R u65 Z1676 65),(R u121 Z2516 121),(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R u7 Z1978 7),(R u117 Z2733 117)⟩,⟨⟨(R Z577 u108 108),Z3881,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1347 u59 59),(R u44 (R u43 Z2224 43) 44),Z2860⟩,⟨⟨Z778,Z4088,Z778,Z778⟩,Z1486,Z2379,(R u57 Z3124 57)⟩,⟨(R Z949 u67 67),Z1727,Z2570,Z3339⟩⟩,⟨⟨⟨Z424,Z3735,Z424,Z424⟩,(R (R Z1187 u8 8) u32 32),(R (R Z2033 u8 8) u36 36),Z2770⟩,⟨⟨Z619,Z4028,Z619,Z619⟩,Z1377,Z2301,Z2893⟩,⟨⟨(R u65 Z835 65),Z4120,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1528 u96 96),Z2412,Z3211⟩,⟨Z991,(R u100 Z1828 100),(R Z2618 u59 59),Z3412⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3786,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1246 121),(R u57 (R u43 Z2078 43) 57),Z2794⟩,⟨⟨(R u70 Z661 70),Z4047,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R Z2328 u125 125),(R u57 Z2927 57)⟩,⟨⟨Z882,Z4147,Z882,Z882⟩,Z1576,Z2471,Z3257⟩,⟨(R u117 Z1039 117),(R u117 Z1881 117),Z2649,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1051 u69 69),(R u117 Z1892 117),Z2658⟩,⟨⟨Z474,Z3824,Z474,Z474⟩,(R u121 Z1257 121),(R u121 Z2098 121),Z2811⟩,⟨⟨(R u70 Z673 70),Z4054,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1423 u96 96),Z2333,(R u121 Z2942 121)⟩,⟨⟨(R Z894 u66 66),Z4154,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1583 u96 96),(R Z2484 u108 108),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u70 Z1947 70),(R u100 Z2687 100)⟩,⟨⟨(R u44 Z543 44),Z3864,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1309,(R (R Z2166 u108 108) u122 122),Z2840⟩,⟨⟨(R u71 Z721 71),Z4074,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,Z2362,Z3096⟩,⟨Z928,(R u65 Z1685 65),(R u121 Z2528 121),Z3317⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),(R u71 Z1994 71),(R u117 Z2745 117)⟩,⟨⟨Z596,Z3886,Z596,Z596⟩,Z1357,(R u44 (R u43 Z2233 43) 44),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z798 1),(R (R Z4095 u32 32) u96 96),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2385,(R (R Z3181 u58 58) u64 64)⟩,⟨Z962,(R Z1744 u66 66),(R Z2588 u122 122),Z3372⟩⟩,⟨⟨⟨Z440,Z3762,Z440,Z440⟩,Z1202,(R u100 Z2048 100),(R u117 Z2782 117)⟩,⟨⟨(R Z631 u69 69),Z4033,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1385,Z2307,Z2903⟩,⟨⟨Z854,Z4134,Z854,Z854⟩,Z1534,(R Z2429 u107 107),(R (R Z3236 u59 59) u64 64)⟩,⟨Z999,(R u100 Z1844 100),Z2630,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),(R u6 Z1912 6),Z2675⟩,⟨⟨(R u43 Z493 43),Z3830,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1269,(R Z2112 u107 107),Z2815⟩,⟨⟨(R u70 Z679 70),Z4059,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2341,(R u121 Z3026 121)⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,(R u1 Z1650 1),Z2488,Z3295⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3595,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),Z1952,Z2691⟩,⟨⟨Z559,Z3874,Z559,Z559⟩,(R Z1319 u122 122),(R u44 (R u43 Z2171 43) 44),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z729 71),Z4079,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,Z2367,(R (R Z3102 u108 108) u122 122)⟩,⟨Z935,Z1710,Z2541,Z3321⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z607,Z4018,Z607,Z607⟩,Z1369,(R u44 (R Z2249 u36 36) 44),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z821 65),(R (R Z4100 u32 32) u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,(R u43 Z2394 43),Z3199⟩,⟨Z972,(R (R Z1769 u3 3) u36 36),(R Z2593 u122 122),Z3378⟩⟩,⟨⟨⟨Z453,Z3773,Z453,Z453⟩,(R (R Z1214 u72 72) u96 96),(R Z2061 u72 72),(R u117 Z2786 117)⟩,⟨⟨(R u6 Z641 6),Z4039,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,Z2315,Z2908⟩,⟨⟨(R Z868 u2 2),Z4139,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1552,(R Z2434 u107 107),Z3244⟩,⟨Z1003,(R (R u100 Z1850 100) u108 108),Z2642,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3563,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1086 70),(R u6 Z1923 6),(R u100 Z2679 100)⟩,⟨⟨Z506,Z3839,Z506,Z506⟩,(R Z1292 u58 58),(R u44 Z2132 44),(R Z2832 u53 53)⟩,⟨⟨(R u7 Z700 7),Z4063,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1451,Z2348,(R u121 Z3038 121)⟩,⟨⟨Z905,Z4166,Z905,Z905⟩,(R u65 Z1670 65),(R u57 Z2502 57),Z3302⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3610,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u7 Z1974 7),(R u117 Z2729 117)⟩,⟨⟨Z567,Z3878,Z567,Z567⟩,(R Z1344 u59 59),(R u43 Z2185 43),Z2850⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4084,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1479 u125 125),Z2372,(R u57 Z3112 57)⟩,⟨(R Z945 u67 67),(R u100 Z1722 100),(R Z2565 u58 58),Z3331⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3727,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1170,Z2011,Z2765⟩,⟨⟨Z613,Z4024,Z613,Z613⟩,Z1373,Z2297,Z2889⟩,⟨⟨(R u65 Z830 65),Z4116,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R u43 Z2401 43),(R (R Z3207 u122 122) u125 125)⟩,⟨Z977,Z1784,Z2610,Z3385⟩⟩,⟨⟨⟨Z460,Z3780,Z460,Z460⟩,(R u57 Z1225 57),(R u57 Z2072 57),Z2791⟩,⟨⟨(R u6 Z651 6),Z4044,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R Z2325 u125 125),(R u57 Z2923 57)⟩,⟨⟨Z876,Z4144,Z876,Z876⟩,Z1572,(R Z2459 u64 64),Z3254⟩,⟨(R u117 Z1034 117),Z1863,Z2646,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3570,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u70 Z1940 70),(R u100 Z2683 100)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3859,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1298,Z2152,(R u117 Z2836 117)⟩,⟨⟨(R u7 Z706 7),Z4069,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,Z2358,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z919 u3 3),(R u65 Z1679 65),(R u121 (R u117 Z2519 117) 121),(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1139 71),Z1979,(R u117 Z2736 117)⟩,⟨⟨(R Z578 u108 108),Z3882,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1348 u59 59),(R u44 (R u43 Z2226 43) 44),Z2862⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4089,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1487,Z2380,Z3158⟩,⟨(R Z950 u67 67),(R u100 Z1730 100),Z2579,Z3341⟩⟩,⟨⟨⟨Z427,Z3737,Z427,Z427⟩,(R (R Z1189 u8 8) u32 32),(R u100 Z2038 100),Z2771⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,Z1378,Z2302,Z2896⟩,⟨⟨(R u65 Z837 65),Z4121,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1529 u96 96),Z2416,Z3231⟩,⟨Z992,(R u100 Z1829 100),(R Z2619 u59 59),Z3413⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3787,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1249 121),(R u57 (R u43 Z2080 43) 57),Z2796⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2329,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z884,Z4149,Z884,Z884⟩,Z1578,Z2475,(R Z3258 u125 125)⟩,⟨Z1041,(R u117 Z1884 117),Z2651,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3519,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1063 6),(R u117 Z1895 117),Z2660⟩,⟨⟨Z480,Z3827,Z480,Z480⟩,(R u121 Z1258 121),(R u121 Z2100 121),Z2812⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1424 u96 96),Z2335,(R u121 Z2943 121)⟩,⟨⟨(R Z895 u66 66),Z4155,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1584 u96 96),Z2485,Z3291⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3589,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),(R u70 Z1949 70),Z2688⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,Z1312,(R (R Z2167 u108 108) u122 122),Z2841⟩,⟨⟨(R u71 Z723 71),Z4075,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,Z2363,(R (R Z3099 u108 108) u122 122)⟩,⟨Z929,Z1687,(R u121 Z2529 121),Z3318⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u71 Z1997 71),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,Z1358,(R u44 Z2236 44),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z802 1),(R (R Z4096 u32 32) u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,(R u43 Z2388 43),(R Z3183 u58 58)⟩,⟨Z964,Z1746,(R Z2589 u122 122),Z3373⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3763,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1210 u72 72) u96 96),(R u100 Z2049 100),(R u117 Z2783 117)⟩,⟨⟨Z633,Z4034,Z633,Z633⟩,Z1389,Z2309,Z2905⟩,⟨⟨Z856,Z4136,Z856,Z856⟩,Z1547,(R Z2430 u107 107),(R Z3237 u59 59)⟩,⟨Z1000,(R (R u100 Z1846 100) u108 108),Z2638,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3545,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R u100 Z2676 100)⟩,⟨⟨(R Z495 u3 3),Z3833,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1270,Z2117,Z2823⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,Z1434,Z2343,(R u121 Z3027 121)⟩,⟨⟨Z900,Z4163,Z900,Z900⟩,(R u1 Z1653 1),(R u57 Z2490 57),Z3296⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3596,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1118 7),(R u7 Z1965 7),(R u100 Z2692 100)⟩,⟨⟨Z561,Z3875,Z561,Z561⟩,(R Z1320 u122 122),(R u44 (R u43 Z2172 43) 44),(R u117 Z2846 117)⟩,⟨⟨(R u71 Z730 71),Z4081,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2368,(R (R Z3104 u108 108) u122 122)⟩,⟨Z937,(R (R Z1715 u2 2) u36 36),Z2548,Z3323⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3716,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z609,(R (R Z4019 u32 32) u96 96),Z609,Z609⟩,Z1370,Z2276,Z2886⟩,⟨⟨(R u65 Z824 65),(R (R Z4101 u32 32) u96 96),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2396,Z3200⟩,⟨Z973,(R u100 Z1773 100),Z2594,Z3380⟩⟩,⟨⟨⟨Z454,Z3775,Z454,Z454⟩,Z1216,Z2064,(R u117 Z2787 117)⟩,⟨⟨(R u6 Z642 6),Z4040,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1403,Z2317,Z2909⟩,⟨⟨Z872,Z4140,Z872,Z872⟩,Z1553,Z2435,Z3245⟩,⟨Z1004,(R (R u100 Z1851 100) u108 108),Z2643,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3564,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R u6 Z1925 6),Z2680⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,(R Z1293 u58 58),(R Z2142 u58 58),(R u117 Z2833 117)⟩,⟨⟨(R u7 Z701 7),(R (R Z4064 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1453,Z2351,(R u121 Z3040 121)⟩,⟨⟨Z907,Z4167,Z907,Z907⟩,(R u65 Z1673 65),(R u57 Z2503 57),Z3304⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3613,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R u7 Z1976 7),(R u117 Z2730 117)⟩,⟨⟨Z570,Z3879,Z570,Z570⟩,(R Z1345 u59 59),(R u43 Z2188 43),Z2857⟩,⟨⟨Z769,Z4086,Z769,Z769⟩,(R Z1480 u125 125),Z2374,(R u57 Z3117 57)⟩,⟨(R Z947 u67 67),Z1724,(R Z2567 u58 58),Z3333⟩⟩,⟨⟨⟨Z417,Z3730,Z417,Z417⟩,Z1176,Z2019,Z2767⟩,⟨⟨Z616,Z4025,Z616,Z616⟩,Z1374,Z2299,Z2890⟩,⟨⟨(R u65 Z832 65),Z4117,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,Z2410,(R (R Z3209 u122 122) u125 125)⟩,⟨Z985,(R (R Z1798 u67 67) u107 107),(R Z2615 u59 59),Z3386⟩⟩,⟨⟨⟨Z463,Z3783,Z463,Z463⟩,(R u57 Z1226 57),(R u57 Z2074 57),Z2792⟩,⟨⟨(R u6 Z653 6),Z4045,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,(R Z2326 u125 125),(R u57 Z2925 57)⟩,⟨⟨Z878,Z4145,Z878,Z878⟩,Z1573,Z2464,Z3255⟩,⟨Z1035,(R (R Z1875 u5 5) u53 53),Z2647,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3572,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R u70 Z1941 70),Z2684⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3860,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1301,Z2161,Z2837⟩,⟨⟨(R u71 Z714 71),Z4070,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2359,Z3083⟩,⟨(R Z924 u3 3),(R u65 Z1681 65),(R u121 Z2522 121),(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3645,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R u71 Z1988 71),(R u117 Z2738 117)⟩,⟨⟨(R Z579 u108 108),Z3883,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1353,(R u44 (R u43 Z2227 43) 44),Z2863⟩,⟨⟨(R (R Z789 u72 72) u96 96),(R (R Z4091 u32 32) u96 96),(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1488,Z2381,Z3178⟩,⟨Z951,(R u100 Z1731 100),Z2580,Z3351⟩⟩,⟨⟨⟨Z431,Z3739,Z431,Z431⟩,Z1190,(R u100 Z2042 100),(R Z2776 u53 53)⟩,⟨⟨Z625,Z4030,Z625,Z625⟩,Z1379,Z2303,Z2897⟩,⟨⟨Z840,Z4122,Z840,Z840⟩,(R Z1530 u96 96),Z2418,(R (R Z3232 u59 59) u64 64)⟩,⟨Z993,(R u100 Z1837 100),Z2625,Z3415⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3789,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1251 121),(R u57 Z2081 57),Z2797⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2330,(R u121 Z2936 121)⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,Z1579,Z2481,(R Z3259 u125 125)⟩,⟨(R u117 Z1043 117),(R u117 Z1886 117),Z2652,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
