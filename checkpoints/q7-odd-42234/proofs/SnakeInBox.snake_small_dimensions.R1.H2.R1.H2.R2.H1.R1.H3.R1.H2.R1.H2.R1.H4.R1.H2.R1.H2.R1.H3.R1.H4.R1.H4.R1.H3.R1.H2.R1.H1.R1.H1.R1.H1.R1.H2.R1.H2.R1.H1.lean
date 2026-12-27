import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2476674 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 57731273269289) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 3375385) (lf 2885984291) (lf 2885984291)) (node (lf 1531963) (lf 15301640199) (lf 1531963) (lf 1531963)) (lf 1712209)) (node (node (lf 647199) (lf 68727060930661) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 3359035) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 109962437656616) (lf 12819292319) (lf 12819292319)) (lf 118761685827734)) (node (node (lf 47830836387863) (lf 9372026984762097385646) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315234859) (lf 3342687) (lf 7315234859) (lf 7315234859)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 105180088500219139439820828)) (node (node (lf 120407194820755) (lf 140203706269886) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840803) (lf 3408255) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 1585320401457348640))) (node (node (node (lf 873787397950718084) (lf 128108608430249) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078338083) (lf 3277089) (lf 29140078338083) (lf 29140078338083)) (node (lf 855787295844155546) (lf 11275477032) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353741)) (node (node (lf 663569) (lf 139104127639725) (lf 663569) (lf 663569)) (node (lf 89464347826477860678565896) (lf 3227973) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12685090977) (lf 117659824472116) (lf 12685090977) (lf 12685090977)) (lf 119311307448473)) (node (node (lf 118208171532435) (lf 16175194345) (lf 118208171532435) (lf 118208171532435)) (node (lf 15906349229) (lf 3506533) (lf 15906349229) (lf 15906349229)) (node (lf 118210990497987) (lf 139652339056726) (lf 118210990497987) (lf 118210990497987)) (lf 8265136760400524181660)) (node (node (lf 6241624093) (lf 2040049) (lf 6241624093) (lf 6241624093)) (node (lf 11363464596172608667668) (lf 12214902838) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 106993846205060452603936802))) (node (node (node (lf 1237127) (lf 1925227) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 3457321) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685107381) (lf 15301640209) (lf 12685107381) (lf 12685107381)) (lf 1744981)) (node (node (lf 10134659219) (lf 62129856897103) (lf 10134659219) (lf 10134659219)) (node (lf 8560118005452542083208) (lf 3293515) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5570650179) (lf 125356540198966) (lf 5570650179) (lf 5570650179)) (lf 12765570287955625001034)) (node (node (lf 10330428896601853558792) (lf 2072757) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040468655) (lf 3342701) (lf 16040468655) (lf 16040468655)) (node (lf 57729796874311) (lf 126459138850916) (lf 57729796874311) (lf 57729796874311)) (lf 52232909938719)) (node (node (lf 6375612447) (lf 3514795) (lf 6375612447) (lf 6375612447)) (node (lf 101717107859607) (lf 15704563818) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 15906709733))) (node (node (node (lf 368669) (lf 131407411765419) (lf 368669) (lf 368669)) (node (lf 88859811084653856798556166) (lf 3391797) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298010295745849426076) (lf 102264782405656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1761367)) (node (node (lf 86321931657363) (lf 132507192090799) (lf 86321931657363) (lf 86321931657363)) (node (lf 102815948431523) (lf 3539285) (lf 102815948431523) (lf 102815948431523)) (node (lf 55531042054213) (lf 16644522042) (lf 55531042054213) (lf 55531042054213)) (lf 53332555817045)) (node (node (lf 1269787) (lf 1711436585126035516) (lf 1269787) (lf 1269787)) (node (lf 11879702701) (lf 3473779) (lf 11879702701) (lf 11879702701)) (node (lf 114912455614601) (lf 138554572243056) (lf 114912455614601) (lf 114912455614601)) (lf 122610245099727)) (node (node (lf 14966841503) (lf 3260687) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974297) (lf 12080021511) (lf 101717107974297) (lf 101717107974297)) (lf 6375989323) (lf 13208364209366475784230)))) (node (node (node (node (lf 548883) (lf 62129453998121) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 3490073) (lf 3422871587) (lf 3422871587)) (node (lf 33539064487963) (lf 15704580202) (lf 33539064487963) (lf 33539064487963)) (lf 53331750395977)) (node (node (lf 1695889) (lf 68727060930605) (lf 1695889) (lf 1695889)) (node (lf 31339370061863) (lf 3277117) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309487) (lf 123156577386536) (lf 105015911309487) (lf 105015911309487)) (lf 119311441764553)) (node (node (lf 47832446984211) (lf 62129856913489) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094009381) (lf 3473761) (lf 4094009381) (lf 4094009381)) (node (lf 47833655337027) (lf 131955623329876) (lf 47833655337027) (lf 47833655337027)) (lf 139103322218715)) (node (node (lf 981871590655615122) (lf 17114800369) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286643) (lf 3539327) (lf 33538930286643) (lf 33538930286643)) (lf 12175328513094859710530) (lf 15101321437))) (node (node (node (lf 303109) (lf 136904835899593) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 3522851) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366643761306) (lf 12215001142) (lf 103366643761306) (lf 103366643761306)) (lf 8855446076609906933904)) (node (node (lf 1712273) (lf 139104127590605) (lf 1712273) (lf 1712273)) (node (lf 97318121824393) (lf 3211591) (lf 97318121824393) (lf 97318121824393)) (node (lf 1548449) (lf 126455917625396) (lf 1548449) (lf 1548449)) (lf 136903761928345)) (node (node (lf 7895918115861830975622) (lf 16175145137) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719399) (lf 3424615) (lf 3288719399) (lf 3288719399)) (node (lf 127008023060679) (lf 128657491050586) (lf 127008023060679) (lf 127008023060679)) (lf 1826911)) (node (node (lf 12684861595) (lf 3162371) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 13422862408) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 57731139264549))) (node (node (node (lf 40134926082057) (lf 59930565173323) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 3244331) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 15704662122) (lf 103916399665325) (lf 103916399665325)) (lf 1531274456545771588)) (node (node (lf 1220629) (lf 69826438324327) (lf 1220629) (lf 1220629)) (node (lf 25841543503907) (lf 3211601) (lf 25841543503907) (lf 25841543503907)) (node (lf 13624713411) (lf 16644489270) (lf 13624713411) (lf 13624713411)) (lf 12765570287405265141786)) (node (node (lf 119307280507029) (lf 1135043460841767092) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226791) (lf 3309935) (lf 12819226791) (lf 12819226791)) (node (lf 12101532530700077023300) (lf 138553766936676) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 69825364418591)) (node (node (lf 4228112407) (lf 3211529) (lf 4228112407) (lf 4228112407)) (node (lf 101167352037526) (lf 2031749) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 128108474179749))) (node (node (node (lf 1286289) (lf 129758144315562) (lf 1286289) (lf 1286289)) (node (lf 127004935774371) (lf 3522869) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705591) (lf 119856968712216) (lf 69823216705591) (lf 69823216705591)) (lf 1540282755446358086)) (node (node (lf 117108525670547) (lf 140203907735759) (lf 117108525670547) (lf 117108525670547)) (node (lf 129204361715875) (lf 3473751) (lf 129204361715875) (lf 129204361715875)) (node (lf 97926681115943859833552900) (lf 117661166649416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 51133398294605)) (node (node (lf 32437673615379) (lf 16980484317) (lf 32437673615379) (lf 32437673615379)) (node (lf 11879686313) (lf 3449251) (lf 11879686313) (lf 11879686313)) (node (lf 128107668906181) (lf 139654889193596) (lf 128107668906181) (lf 128107668906181)) (lf 140202699612319)) (node (node (lf 53328528793625) (lf 3391763) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622839) (lf 12482723847) (lf 16711622839) (lf 16711622839)) (lf 7449862223) (lf 131407143297191)))) (node (node (node (node (lf 1335429) (lf 136904835916005) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 3244315) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455804051498) (lf 2031751) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 101553310987325458780586000)) (node (node (lf 1433759) (lf 110016824868412175078228012) (lf 1433759) (lf 1433759)) (node (lf 31338833158153) (lf 3277119) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866527) (lf 131952670539816) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930391)) (node (node (lf 84023517546408279781031942) (lf 13577312605488510992464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686315) (lf 3195235) (lf 11879686315) (lf 11879686315)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (lf 121510733455517)) (node (node (lf 1946378261) (lf 2089201) (lf 1946378261) (lf 1946378261)) (node (lf 29140480991253) (lf 1089553) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 7181475939))) (node (node (node (lf 1351813) (lf 136905372803241) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 3309861) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504349) (lf 14227767313) (lf 33539064504349) (lf 33539064504349)) (lf 5704933443)) (node (node (lf 3422724115) (lf 9298240007368015970476) (lf 3422724115) (lf 3422724115)) (node (lf 97318121808009) (lf 3408201) (lf 97318121808009) (lf 97318121808009)) (node (lf 1597507) (lf 138550545711156) (lf 1597507) (lf 1597507)) (lf 9150593986187843141784)) (node (node (lf 1253401) (lf 679987) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 3178857) (lf 4228243499) (lf 4228243499)) (node (lf 127008023109831) (lf 139652607492186) (lf 127008023109831) (lf 127008023109831)) (lf 53332690034719)) (node (node (lf 12684861589) (lf 3227907) (lf 12684861589) (lf 12684861589)) (node (lf 31339772698647) (lf 14362386518) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 59930430971973))) (node (node (node (lf 110512261243017) (lf 13355938164705535475786) (lf 110512261243017) (lf 110512261243017)) (node (lf 30239724216359) (lf 3457325) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021021) (lf 2031761) (lf 139100906021021) (lf 139100906021021)) (lf 1531274456545656852)) (node (node (lf 46731190509587) (lf 69826438324271) (lf 46731190509587) (lf 46731190509587)) (node (lf 58827026554915) (lf 3227987) (lf 58827026554915) (lf 58827026554915)) (node (lf 42336097181763) (lf 116560715481146) (lf 42336097181763) (lf 42336097181763)) (lf 122610245001371)) (node (node (lf 119307280490633) (lf 16712016089) (lf 119307280490633) (lf 119307280490633)) (node (lf 1450033) (lf 3441009) (lf 1450033) (lf 1450033)) (node (lf 12101532530700077023240) (lf 16644882534) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 123710025195727)) (node (node (lf 10805829783) (lf 3195149) (lf 10805829783) (lf 10805829783)) (node (lf 31339772813353) (lf 17046741118) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 1892455))) (node (node (node (lf 1417373) (lf 68727060930667) (lf 1417373) (lf 1417373)) (node (lf 100617059360931) (lf 3473719) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672799) (lf 128653061865496) (lf 69823216672799) (lf 69823216672799)) (lf 1540282755446259734)) (node (node (lf 6641530511650192507012) (lf 140203773485263) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1053937981860438178) (lf 3391835) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 117111747289283) (lf 126457259802696) (lf 117111747289283) (lf 117111747289283)) (lf 68725718605853)) (node (node (lf 10404368998033204142098) (lf 210015244632126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855234388183685070992) (lf 3391869) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 9371954918371161129118)) (node (node (lf 10805829785) (lf 3522835) (lf 10805829785) (lf 10805829785)) (node (lf 12416622761) (lf 14227767303) (lf 12416622761) (lf 12416622761)) (lf 16040730831) (lf 127558852591782)))) (node (node (node (node (lf 1597575) (lf 132506789404873) (lf 1597575) (lf 1597575)) (node (lf 93469629776035) (lf 3522845) (lf 93469629776035) (lf 93469629776035)) (node (lf 11584834533905444192282) (lf 17046757502) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123709085573321)) (node (node (lf 1187857) (lf 139104127639781) (lf 1187857) (lf 1187857)) (node (lf 89464347826477860678582308) (lf 3359043) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (lf 136903762043033)) (node (node (lf 100615985504407) (lf 13577312605488242360368) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686309) (lf 3375461) (lf 11879686309) (lf 11879686309)) (node (lf 98530627489893313900199942) (lf 128657222615126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 123709890928797)) (node (node (lf 4093911069) (lf 2072825) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608782372) (lf 11275378728) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 6913024067))) (node (node (node (lf 188423) (lf 9150666052579048063144) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 3309863) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810925) (lf 14630469649) (lf 68723570810925) (lf 68723570810925)) (lf 5839151123)) (node (node (lf 5570224147) (lf 69826572574827) (lf 5570224147) (lf 5570224147)) (node (lf 128104984289417) (lf 3539273) (lf 128104984289417) (lf 128104984289417)) (node (lf 6644342851) (lf 116560447045686) (lf 6644342851) (lf 6644342851)) (lf 52233044189211)) (node (node (lf 31338296188951) (lf 2040021) (lf 31338296188951) (lf 31338296188951)) (node (lf 7449600047) (lf 3391851) (lf 7449600047) (lf 7449600047)) (node (lf 8486466157489704943750) (lf 131956428636256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69825498701903)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 11437260579666835947558) (lf 15301640197) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 13134568226422340206628))) (node (node (node (lf 237585) (lf 13355938164155175485482) (lf 237585) (lf 237585)) (node (lf 56628003266595) (lf 3244337) (lf 56628003266595) (lf 56628003266595)) (node (lf 16980091053) (lf 17046839422) (lf 16980091053) (lf 16980091053)) (lf 14832804037)) (node (node (lf 46732801155093) (lf 110621361574202983892762670) (lf 46732801155093) (lf 46732801155093)) (node (lf 10994736874783114616866) (lf 3391829) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 55530505150531) (lf 125356808634426) (lf 55530505150531) (lf 55530505150531)) (lf 999920078253801626)) (node (node (lf 7969822190145161576596) (lf 208915598770268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215841098488869093392) (lf 3539313) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 128106595147973) (lf 16644915306) (lf 128106595147973) (lf 128106595147973)) (lf 140202833862871)) (node (node (lf 12819095707) (lf 3326221) (lf 12819095707) (lf 12819095707)) (node (lf 1405154423445192728) (lf 10200743943) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 5436465223) (lf 13208364209916567371846))) (node (node (node (lf 253969) (lf 59930565189709) (lf 253969) (lf 253969)) (node (lf 6715398561535624495238) (lf 3211577) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325103) (lf 139648178307096) (lf 12819325103) (lf 12819325103)) (lf 119311441649815)) (node (node (lf 1237015) (lf 9372026984762366017742) (lf 1237015) (lf 1237015)) (node (lf 1417261) (lf 3277149) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 138551887888456) (lf 125907840344261) (lf 125907840344261)) (lf 68725987057741)) (node (node (lf 102814874558611) (lf 17114718431) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187603) (lf 3506557) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 53332690051105)) (node (node (lf 15100813465) (lf 3277077) (lf 15100813465) (lf 15100813465)) (node (lf 12416524441) (lf 14630469639) (lf 12416524441) (lf 12416524441)) (lf 14966972615) (lf 57731273498697))))) (node (node (node (node (node (lf 286727) (lf 62129454227529) (lf 286727) (lf 286727)) (node (lf 3422855203) (lf 3408153) (lf 3422855203) (lf 3422855203)) (node (lf 34638710399027) (lf 15301927012) (lf 34638710399027) (lf 34638710399027)) (lf 53331750412361)) (node (node (lf 647215) (lf 62129722662989) (lf 647215) (lf 647215)) (node (lf 1384489) (lf 3391803) (lf 1384489) (lf 1384489)) (node (lf 17114325175) (lf 116559507521576) (lf 17114325175) (lf 17114325175)) (lf 999917878962077846)) (node (node (lf 47832447000599) (lf 1974385) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288703013) (lf 3375457) (lf 3288703013) (lf 3288703013)) (node (lf 8412670172895966150788) (lf 125358553464916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 105181121517887267174711324)) (node (node (lf 120409073901723) (lf 17114833145) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959840787) (lf 3441023) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 12986944728738600452128))) (node (node (node (lf 1089541) (lf 136905372803301) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 3359011) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466222637226) (lf 12080021521) (lf 104466222637226) (lf 104466222637226)) (lf 8265082710607389065360)) (node (node (lf 1187977) (lf 139104396091621) (lf 1187977) (lf 1187977)) (node (lf 97318121824421) (lf 3293509) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548473) (lf 119858847760436) (lf 1548473) (lf 1548473)) (lf 136904298930377)) (node (node (lf 118209782145171) (lf 16175194321) (lf 118209782145171) (lf 118209782145171)) (node (lf 8707709976289488486564) (lf 3539301) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127007083520195) (lf 123159932829786) (lf 127007083520195) (lf 127007083520195)) (lf 9298167940976811344028)) (node (node (lf 85837127663781805736280084) (lf 2040033) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685090997) (lf 12482723845) (lf 12685090997) (lf 12685090997)) (lf 1053955576194228418) (lf 1876069))) (node (node (node (lf 1368199) (lf 61030211084387) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 3522857) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107373) (lf 15302008932) (lf 12685107373) (lf 12685107373)) (lf 51132995625029)) (node (node (lf 10403094675) (lf 62129856897071) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034123400) (lf 3342667) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6644392003) (lf 126456051843126) (lf 6644392003) (lf 6644392003)) (lf 12765570287955625000986)) (node (node (lf 10330428900450345598984) (lf 1876181) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11745452199) (lf 3162479) (lf 11745452199) (lf 11745452199)) (node (lf 44535120453641) (lf 128658162139236) (lf 44535120453641) (lf 44535120453641)) (lf 69825364451407)) (node (node (lf 2080595991) (lf 3547567) (lf 2080595991) (lf 2080595991)) (node (lf 105015642742935) (lf 16107044869) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 130307766132933))) (node (node (node (lf 630813) (lf 130857723322570) (lf 630813) (lf 630813)) (node (lf 88859811120685952352403462) (lf 3424565) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 109961363914776) (lf 1564735) (lf 1564735)) (lf 52232641470535)) (node (node (lf 99516071190675) (lf 140203907735783) (lf 99516071190675) (lf 99516071190675)) (node (lf 129204227498147) (lf 3359063) (lf 129204227498147) (lf 129204227498147)) (node (lf 55531042086981) (lf 138550948364346) (lf 55531042086981) (lf 55531042086981)) (lf 53332555817037)) (node (node (lf 50029859676187) (lf 2072813) (lf 50029859676187) (lf 50029859676187)) (node (lf 11879702697) (lf 3506547) (lf 11879702697) (lf 11879702697)) (node (lf 128107668906183) (lf 139654083887216) (lf 128107668906183) (lf 128107668906183)) (lf 140202699612375)) (node (node (lf 8191210140627843104918) (lf 3293455) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297269) (lf 12080701492) (lf 136901614297269) (lf 136901614297269)) (lf 7449731147) (lf 131407277777095)))) (node (node (node (node (lf 548899) (lf 13282128667113555558440) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 3522841) (lf 6644097059) (lf 6644097059)) (node (lf 34638576115755) (lf 16107044871) (lf 34638576115755) (lf 34638576115755)) (lf 62127843418185)) (node (node (lf 1302663) (lf 68726792429645) (lf 1302663) (lf 1302663)) (node (lf 26940786663433) (lf 3309885) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309471) (lf 125355600674856) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043093)) (node (node (lf 47832447049751) (lf 62129856913457) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315234853) (lf 3490145) (lf 7315234853) (lf 7315234853)) (node (lf 56629748359235) (lf 16644735060) (lf 56629748359235) (lf 56629748359235)) (lf 123709890977949)) (node (node (lf 981886983952629915) (lf 17114800353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339638579237) (lf 1105925) (lf 31339638579237) (lf 31339638579237)) (lf 12175328519692063703115) (lf 123709890961617))) (node (node (node (lf 565253) (lf 136904835899561) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 3178789) (lf 55528894341157) (lf 55528894341157)) (node (lf 104466155389082) (lf 12482723857) (lf 104466155389082) (lf 104466155389082)) (lf 8855446076609772716176)) (node (node (lf 1204243) (lf 139104127590573) (lf 1204243) (lf 1204243)) (node (lf 128104984289447) (lf 3227975) (lf 128104984289447) (lf 128104984289447)) (node (lf 1515681) (lf 128654940913716) (lf 1515681) (lf 1515681)) (lf 9150593986187843240136)) (node (node (lf 7896026202252887867526) (lf 8892402629997261095088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228259887) (lf 3457383) (lf 4228259887) (lf 4228259887)) (node (lf 118211393151171) (lf 131956025983066) (lf 118211393151171) (lf 118211393151171)) (lf 53332690034775)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (node (lf 1499191) (lf 14227767301) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 59930162520133))) (node (node (node (lf 79790579942186610048679940) (lf 59930565173291) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 3260715) (lf 1368103) (lf 1368103)) (node (lf 103916399665309) (lf 16107044881) (lf 103916399665309) (lf 103916399665309)) (lf 1531274456545771540)) (node (node (lf 29138736029715) (lf 61030076833871) (lf 29138736029715) (lf 29138736029715)) (node (lf 32438613270563) (lf 3244369) (lf 32438613270563) (lf 32438613270563)) (node (lf 13624729795) (lf 138550679928886) (lf 13624729795) (lf 13624729795)) (lf 122610379350219)) (node (node (lf 119307817394327) (lf 2040041) (lf 119307817394327) (lf 119307817394327)) (node (lf 16040452263) (lf 3342703) (lf 16040452263) (lf 16040452263)) (node (lf 12101424440460528091144) (lf 139653278580836) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 105784551419033653416149022)) (node (node (lf 6375596055) (lf 3227913) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552431766) (lf 16912449541) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 15906676933))) (node (node (node (lf 1679505) (lf 130857655943338) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 3359031) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 123155503644696) (lf 69823216705583) (lf 69823216705583)) (lf 12617996332616565440534)) (node (node (lf 99516339658901) (lf 140203773485287) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167055019) (lf 3490135) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713432342723) (lf 119860189937736) (lf 112713432342723) (lf 112713432342723)) (lf 68725718605909)) (node (node (lf 50031738740763) (lf 2089087) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 3187075) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 140202699579599)) (node (node (lf 53328528777241) (lf 3424531) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107875993) (lf 12483354682) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 130857454854342)))) (node (node (node (node (lf 1597573) (lf 128108608659657) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 3277083) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455804051482) (lf 16912449543) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 101553901283135817486237712)) (node (node (lf 1695903) (lf 132507057873125) (lf 1695903) (lf 1695903)) (node (lf 57728185999397) (lf 3309887) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551833775) (lf 16644374568) (lf 140200551833775) (lf 140200551833775)) (lf 123709622509721)) (node (node (lf 87421443301523) (lf 13577312605488510992432) (lf 87421443301523) (lf 87421443301523)) (node (lf 11611234469) (lf 3228003) (lf 11611234469) (lf 11611234469)) (node (lf 56630151012419) (lf 123159664394326) (lf 56630151012419) (lf 56630151012419)) (lf 139103053766861)) (node (node (lf 4093878299) (lf 2089185) (lf 4093878299) (lf 4093878299)) (node (lf 33538930286629) (lf 1187973) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 6778806339))) (node (node (node (lf 1613957) (lf 132506789159081) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3162407) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860085) (lf 14228267092) (lf 68723570860085) (lf 68723570860085)) (lf 5704933395)) (node (node (lf 5570207763) (lf 9298240007367613317292) (lf 5570207763) (lf 5570207763)) (node (lf 128104984289445) (lf 3424585) (lf 128104984289445) (lf 128104984289445)) (node (lf 4765294659) (lf 139650057355316) (lf 4765294659) (lf 4765294659)) (lf 9150593986187708924056)) (node (node (lf 18143619768341) (lf 203416228479026) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 3228009) (lf 7449468971) (lf 7449468971)) (node (lf 7896134315035445444742) (lf 125359358771296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 53332690001999)) (node (node (lf 14832345237) (lf 3260675) (lf 14832345237) (lf 14832345237)) (node (lf 34638307680295) (lf 14630821978) (lf 34638307680295) (lf 34638307680295)) (lf 6241787981) (lf 59930430971941))) (node (node (node (lf 6198790635083801870468) (lf 13355938164705535475754) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 3522861) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685058221) (lf 16912449553) (lf 12685058221) (lf 12685058221)) (lf 14832836821)) (node (node (lf 46732801122323) (lf 69826438291535) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831894059) (lf 3277139) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734143692867) (lf 117660227125306) (lf 46734143692867) (lf 46734143692867)) (lf 122060556427466)) (node (node (lf 119309428007061) (lf 16711884985) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695688749) (lf 3457393) (lf 62125695688749) (lf 62125695688749)) (node (lf 12101532530700077006856) (lf 138553901154406) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 140202833862875)) (node (node (lf 12819112095) (lf 3244301) (lf 12819112095) (lf 12819112095)) (node (lf 31339772813337) (lf 139271) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 61029942616163))) (node (node (node (lf 1679517) (lf 62129722712141) (lf 1679517) (lf 1679517)) (node (lf 127005338427555) (lf 3506487) (lf 127005338427555) (lf 127005338427555)) (node (lf 11732412989545260630046) (lf 131951596797976) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 12617996332616565440534)) (node (node (lf 7822122132367603810436) (lf 140203773485231) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1053944579064430763) (lf 3440987) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 125907840311491) (lf 128656283091016) (lf 125907840311491) (lf 125907840311491)) (lf 53332555767885)) (node (node (lf 10404369013426501156891) (lf 210015244501054) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3691421747) (lf 3416479) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 9371954918370892693662)) (node (node (lf 15100813471) (lf 3178773) (lf 15100813471) (lf 15100813471)) (node (lf 12416622745) (lf 14228185172) (lf 12416622745) (lf 12416622745)) (lf 13893198023) (lf 130857387475110)))) (node (node (node (node (lf 1335443) (lf 132506789404841) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3178785) (lf 1351717) (lf 1351717)) (node (lf 105016045559963) (lf 10200743953) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595529)) (node (node (lf 139273) (lf 130307900350669) (lf 139273) (lf 139273)) (node (lf 89464347790445215167578120) (lf 3391811) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1564857) (lf 102266661453876) (lf 1564857) (lf 1564857)) (lf 123709622493385)) (node (node (lf 118208171548823) (lf 13577312604388730732592) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906250925) (lf 3391845) (lf 15906250925) (lf 15906250925)) (node (lf 98531217785703672605851654) (lf 131955757547606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139103322218701)) (node (node (lf 6241394717) (lf 2072817) (lf 6241394717) (lf 6241394717)) (node (lf 11363464596172608782356) (lf 12080021509) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 6913024035))) (node (node (node (lf 319495) (lf 9150634525732254580904) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 3375401) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810909) (lf 14630920282) (lf 68723570810909) (lf 68723570810909)) (lf 6107586627)) (node (node (lf 3422773267) (lf 62129856929871) (lf 3422773267) (lf 3422773267)) (node (lf 6789194545579406164104) (lf 3162443) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5033746499) (lf 117659958689846) (lf 5033746499) (lf 5033746499)) (lf 51133398278219)) (node (node (lf 31338296188949) (lf 2039989) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879702699) (lf 3441003) (lf 11879702699) (lf 11879702699)) (node (lf 1646665) (lf 16644833376) (lf 1646665) (lf 1646665)) (lf 69825498701855)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (node (lf 11437260579666835947542) (lf 15301910628) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 13134550210374361710628))) (node (node (node (lf 368657) (lf 131407546245323) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 3309873) (lf 56628540137507) (lf 56628540137507)) (node (lf 16980091037) (lf 92369177608216) (lf 16980091037) (lf 16980091037)) (lf 14832803989)) (node (node (lf 46732801187861) (lf 132507192090855) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994736881380318609451) (lf 3424597) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 55531042021443) (lf 126456320278586) (lf 55531042021443) (lf 55531042021443)) (lf 120960977551514)) (node (node (lf 7969822186296669536392) (lf 208915598770236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124826914795126800) (lf 3359091) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 110514274869385) (lf 138554169589866) (lf 110514274869385) (lf 110514274869385)) (lf 123710025162911)) (node (node (lf 14966579355) (lf 3162383) (lf 14966579355) (lf 14966579355)) (node (lf 1405154423310975000) (lf 10201653272) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 6376005711) (lf 13208364209916567371814))) (node (node (node (lf 385041) (lf 59930565189677) (lf 385041) (lf 385041)) (node (lf 8486285992611741450374) (lf 3227961) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325087) (lf 98967321215016) (lf 12819325087) (lf 12819325087)) (lf 122609976533143)) (node (node (lf 30238247673875) (lf 9372026984762366017710) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288703019) (lf 3211615) (lf 3288703019) (lf 3288703019)) (node (lf 125908377215173) (lf 139651399532616) (lf 125908377215173) (lf 125908377215173)) (lf 68725987057693)) (node (node (lf 120407060603027) (lf 17114718399) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959873587) (lf 3539325) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 53332689952801)) (node (node (lf 8264866511433774596240) (lf 3211543) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16711622825) (lf 14630838362) (lf 16711622825) (lf 16711622825)) (lf 16040714439) (lf 57731273498665))))) (node (node (node (node (node (lf 548871) (lf 62129454227497) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 3424537) (lf 6644080675) (lf 6644080675)) (node (lf 34638710399003) (lf 15435874311) (lf 34638710399003) (lf 34638710399003)) (lf 62127843434569)) (node (node (lf 9961593105864873607174) (lf 62129722662957) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786663461) (lf 3440955) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 117659019165736) (lf 17114325167) (lf 17114325167)) (lf 122060220711062)) (node (node (lf 30238650327059) (lf 62129856946281) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094042157) (lf 3408225) (lf 4094042157) (lf 4094042157)) (node (lf 8412670172896167501956) (lf 126458065109076) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123709890978005)) (node (node (lf 120409073868947) (lf 17114833121) (lf 120409073868947) (lf 120409073868947)) (node (lf 92484965266054652776169490) (lf 3473791) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979607107) (lf 1585320401457250336))) (node (node (node (lf 73733) (lf 132506789388489) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 3391779) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222637210) (lf 12080783412) (lf 104466222637210) (lf 104466222637210)) (lf 8855378520966094717072)) (node (node (lf 1319057) (lf 132507057823949) (lf 1319057) (lf 1319057)) (node (lf 101716168335525) (lf 3342661) (lf 101716168335525) (lf 101716168335525)) (node (lf 12685025441) (lf 123157382692916) (lf 12685025441) (lf 12685025441)) (lf 123709622395033)) (node (node (lf 118209782210711) (lf 16175177961) (lf 118209782210711) (lf 118209782210711)) (node (lf 1433647) (lf 3359079) (lf 1433647) (lf 1433647)) (node (lf 118211393167559) (lf 125358956118106) (lf 118211393167559) (lf 118211393167559)) (lf 9298154428528259072156)) (node (node (lf 10805813403) (lf 1974497) (lf 10805813403) (lf 10805813403)) (node (lf 103915996881045) (lf 12483338298) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 59930430972003))) (node (node (node (lf 1630343) (lf 61030211084363) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 3162411) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685107357) (lf 15435874321) (lf 12685107357) (lf 12685107357)) (lf 51132995624981)) (node (node (lf 10403111059) (lf 69826572574799) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 3490125) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97322144410151951708749891) (lf 128655075131446) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 12765570287955624935450)) (node (node (lf 10330428900450345582600) (lf 1876149) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819226795) (lf 3211631) (lf 12819226795) (lf 12819226795)) (node (lf 57729796874309) (lf 131956697071716) (lf 57729796874309) (lf 57729796874309)) (lf 69825364451359)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (node (lf 104465954168998) (lf 16107217008) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 15638241477))) (node (node (node (lf 630829) (lf 130857723322538) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 3473717) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148527) (lf 116558433779736) (lf 34638576148527) (lf 34638576148527)) (lf 52232641470487)) (node (node (lf 117108257235091) (lf 132507192058063) (lf 117108257235091) (lf 117108257235091)) (node (lf 129205167038635) (lf 3408215) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926090784102505085681668) (lf 139650460008506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68725987057755)) (node (node (lf 32437539397651) (lf 2072797) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030849705) (lf 3539315) (lf 132503030849705) (lf 132503030849705)) (node (lf 119310502125705) (lf 16913465468) (lf 119310502125705) (lf 119310502125705)) (lf 122610245099679)) (node (node (lf 1318945) (lf 3326223) (lf 1318945) (lf 1318945)) (node (lf 12416639145) (lf 12214255623) (lf 12416639145) (lf 12416639145)) (lf 6375989319) (lf 131407277777063)))) (node (node (node (node (lf 9518817198302440767492) (lf 13282160193960214593576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422904355) (lf 3162395) (lf 3422904355) (lf 3422904355)) (node (lf 34638576115739) (lf 16107233392) (lf 34638576115739) (lf 34638576115739)) (lf 62128917192781)) (node (node (lf 1433735) (lf 68726792429613) (lf 1433735) (lf 1433735)) (node (lf 31339370061861) (lf 3162431) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866551) (lf 126455112319016) (lf 140200551866551) (lf 140200551866551)) (lf 119311441764505)) (node (node (lf 84022336846697872777953286) (lf 62129722695761) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7315365933) (lf 3514795) (lf 7315365933) (lf 7315365933)) (node (lf 47834058006599) (lf 138552693194836) (lf 47834058006599) (lf 47834058006599)) (lf 121510733455565)) (node (node (lf 1286173) (lf 2089209) (lf 1286173) (lf 1286173)) (node (lf 33538661834789) (lf 1089543) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 8302034753247350751392))) (node (node (node (lf 1122437) (lf 128108474212521) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 3195173) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 13422362641) (lf 1548349) (lf 1548349)) (lf 5839167571)) (node (node (lf 1543675923) (lf 9298240007368016167116) (lf 1543675923) (lf 1543675923)) (node (lf 128105521160359) (lf 3342663) (lf 128105521160359) (lf 128105521160359)) (node (lf 1450145) (lf 131953475846196) (lf 1450145) (lf 1450145)) (lf 9150593986187843240088)) (node (node (lf 7896026205551489900678) (lf 811091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7449485359) (lf 3506535) (lf 7449485359) (lf 7449485359)) (node (lf 127007486173379) (lf 16644784218) (lf 127007486173379) (lf 127007486173379)) (lf 53332690034767)) (node (node (lf 10805813397) (lf 3195139) (lf 10805813397) (lf 10805813397)) (node (lf 34638441930791) (lf 14228168788) (lf 34638441930791) (lf 34638441930791)) (lf 6241755211) (lf 59930162520101))) (node (node (node (lf 79791760533807327459983364) (lf 61030076801099) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 3309867) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021045) (lf 16107315312) (lf 139100906021045) (lf 139100906021045)) (lf 1531270608053633044)) (node (node (lf 46730922074131) (lf 61030076833839) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831877675) (lf 3342673) (lf 58827831877675) (lf 58827831877675)) (node (lf 111063963566275) (lf 139650191573046) (lf 111063963566275) (lf 111063963566275)) (lf 122610379350171)) (node (node (lf 88520954912905) (lf 2040025) (lf 88520954912905) (lf 88520954912905)) (node (lf 16040583343) (lf 3375473) (lf 16040583343) (lf 16040583343)) (node (lf 99135754491495030974873608) (lf 128658296356966) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 105785658228184424664121374)) (node (node (lf 6375858207) (lf 3293449) (lf 6375858207) (lf 6375858207)) (node (lf 104465886920854) (lf 16912523388) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 130307497435301))) (node (node (node (lf 1286277) (lf 1941613) (lf 1286277) (lf 1286277)) (node (lf 127005338443943) (lf 3408183) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 125354526933016) (lf 69823216705567) (lf 69823216705567)) (lf 1540282755446358038)) (node (node (lf 117108525703317) (lf 131407411994831) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167022243) (lf 3539287) (lf 129205167022243) (lf 129205167022243)) (node (lf 117111478853827) (lf 123158724870216) (lf 117111478853827) (lf 117111478853827)) (lf 51133398294557)) (node (node (lf 50031738707987) (lf 69826438225983) (lf 50031738707987) (lf 50031738707987)) (node (lf 16174686381) (lf 3219847) (lf 16174686381) (lf 16174686381)) (lf 128107668971721) (lf 140202699579551)) (node (node (lf 10625473221738958618640) (lf 3473683) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136901614297257) (lf 13422362631) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 130857454854310)))) (node (node (node (node (lf 1204359) (lf 128108608659625) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 3440925) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455803985946) (lf 16912539772) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 114912858317001)) (node (node (lf 1695919) (lf 132507057873101) (lf 1695919) (lf 1695919)) (node (lf 57728186064937) (lf 3350935) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200551833759) (lf 138549740404776) (lf 140200551833759) (lf 140200551833759)) (lf 136903762043081)) (node (node (lf 100615582834835) (lf 111225344864161882050265136) (lf 100615582834835) (lf 100615582834835)) (node (lf 12684992683) (lf 3309923) (lf 12684992683) (lf 12684992683)) (node (lf 56630687883331) (lf 125358687682646) (lf 56630687883331) (lf 56630687883331)) (lf 139103053766813)) (node (node (lf 6241361947) (lf 16980582641) (lf 6241361947) (lf 6241361947)) (node (lf 33538930286613) (lf 10201636888) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 6778806307))) (node (node (node (lf 1105927) (lf 136904835670185) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 3211559) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860077) (lf 14362001425) (lf 68723570860077) (lf 68723570860077)) (lf 6107619411)) (node (node (lf 1812127763) (lf 1957999) (lf 1812127763) (lf 1812127763)) (node (lf 128105521160357) (lf 3457353) (lf 128105521160357) (lf 128105521160357)) (node (lf 5033730115) (lf 102266795671606) (lf 5033730115) (lf 5033730115)) (lf 1794139)) (node (node (lf 31337759301653) (lf 2072825) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243495) (lf 3260777) (lf 4228243495) (lf 4228243495)) (node (lf 8486430125394151096454) (lf 126458870415456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69825498701911)) (node (node (lf 14832607389) (lf 3293443) (lf 14832607389) (lf 14832607389)) (node (lf 34638307581975) (lf 15033171973) (lf 34638307581975) (lf 34638307581975)) (lf 7315529805) (lf 59930162274341))) (node (node (node (lf 7379382255801213173892) (lf 13355938164705535279146) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540153895) (lf 3178801) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685058205) (lf 16912621692) (lf 12685058205) (lf 12685058205)) (lf 14564368581)) (node (node (lf 29139004497941) (lf 69826438291503) (lf 29139004497941) (lf 29139004497941)) (node (lf 58827831861283) (lf 3342675) (lf 58827831861283) (lf 58827831861283)) (node (lf 55530236715075) (lf 119859250413626) (lf 55530236715075) (lf 55530236715075)) (lf 999920078253801626)) (node (node (lf 6789122479188201341064) (lf 16712016089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695688745) (lf 3482023) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912455614661) (lf 139653412798566) (lf 114912455614661) (lf 114912455614661)) (lf 123710025195679)) (node (node (lf 14966595743) (lf 3260685) (lf 14966595743) (lf 14966595743)) (node (lf 31339772715033) (lf 1187847) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 61029942616135))) (node (node (node (lf 1679533) (lf 62129722712109) (lf 1679533) (lf 1679533)) (node (lf 127005875298467) (lf 3522871) (lf 127005875298467) (lf 127005875298467)) (node (lf 11732696719070832476190) (lf 16644243480) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 122610110881991)) (node (node (lf 7822230220957683957892) (lf 140203773452495) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1053944578930204834) (lf 3490139) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377182403) (lf 131954818023496) (lf 125908377182403) (lf 125908377182403)) (lf 68725987057749)) (node (node (lf 102815008792731) (lf 1720444884026638398) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959857203) (lf 3441021) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 1843297)) (node (node (lf 10805813401) (lf 3195157) (lf 10805813401) (lf 10805813401)) (node (lf 16711622837) (lf 14362001415) (lf 16711622837) (lf 16711622837)) (lf 14966972619) (lf 1908841)))) (node (node (node (node (lf 1597587) (lf 136904835915977) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3211553) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399583387) (lf 10201735192) (lf 103916399583387) (lf 103916399583387)) (lf 123709085556937)) (node (node (lf 270353) (lf 130307900350637) (lf 270353) (lf 270353)) (node (lf 89464347826474012186542088) (lf 3178821) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1564849) (lf 109963242962996) (lf 1564849) (lf 1564849)) (lf 123709622493337)) (node (node (lf 118209782161559) (lf 132507192107241) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992677) (lf 3424613) (lf 12684992677) (lf 12684992677)) (node (lf 98531217821735768159698950) (lf 16644751446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139103322218653)) (node (node (lf 4093878293) (lf 2072801) (lf 4093878293) (lf 4093878293)) (node (lf 11363446580124630417428) (lf 12080685108) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 7181459523))) (node (node (node (lf 581639) (lf 9150666052579047833768) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 3408169) (lf 125905692598437) (lf 125905692598437)) (node (lf 11658617006051033448476) (lf 15033171985) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 6107586579)) (node (node (lf 5570256915) (lf 62129856929839) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034123428) (lf 3195211) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5570617411) (lf 119858981978166) (lf 5570617411) (lf 5570617411)) (lf 51133398278171)) (node (node (lf 84626873552489231146975240) (lf 2072805) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11879702695) (lf 3457387) (lf 11879702695) (lf 11879702695)) (node (lf 44535120453701) (lf 138553498501216) (lf 44535120453701) (lf 44535120453701)) (lf 52232909938767)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (node (lf 11437233557518980268054) (lf 15435874309) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100344827939109294114947140) (lf 13134568224772871192612))) (node (node (node (lf 630801) (lf 131407546245291) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 3277107) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971885) (lf 98966247473176) (lf 139100905971885) (lf 139100905971885)) (lf 14295802005)) (node (node (lf 83417800140907063963435012) (lf 140203907735787) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816082665643) (lf 3473749) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734412161093) (lf 128655343566906) (lf 46734412161093) (lf 46734412161093)) (lf 122060489179290)) (node (node (lf 7969822190145161576584) (lf 208915598639164) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124826914660876304) (lf 3391859) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311039013063) (lf 139653681234026) (lf 119311039013063) (lf 119311039013063)) (lf 140202833862863)) (node (node (lf 12819095703) (lf 3211535) (lf 12819095703) (lf 12819095703)) (node (lf 12416639157) (lf 11274616839) (lf 12416639157) (lf 12416639157)) (lf 7449747535) (lf 13208337187768711561254))) (node (node (node (lf 647185) (lf 68726792478797) (lf 647185) (lf 647185)) (node (lf 8486322021408760414342) (lf 3277113) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325179) (lf 100066832859176) (lf 17114325179) (lf 17114325179)) (lf 122060287959238)) (node (node (lf 47830433718291) (lf 8855513644349823500462) (lf 47830433718291) (lf 47830433718291)) (node (lf 3020251173) (lf 3277151) (lf 3020251173) (lf 3020251173)) (node (lf 7822338331541218279556) (lf 117661971955796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68725718556749)) (node (node (lf 120409073885339) (lf 17114587327) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405347) (lf 3359103) (lf 3691405347) (lf 3691405347)) (lf 50032947060803) (lf 53332555735073)) (node (node (lf 1335331) (lf 3227927) (lf 1335331) (lf 1335331)) (node (lf 16711622809) (lf 15033171975) (lf 16711622809) (lf 16711622809)) (lf 16040845519) (lf 62129454243913))))) (node (node (node (node (node (lf 286739) (lf 57731139051561) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3473689) (lf 2886000675) (lf 2886000675)) (node (lf 33539064487979) (lf 15436144742) (lf 33539064487979) (lf 33539064487979)) (lf 62128917192783)) (node (node (lf 1302673) (lf 68727060930637) (lf 1302673) (lf 1302673)) (node (lf 31338833174565) (lf 3522875) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 119858042454056) (lf 17114325151) (lf 17114325151)) (lf 123709622509781)) (node (node (lf 47830836371475) (lf 62129856946257) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315267629) (lf 3440993) (lf 7315267629) (lf 7315267629)) (node (lf 1630279) (lf 128657088397396) (lf 1630279) (lf 1630279)) (lf 123709890977997)) (node (node (lf 837756402579759250) (lf 2089213) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 3506559) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 1585320401323032608))) (node (node (node (lf 172037) (lf 132506789388457) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 3424547) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844155546) (lf 12214255633) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672)) (node (node (lf 1450129) (lf 132507057823917) (lf 1450129) (lf 1450129)) (node (lf 128104447402149) (lf 3162439) (lf 128104447402149) (lf 128104447402149)) (node (lf 1548465) (lf 125356405981236) (lf 1548465) (lf 1548465)) (lf 136904298930329)) (node (node (lf 6715326495144419672198) (lf 16175177905) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719403) (lf 3408231) (lf 3288719403) (lf 3288719403)) (node (lf 127007486189767) (lf 126458467762266) (lf 127007486189767) (lf 127007486189767)) (lf 9298167940976408625308)) (node (node (lf 10537361557) (lf 1144052860462170336) (lf 10537361557) (lf 10537361557)) (node (lf 12148056213) (lf 13422362629) (lf 12148056213) (lf 12148056213)) (lf 1679437) (lf 57731139264581))) (node (node (node (lf 1122313) (lf 61030211084331) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 3195179) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091067) (lf 15436226662) (lf 16980091067) (lf 16980091067)) (lf 46734814781461)) (node (node (lf 84672462880915) (lf 69826572574767) (lf 84672462880915) (lf 84672462880915)) (node (lf 1400875) (lf 3178833) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 131953610063926) (lf 13356277955) (lf 13356277955)) (lf 12765561280206010400794)) (node (node (lf 88520954929301) (lf 1745077) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 3285391) (lf 16040452267) (lf 16040452267)) (node (lf 44535120437257) (lf 16644866148) (lf 44535120437257) (lf 44535120437257)) (lf 69825364418639)) (node (node (lf 6375596059) (lf 3178761) (lf 6375596059) (lf 6375596059)) (node (lf 104465954168982) (lf 2031621) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 15638241445))) (node (node (node (lf 9887797121271134814212) (lf 1071986469458493610) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100616656707747) (lf 3506485) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148511) (lf 117657945423896) (lf 34638576148511) (lf 34638576148511)) (lf 47834326425623)) (node (node (lf 99516339626131) (lf 132507192058031) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816082649251) (lf 3424599) (lf 102816082649251) (lf 102816082649251)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 53332555816989)) (node (node (lf 50031738724379) (lf 2072765) (lf 50031738724379) (lf 50031738724379)) (node (lf 16174686383) (lf 3252619) (lf 16174686383) (lf 16174686383)) (node (lf 128107132035269) (lf 17047683198) (lf 128107132035269) (lf 128107132035269)) (lf 140202699612367)) (node (node (lf 53328528793629) (lf 3358995) (lf 53328528793629) (lf 53328528793629)) (node (lf 12416639129) (lf 12214919222) (lf 12416639129) (lf 12416639129)) (lf 7449731143) (lf 128108608413863)))) (node (node (node (node (lf 1204357) (lf 132506789404901) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 3195163) (lf 6644129827) (lf 6644129827)) (node (lf 34638576050203) (lf 2031623) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192777)) (node (node (lf 1695879) (lf 110016382146554406048989228) (lf 1695879) (lf 1695879)) (node (lf 26940786647049) (lf 3211583) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866543) (lf 128654135607336) (lf 140200551866543) (lf 140200551866543)) (lf 123709622509769)) (node (node (lf 84023517438318590189256710) (lf 62129722499121) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 90673421238059478307651620) (lf 3162467) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630151028807) (lf 139652204838996) (lf 56630151028807) (lf 56630151028807)) (lf 139103053766869)) (node (node (lf 2214830107) (lf 17114734817) (lf 2214830107) (lf 2214830107)) (node (lf 33538661834773) (lf 1106053) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 6913040483))) (node (node (node (lf 1220741) (lf 136905372803273) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 3227941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 13422960712) (lf 33539064504365) (lf 33539064504365)) (lf 6107603027)) (node (node (lf 1812111379) (lf 9298240007368016167084) (lf 1812111379) (lf 1812111379)) (node (lf 128104447402121) (lf 3375433) (lf 128104447402121) (lf 128104447402121)) (node (lf 855787295642878112) (lf 16644472884) (lf 855787295642878112) (lf 855787295642878112)) (lf 9150562459341049888920)) (node (node (lf 7896026205551422750854) (lf 811059) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3154468903) (lf 3539303) (lf 3154468903) (lf 3154468903)) (node (lf 127008023044291) (lf 138553095848026) (lf 127008023044291) (lf 127008023044291)) (lf 69825498701915)) (node (node (lf 14832378013) (lf 3219847) (lf 14832378013) (lf 14832378013)) (node (lf 34638441930775) (lf 14362001413) (lf 34638441930775) (lf 34638441930775)) (lf 7315497035) (lf 55531981545509))) (node (node (node (lf 79791760605864921497911300) (lf 61030076801067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 3326251) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021037) (lf 2031633) (lf 139100906021037) (lf 139100906021037)) (lf 12544200348022960848916)) (node (node (lf 29139004465171) (lf 69826438324303) (lf 29139004465171) (lf 29139004465171)) (node (lf 32438747488291) (lf 3162451) (lf 32438747488291) (lf 32438747488291)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (lf 121510733373595)) (node (node (lf 119307817394325) (lf 2039993) (lf 119307817394325) (lf 119307817394325)) (node (lf 8781505959783715651750) (lf 3408241) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12101532526851584983048) (lf 131956831289446) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 123710025195735)) (node (node (lf 10805829787) (lf 3178765) (lf 10805829787) (lf 10805829787)) (node (lf 1515577) (lf 17046683653) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 1062977070777794724))) (node (node (node (lf 1679493) (lf 62129722712165) (lf 1679493) (lf 1679493)) (node (lf 127005875314855) (lf 3424567) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 126454038577176) (lf 69823216672815) (lf 69823216672815)) (lf 1540278906820018198)) (node (node (lf 117110136316053) (lf 131407411994799) (lf 117110136316053) (lf 117110136316053)) (node (lf 837765199746654370) (lf 3359067) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 125907571876035) (lf 125357748158536) (lf 125907571876035) (lf 125907571876035)) (lf 68725718605901)) (node (node (lf 10404224882845128286226) (lf 210015244632158) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16174686377) (lf 3375485) (lf 16174686377) (lf 16174686377)) (lf 8560262142083443769540) (lf 8265145767599913156766)) (node (node (lf 10625756950164884652048) (lf 3490067) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 136901614297241) (lf 13422878792) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 1071984270166769830)))) (node (node (node (node (lf 1335431) (lf 136905372803303) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3490077) (lf 11476983971) (lf 11476983971)) (node (lf 11584825526706189451290) (lf 17046683655) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085573325)) (node (node (lf 927837191354318982) (lf 132507057873069) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89462576903014139050622984) (lf 3547567) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9371806279240076607646) (lf 139649252048936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311441666201)) (node (node (lf 118207768879251) (lf 13577312605488510795824) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906218155) (lf 3342691) (lf 15906218155) (lf 15906218155)) (node (lf 56630687948871) (lf 126458199326806) (lf 56630687948871) (lf 56630687948871)) (lf 123709890928845)) (node (node (lf 2214830101) (lf 16980582625) (lf 2214830101) (lf 2214830101)) (node (lf 31339638464533) (lf 11274616837) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 7181492323))) (node (node (node (lf 73735) (lf 9150666052579048063176) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 3227943) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860061) (lf 14362484822) (lf 68723570860061) (lf 68723570860061)) (lf 5839151171)) (node (node (lf 3422740499) (lf 62129856929895) (lf 3422740499) (lf 3422740499)) (node (lf 128104447385737) (lf 3490121) (lf 128104447385737) (lf 128104447385737)) (node (lf 5570601027) (lf 109963377180726) (lf 5570601027) (lf 5570601027)) (lf 52233044189259)) (node (node (lf 18143619768329) (lf 2040037) (lf 18143619768329) (lf 18143619768329)) (node (lf 7449468967) (lf 3359083) (lf 7449468967) (lf 7449468967)) (node (lf 8486466154191170060422) (lf 128657893703776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 53332690001951)) (node (node (lf 8117414157133615939732) (lf 3326211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 93694038668630720082395158) (lf 15033475168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241755205) (lf 13134568226422340206660))) (node (node (node (lf 7379454313395251101828) (lf 13355929156955920744490) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724199971) (lf 3211569) (lf 30239724199971) (lf 30239724199971)) (node (lf 16980091061) (lf 17046683665) (lf 16980091061) (lf 16980091061)) (lf 14564368533)) (node (node (lf 46731190542357) (lf 110620845065368920025317422) (lf 46731190542357) (lf 46731190542357)) (node (lf 10994520702001000833058) (lf 3375445) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 46734412128323) (lf 123157785346106) (lf 46734412128323) (lf 46734412128323)) (lf 122060556427418)) (node (node (lf 7969714099905612644488) (lf 2072701) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 62125695672361) (lf 3506545) (lf 62125695672361) (lf 62125695672361)) (node (lf 119310502125765) (lf 131957099724906) (lf 119310502125765) (lf 119310502125765)) (lf 123710025162959)) (node (node (lf 10671579287) (lf 3293453) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 1105937) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 61029942616103))) (node (node (node (lf 918828892453732484) (lf 68726792478821) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875364007) (lf 3178809) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325111) (lf 138548666662936) (lf 12819325111) (lf 12819325111)) (lf 122610110881943)) (node (node (lf 7822230220957885309060) (lf 140203773452463) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1053944579064422562) (lf 3178845) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 117111747322053) (lf 16644636744) (lf 117111747322053) (lf 117111747322053)) (lf 53332555767837)) (node (node (lf 120407194837147) (lf 1720444884026638398) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187619) (lf 3473789) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 53332690051153)) (node (node (lf 15100813469) (lf 3227925) (lf 15100813469) (lf 15100813469)) (node (lf 101716973658265) (lf 14362402902) (lf 101716973658265) (lf 101716973658265)) (lf 16040714443) (lf 62129454243941)))) (node (node (node (node (lf 1597603) (lf 136904835915945) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3244321) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911211163) (lf 11274616849) (lf 105015911211163) (lf 105015911211163)) (lf 132505178579145)) (node (node (lf 401425) (lf 139104127639757) (lf 401425) (lf 401425)) (node (lf 89464347826477860678582280) (lf 3195205) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564833) (lf 116560312827956) (lf 1564833) (lf 1564833)) (lf 136903762026697)) (node (node (lf 100615985488019) (lf 16175194349) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906218149) (lf 3457381) (lf 15906218149) (lf 15906218149)) (node (lf 113812943986883) (lf 138552827412566) (lf 113812943986883) (lf 113812943986883)) (lf 9298167940976811344076)) (node (node (lf 6241361941) (lf 16712081633) (lf 6241361941) (lf 6241361941)) (node (lf 11363464594523139899412) (lf 12214255621) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 7181459491))) (node (node (node (lf 1122439) (lf 9150666052578913616040) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 3424553) (lf 125906229469349) (lf 125906229469349)) (node (lf 11658900734477227884572) (lf 15033573472) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 102157552558725185994768402)) (node (node (lf 82814444134824463330082835) (lf 69826572574823) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560081976655523119240) (lf 3244363) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6644359235) (lf 123157516910646) (lf 6644359235) (lf 6644359235)) (lf 52232909905947)) (node (node (lf 10330428900450345598996) (lf 2072789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819243183) (lf 3309933) (lf 12819243183) (lf 12819243183)) (node (lf 57729259987013) (lf 139653010145376) (lf 57729259987013) (lf 57729259987013)) (lf 69825364451415)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (node (lf 11437260579116744491030) (lf 15436128358) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432139) (lf 13134568226422339960868))) (node (node (node (lf 368645) (lf 130307900137643) (lf 368645) (lf 368645)) (node (lf 88858040197222780681601030) (lf 3375413) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971869) (lf 100065759117336) (lf 139100905971869) (lf 139100905971869)) (lf 990910679573102740)) (node (node (lf 83418980732527781374738436) (lf 132507192090831) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204361732267) (lf 3490133) (lf 129204361732267) (lf 129204361732267)) (node (lf 55530505183301) (lf 131953878499386) (lf 55530505183301) (lf 55530505183301)) (lf 1810525)) (node (node (lf 7969822190145161560200) (lf 1711436585126035516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97318524526761) (lf 3424627) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035271) (lf 16644964464) (lf 128107132035271) (lf 128107132035271)) (lf 140202833862815)) (node (node (lf 14966579351) (lf 3244303) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974313) (lf 11275395112) (lf 101717107974313) (lf 101717107974313)) (lf 5302214727) (lf 13208364209916567142438))) (node (node (node (lf 385055) (lf 68726792478765) (lf 385055) (lf 385055)) (node (lf 8486322024707362447494) (lf 3309881) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12819292335) (lf 102265856147496) (lf 12819292335) (lf 12819292335)) (lf 122060287959190)) (node (node (lf 30238650343447) (lf 9372026984762365821102) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009387) (lf 3318163) (lf 4094009387) (lf 4094009387)) (node (lf 8412634141899923931268) (lf 119860995244116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68725718556701)) (node (node (lf 102815008776339) (lf 140203773386943) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691405331) (lf 3383707) (lf 3691405331) (lf 3691405331)) (lf 58829040083011) (lf 1585320401457348688)) (node (node (lf 2617548835) (lf 3277079) (lf 2617548835) (lf 2617548835)) (node (lf 136901614182553) (lf 15033491552) (lf 136901614182553) (lf 136901614182553)) (lf 8781650092566125297862) (lf 62129454243881))))))
set_option maxRecDepth 524288 in
private def p2476674 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d43ec4f439d5a297a7a0c8b912dd3a763c8886f11723a743dc4f3f9d121ee279ec62d0c953cee13a87f29e7309d43f84f378b461b7279ac8c90fb13cce45c8f318e6a25ba797c62d0dea192c796ce8112bd3cae4d08c4c9e53257c6bacd7516393c9e30789109e4b183c48d4f2391921f6a790c4df0f6d3c7e31b89aa9e3b1bd44ac4f1b90ee256a78cc6f71e2f18c43198d9690f31e4443c84e30f6d3c561bd8932935b2db44d64da79b4e02126c8c5110c1e24445a68b7f1b213c4e42c88530b5e161a788c0d50735290606c8a409e1f20843f549cf939e019a786c62d1e1703643254f0989c21eda6cfce1d0f6d26ae4d58d9e9e0f14443344f0581b20e6a781c4e10f6e2c7c3244f01810a235c4f18aff16913bfe16682d50d861b040b3816d0b0a16046cb4abb96d62aea77ec4c90b82140a77dc78f0f22354446d8d589df325745b789c516fa361a77bc3e51deb09bc161445988b61162779c8e71de309cc3f64eef87ca0f12776cd471206200c6b5852919ed3bae40487ff19ee14a46a84ec98a623b22774c52f1dd21fac34288e711ca049404b4ee9803e14bc3f587f111ce09e2773c6a319da1a4467446a38d2a1a8c6894ee58b9a140a76fcedf1dca32044028cee9dcb20244018c8a9dc733ec4038d4a9dbf3b7c6a24ee187ae01240a24edf99ea201c6484edd8e5e34b276dc6dd0da61a140628715030d36b638a8dac9db30fe40fc815c9d73149c3f54a619d72298276bc68d0d013b5616183410fd93b4e1198ed184ca0b02767c5250d013b3613383c8956b2d5455a4ecb8a4a1a0a764c8e50fd53b1e12587f29d8b11a47384ec384961fb2760cb19117e27145be89769d7f092c1e44ebd92b23aee7058b6e9d732dcc51e4eb79ce23ad66fd86689d672da45734eb1847e0b02757cdb30cd13ab65bf8ae29d5736bc4b74e618c1e2b6c730877e9d5337a458c4ea783ca0572752c08508e62a464f08b4715213a8e28887d89d1b3a345e345dd8bb61772750c363095d2c0601580271c7d279658089b9810a26e44f24e9f8866104a74ece8912dd3a6e5928b7f155d3a6631a872b0d853a5e23183c695b32b645b98b049c2300ac012860f0ffa384274ace6115653a4e5318413137a2a12748c4c70a693a3e469896e9d1b268c4cc89a1176a2f2c5e1802b004e24e45d586f50ca22b6c4de8b7512b2220449b8bb89d1706142154a43914a01da4e1c9c3148528fe5b48a3e9d13382c58c4e879d062572701c02b0052380a742c4831c5d3a0e6ba8a629d0335d456d4e7f917e39f63c787d89cf71e3c3ee4e798f1e22fc3fb87da9cef11dc1e34e7584de1fb2739c48d084939c639a89729cdf0f3c1e34e6d8a521faa735c96f1cd3382c5814e678052009c01281450742399672f8a029cc70d2404b4e61937a2c1a6d7cdaf16f917762ee896e9cbf2dcc5304e5d8e9e19fa72dcb73163539666c98a3a94132c345044e5791921f82506cb6b141939564b985e912e1394e042817113ba283e5b68a0e9ca3111c2124e4f91021fdc6f24e4d878e392e25184249c9319a42f3896e9c8f23144b74e458ea2167436c444d889a1092721c02b004e2906316864c937f26fc5204e418ec2167436e48ab915601da71fc6f50ca138f6394896e9c772dcc5b84e399c16297a71bc26f079137ce01580271be538d623e8d889c6726ec5934e318e5219fa717c3dd078d38b63b286849c5722d43f64e2987da0f22713c59f0db9389638286d694d3270c5344de39706378c4de8b5e9c47297c710c9c516fa25c222cc45900ed387e32689c193822b7a70ec64d163f2c7c5aa8adc9c370e7470ccadf1c2f2c345334e159562384e5b98ad89c2322fc2a989711c1f382c5574e0d9b722992705cb7f16f938263b186849c0f1b944ae4e058a1e1f62701c78f0f7528de5b38a369c031044540c9c5150137fe0148027073937f62948df0956f270455b4dfb95ce2da45c14df98a521fc26fbc9df15572d9c5554df58a0e1f626f9c62f0c9937c634486809bdf0f8c1e44a4b968e292a6f6c37508660e626f5c37307a209541ce87dd14be37a65bf8b249bcf13843dd4de58f1e1ee26f1c62f1265378619382d69bbf12d42d5858709ce377655d8b6b1539372e2fd8dca9bb723dc2fd80969bb30bb44354dd78f2221bc4294dd584d2207c3f84dd391b621aa6e8c79110ee21426e7cb6f166f2dfc59b4dcd8bee372e1a680969b9305f40c281831b92008417082e700ee163c04b4dc982fa060c2c9859900ee0b7404b4dc7849608626e2c5c50db5370e16e84269b83133c3244dbf821604246be4b2b96aa2caa6dec4910eda26026ddc1850dad36e64df8b1e9b6f040c1dd4db589c219226d9cdaf15c536c62fe86d2935f26bc06989ad001936be4e28ad69b2b00341158d949b5b1c4c03b4dab90ca21ac19085c500ed36a61a482189b4f27746d2c0671b4726bc4e84da1916e1f6a6cfc9a9001936762cf88689b37034c6ccc0db1b2f00346cac06713522dac4e74d9396fe29aa6c8cb250fb1363e450889f00ed36362ce8d8b8ece1b4a6c4c4410849361e23489709b0b14a433e4d8389c233b26c0c51f1aff16642664d7d84b609746bdc00d010a26b45b689dc9af327740424d7792b235d64de8b749ae713244314d7187d605726b7c11d0d0135b613787f09ad7351c6a887f71abd) (ReplayFast.packedGroup 6 0x9741848358a0cf23ac4c05065916a2602831c8351a15417e45a87ea954f33f45538d050a52417c68590618d2a1a0282fcc3317e633f45538d051a1640ee41085290d2a1fc43f5867d04da40ea553d051154d2c6e12d879b0fb52a4630e878c88eb23044618085152211d2553cd0316362a9c685505d8e5e416e464896ea0b30bb421150578bfa025a82ac425208e12ba71ec5210d012a9e67e853b17562fc434a898d134226646878d091a1a22fc440867f154e38f2829c0c308492c6e58d9051926e342a827c1d70849413667f8423084a3724369504b8e5219f258dcd031d5232e458d8d0a964b1d8c4c04b1b81f233f429d828317e630c45d58bf118662eb434a893b134226344cc89a3193e34246878d0d1a0222fc4408b1b18ca0f4c553897112de11c423787290e72021433e89db0a0e2dac73f8fdf138e2c943bc804f16fe28040a14aa7917e1e3c5c18b8520922da45aa8a9d163a2ca45a98b6b0f6e39fc4888aa70966176428c4b1b917e1e3c08d8051022e412c4b787290cfa141c29285211cfe025c01082651635412e45f878f17062e145b48b55163a2ca45a987b71cfe2444267903f8a0e40fa824c8bf0f1e2e0c5c28b6916aa2c745948b530f6e39fc48885b109661392823c1cf034a07ea81bd0370fb140fe300857096372c9c5928b7316fe2c6c5a687b91226086c1a882ba9d533aa41f283c504de341468589a11a121fdc813c9371a053aa67548cfd07ca39dc68583c5131a343c1378d05049603e41f289a11346409c6848d01170622fc39a8b6915ce2ca4336892d0fb53aa66198bf307ca39dc1e2826b1a162634687826f1a0a099c1258bad024a048c04b80211d52339c81f87fd208b2684684503f97e630cc5d683e51cee0f14125826f1a0a342c135898d1a1e099c092809702460084295894d207d410e4888f7b9ef62c9281fc67d0e52268449b8d031a1222fc4de90289d5314ac34a903f0cfa26844cc89370bea342468684cd1a0622fc3fb8881099e3aa2820c9a31a0140fe3c787971a06341c277903d8b36133281dc5fd03be025a81cc63519fd40de496866ea06b244c819c95b206338ec5a7502f8856108c0d48daa9487021480489c6915f21b443248a7914e290a456c8ad00ea22ba816cb6b154d40ae3dc87bf0f261392814c78f117e1f6a813c9a1134626346848d011a1e3cc473888bf08c63414812c26f0789408e1378eeea0430dec2348412a03f09d41e64fd396ea2c1c37d8fd312b94076238874912e5406e7bf8d869f9b3f34594471d8916372a38dc71b0e3a01da80cc7330f0a405e2ec8668a02b128c24c83c4a027183c45b87fd10e22442808c48102320f1a781c78f1e052d765ae89329cc7010c7314db58c5e36d2807c37506e632d2754cea90fb5401e11490071ed140366088096a01707743424f518f1e1e446a64f159e2a3d447a6500996d6276a803ce0d0731401626485a2a0071f64754cea90f6d40064998f510cd13ffe23e898096872dac5a14ffd810a04344f08b4713fd3fee1ba8398963f192458f87ba9ff312341e64ff795d219a270ac7f709c2152470a86489b6f0dcc6db4ff59d7a3cc27f9c87712b13fc63db8d779aee2c727eecfdd0fb13fbe3fb87b69fdb22047f64adb96d22b6a7f6c4e11fd719247f4cd7715b526ee48889bb169d3f9e40189591fcb35d43dc4fe396d22c72502cb6914093f2e7e58b849fc32da456d8a63073624c43254f678f1e1fec7b34fdf910239fc7eecf8112b13f6e2a88fd996ea3f5e5b48ab29fab1a246c24fd383321e027e8c79711923d627e7ca9714e93f365b48b8312e13f2e59587d89f9300740628f369f8f08fc15d4fc5803a14bc09386849f871e3c4408f089f8322044ac4fbf916a21927dec4e10ca13eee1fc84ae9f73118c4b84fb7818a10927dac5111f6719a43ec8ae996562ba27d8c7f71cfe1c944b94fa792b23e9c5ba4c498152029c43688771256236c6244faf84d21fb27d6c8b510c53eae23183c49f53268c6284fa796d22b9c3344fa591723dfc7a04fa3970a24647d0cb5516a53e7e30785489f3b18d43958f9b8a223d5c70bcf830cd12b7e56f8e1707353e664378f929f2f22fc2888f959d6a25ba7c9c7910f71277e4ef80849f2302144f08b47144207b2585cb0d16153e3e43889589f1b00740c28f369f17373c42949bb93762dc44ac4e879d0e0e62571cb7512b9271657189c516de25727c4cf830f013e1e4c68c509f0b10cc4ae4f839d5a2c0a7c0cde916dd01a6034893918a13dfe4888f7d96fa3dee5bf8b4c9ef324044314f779d7625727bacebb12dd3dce3c08f7192ba3dbe71d8b049edb0fbc0ae4f6b916e1e5c3ec4f458a0e3d1276bc11d1dad3da61148de49ecf08a43dd406980d224d46284f65916a25ba4decb29137a3d8e5c1896e9ec30a144894f5f90da1eda6fbcdf701093d7605480a30a52207434a85769eb703641ce4f5984aa1f6a7abc60f0efd38ce12a89330fb638cc5ae4f5597063d4e5b48a6e8e4b2e0c043cb69165101ae08e83e702b901a6043806b00d21c9c3a7872494e72bac5868a729ea32b945b98b5c811318b428884e10cd236cc32440878112021c03580690f121dcc4c387269d5f3abc79e4f4f8a0e15c27a6c1030cd93d2e56b8103138a2b8c3364f439e860e6a7a4c8b512553d1e31686489e8b)) (q (ReplayFast.packedGroup 6 0x25c2318d0311022a8c67388030c1e2c745b48ae70db23dfc4b846d99a1222d445c905f1a0e141c2f985310bf233f443588630e6a107c17288b30cd2174431a86d919fd2c765a88b83122239c482f853119f92a8e40f846317e630cc81d852719fa39c45c08b7316e2256436f86e519fe1fac6e68db093b7276c68549dd8b3a17fa4edcd05025611dc65c847d1a1e118c1418c31175626844cc89a31a12343468088bf12e22e0c5c08b8516d22dcc5aa8b1d16522dc45a99027117e1fdc814878f1102379473f825d12221edc4ad83090c1e2a8a095cd0b13b6339c09590271006277259ecb551679276e4ed8d0a94871ca43c649db93b6111c6868441193e129c251842d148604ac3fa8bf3186640ec49b90b093b7276c6854a6f88de25c24edc98d134226644d18d0d126e343c4ed8d0118662fcc521903b19fa3cc45c08b7316e234245378bad1a0622045be836312b21b7c3728cff084a108c6e4818320ae1b4a82ac05102bd2df61fd906320a929be0958a6f06de0d8c2538d0916fa290e537836f1a1204ac68287f7148541ce55d858694df29bc6854a6396d2298a830c73f19fd2ce65b98b3894df04ac4d08d09215e268468489991a1a0fec4d1812b0fea2fcc6198bad126e340c3fb8d0520c641542168441193e29bc67e903ba07614a483049db93b6277668489a11a15274684e88cf010a27745b689d1213221fc43e806693b722d409589db06c6129c8548d0f117e34145becb7d1a153aa627784cc96fb1fd45f98c33175a1fb43f58a01215e149c291908293b742ac2238d0d025624142208c9f085a42a4687895b16de2dfc5be88c5118e3aa465c84a318622fc468589a31a02425404289db16d62cc485688bf1a1604ac3fa828319ce202c83987a3216329bc67e50ab916a42a468788bf1a0a342c09587f517e630cc1fd84af0fda1fac13690ab215f339c856c803204d42ae2938097039e1092854c98d1a15429e0ed8424a14b032c09f50a3912a225c03b50a185ca108a804d0090109427e18b82f0a13b1bec84dc43b12b942664ad8959087610e437c8066a12f0ce419b83b8a12b11c4849c73b12e5424606a843b0735423e2378da6a11b067c1cd5083812e420c21249d780ce2bfc4eb508b8e7e422631a8668a10f24b43db508583661e32841c17f004104ae0958d0aa10321c44ad504d8dca33fa824c60f1efe3cc2559cb5316aa2c22095d04d19fa04ac673898d134226644d18d0f1a123434680860f15663cc45c28b5516a624447edc881204d2ace4c68d0f209a33f44d18d010e6a04ac67389a11a123aa465c83fb050622d446388bf118a22e46828d07103e1fac3f68507049609b4134893b193e41246328fdb156541261b9810307a60ef453986709fb7268c68089a11a12183c4cc8d0d07f62eb42168443094e24dc681824711020b144ad80471fb5385e71d8ae49567141c4c68d0f1346340439a89a11a12183c5f98c3117562fc46198bad1566008482484251f6e06144a6815919fe079431a8e170f092ace09885070a5a132c04b8863037207c44368085095e276c1a88b6b1236271c5a8804b16d22acc2a8507b876a04fa819d0331221413683d812b19ce26344d089991346343c6848d0d1a02183c826507f9e8241f675d8f8ea09b2fcc6198bad126e340c4408911169e2d345b98b7f16e22df44ad895912de10b436f86e50e52413283dc8b50256339c7548cb905062fcc6188bf118662eb44c689a11332268c6878d091a1a340446388bf118a183c682881f0fd61fb4298852f04da09a404b8021037204840bf893b010a031c49b8425193e276c0648d03085a0dcc5b5888114aa256c5ba8b7716d22d545318b53073e246c1158358954712cc55149ad935a0032551c91312220d642d88a5b09ca2bfc551412b82560fec68550798dca3e3a83bc1750849368e1ac80671b46295a550cb67154141d613687f0a0e722d445f8e6d1a0941c61958329077141be1758422953f2db454f506d96d22b9c336506990de341a831c83520d1414e06181a701e9414610a8246954f01440aa412b8256290e8288d029403085c211412b948604ac7548cb9154e418c5008d0aa093414c0104f7d8a0e1faa500c36f1a1212b41a8853b050626344cc89a31a1e343468090491102341453a8c65140238ac7988a719efa244a500c10306de34241a8828318622eac5f8824b1276327c1b983d3077a29b45388a0116e62d545b88b5312b21df448d4a7580a21aa40ae4a6b8dca2562521d05120d92806081873514d629d45bf8a97160628045c4878502863cc480e8607009e231c521506d954e418c836842d0882111c64f8d0d1a1629be7548cb906e6340c5d689a120d23424632888102060f4c4ad8b7516d2298c5378399077a086c12582bca0db342c8318c33175a268c834905482574144095504f9d76256a095c12b094e2fcc55386611d523edc827812e8257418c55386610256342a835cb7316e2256a095cd0301f23aa465c8bf3175a26844cc8d091a1a22048348c65025604b400d81d1127612bc64f842d08860dcc1e9895b048e2dd415e8b69049629bc1de506980a20b14161893b0426091c18e83130845412645f8c31175626644d18d0d1a0222047988b8317022e148248b6916e62d545508b1d16522dc45a98b671bca40a44ad891314b2) (ReplayFast.packedGroup 6 0xd2c10c50b584e61fca859ccc919c23a446b350b185da428c43250afa146218a856c0950bea21ac5bf82eea15720643f550a98bf217d42665099808a0104340412d83be04b2841c5ef0151418e2fc85389e471e5c79150579a6e1b946945029a052414e6ae88771a9541467488cc71e823312823c8b710a140ee0ed8186a05335748018d4aa0233d44803c8770f6d401659a8b1120071e443db4c099812355c43b8d449d2311a44b94e7f8bfa2404728c0910ee53066047808b0ee53056490892510c530464028d46981b028c02b4c0990e222046a14c079792314403b4c03992633846578beb1a8d2e4e69986e51a4901a6034870d17252ffe09183c697f72bfc3728b5a97ef13242788bda97e73e144ac8881194d2fbe3f687f30ac620fa5f5c43311022ecc5f3ce8312b52f8e039818697bf011402187f28ccf199c1de4bdb90c62dfc4594bd799922d5410b83c496e708545b94bb3845237b25c9c6cb0e222dfc03b4b8f837a40225c5c59f09992dfe431831710d52dce189824096db089c6f24b6b8ff6401a5b4c7f71cfd00865e2802096c72ec45b14b61975a2d825afcba116bd2d765e68b5c96b72edc5ad4b5597922d525a3cbd1168d2cd65e08b3496672ea45994b17973a2c5a58acb9516292c4e5df8b1296232eec5884b0f97322c3a586cba516192bfe5d98afe96cf11dc72840979726025a57acb9115e900fe016803e806b2e3401a4a9580462a525b2c0311d21015e016805680a700b40294055805a0152026c09b0099012e04d804a809f026c027404d806e0132025c0370095013e01b804e812f2e3c04b40198032025a00bc017012d005600a8096804330340104b6397ee00825b0cbf300412d7e5f3802096bb30540104b5b97fe00825aacc1100412d1e60c8020966b30240104b3397de008258bcbe300412c565ed80209627301c0104b1198060082587cbdf00412c365f5802095ff2fec0104af597ae0082046c08d0041022e0458020808b011401040438086008201fc03f004100d601a8020952b2e2c010408f811e0082020c0410041019e54a8066801b2a540064a4f952a293a042caff010926d657f89b495832bfc56049cd95fe27324eacb4713a926de5a389b693672d1c4d94af1968e2cd2528cb6714a1288e5b38a2293632d9c4d84aef96ce2cca53dcb6714f528be5b38a2e93fb2d9c4fe49f796ce27da4e5cb6713951e865b687a0957b2db455e4a4796da291a516cb6d145927d65b689f494bb2dac52e4a2796d6289a546cb6b151929165b58a4494672dac5194ac596d22b1250acb69142927ae5b489ea95d72dcc5ae44c596e61312108cb73042102fe5b980be95ab2dcc5784a8396e62a0a54dcb7f153528665bf8a1893df2dfc4f749e196fe278254bcb7f15dd0c3e54b830e93e32a5c4f841a3952e068a4f3ca9713cd2a1e54b8a8694172a5c50545bd961a16f24f6cb0d13d9278e58689e295a72c3457a4ad1961a2baa50bcb55142d24ce5b28932959f2d8c4994ac596be24ca54dcb5b12652a665b089328f432c443d04a5d961e1e82529cb170f41294658987a094532c543d0463f95a618fa513cacf0c7d289656a863e94472b4431f45bd958a16f2262ca9b0989286654c84c4870b29741c2430f94a60c3a50bca51061d08465128210942b289c10849f1945208424f7ca230421068e50c81a293db285c0d149e9942a068a05fc9e9017d27ae4f580be93cf27c405f49e393de02fa4f0c9e7017d27664f680be810b278c04249d593c20212033c9d900cd274e4e98066936f2754033400d936e00324dac9b5001926ce4d9800c936326c40064fdf8fee3f7a23ac8bf08e93f9e4408fe69f8b1e3c8014f038ff23c0a774c0191dd136fe01c8dbe9afb00ec6be4fc38ffa3f0a7b4c0191f8926a601489a89c9b12347264e578f2e395a38ec0450e3929d61ff8a749dfb0f9c8084ee58ff63da26edc0451bb5043e01c810e86b7027c1ad435d813e0d720f6c09d03d907be04e81ee81bf009c06f4359813e0d62116c029045908be014822e822300e4088410d80720432130c03b04c1097e01d825e84c700ec1314519807a146228ec03d0a39146e01e851a89cf00ac2734ddf8056377a272c02b09c913a601584e88c230284308404d804a0132025c0250095184e0508612809f009402740dd804e0372748c31320a137860228e908c5300cc77240a9815218a229cc0450a7114ce02285328a6f011429b4535808a14d2280c0330a01015e01f80568c5702a431546238152188a313c0a90c4d1896054862481e300bc07840f3805e03ca07ac02f01e90dc6053837080a700fc0294055807e01520fdc2fb1bc1029605281fa9b9701146e541278082049a094c041025104b6020812c84ff010c13f4279808609e2097c041025d13f601984fc81ef00bc07b42498062092213ec04304f90a06021828084f7010c13d45038066140a27fc03309fd14160198504848f00c412342438062090a122c0310489090601882409b9b02948234dc9805e414a6d8c5c120092df60198efc93531e3c3cc879b001a08bc4d48b6b14552dc6028815c96a718542b84b298a621fca58ec53d122104ae0958d0a95cf0ee4551cf5512e1276e2ce86d28db316744768862825724dc4d18d01025611f468789a11a12266468689db103e2fcc619847908f6))) (q (q (ReplayFast.packedGroup 6 0xb644e8896ea45708746cb52298c7202d4336522787ce44d23d2cda513ae26dc51a8a571af22cfc5098e8f118a05c41ad888f000e08a43d2826384c60a62912c37522660e6c4db80af2447284c0b852219a16487e4a18d46a43b001c005863ea4372e0c5838a1d1af217740f68784a43306fc3c0521783da406290ac9371a65484e1ba8b7516de298c5628a8108261044107884f05b2018411281712423034c1cf520786ea10cc9078e5517062e045318e3b150646248998f8508261bf49038a0d139d483e1ba843313aa4024509920f1f0a256c37e86ff139e380689983011c02297a907c37516ea2dbc5318a81240e104a906c0db073d482e34c9142a4131ce439d8c9324071ad4901520786ea46241cd920581a605c2901c6f51f0a2dd45318adb06ea10cc5808c0f189e35e450791fb02e2480606d91ff873e192c8fec21d23a947ee31980d30c9547e65958a989c931d1c72451f78bce19a28fac7471d6a3a3a5cbcbdd172e307c1ba91a1201235e453b83d901b23c2c1cf91d5044624dc64551f3911a222c6cb51f197ea30d48f551ef88c61cd489a8d1ca3db1bd47c28b7916162dbc7058b7514c62b6c235846d06ea10cc7fd9189226637fc1cd821d01a6303c62791eba3c6468639c91a0a3c740248f18d78a3d342f43bf51e7995622e465651e5903239b28f1c9cf09ae26b28f0c5290d09477e29487f2a3bb1e543c989aca3b71cd48c651d99a7222e469b51d7a2d63c2c8eac6310c6626b28e9c1c703d61de40b8863322b5044605a81108efb299c50489c114ca2ad46dc80d9009213848d58ee10efa154a8e8d0091af2277c4d889cf22d6135a8e7c21705dd43ce23690f2a39b297c72f8e0b1ce225cc68f87290d3219fc8e5811d1995472e5368b81077625cc718c0f91c61472673890e31701471e3168d2095bf2b7c79e51c595362c643dc51c3823a46fa8e0d1bd04ea1a143b09186a37f1a5c2948680a37b09d42989186a37722e46ac51b99372277c55689fd021a034c28d84e10c9946de6a08df919dd46d604d809f054146ce1658416a363193454d87910f2a1e3c3d3826311ae0d5c14c51af877633228d6c1610dad46ae27088070c9224b46f351a989722baa8d3c65122ae138c4e751a5a01235e44e7916b09c6194226bc63109ae19228d1c375181e313c8d18a5f1b262a041dd90f1016a104a8d1c37523120e6c0698c0f189e43c48d18a6ca1e30eec84b90f1021d468e54184131ca610428d0c5dd0efd467e069864ca33b13843df519b9a8a22e46a1519987fa0fa462f51978c1a1e0a8cad10121d61e028c9c91312220d5485e51918c621e74562518f85c621928c6c62d0cd9462e3168ac4a3130dd421880db0735461e00c8015008546161cd81910825460e5078a4705b2105c8c0c0af02e145fe0248552a2fb220c3068910a2f707b43c1517984521efa729c3331ca545de2fa8db0a2df45bc20951758f321e6c6bd517391b61faa8b8c8b91b0d45be5438b88a1c708a4871516d8dc218bc1ba8e1b1e1608741128ad71c262a5c54d8b050d861b043bf816702da130c2d48d96a2d71bdc3798da4a2670dd48995169873a459e49686470f75459645f8d86a2c712e42735161843a089478b4a07956a281a8afc50716d145761ce8e190ca11016370862f06ea0f5c06c8f0b15ae2b8454b8a690d8610141cd515b87ae386e06c8e1b1e15456626187910f2a26b40068a1d158607b43c185a90bae16228abc6310c6626aa8aac6f3226d454e7ab8c72a2a304740ac514f8c7a26c28a6c4b30a393e96437860f1f49452e30788b9122145266228c051b4d451e29e877ea28b1a348a1c11d0cfd45063ce913f8c762baa89ec1ed0f0d44ee129824f1af544e6300877ea26f18243bf5135823a0f1a899c42f044a0e62898d02d153944be31e863b02d635ea896cd570c1e33ca895cabb139d43fe3168b83170e2b6c75990ff158944a656c8648a24f22fc7358f56a24b37ec4b751238dc2192a890ce9108d20f4412a8f552191447e408882919e1447623483baa2371e5c464911995d6445e5c0896ea22b3d34663511390221faa888c4f50999443e2f68622a21b11b42358da6a21703e41e3510982da365a883c9ad13f60432882c9f713a5440e30785509bef00f4235896f0bce37dc28d5101814202743c24c3b9876006400a801715fd43fe585866921ea1dfa87ec4e7001a2a9287ac4bf0bb2192c32480d30a7a16c487a50fb86ea2baa87cca97166e3bfc42950d3a1a605ba87bc78f0f2a439a87ac4e7153a40b44d5879b0a3543ce2358ffca1e327f44ef50ef9d2243b65758b80a1cb1e543c9878f007a192479e84e101a64392875c1ed21d326dc51050e7807a177c872c51b001a2ab2871c3751c26397c575839d1ff61e4c3ca80db01a610bc4d589cf21c31bcc86fc4e30c9143764d88abea1b7328c3958ca0a1b3286c0f650d78c5e1b843bf87810bba275451081ed031e065c361864b21ab2b6c57950d3941e35e2868cd7913ea0372867cabd0b11433631a866ca197432c8668d230e7e344a866c72f0e6a3442865cd3f1a421cac69850c986f60ee2863cd3b0dca34b2862c76b0eda0062861c5ef0bf215da860c2ed205d42fe5e38d3b181e313c6af8c750f021dfc0f581e9217b18343038da6a177040c33850b99a7e1b9469850b7868e) (ReplayFast.packedGroup 6 0x2c1c4b680d907ae0dd420091eb14062c9c145428f86ea0be421782251b5a456c36b91d502c246ca145cc0f178e03641eb8da5217a4a7c07c81250282012467b828b1db63bac48c9193051e16e48ae4eeb98a22f243fa87ff1aa21fac79c87f1069617dc8c3428b8a0e3bac29489191aa20a2c3ef529f8d0a3bac8be929d927a351a8f5c3751c26397c8fd9133073a08748f5529799264a5c6858c4f12de22d44b9846b08da118c1d58d65179231446078c7507ce266c6af8f41118a35648048a1b253a2b6c75991fb21e644d48c68d1ca53b0dd45428b070f0207b40c68431031e363c94dc41725330b1c43252979a164a4c4b8928f989e4a3a94ad14318e94a3e39a872906ea4a545318fd71aca31d468e811d0cfe1a1434b850719ee4a3c21880db23120e7c14982910aa2266c3078d5ea51f4a5439a8d1d18ea1ca408e867f0d2e33dc3428507181e2f1c6b28adb23f63f5c39c873b0d6a0dd49478b0513362a0c6af88c71dd6183c6bc8549141e13740b88da5085e104a94ac8b50e6a1ca41ba8a85252a10c420884131aca31d468e82c702c2047436b86dd0d0a25a438984cb0be621942d1529598ea2c1c947c7351a3a1ce439d8729023a19fc34b8d65181e33dc4cd8d5f118e183c804928ea5271cd463a8d1d2523118c913513da17a44f2947ca1b22794a3621a895b06021042945c8d316354a26236846b1af14a1e301850d0aa14a162ee85e70aa14a0e4468b6ca5030dec88e527f92e611ac236895d12b21dfc8d084350b6a369a93ece7112e63284394920aa4f716fc3115279a4161a6464c837b239549de61280150032005c58b5275a34240249228a1b0b6a44f2939c1330f01413637a904ca4e311ac23683751a1634b48638c0f189e18bc3978f8516ea2dbc5bc8ac5152e382c58586c10d8625bc2f1884d0986059c4dc89d5158628842c481ed0b521e0a937d10123421e0486cd009032e4362936d251019649ae39791a10efe35e46d289ad0b5218ec36052698dca1cbc7c28ebb12e5499e37a8f8516de382c76e897297a71624561806717a600328f6d1ed1a1549960e180b502e1152e301850d0a95498e3c787fb0f7549860e292249c030dd42198f8512b616ec700925d032a067c209839b14c62a1292fc37508663e144ad85bb14c249740cd819f212239940a2525d8e0226dc57c4a61844a44cc1838a610541496e00b8b0ea4b301fc16c52578d6a33245e38c0f189e31d44e989b713ee284c92792571a39493e6289145246f44d43b2876108fe40328c2c01716a9292e664923718e9288e1ba84332309001635a83750866493c5ba8b6f14c62a047058dff1ff644cc1cd8413082239c44b88973043a02bc199873b02e2284450989f71496037c16c884f158a288c0028c4f1ca5493e35a837508663e144ad86f91c02313c92c8bc7249d49664b98b8317022e1c5028a6315062c2c6ff8ffb0736104c2088da5139e26dc10e80af244a2b2452289f900fe02040e181bb01be0b64438878502860124309524f981e493a92bd22901be05c41cf81c3043a19c433684bd1361461684e8b7516de298c5409184a4ab30c45d586b506ea10cc92a897317062e045318f531c762a0c1dd8f850826070c37c9224a4ab2fc46188bab0d6a0dd439a924f1ca633f471d8c6524a71a648e55251a13a3a0c8484e538e721cec1ba8433249e2dd45b78a631502382c1cd8413082225c40658e52a49f1ce439d837508663e144ad86f91c0236944eb8d79167e493c4b88b831702298c54192250825493e1ba843311a20ccc4638411111e2a145318bb29c030dd47005105a20a037a926cb7916161e0289bc6f9226d486e4fd921b1af23acc2f3924b8ce219a405c810ca49335d44ad5247815a18e433652459b4a42946bc524391923542920cd0b07ae31d41e7913524423474114839f0192197c26783c70f7a03e4496866ca4730f3c1eb8d0b245e3acc5318469199231d491b846b08da118c1ba84331f0a42744ad86f920322c0c705923912dd48fe112839ea47b28746bc81ed2477180c3c2501987ae31d46278c0f178e0f3c89a8d1d244208a4446839f1b4a26dc50e8d7913f207b406f8639203148e6219895b1f0a1be484e8d0b245e3acc5318469199231d491b8c4f181e2f1c235846d08c60dd489a8d1d244208a4446839f1b4a26dc6bc89f90bce037c0568670a45f11a46648c75246e313c6078bc708d611b42198b751fa6486c7c2895b0df248bc6d252378e521cd48a28d1c8aff11ac236837508661ce44b689df1af226c46d291830afe21f43ce8850a14b1ce48d085dd0df243ac3c24e6790960b624ffc46b08d211b41ba87390e6a1de44ea8d791cce284c4ff8da50602105c0b88111214948c665c8c65241633f23d2c7a524622dd291ac4fb0f9d48ce08e815a8f4b313c3d2923194c62ecc910522d9a16037c63a80b3015a1a343368d1c8f4b3a343d251ad94ce28240a047a5981e1ad49168a65137e297c5c18a850866256c7c286f90dbe4274235846d1a1646b44b789d11ab21e94917c88d243d1e965c1896f116a2a14436846b08d211b435a8375136e284c43282c7082e05c43d280bd153546b6235846d06ea10cc39487391af2369418091ad082d48b65c18a851f0a1be484e846b08da0dd42198ffb2266489410e8da513ae105c6bc8a4d0e72)) (q (ReplayFast.packedGroup 6 0x342c93386f51f0a2dbc5408e0b082610444b887a512e500166278c0f178e34ec649843306ea001469690c70e5e49a47c2846d08d62dd45b78b7914c62a5c7058b0b1bda0e6c899821d24da49ba3d2c3332411001632087a5144619043d28004822334ec0888b83010e456c6498d651a16438c1e783d107ae332463a899b1d4e1cd476e91ef1e223474947916d1d7d3a9e6af8d0b1d4e31d41ba8d5f1aa222fc5c1808717023afc68e862d23822baa753cd0b181e2f1c5c38b0b17022b541ba8ea71a5a18bc3708aeb23a64a4a753c7d118ea1ad48b68d1d1a162e0c56d8ea70dee036c79e516d98a248dc94f4ea798ea342c6278c0f178e324c5c38b0b17022a0c5c18eb314c60dd468e862d0cd2463457584bf01f23a9c90b8a0f24ca45b42178225082e0e7c16589aea2db45ac8744ea78a76183c60686ab1d4e1e12871d15b0222342c6278c0f178e35946498b8716162e0456a8b8314c60dd48c490e31dba34b431786e122da2bac949c6c10d8605b40b591592539438e088915b06ea324c6b28d0b1706266c871929918ea1cd468e8729189e303c5e38087223a33247889293251e3afc94fc11d07ce31445e491350d0a3bf41e4847f2379447639c873b14c646248998f5315b60dd423483b9049a09446bc916b23f6478a871cc931a16266c6af8b83010e0dd488e8d51224222fc664929918ea3afc8718d1c9d7f0f9c6af8c931aa21ffc08e8ebf23831e3c94e4ebf9d7e1f6a871cc4f181e2f1c5c0862d21c64a7288ecc931a16266c6af8375253231d46858c931706298c8c49133189e31445e48bc7170e2c2c7598f5306ea447467b8f570c1e45ac3c28a1d03da06e423681bd077633241f3918d1a3a44d408e847f23820f2288ecc750fa22e0c53191892266313c6078bc71ea62e041ba853b223a347431690e317063acc5c0862d0cd243fc575916b097e485e50e8aa9242e146a94ccb8314c603641ce8229253944768df91c32239474e37391d2a52f35643c88d46a42f2e1c5858b831d66020490b50e98f021dfc0de81ed0c1a43a288ec0f9223a3322948c5f90ee1066e3078f5703361e12439c60b10e624428e9c1670d8545362a8914d22fd46e6024854ea367076c36d517ba17a45ea8d8c2770fe5469613883c4a347069c06180f0a2bb25cc235846d06ea10c4846926f07350446088915b927e3592881c91112320c1c1ac50d7809215448a68552a16700f401b910317d942361ba908c8223044469d4b49a372001c3d049ff902639b24f4c469228632fa44cd1351a2504460888edd192622646858973080a34b244ccd0b113224163708d2c913325cc235846d12de0dd46b28d2d181e313c4cd8d5f1e8223149448263957a18bc86b8b07160a2b6c5628ad50c921b0425c85ab0b11044608889ff192627a468583d712e611ac236896f1d221ad41ba86f701b235945e38c0f189e266c6af8f41118a22fc6ac8d7913be0214507916b146e2d24217822506ae44cc5328a5f14ce26fc54089c11132105c50b8171120a001c1314899981e2f1c45a82c7059621948ea88992362351a4f4c9e91a154236218908c9d2707b485e878493d325bc45a897308d611b474886b506ea1bdc6b28bc7181e313c6648c751336357c7a088c51ab235e44ea8a0f22d62884948842f044a07b468e862d1d260e7c069817121e619b45728a8315d6105c8ee82c713d13a4e4b788bf12e611b452f8a671d5a2a6c58586690f0a12fc3078df693ff324c8598d0b189e0f5c39c873b0e521b7c35a83751aca2f1c60786d702c227fc4b8899b1abe231c6bc916b085e3a4c89949ff981e2f1c37986f707ae1ddc39c896d251245ac4cd842f2266357c5328a5f14ce0d5c7d08a81141227fc48b50b3a166342a85fca4705b142ce35a8f11189e1cd439c873b1aca2f1c6078cc908d20f446c391a3085e45ac4cd8d79118e357a788c7350e521b7c63a8d1d023a1b5c33f8dc90d2e303408e83e702aa0a3e24f91348223100408890b319263c4468583d70e721cec1ba80d9027e35945e38c0f199211a41478d869e23342c62787350e721cec35a83751aca2f1c6078cc908d20f446c391a3086210bc4cd8d5f118e402485e8a1b03da3bae3c38b0715b63d4c8fd90f082231ad494b81111926342c1eb897308d611b44b7837501b204fc6b28bc7181e266c6af88c52512283c775842f044a44cc8ad8a5f0c66475454082cb082e01840b84eeb981e2f1c1eb80d9027e04c485f8b0715b6298c8eb821d0739044664981111a153b6e1ba84311e2104461eb87390e760dd406c813f022225c46b28bc7181e0a3e4cd8d5f118e0a3c56d8a6323f644cc8c4839d043a478a147c72907ae036409f8bc7179231446078a850e761ce46bc828f116a0dd445f88b91ab23b6c0c684311b1e4a642084edb9ab2303c1eb80d9027e35e45078b07150a2f1c35a8375217a1e1c145839d23a6299c20c89c1058e46944f4c8651132351a145ca47141e0dd4114821d05b247548eb841915ae05c454d80090f4104fe050809d01361e1c0a28a05160d044606c83d70e720dd46b28bc7181e4a244cd8d5f02222b6c5318f0b23fa0e72088c7390e7611ac60789df13fa03641eb873507560a2c21881eb231227a45338111141204fa145c7290e761ce42358bc71792314460792890e6a3474542828f16a2) (ReplayFast.packedGroup 6 0x37c9238cfc85233a4c5bc8b0b1d4e2dbc705896f06ea10cc5ba8a63217a2a047eb8adb1fc6480c3d290a500c6036c1cf829305220874114917b22c64684944516395b62a7c8ea8ac522c6193a8bdd2850c96475494450a586ea10cc53190bd08d611b48528f910f011e964b78375217a11ac2368d091e82231494489d5148e2a7c510917b1eae018c3d287831212241c49b8d03045240aa901c6fb240545767498b7916163a9c5b78e0b16ea298c5d9913322ba486e49b8c009d4f30c437a8ea6a2bb10cc1ba8a63073642f48ae896f08d611b493792038df21bd488688c51a113a4e235846d08663e1484e895b0df21bd45d58c3117e23424444910d136e2314510896f170e2c2c74951c98a1e1f7a8acc46b08da10cc1ba83d724a245645ba8b6f16f2298c5408a971c162c2c85e8ded073644cc4b7821d01b2032c6188bf11a123d044629289221a460c377926aa2b30dd41eb925108d610cc7c2895b0df21bd43728bab18622fc46848871111244344eb88c5149a25bc5c18b8114c62a0c3bccded24c21de27e5c8d30a1e3f2c74751218c6e19a2146c28d123144761ab8889122542f60138029073d3bae944910d23820d5c4448a651f42245a2bfc0cb043a15fa76eceb30ce53a9e050809d0f0537de4b9846d1d2237dc87986729d3b3e147b7877e979b028485e4b499d5a2aba3d2c06106ea065c0c7839f0ef3105c10e82d88517141c9254263800a098c4cc8c9484c7001487189351a1a2f2c6098375051634bc397862f0dc2098c5c18b81170e2d245628ad51616474c36086c302da05ac8ac87a484c71b8439789a11ac2314c6098262851726846b08bcb18a6304c1458b8315b628145318fd7010e2f3439487351a3e3a7467c860f10121de463b8edd19960f4488e477986ea0f5c06c8edb22fe3b841ce84dd0ef245847854e9d9342358434a867d0a0e14a46a98b690f492f365c38b0b170a3e845c08a8317063acc7a98bcb18a6304c1ba8b4918ee0ff47758bcd181a33e430788091eae455448c87850dee0d541ab81e51b4a48f423681bd231a347c34c815d023a486c6654bcd87fa3acc7a983750d5248dc5e68d532242332c49b8d491f621e3c2838aeb0c5a35bc68f4bcd86ea207449b92031a9208a44028e9d1ab623bc4768ea7179a347a753d1c3237e48b46654bcd98aa2f2c5e68c53182618b433491c90a0e0f443f88ccb04ea3a9a91bceb308c611a466591351a3e48be1e380f923193bae63b8bcb18a6304c1ba88b5118a231c45c88bf1ab6354c7759203181a33e43078f5722aa1e1437b81e51f2206f40dd918d0826106468f842f058e1a644eb886b02ba29342cf811705b207f45ae5203903a47ac3f58d1f23fb141c8e6c62d0cd13bae45f8d53118e231445a8c531826118c23684692012332c50d922f240633e25a4cb8314c60dd41eb80d9073a08a43d2c9371a910a2e35a89a11ac22f2c6298c1306ea1e9439d87390e6a0a2c63b8edd199611a41e88d87239a231c89991891af242f48b58f911dd50a2e39a8d1f0e721cec4d08d611796314c6098b4912e222d446388b9117e35e44dc8d53155a47ac67c860f101247f45588e5f15060a2a8fec04923f947ae40e8e6c969303641eb87351a3e1ce439d8729134235845e58c5318260dd4235896d25122d2467c860f101247aa5a4c9370d2a352433e82290a0e14a41ce8d5314c329945958b688f4b26846b08bcb18a6304c1ba89731d2225bc7a0846308da11ac66587a5116a231445f8d7913aa354c510922f19f2298463b91351a3e18b49018b0715b63acc562918d0cd243cc25f8b48a45f31545e6881d0fd61fb4291852704ea09dc5ae8405a30e047c1e3426386ea25cc4b78f4108da11ac20288c504c635e2916c0f924370f441dd5217955214627b6c11d0d323db2904c4bf0a35480e3078785033607b28fed17f0aa2134c28e428b81b20f5c1ba918922660a2c1ce51eba406202430780d907ae2c1c5a8891906ae45ac3c381eb23d6369455891fc94c32024307804907ae25bc462928914c2480e5318fd7238247f626e917e94c320243078b0716a23d5c8b5835714c2246a8f7c6951b0947b654b8b02a3830f5c76d91331b4946ce0f48da6a2db17b431350e39272001280cc9a11ac13b7639487351db93c461ba842f247d3b769058d1e9d7f46cc36947a587d204464cc8cca800b04446498d3b000a0f3c1eb83d119921e946858ebf1a5a49c49344ebf9a761bd47c28b7916162dbc7058a8116ea298c56d843306ea3afc4b989710826104472a873b0666480a75fcc75189e303c5e38d3b06ea11b423591ef24de46841cf864b23fa4a223d2cc93022200141e883d71a7610cc52587a5218e3e145ba8b6f16f2298c7058ebe8f4b324c088800507a234ec1eb8a4b0c820f3c21983750f4a2e0c5c08a631d6638ec5418f85213a1be476e928d24ae104a76ec111192600143d28b811c7634ec32092388f4b324c088800507a234ec1eb8a4b08661e947c28b7516f2298c75fcb0b12e611ac2368c0f06ea49bc1cf8229243d3a9e77e91868f4b0444649800507a233241eb8c75079e1b7c9278d1d1a761bec37c8a4b12e611ac236846312de19046278c0f178e10cc1ba9239245e486c5bc8fe314c63acc4fa8da51616089480c839f245a4902002cd3b192610cc1ba800523da)))) (q (q (q (ReplayFast.packedGroup 6 0x183c4048c2317c22e6c231846919320fa4889896f17062e045c28b871fae38ec7d08b0b242224444438881229a328490d913518b9486e3078809009245fc7ab855109661bec37a84e91542274a8a6c46b08da20240cd910d1b4a4a1c024923ca227399c6598469193211ac236846318f632948b19159195a1014307880918462f8445f88c513722ab48898ca1245a3174024921b229a2dd2916c3e92269486e908846b17c2308c23688c520122e6c9168fd72425444e462860f1012308c5f08b9b22262ddc5bc8fa11616066c89b910d11120d5c48d511388d611b45f08c23118a277c4fe9009117e32a445a8469173648449098fd71d6648b4925850722262fcc37c921aa45b484445f8ca9118a22d4307880918462f845cd804922fe15442839113194e2fcc26f921b8df64432909cb071fa644dc4e75211886a2e76444895a880b32742028973170238ec5ce51e99d662b6c8c681331e793d8673c88811ec237925cec939193e1bd449b8bf2880b308c5f08b9b08c611b4234846b19320fa4908840512de2e045c28b871c763e84585911d173a309637a8939193d2e764ae843723d110166128b9d116a22fc654881d0fda1fac13a82770a46149c2028042a4232014901c937194d47fe4b78b83170e47c656d8eb316163cf4939918ca3333dbc4ac517b90fe256a8b1ce67196226648ac4fa39f4625c28a6cfd7229945667338caea14b1e6c12787da9d8713242e084fe9d271cbc6514e6786ea00045e78c1718ae325c73384331ace45641eb89a11ac642946a58229100a22044ad8b7516ee3f8c51f8a631f423b948bc87b9073e35543c987951272343c27084e31d26036c0698cfb139226c440e804d13a644741ab88b51d860a6a8aecf6f0f05456664b8d67214a352c5f5913d9342358a871d24d1f0942fe5858782a14b24dc6b34e67800235a44cc8e669dd714442a44ea79396274a5a4cb490a91399e0008d66972f1dfc0e08786944718342dc891093d318bc324428b8a124482002c32b053d000600289a1000200144cc8d3d0866322461e8bb517fa0dd469c828b127234044f489731caa25c44638b9716ea2dbc5318a810826071c6bc8e530c5e42924f4c433170238ec5114899841e399a145c0050002266469c8d3d191211a465f83e921c634041458729113231ac7758b751d4e27a453190bf1a2527a634c89e8a17f2ff45da8c3d1a024a2421983750c5a42965628e9324293f6e06d84dd22193c16236846b20122b1c37e86ff221a447444483571012184448b4ea78e523a9a775c72908d232fc2198c3d176a2ff47c2895b0dfa1bfc444910d1d4f482c3a38d1291330f5c5f5921485170004680800508d232fc235846d08c6266469e8433191230f45da8bfd06ea15fc0018c6b172e2dd45b78e0b12de22d446288bf2512277c69a89fd11323acc6808003176a2ff43168ac5051634cc749c22924224772145c28b22252f661ba8433000611a437e86ff221a3c4406990f323192e5e2198a2392b6220490a477993ae293421983750ef115fe2198a5f14d2382c5bd896f1f0a256c46286fd0dfe22248864291910e2442131c46b08da4a248868873230500de6bc88b9217d0006002837504c6255c2198001183e2f748718c830dea3e145ba8b6f16f22b6c5318eb31502382c585803724d2104c20889731caa25c40e383330e5235e45078c8702c2320c36b86dd0b861c9c0c691fb02e100de1ba846d08d211ac63e89a1192200dc3948735190a482c62d80d9172e0e6a01bc96f1eae22d445f8c81191a47ac40e8c8523fa1faa000c263000a438c00089a124d210cc1ba803705221ca439d87390e6a288c37a8f8516ea2dbc71d8f531c1625c45ec8e53183630d42bf869907a2472a5ecc03900762f645fa83bf24162f92729c37516de2a04208833308262dd453190bd010a27546bc8a4d1426484c31991d502e208749064a23806e0a4439a872924d233fc91883d114464952148c43312e62e0471d8f8512b61bd47ed8d08806f49a42198375052225cc01b86f500060b2e7418f84806f0f5c01b837524a249a45d58bf11ca50a461eb803706ea49442198b831702298c71d8a83217a000c6f691331f0a256c20984111a12087437c887113ae4894526925880070f5c782400188d2268400087290e6a000c14892310afe0b2c5ec8be524162fd22bfcc1b184e482c61a42cb88d21ca439787350f4a0dd42198f8516ea298c85e8b6f15022b6c39c846b08da4a244ef8a0f0afe034c06d8171082e3a4c16591d513622b1425c86489d270dd47c2843308da036c39c846b13aa28845ba8a63217a2de4585913c8f4b331c639920b1a3515fe85e91fe85231bd4918400388660dd41eb803700062fc437a80d91f0a04fe741839a806f30c437a80d9027d000e1ba83d724a21cbc21980031f0a2dd45bb8b6f14c62cf454090bd1bda0e6c899857e80070dd41eb925112da1ce437c86f50eee2eac7758d08800311a48ac919922ba3a4c5b78e0b06ea10cc5ba8a63217a2de45858eb3147e2b6c7f1846b08d211b42318291007a000401c8003006e00ec5f88bd918162f9490d86f5045220141cf9167053644d406d867306ae47c2148ce9316f22c2c7538b6f1c1625bc5ba8eb314c611ac236829100c23c44937846908c61bd465c8d0918ca231494489f5226a) (ReplayFast.packedGroup 6 0x34b48a18d1d0e8e3f646fb862d1536083c14a88871112443421882930519083e3168c0f189e4a246968adb08d611b45e383750c021e343858707180e0be484685b1041e193c8c8879f135d4236944837524024432107ca0f06ea018c2d8864f01a6460c0b8820f082d0a564888295122d37de68587051bed3f666278c0f178e1dd436f8f051bef1e3430087a11a8e3044423c88112211e864a18d0a8ef310cc7c2895b242222042348cc9189e303c5e3872924424a4c3a3857fa28634722becd5f189e303c5e3843306ea10045f58c030afa297c5348a8116f63e144ad9211110e21c42bf8d2d0e861de22bfc6df08d233242358c4f181e2f245e3872924421bfc94989cf0e8e291468e8e5d0cfa1b4c36b812309960584020841703fa0b622bec469199210cc1ba87751bda0e6c10e80c90afa2dbc2bf873f1a3a250c68580031bed15fe5408375073603248998469199211ac2368c4f181e2f1c4a18d0b000646240698c7503f2454468e87470c5a4a2454d91830f3a26b22bed13308d233246278c0f178e1ca421983751f0a256c8468887136e443457c87430e8e1c0468e800325290436208884712e1015e86b843306ea101402b8d5f178e303c627857d12e62e0c5c08a631d6638ec5418f8512b648442088413110e21c40ca8da5139e27ec506928507ae0f4463a86930d3a3474685810d24ca46322becc4f181e2f1c2be83d718ea1a94349869d19ee3474685862d0afe2e0c5c08eb31c7619a42868f108aff15fc316846912de3d0445f88c50f423c440698b7521e641b22bec43306ea49f46f6839b043a15f434d86870d3a33dc68e8c751012012452e88c50c0a14344b78e0f0aa12976235846d189e303c94484d189a2277a2bec43306ea342c2be80031a3a1a4c63a44d1989e303c5e384330d361a7467b8c751012032c8e089b1110e182c268895b1fb245fa02bd0d708660dd42028d5f00ae25cc5c18b8114c63acc71d8a83217a3e144ad92110822104c36f886d110e220443882c702c206546278d471ab2273c4a1886510d228345228d0b0bee1bac69692650dae1d3c68e862d158a29743395285832a0dd421990bd080237b410e8c4f1806273c4a18a451a160b64375807f2449015e231846925320f3c1eb8bc718a2303c6278cc918ea0f1c0fc80f9023a34749428d0b0afe015c94dcb831d664632942cc7508d2332423183c7023a34746278c0f178e10cc1ba89431a8e3044114888112b62dd45b78fe314c6382c8bc9285073e133c69680c90e0a197a94cc46908660dd4200927d073603246018cc91286342c2be80031a3a37de63a81f922a1297625f820f14ba0b643e8832512010436759863502d605b4562810d041e19cc25f89aa80af18b41ba896f1e8222fc46287a10192034c0af90f300ae14ec7888b751d662b1433984bf1bed3c467c2921125251e86944843306ea3c441cf821d04524a4c7c28b7515b62b1432784b90f414a4e37f86fd22194a1631a896f1e8222fc46292850192056407c866d15ca38ec7c292110ef14a16944843306ea3c441cf821d04521de47c28b7516de2b1454b87a109861b023bcc6ef0de244322becc0f0ef218d4627857d170238ec7c28dff8dd6342a2bec96f118a37b410e913306ea10cc1cd8dff2512342c8c480d30dd644344d68f850afa2f665b78a970d811de6235913306ea37fc2198bd9170238ec5418f8512b6313c68586ff0dfa21c43bc4bd9981e313c4b788c51e8211ac2368ded043a44cc1ba8433073637fc944928515ca342c8c48bd923063e14947ca8716f54a161ba8433073638ec5418f85211a460a93ec43306ea297c5348a811c162dec4b9896f1e823e144ad9211116a23146ac886d110e2f1c6078c4f221a065494d527982da059c06f515187ce4542939c64d24e32704567526f8ab2131c27f4fa39af24a247d14a07901203641eb9189238207bc30584dd1dc2281c8bf526d900a3e624f2c9e50e9549ae26585f30a65499e7598c24a1af435c930c9a308093e661148f989c3338643265259943a07ba92bce891e814956064864ca4a336e454c524f8142027c48c524b88d622ae4638970915322a445551b5a36a08a46205241828228740de81ee80d707e4349806aa47f0a8414e832906b548f63cb8aeaa41b019c566443186ea10c4906523989c6220c8bc52378f2248c643787b6a45b1a4c8a1521b8bba17942a850d7a1ae10128b1c919085a0d4425751598d1e361286bc99d1ac910168ac89a10809309628888af8fb224b43344405a2b2458c7338cb318462f845cd8ca518f632b420287290e761ce439a8ca1184a3274404860f24363e8c80489b924062ab45ba8b7716de38ec7a98fd71f42382c4b888b5117222fc6558ca921ae317493e92790d32326433e867f06f614bc29880f90236045c1df9277162e0a2417488af12353e8e46383551f45486e30788090e6a328439c873b0e52308c5f08b9b08d211ac64c900924163174024920316ea3f5c2a88507129a19f2901d211229a273c37c888712b1453637d9113886e2572612c6950cfa19fc28385290a4a148465488bf184a25c45c1808716d2480a612c46308d232641f48125024649dc8d28b16880b458c7338cad22b232cc6528c7b080a183c8898973170e2c2c612877ea227399c6598c7b194a458c8ac8cad080a)) (q (ReplayFast.packedGroup 6 0x8b2958c7930f2a26aa3bec2290efa0e7270cc4e11bce0e744968e18a55f22fc81a5233805e00b491952a7a54e0082956c7930f2a365a5f3cbe707354aae5ba895aa35b46b41ce52a9903a2efa953cb1d16254a962888f6a9e8718b406c8f431e993e6e3168f9aa2db00cc016806f0aea45b42bc52a395b21e02950c4e104522c7a94fc98316b94a7640e8532a53326345e85199a3323d5a94ac98d08094a4e4408020a50b138c26d8d96a4fb2a6c5b7525f8c5a36ce7a68db31e1549462fa86daa44b00bc01681f1023205527c9c22b1f25483e44e889b00ed481e3378ae90fb93a6e74d855088bf145428b8d7a88bb117422f8076a40b05f436d5201898e14e28e0c425062a10aa23ac3730fee1e3c7728255163237a46c987db077a0ee40e48474a35f073c3c65183865e081c16b516f9cb62d3a7ccc79124a23e628a8cfe314c61ee44978398a267123421150f38b56139286bd2510f6d42f661f8017002a2d6a846c6d70dba06d42e180769fbf1e541bb8ac49b2b088c6ca4fdb9cf225c47d5c24b1f553e8e21c8f7b911a256a7b0c79506ee2baa58ec8810f1e1fdc45f8f6112e225bc0e68f7b163a1f647e28fdf164e021c01585b71cb638ec5a88de512b6493c48881a10612273c2ee877720122ff44d18c0e963b22fc7b089711ef6118c4b787f70f1e220401e8b1d0bca3e8c5a88b4f1fc6021c71d8de50f6e380c73c895912b612cc12585b703420c247ec908d155214643318fdaa11b16dc12581ff08c62a7c4d684e50c663f6e5628c4f07660e346138c2307c70f8c1e24fd9807a3f627d1c8bf1ec225bc2f28b1d007a25c47bd81cd0fee1e3c440924f122240244dc8ac7155a3e8c3db8db916ee25642d987770c213e8e2f284b30b62146439a86109ec322fc3fb878f11022e0c5c08b851fc6021c71d8fa11bca1edc7018e791ec225644ad924f12260c242db83290342368a58ec8bf0fee1e3c4408fa312de2e0c5c28fe31f422c743db4fa38a22141c45f87f70e523e8c9278c3516a23f8c7e18c31189e1a2c33e4fa3917e1fdc4408fdb12223e8c3078bb513462f1a7edc03d117e1fdc3c7888116a22d3c5a68fe31c76382c6f287b71c0625644ad89710612137c0d08f7b1fb336947324fa3807a22fc3fb878f11022444489860b0a7a1edc58c8db91c162ddc4b8895912b63dec73281a1060a36927bdc8bf0fee220419a832b1cf23dec4894f959b262a6c1dd83b90f3203ec07f8d7c9e231dac47a89809e0b075c0934e658bca394e0e68d789c430eec19a83bc8a1318dc284866e9c0309bc1f682c09bef20b46d0c0510ae9301e3cb8da09807005c00c8040971307e40af4a5d8e863a3a528c9af0529281e46d87ec935f269420247798142026c2a98c2c8aff1cfc68a457d8c5e1b0a268c0c101e10a56202800305290b3e10082fd05b10a564d18c92852723142868f94851b0e7c902841684c708141174003880a268c001420f92722fc2086ca851706043202bc799158900de49c90268007435c219840500ae357c5e38c0f189e00dc107800304c60f5c63a86a50d261a7467b8d1d1a161d243a3828d16de394c710428d8c5a10cc1ba8f8512b6484437f86fd110221c44db89d31b4a284c6bc924b17062e047598ac51506104420982cf02e24994004866f0a222942001c20f189e303c5e3843306ea1cfc3bc8d1d16ea1a4c3438a6318ea000c6854263841e313c6078bc708660dd41318b7516de298c5408e0b051a37b41cd841324963954685821d038e13446bc4263841e313c6078bc708660dd43ba8f851c021bfc37e828d14be000c14a8c750e921a4c68e420f989e303c5e3877512da098c10783d718ea1a94349869d19ee347468588090e8e3c445ba8b7715b63e8488e8f051e8e3f6c79e426388d611b46278c0f178e1dd43a1873f2512402468e8a1b0d1e1a4c3438cf718ea342c5038e831e21083e4b68c4f181e2f1c2198375041e2dd45bb8b6f14c63e845408ded073644cc10e82931a16000c8c48c750d4a1a4c67b8d1d10121d1c13142938d0e29743a38d1c841f11b46278c0f178e10cc1ba87751f0a256c9088887041e3c4437f8747136e3474510868f0d2607bc67b8c7501b2000c7328ee0841f313c5e387751a161a6c34e8cf718ea2024024925e806f1ca4107803707ae0f4463a8cc905261cfc2bf42939abe0f4466483d718ea313c607872908660dd469691431a3a1d243a3829316de2a04705841312e205847298e251a150a4e1eb8c7503f2313c6078bc708660dd47c2895b24221b7c44388810f1a180491086ff136e36945098d791f46492c1498b831702298c541839f240a104a01bc20f1abe313c6078bc708660dd42008c030afa1d0c3a2877916ea2dbc5318a811c1637b48998411249625c410e80368ef31d143a1843306ea3e1490886b90dde1bc42098da5150e35e45c4924a8afb357c6278c0f178e15f45b7828d0f4115f66af8c4f181e2f1c21983750eea3e144ad8e01110e1bfc1468a5f0736000c0648c7503f20a540e387490396104c68e8a8522a23d4c8d7429588660dd4903922522de492a146c43306ea2a047058413249639540e3920e841f357c3948469199215f41eb8c750ef22dd48a18a631a3a1cfc6af83d718ea1de45b78a8116ee3e845ba81f908d233244b68c4f181e2f1c394843306ea) (ReplayFast.packedGroup 6 0x2eb437a8fed125a3f9a018c0130022003c0184e45919225c25e2c4d50f261eea5e0c24b05812e9639f866c9733142c2a742a1860e0a825cac0f91d2d025e39f897280df18d4395866c805f004c008800f005e4baa018c02d0c862c4c01080331776004c008800f133226345ae8b1d17a100be0188b7516de3acc7058bc9172a01bc017809680df01bc94c4097879e24ec0118483012d2e56008800f00260f3c0188b75179224ec58b802316de382c043803317762c541eb8b99005a190c4c68b1300422e945e84031879e00cc5dd8023002600440078bc912762c5c0188b2717024b5c5e88b95162a0f5c5cc802d0c862c4c0108ba5917e3f6a5cad2d717a200c45c08ae517920f3c01180130022003c0378463005e2edc7388b630d3248ca04bc02308ee2e945db8011001e004c58b8bc11ccd01be1e78023078e03e408e8bb123b62f12018cbc900624a62036c6f51e8d00c60188011001e004c5e4893b162e00cc5dd802300da11dc23f8481174a061c04b899916ba10cc7c28f1b0dbe1bd43758b35176e391457f40318022003c0098bc912762c5c0198bbb00622c3c1eb8229172a4bbc0178bb71c26396c0198bbb00de1bd48d58ba88063008c5e483cf00662eec0098011001e40940188b13244a008458e92eea44b0f3c95a4fc391be218a018c0331776004c0078011005a2c4c72d8831106a00845d48fc325dd00b6011802d0062380640f8e009783008c912806d002600440078463090611dc23f8bd1030e025c4b98e7112e21cbc5b18aff023a39041e48bc104de2324589532f8da64cb62fe8862a65723c43b38980a65307bc993c1bf038225ca992c92113014c8e1f3811d1ced4c862468980a63f0244094531d869209ea98dc3e703f212ba98cc24b07994c5e0e68ea4a62b1b7c4ac531383e61e32988c8b712254c3e1bf863315d54c363c385db0c254c2e081918ca6131bac4ae53078c5e1bac32553058c1e2462981c0d313cd4c0637a8f84a56f0bac21552a98cf615c293ac5e50fb1494e1a18864a45728dc13051f385d6123c21551a785e210a283dc22524553d2e3a3850d0cd13b9e45c89709c33136c4d84bbf92e639544f24ba1935a39925c8c72b1e99008e0098011001e2f2401192ee971b18bc786873f1e951df606c877c8047004400780131792008c49c8b609413004c008800f105e2074953402380462eec019c9371791008e008800f00262f2449d8b1725ae2f445d0837317222e34011803316322c845918db91cb6382c4e08b0b14d22ddc5048b0f07a208a41ce839901b6036421c8b9500de2ea4270802f176e1bd484a8f4712b249d45b1846f24a528260098011001e0fec321802111022c744ac8bbf0dea3b9c5db802f172900ce008800f00262f2449d8b1725ae2f445d08033172a0ff40378ba909c228245cc86430042220440187b7125a3fb437a8bc5976e00be353802e941313841b98b91171a008c1e88229100e379c6f591790f2a1e4c06d80d323e501be0098011001e1aa401789a1004245b458e92a880672e84008800f002601bc5e4893b162e0dcc96b8bd107a603640198bbf1dce2c3c6f58b33103a2824436888110ee2f1459a88db260221926f5c229100e3862504c37307a60364114839d14be364c9788a6316ea299c5048e0b17222e340118deb1f462f9c4ac825108761bd437e89b71b4a28846bc81ef20f63952773c0d907a60dcc5c88b8d005a004c0088023001e00c41fd881f05824ad4125802111022f9c21d84391bd60e741118ee712b22dd456d91a70c953b9e37a89a3176d37ae0098011001e297c5318d9316ea0ef44ac80f902061bd43758b63176e2bfc3488e5c80672c745e2803317320fec321c831256900ce58e8bc50f1e03641e98373006600b40098011001e08a412a87fb1dca37ac6f3839d111a222c2838b3314ca297c5338a63105e2cac6c98a9b161615d43ed83b90c8618b477388d3256d4c0617588db04f21fb297fc2790fe54bf64679008a5f717cc3f952f988e20eec0e58972a5ef222c8bc85b712b14bd6057816ea5e7060c36b4b9d88722e72978c47101fe0eea544c72f12e61b0c2318161084910fe21f89b7151101be03780130022003c5aa406f801e0044009806f25df26645ae4b898f1e4002017c3fd005d01be5c4806ea5db1bf44ac4b898026004400789a316a900be017802d17114ba63538b8880df4b5c5e88ba51742004c008800f25d22c5c0078013002211a45db926915fe10cc4ab806f1f0a1bd4975d2eb16c101be234837b00da004c008806f001e2dbc7058a811d22104c39481610dae1c9c975c93916a94ba60098011001e24ec5aa52e78bc64b9625a8586a4331cdc90c52e3821619b2970c9b7151210f296fc1830dba218421552dd931a2d527ccc8051f314b6e23e92d9888e108a96bc98d17914b562208422a5a71ca44c0509388da424a968c7350f014b3e2d885b31e8d4b360d0819d1e794b2e34b867e85271d1c14952c984da4b1e1b1834ea58b1cac7ab52c384d611fc1e552c190be109a95fc22b07314ade5c88b8d004625b419c8fd3256e1e0295ec2eb10c91eae71d87ab12b1190e4968b91171a008c37e86ff0c861edc3dd888d043e3c5a95dc8db23c91eae7098aeb0f56192295cc39d0f6a194295bc1bf1b4d4ad6016803106de0b12959d1571456))) (q (q (ReplayFast.packedGroup 6 0x5c5ef53f3999624d46645187992609bc6a84e638132398a628c017230d310e6868d6923b6347a04cc09918a2310a9f8c7330cd14fbe1ee84830789432623490c8a7db2c2c9f453eba29a44329f4c72f0dca1dfa9f3ce131e8d410e30787fd116e410c9524c51926e31429f2c48d07894f8e39a86711bf639c29f0c6970af147c65ba91f116f1452e404914a9fd31bd47f453df88662f9a9eec0d907a60e6a9edc7391d1d3e1e219895a8ccf199c7a64c59849638aa04cc0991f0e31629bdc78f26f54f6637a93d78c5a3fb29eac3d1045245e47068ffaa7a7085412153d19bea15c2289c9b10a261f629e7c2ed10c94f367098e5b1eb94b4e13383c4a1b3006c07a508787ee1a8407790549f534b4c3c04f7b906a15e27aed0870c913cae1b983bc9cb3138437a8ff098ab120c8114c4981fe050a623c261146629541ac4c3f8f2a07fc3dc4c3789063bba619caeb15c930be46a8c2192e20cd49e44bd5886a3dea04cc09918a1029e1de8e590539028e39289748133026449c8c3281333ea461f8bd501323cac623899918aa312437a895916ea2dbc5bc8fe315b6382c58580a3185e3d7461b87351ce23cc479e87812342486419c91e921b1028e05380a309c2192449687bd0f6e086c3fa880718420fec1624f2b9e56266462a4f2b963a3caa9e5cf7712e13e9e39a862d0dea3e9a91dc73924754f263c787daa78f09d4626c249043131264408c4d102e31229e2c21304854f0e44289cea7830b141618213048d4efe265853497ef13d45fb53bd8a2240da9ddc01b030d4ee64b993b7839219b29dac6ff12b94ece37e84dd0c914ec63608959275f15ec9d6c86d10c54eae0648154a753231c53753a782021d2433653a59112256c1828912a3ef17a48fb4e499d5a382c72453a391aa25c29d0ce81260d4e7e37589e8a73b176c2f48910a737086c6f253998b3e1b4a9cbc04f028935b640a8d6ca72b07a43c05393879a0ab41e35391830a10a29c7c8770f714e364458958a41b48343094ac99592184a7f8c8811fe14e2e37a8feb90e23faa9c4c6eb12b14e1e04387d8a70b18b47da53838e6a26f29c0c6f51f1d3c264018f08a6ff061436d537da0261bd45a78e3b1f1d45be30784e1122245bc3db537b8dea4de62708ff0a6ef396c57253758c6a43b404b5373940209e29b8c46f118e25d29b7ce0b1c8d0e164d98384a6db3df4334536b82be0574060812ea6d31f7c19a8970a6cf1eec497839ca6cb15dc9008578a6c7226c27988630bf613329b0c47726c2069c6c45361928a01c423b83dd07520f142118425042e069412182a3095d4cf640a933ca6bf116c6c7535d90de2142333c9310ccd4c761e4931d078d4d6e00e80f2a6b30bb443453578892112c03b4da990b60c7c6d4902ea6ab23cc4c048ab865622aa9a9c95912ba221c21b89ce915f37a475688aea6a311140be81b6a69f2b4c5c34f0990de3c229a6c5d1036a01da8a7c63b229d4d2e0d28188a6932b54360857d12e6178c0e280af03220ce44ea89df1af2284c4d891dd02de0e0457550d38d921b040e2819521a54d1e40d934584da1fb29a1c88b1e412a36219843908e62a344e75341a26e1dfc3c086030332369a99fc5230fe130a66148017002a00645af533d903622ca99dc02b00521efa99cc7ed0fd6148c13a8044a66f019c5a0888ea4a311a46c383b91d8f22d47634c1da4a21b5a58acc1d002e006400a8b1497130dcc5c453358c1a1bcc94c5333916e32aa890c4b32241423647587ea801f003c846445d801e1172601c00f180522a600788a8a41f003c90751bd801e46f28c3c00f230d42c600790b0a183003c860408d801e023260cc00f183142be00790ae80d3003c034408b801e022a020c00f0081023e007808e8087003c0215099801e4262022c00f00892f7e0078bde914f003c453471b801e1c6a817c00f205d428e00790a288b3003c22c4dad801e36b203bc00f00ed36ae0078daa9b1f003c6c7533186e62a6a98cca9d09cd4bbe0da81ab084d11d61e88474a5d7173c27f52dd8e7e25ba96bc6a102ad4b360d48186a57b0c4c17752b5801e4ad27e3c3f11f8d394e2ed8e52a56b22d445f8bdf16254a9e1038260a5331cd43bf4d9589c6136c6ca4ba1866a2e828b6c66f0bca19b25b6cde516da45b2929c22722db087c6cb4fdb8c5a19341148e1d09b60e741d0892f06f24b343dc89b1061a274a74bc3e508ee409270ec22306ee0e725e8c3e507952f2606c8ba8859704941e3402d859637b2011c8ef2579004e0eb812880231cfc7a0400f805a008c0098011001e0fa45aa4ba9900e138470e8ba8977714445dbc6350e5619a25d8c7650cfd2eb629a868497334c643ed4a0980922e62321c125079900ce21d80d5074100be3a38e8e805b004c008800f005a4b745e8402d9d2e004c008800f005e2d540198bbb00260044007802d0c864a9a018cb1d004100be74b8033177600c40178023002600440078b0f1fb600844408bc91276282449c8b17175a2fac5868e7701f2268c5db916d0dea1a544ac8bb124672dd4912ceb323b5399e733827a9fb726845e44e97802600440078b5d13322d52733c34b24a537ae2578929134d2e9631a8ba4975308a46f5892f1bcd00c65d48bc91342003c008801313322d740198bbb12762c5c0188b0f045200844d18bb71272) (ReplayFast.packedGroup 6 0x21dc6598939193e511465286f512b22dbc7058b791ed632b4a258ca911922e6c79886951941512e8f2943f21552e6e49d8cb3076624d46588937194e21dc49c8c9f288a329437a895916de382c5bb8b3d16ea021c048945d119239146e88f3128b6118c2bd8ca10e5e19f433f8ca30a421b4c36e81ab018a1c9ca19804500ea512a1d9c93b126a32c449b8ca710ee32cc49c8c9f288a329437a895916de382c5bb8b3d16ea021c192945d1ed632b43c88c2317362f8445a88e710a63cc46548ca11f263914a2d8c9d039a1ce434a8d7913be19f451b85071e6a395c3fd820704be47541d99434a8c31a4433e543b89c250eaa2ec93b19663dac656946128ce232465488170fda1faca2e946901224d1c7798343133e17e449d87730ee214bc2028b171d16326aa34c93b28ce232465494611ed632b440b87eb0bf2517c49a8cb1126e329c43b8939193e268c93b8ca512b22dd45bc8adb287e47943b28c9d1b6a328aa33d45f0e5224ec49a8cb1126e516c653546584ee1fb2a30d45f0e5224ec49a8cb1126e329c45a945aa88b24ec7b59444a8bf24ec49a8cb11272515c64f545b9eea3fca7b5c8411276240ca2d94650bfa3dac39188ff28c202441a5945f0fe2327429489a30ee53daea2d94650bfa1ca445a893b126a32c46118b9b1272327c49b8ca717c225fc4c58ca50dea3dac7f988f716ee2dbc93b8b3d152e1db43b481db1bae328465182c70c5a3bfc2158c9aa8cb268ca2d8903126e24ec6538791126a32c44208939193e329437a8e591fe632745b78e0b131a32cc3918f3323de32823bdc6f51fe62ddc59e8dd71ba22dbc54b8fa116ea3f8c5bc88770f223fc443c87b91222244c26d820105fa181c1938bcd1af2291c55e91d5135a07ec2c3816d01a2474c21b877b13d93dae49d8935196224dc653945b116a24e464f86f51fe62ddc59e8dd10af63e845ba80871fc61e4472c8c9d1082240c456887719523dac3fb8e4f0a0e4f247f889111226086c12584cf0c020d441428c7b106a0af44a9856ea8b7516ca31c93b126a32c449b8ca7287b32a458e943ca8b724eca31945b1965518e49d8935196224dc65388771272327ca3087eb0a0e517c64e91eb1942268c7d38ca4a8bf24dc49d8ca70f2224d4658893928be327aa30c9371276329c3c88935196224e464f881d193a517e72c9454a8bb07843f687eb0bf2398aa2dc9371276329c3c88935196224e464f898b129632943f586f51cb23fcc64e8b7923d650faa2cc93b126a32c449c8c9f0dbe1bac3698ca2a8af1bd4a2ac9a319494cce49d93331952252c3f5533399561f444649333131232caa25c2e7126e24ec65389811966514c10c944904960994654944b1e45514e10992c70491514618e8422a89f1d244b981c90ce5513628888c91f8936a604c859f0b2e05f40c280771b520232a25c7fb18f53c067058a9712e625bc36083390bc63c02a24c2730431511e4a587eca88b267c65650078f22401aa1dc7f91f893c0e3168f02a11b1ca449d8935127224dc3ba87350e5632cc651941b127224ec64f893519621bd43168937194e2624656943b1102252c4a6856f193a13847c98feb19524234655544399360dec64c543f927624e464f8ca10c5a2b4428386690e6a50fc6598989195951062e185a2a87f24ec49c8c9f0a0e24d46588937194e22047d3943d931a32caa1dc93b126a32c46568939193e1bd43ba8937194e22043009421194629ac7b78fad8e561dfa7b5c9371276329c654878f0fee3dac3ec8fad195550e637a8881286f18b4a1ad27d12b150ce36e86d30356061aa18c0710e4d50be66f888119b150b60628186a85733c47cfc80309c23e7aa14c099002a300a7f7c78f1fdd4cce65693331951509e8268d010dd6348aa12c11701ea057a2b0c55b0ac2174aa11c63104463662a10d41d0dba1b4c0d5941f8b921c9aa0ec5eb0b7e189aa0dcb7d0dba1b4c0d594198b9a1c9aa0bd1f91ed5505613583c4a8270264175902e969318b43fb851109c2183c5a48f06a8231daca07c5250cf9503604c8017003200545ae540b8a7250262ba85770b8e140aa03c1dd1b9550162678574a8070144162540180a20b0a9ffc34b18a14ff6092867e98a30264628537b81321db48628017002a30a4021804107994de68268958a4a30dec92850f5925a43d2872c62d21c911d6440847494a30e1c52850118ff24de2001c28300053e4e3fc937a8efb0f5c3be429592d60a52000c38700013d0e1b98f429b6f210480848fb87a636da43dc87b1f2523e604c81a700ed1c8e47c809511f51c7e38f80730e4543a688090e8951b10ec5464a51850629429bcc78f26f145be401916e800725ac0014e59900639623bec8070ef9494e01492529b2b00a46ca445f807a117a14ac387052945860149160800325ac000513b807644ea9b1c58d26c53d0e1e98f429f2302747c85149977a45229aec79126b948e64029238a1cf12ec87350f7898643da856c5fd21593cd63cb8f34a5071fec94152a58ffa4a92784c7911e114d1e47393469ca702847294e65807a39929fdc8eb0fe54b0e1f292c2a1e712d48794899860222628e7c343239d4efe2f993bea57b085495e4f05818a3c129fcc5750bda15e2589c099002e005400c8b12a7ef3fb465b4eb99d724fd2009c0c500254fd604c80150032)) (q (ReplayFast.packedGroup 6 0x17fc2e384cca9df23c44c054ed87be50520d6c073035a53ae312878ca9d338ec53554e78fda09dc75c54e591ea23dca1454e3a18a1a12a3bc75528ed39ae7358782887f497c7ad8f430dea1bdc379822b087d538619e8370a5fb234497e54df87ce39daa6ec6eb0d8d536e49489250645114e22a845300ed536636b86d302fa165c03b54d7889e4282894c6e109c244a47d654d5a4da38367068bb2a9a7106420a8381070610dc21a8d96937b23244de8f22a9a3266468f440797062e0459c8ac5080e214aa67c2e9002d533613a82671079532e222844300ed53264098eb8a98f11442278076a98b16046d354c38f223c6c43b8f8aa98311dc1e254bf883e52029afc8df11c20052482c9051a75026604c935ea69b02649a6400f8132003a22ec09908b9300e04c8c0291530264454520f8132483a8dec099237942c604c90b0a183026486050af813242ba00bc099002d005604c80148033026400c50c581324312453c099114d1c7604c871c8e37026438d502f813240ba851c09921453ba604c8ee888b3026422c4dad813236b26edc0991bb5014e04c805280ab026402a4dcb8132372a03bc09900ed36ae04c8daa9b1f02646c754bd861a4b82a5dd4b91a9224d46a354b9927a24dc6b254b7876632bca5ac9451a8d52ce31886331af952c604c8423084a0b940be8076a95f149c3f754ad8132314400a8019002e01143f754ab81321c443868076a71f1e449c754a9863a091aa53c3eb2269461604c80192309403604c87670ed24032a52c8772021528e33d812ca6af02649ab54a186420c7c1d4549f8dea3fcaa4ec099103a15cc2b786a900a5526e04c8d8f10c9526633e86850d2e049a92dc0990032496aa03c09907921fc4a0387eca92f17dca4ac6dd1c121b4ca49c1ab28d952462478423068e2602853c1e1214d523e1a58278a91b007400d850300ea091a38cc0990e2e1c6403b548b92ea522639293c8814722fc0518e78a90f1c3436d548590d2218c1a382eea907026400b801500322c32a40c34505dd51fe5958b85117e3cc2a3ec5f309961682a3dc70b0dad51e600f859b05e151de04c859700ee51d638581770dad279e40f87ec82cb36944d680d102ca279a6fcc8211bf151ce09183cca8e308d485b546f91ee2602a36c1d7285951ae3c88f1b10ee3fcc46887b92686068418489b71b4a2be46bc873b0e8a1c02a31c4631ce13b3e08e8ecea8bf20cca00545783c2076436b4eb78c5a3ada86ec2d521b9515630584df0a9150fe1d98caea5eb1b1c36081c725e950f6090808aa6db0774063520d8dea1cd4044862d17062e045c38adb1d6638ec5858f471e7a19a44ac895d2532138c0ce8517111a48325f0c3ff20a90ece49d83b317c149ee2f5927aa11b2e046c343b3927624d46588937194e50f449d908d19420ecca1f8d8528be4db464e543f927624d4658908d194224e464f86910d2a329464e86f526db24dc49d8ca7100624e464f84e1126a51a4658508d927624d46588939193e515c49d936d126a32c449b8ca7110225645bc94550cc250fc846545988d20dec1df536d927624d46588937194e220449c8c9f28b2518ca2f895916ea3acca358ca10c5a4f5c64e881d26d951aea2c893b126e329c49c8c9f126a32c4a31945f23d63274270880328d33fc4a33c92d1fd95176089808aa8b324ec49b8ca7126a32c445a8881131a32cc49d8935196224e464f945728890ece49d8935196224dc653872928be0ecc45a89a1195a2204a228979196551167ba8958a6672c746564e9383be07841e343b392760ecc49a8cb1126e329c4408be1934232b21d9c93b28aa24ec49a8cb1131a32cc394945f12b22dbc705897308c63a4c65083b3195624e464f877517c218bc65187610eca49dca098c9b1d22101464c90d184d63bba5f0c93b126a32c4a2f895916de382c5bc8b0b16ea2b6c7498be119413dae05d816e97c324ec4c68cb30e5224d4658896f12e60ce4a2f8c231272327c49b8ca717c21dfc8d087810c9216c499384e12012327456391eb0c262c746544e93927624d4658898d1966517c3948c231272327c5f0862d134632944ac8b7516de2de456d8eb31c1639245858f3d23b63cc47388781248e07240998339032e434263dd1e90f010ece49d8f6b195a26241d94953858e214a1d9c93b126a32c449b8ca710ee210449c8c9f19660ecc6509445194a1bd439a945b1f4e22d42839332876724ec7b58cad28ce51744a986950cfe24ec1d9867d0a4a49dc0eb8cb31b0a32a44648935196224e464f8937194e1bd4a2d8c7b1d25254ea2e893b196624d46588937194e21dc3c88939193e32742708953195223243fc87b7163236e459b8b771ba215eca2c895892a724ec7b58cad12a6519e4cf8ca498f71b7436b857b0dbe37446e78ff292a724ec7b58cad102e24dc6538939193e327427083b328ba24d465888770f22210437a895916ea2ddc7f18adb167a1edc3de8f470ca21924403821b194203243178c7b1d92328c93b8b9b12a6075c36e86d70af6170c6e885a3116a132c9994953813219fc34289530d3214bc02a8045289709a41604b9b8242060406343b392763dac6568935196224dc65388770f2224e464f9445194a1bd44ac8b751fc60ecc64e84e11f261edc6548807268e31ea1d9c3b3127624d46588937194e) (q (ReplayFast.packedGroup 6 0x1b4c0f095c188f2005aadfc7292b773d44adc95bb12e62e0c7f187b7181256f66ad886f1ac156ee6458d411a86330472287251fa156e664b8d691aaa35746b18ccd2052095458c8de9180d56863e295a0ab6f101467055ab869a0d144324e9f95063a7aad0c01f0a062df420dc0730835567e58c8e0b12e6359aa85c97d0da9106e20d8c7f83c2076436a441b8036567a179c4cf0836568463f95ab09f60bcc2ce88632a161b4a179c093012a125c00d84630fea30740c38071127e0bcc4a389392b3a4f1e41093c6ab6b268cad6d5ad2b6710146728cd919b62c7466f55b1834e061aad5c7c52b5556be3fa8823105610146678ce519a6336c66e8cd719be1444a3f8f34ab5b101467155ab8126106c00f801b09fe01cc0c38c1c98ff568420d80930036118c26787f50ece36343698c1d0b1e17cc2fb8161030e069c0d2893f2b5615a42b584fb0cfa251c49c943f18fe3d444c884831072403c24d90552ae2396c5418d6518123a7c3db8cd8a5af0dd474f4c7f80361fd440c88211e7604bc96b95711cb638ec6b28c091f0e31fc8bc8cd8ab57007c3e284feab431f14ad055a98f2e1f6aad3cd090c5a346aad2ccd30c5a3342ad1c7b712b255d6aba8d02ab43106c0498b7d0036007c28180732b3f061c36d558196fa1b6a20dc7c52b0224e4ac0841b0bea11f46b3872908c625cc5c18fe3127e1fd42679359200f35646a390071ac9106e20d958108fa007c3fa86d30b1e167427f8819127e118c267959d9ace566e6ac8d471aa235947228e891b6d5666acc8970a487490c6ac55999a8623246a055818836007cac0882f10461402ac0c7c50836007c26787f50a062df42808075103220ccac055978f76351aac0d35908c61b6c369841f0e521d9cacb8219049225046b395811ac9565e231824b1ace3544acb89bd1a85565ea4588c91ab156064b98b831fc635646db8d468837106c49c9580ab2b35a468f87351a7955e6abc8d14ab2734d439a8d16ab23315c60b8c971a96355465984751999563e6b18d1b0e6a34e2ac0c41b126e5602ac6c5111a31562e6a7851119e9560620d801f0a062df42808075103a20d4ac055899ac235a468f8d5b1a9234f443787b72b0f3a247994f519ea2350c3cb8d40ab031b6c20f958112760922ac0c095043211dc13f557daafa348220dc7c508354e2e9c58d5eaafb34fc0368d0ea7173564685938b1a7555ce9ac87230bfd106e00f8c1d2b02163c36885eb09fe15a420d91bb893e1e3220dc47d2ae6307420f841b2b0217cc368801f0b1e13fc0be80770ad219f42ce893f099e46ec41c823106460aac10c51bb9042251c8dd8d64aaf7347439a8d3aa37730246af84630fea46ec6048d5f08c61fd4abe943f2052347439a957b191208a4699558586d20c8aac0d573183a106c49f817d083e11f423184cf26b21b4c3b087512b0213dc03b8d6508c61ca43fa8c092b0a302439484630fea46ee8dd821b2afa1efc6a351bb86460d44abe902912e62e147d091bb122556166b18d571a8a1e444b995839d121edaac0c7f5106e20fc1348219043635946af957d181240a468e87bf1a8633bc699957f91724122abecb191c1635647738d66aae7007c267850316fa140403985690ad655caabdd0290f7e55e639a8d32aae74d6400d84630da61d843a88d0b2ae6250407a943f093e126c23b815f2aef31d4ab88e1314823472ab9cd650fea55caabac6f51a6555ce6858d5f1a761bd4ab9892d0c5a3fc468a55739fd63562ab8ca6d199231d447d8d1ca2eb1f14281445188a201da2d9c5b324b93e567ca8a9b08de45d2018c031162155be2e88862aadb01dc2cb90aeaad707740eb842aaad3075c062812eaacf01cc03a8460aacb11942338d78aac708fcab0c3f10751557e12988cd0fb5543600b950ca82f1e5ca0b555d86de206c16154239bce47ec32894230c91199e5728a6d0ccd556e60e8db10db555667a386490c5e3442aabc4eb0ae655562df84ccaaa708cca25555187062a6aa8dc2692a35553e3f587f3102a09e2aa6c1210d09552e11d83a8aa9319f433f8531023650a2aa3c8150fd944260b39108aa8b0d2413c554396fa15caa9fc76d2a7d55067ea8dfd0eda1daca14553f8ed63142a94c1db0856429c18a82f0a9eb53d43b5897d12f24deca90c277079a547c33d90b4a9eb53d400d95092a42124c24a94f6aa4354244c087e928e553d6a7a89812a42407ca918684a9eb124c24a897b29ea53dc9fa808f2a520f0c3f9553d88663e1c9478412aa77058473955398dc23c2aa9bc11d2a6b0f9c1e5553388664202a98c689281d54be02a82baaa5b09ac1e6552b86c60aeaa94c0190a56538aa57c8f5295d549e1378df8aa4b167c43155238a5e0112a90c12529c9547e32183cd28e65394a8a80408c871254321471d8a621c74244848b27e954769ff87f0aa3720543f85519824a12041e655058a62120423f9504aa2f2c2c3c255158a5e1fcaa89c4770849544613783e51036543ea039022aa1b005400c8b46aa1717f40f0834d002d54260918684aa0f120473183dd08fe50a41e45505802e53daa81c8ef11da50a2a80ca2f13a553fe3b6812529fb1fa434254fb8b3e52124a9c953084553e61ef9024a9ef14bc2988015008953d613a801711ea2ca25b1c019002a005c5b154f384ee46f434254f18b1a) (ReplayFast.packedGroup 6 0x57c44ac561f9a1a18b468f478b8f1617fab0ecf85195a3e3c6554c1995b63062b0dcd0b19c2356468e8d51195e18b47a3879706ea49c2b0ccb6f1c1625c46b356179ab2359469d8cf71aa2357ca9990312025584e6688d0f052a327a856c97b0bfd2d1e2fe801889332d1c17984990d96584c0f086590c52007c856801889330bcc32c8498ac2b351c6a8878f2b3155c671d9571195d57563c78ff0968f0bcc32c8b4692ff56f44bf55c3812607646d886dcab33351c6b28ff11abd2d1e1798965168d3b0659089c11833342c7a38d1c968f0bcc2e685050c5256845be86df08c6133c3fa8b472b32078460c80192bb21d443b0882f103a5624ade8b5c98331ca436f84630fea577c4178835103a570c7a88c191ac257547608d52abbf0d241a684630fea1fccace559985e612665be8629003a126436e4c19ab7a118c5aecf5112b22dd45b78fe31c16573c3db9598968f007424c897d0db925fe72d8e3b12b2575224cc1ab03b2061a179c7c512fe24fcb0b897f28ae3064aef96152c1a1264179961909da2c440478b4716ba586c417881d00422c74589561b811e4612b0ccec30db6107c434561792fa577aac8d5911ac5577ea2b8c1909320bcc9cc8dbb29b21b4c1728ec32bbe2194046808f2bc64612aefc47d183125fe60c849905e62df463f937f0da6577c431897f0bfa0064280808f16aa578e417881d1201577e1a68d73011930663e28c1893b7276c00a4c19ac2a0bcc24c94572c2e577c60c90ad0029577e24b86d30b3a577a60cd61505e61264af194572c2e58642b484ed2bd2023c60c89a32309586676186db030e01c4a425617ac2a0bcc24c95e328ae363400a893923095856ad58498aba3351c6b38d652ba23542af1cb7d18fe584caf190ad0da5578e5be95e2ac270d3443144998f8a1262b08d5812c1f1c9472251bb9b7646ec369560d802a17d49bf553399c235646b28d5f2a6632bab05cd5b1996354c7e88c94ac13257437a8d0721023422b03cd5d1ad2343c67d8d631aaa4df469f560586ea54f2b01c6850cfa1a6478255f39a163564af98d64ac0323fc9fa51e7a3ce32ca27ec5c1099213f2affcce11ab2357c657837510e254f2afecce11ace0a5465755fb9a7234d469b8cbf2b023222afccce1195e0dd420955f799c635a414a8cb0abeb334c14a8ca0abe733dc69d8d5126fa357aaf8ccdd10e2337aaf7cd5d10e2358aaf6d5a519a63d346304be3880a339224cc2f308c61fd45f184992ab6061449f91bb0da611f44a595eca37736c4264808e89332f8c49f8be3093246eaaf6c4cf0e52401a8ddd1bb0e52118c26789392bd9452e6778d43191634cc8a58d44abdb1fd480351bbabda46ec2b495eea3771b4c6d885eb2375579634395e4abdb118c26787f52bda24e4ace55edabda2074af7cec30da557b667086d31d8620844a38404a89b351c6ac8d6519ee34746a88877289957ae2888fc4abd31d8400c80152131579e4a395b6abcb19fcaedc67d2852048c2958044ab9b1564abb55c999be4f7c6565577898e14caa85c0c5025140166ad88c91aa512664be8be32ab60764ad882f308c6133c3fa86d31b62170426480950be613fc04782f70ad215ac0bd867d00ee251c49c943f1322120c24e849b093e1264191815f04360914ab888211cb638ec7a895c92ba92f8e4a58be316fa4014369897d1282542c63f82f308c6133c68584770936267424f943f0db606146e495cd00321d84ab4957702b215a435555cd8a0230642b49098ab77426460c52ff903e4bfa802c2f317c6542c4a5900516fa31fc23186d32bb2567e00a9184a00b2df463f84cf0fea12346c58c2900320054a068501166a2c4443b9005163237a48c2882f103a20d4010925b1626560612a8c06aa1711e45f15007ab3e401a5f1cb7d18fe133cadd95e517c65604ae6899d0da61ca44cd89411332118c3fa95b71042576a5f1cb7d18fe362c5f1950aabcb2df463f8463099e1fd4af295812b9a2f8c36987610ea25764417881d106a562449d95b2abcb2df46c595e38db62f8e00c801517c6140aac4cd491ab61e44ac455e19a96343c6ae8cfb1ad2358c69f87911cb1577e731942909360f22aecc7290ea2359c4b98b811c76342c6a38d591aca527c69d55bbab422df404a80910db61b4cae685690ad656ec4be847f133a5762aedcf512463359c4b98b831fc6351c6ac92311abd56ee0488b7d0db65734369872908c6133c3fa95db12fa11fcaef881d106a56eaaefc463099e1fd4ace8349069a56843f955b1818656c2aeeca8712654e2e6858d651a3a18b49c555db812257342b58569012a56844be847f134a576624d849f0ee61a04aebc0c51e0a56c40af55d59a92356c9188d60aba730244ad55d1963a357aae7d0291ad157362808505003a2f8aae5c5670b8e1412ad0c559098e140220dc23706450bce20d82f328ae570220dc2f328ae005c1a28e6308361f2410c441bab56568449c841aab8711fcadc441bab42106cae18463099e1fd449f959c88370d3420d85592169106e1798db1003e106c27f55bd981256f46a455c998121efc4ad8cd90866329aae1d5ab05e636c44be86d2ab430bcc00f95a12b861f24ae295c9002e060c0f086d51b62165c17684fd10ca204c4128900ab930d24ae3c2e7043157162478491002d570ead082f316fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0c234808719922e646a8456b895624fc2b584ab0a0220844a095b68ad7261c25545678dea34d2255c56b215a12ac3aa963f0dae15a42b391ae895754b4255856b2d022c5cae853c790c60d1c4344b17895615acb4096850e9e1d44ae6952d278e521cb448015002e520ca868295128e2c5ab44c8ef10ca5a1e1a187f2ad0b54b4255856b2d0242b4b1f86d30dae15a42b3859d0b2e1e340d28077234e0b7c43288ef2ba15a0e66c8d8719815a0685687531b1a58fc36986d70ad2159c2cb878d039e06948d3967facde01da2b5d52d0ad6269ab3ed65f117e331c7488cdeacbf336c7488cc280630054a068b13002e00c4a86565385be59f404655d985de21929eac6290a062df403980752ca515aeb2f952d09564f54a4388370ace15642b5856905e658ccb1887692bb259fc32e8947201a59bc3b488f32caa218c432808d048e1b448e7833b018e0aec77783f9025959fe2818b7d00e61b6c43188f3234d59f61328218acf75954046565faa5a597c4d3567987f2056ab3bc0911202463ab3ac0911201597ea0d86592cbd59ce0f89054ace3337c7c28cacacdf23ccb36c2df10c959ae0c0808aacbf12ac9ea94872a5a20dc2ac85672c66506c27b82f30fea1b4c36b8981116a23cc430965f02ee060403b808b06d208c41918219085a092c6a38d651aa2357c9e4888120d62c9ab32c8811f0d597e4ed9184a90f208436c93c71d8613fcb1f8863290e01cc47781db234d542ea859066a7ab12aca96883f107215649e393d52a16251cafe550b8db21da44bc93fb10ca0d0c9fa53d5895654b441c93c705e6251c83395fca78f1b64314850316fa01d44348ebf299e5212255d52d05e6133c3fa95d90956542c9ea965f0eaa1d443a78db10db65994410964718074f1c601565faa16269ab2dcd751f0d4f56aec84cf0fea58fc369882116fa251c9ea550babb2133c3fa965f2cd2251c3b38763201a573480393d59a8e3594a998b5d16e94f1e13583c5079a0faca85500791ee09b43f944abaa5a20fc2ac856910720bcc26787f527aa401c4a3955b09561ca40ed95b70ea258e4b0082772b3a1fcca3680c5068e01c49e38040895720fc2b385590ad220e436995b71b62596c3c68093012a1fcc0fb84ab28da061c1e3801b04f1401e267850316fa252403986d30db63afca3687290d02359c8038751234e567474450079a16359c6b28ce1246e401c37a84691c5e32fa9eac4cf2c6259744a384f72ab659a4ade900d11ee1fcc85a8343067a09dc046824502f601dc191842d19c2351c6498cc927aa32bab34c9812cb61b4ab2ec4cf16fa597436956678e9e19f2b32c8371d86133c3fa86d30e52408cb1c566399822c7466356618c5a435ab2fc4cf0c5214045be95a10ad21b4cb18965d8ea64e2ab2dc5f71b6158e67448d66aa5b24844c8952d10c6165c5be96392cb3251c4d7c9af19c1595e2198416acab533c43256538db640ec00d9484a31f05dc0c0918f00ed592636996490db55946761883b11b6218a8c7d18f0115593e68f8d531e0e33e2a21d00f288559361e383c5008209c4a14564b88d232e2a96c99b2a5959260ed95b0ac871b4caf3c93f16f954b64d2952c9d1333846a38d591aca332443b8e911d12400a7b2ce0b1ec9567613b83cc980700546018c51079954b6b21899105e61fd4a9685690ab22064419959d099e591aaced5e70c52140c5be86db00e640eca3681db00361a043b9809504f60f2c1ee95b6aa5b133c3fa8ec309fe14046b38073290e51b40ed95e7103651343b091a72a5a5672b23d59d1acd591667184691995590e4c8963f10662694b2155cf9a9635746b495cf1aea3fcab21d5e7283539763438e5cac83060400a563f9d8613fcb1ec5cd0da556766708cc908d25672b17c229196158763878628a34f00540c350ad8e0a18a25aecfe3168f36dc6ac42f38f8a0bca24cc499117e22e46a644999a9e23246ab42f385e6196424c962f168e570c26384c9003e42b417985cd0dbe133c3fa85052b9620bc41a881d08fa1c8c8d38071126a1c9cb0e846309122d72b0ec0192b7f1d442ff4b5dab7256f47a88b5d12fe2c9cb0551a788c636b403b817d036a1b748d395beabb3173432c8502a15b1f14856433f868a0cfc19151a78912469a856c4992c5e2d1c17986df099e1fd4aec90ad0e1e56625a3c4c910d256ac6b9841f0dba07845a350ad85e6173428285692b965764b1784c70992126436f84cf0fea570cb0e90ad0e4648dc23c80190ec217fa856c48f00321d9c856561d8fea587491bcec11a8e356491b8d5eac3b587433e55999a8e35643c89598abb3576432c82f2ac770b9443455d993360bcc2e6850510321264b1784c9098e572cb1d8463099e1fd4aec86dd083e3674ace55df8bfe0062aecc4992c5e132426395cb2c76133c0f095d92b5635cc46f8018abb3078423195d92bbe0062b1dc48f092200643b388e90bfd58e6413883309fd570e0f095c2abd3005caf456379f024a92b17c2f30cb258bab1acd1f1962332c47d8c76ac671d9c47889dcac631d8c33e562f85e658b63e28628ac5756ac172962990ca21a42ce8900ac23359c6ac8c931aa2357cb088cc889331f1424c56278d96218c2fe8900ac4b33847c28caeac47339c6808f571a1158863858076ac3b07843b08e6300320d343f955f1ac3a) (ReplayFast.packedGroup 6 0xb94175807703622d545ae960ca0535b0c36884249b631b6c20e886896bb077c06342e18956029ca6c82e505e6108c05384ab08865362053d0291336029a0abc265069d029e255815722ee3afc81480a71b6246ec3e282f3099e1fd4170883316ba108c17380170ec251346b34b5d8f8a029c26787f5085a5b62170c7c52a1612ac0ab91770db605f475f80a723763d4417984cf0fea20ecb70842314022dcc17095c700ee1d843a884f72d9a351cb178b5d16ea356469d949f1a155b868bb86db02fa110c03b84f71291055e25591bb05e6055a814c0a70f8a20dc41c8db1095646eca8582f30fea055c39491770db63afc0be90292dc224fc2118a011a162d94ae387611ace3bbc6648d51195e356468e83732dcf18b488d56e189560bcc05387c5237636c40ab91770db605f441b87f51d7e111c81456df84ce0f1415a8218a0531ca42678d652052574c216842305c20b9c03b801709ee1d843a8938aa0532dd45b78fe31c1640a496dc49912dd36c62558db1030646ec3e280a705e61fd40ab8767002e0b9c96d8db10306055c3b3801705ce108c21684cf2db335646b296d31a8d055eb6e8156a37712ac8dd9177094159a639487612ca35aac6b341578da61b5c2e0817d00ed029e25582f3014e1b64011815705da005c910c183085513fe40c881b2ca112869bf8b5482af029c3e284ab0046055c5aa818526fe58345be81df0cba031a0abcdbb16a9029e3e284ab2cd22064b1f8ec31d7e1fd4a85881b0a024dfc1798b5509fe01d412496d711ca1d842fc8ec31d7e4dfc3208c0d2dc63cec1258a010caa197409780a702b612840ab40a7999234746578c9319ee488463a837304520f440248103014d59a63e284ab05e65b64aad8183030a59a45aa96df10425b84b1f56e59e8222e453856e18e5209a449f8d671aca5b8c00b96d705ce0acc211834f085a22d4b7056e38bf217f43f956e19eea574ab6fd55b02fa20fc27b80772dbb0b84b6dc443084559a6b3487630ece57345aa801711ee15aab6cc7c50956542c17984cf0a0614045be95a100ea20849bf8ebf0da609245aa96d70ec21d442fe938b0fe6111c50056d7ab8e09cc00b56d585c20862b68c4991ee93e2e4388f8b21015b3e153834eac5f58bc64a56cb811a023c0459600ad93358445c8d68ad8f5ae468456b79672214ab45c2e100ed58b6176842aaa17251cb16950b0ad21f14280567f802e56fe13295c6aa1724eca85558b8dea341aa85c7c50a022504adf88192b16269c3e285012b7e20644a095a105e65adca85965cab171f14281807509560bccac5937f2cfe1104211968b011a0bc2b45c44108465b2c50082152d16571ab3fc4ab2b164dfcb6355bf8f8a12ac179958b26fe1fd4adf96c916aa59fcb6886d31d7e1d84b6756d39b6e35d478d56d19282133c9bf8b5526b23d444818d671a8e5b340148d51189e342c6b28d1d1ab234ec464920d1e6159fe17984ab2b164dfcb648b551b1659fcb67c01705ce4b52b66cd470f763b046858d650dea34eab64d5bf0f8a12ac4a095a12b164dfc267883916aa4d6411996cd27161b4c75f87612d915b36b18965cab7f2694adf56c7a6b22d52adfc4ab2b165b2c3e289412b42572c9bf88392d8e5afc9ac82330e4656fcb6456cb83061d5436a56c9ab8e099401856c78ea61b4ab62cf812101571eae38016ad87218c9e38900ab171f145be44ab895624d4ac54e51812a3942b5fc08d011e022c01856bd963a3362ac5c4ab1272562aac6c2770789562e3e296bd095614044178835103a562cad689a30955562e49d84aa9dd73f5c04395fb2b1a3cd47918eeb2b16346a775c0871fae3bacb5f82550a2232127bcd3c7265e3de2b60cd750f6d5afe679958119015af64c684aaad77159c6825487a90e347ab5ccd610dea34e22b3c5671aa512ae3e284aaad6f58c43f18b24ad6b34ec67b8d671a3a5a747388dfb1e0d5ace38289a6ad6358c459285fb0a695abe08c9428ad5b040c94056ab9aa2356467b8d0b1a3a4e16464879727095aa6628942907955a5e4388912a0a34144b4b8cdcad4f337c14a8cacad4b337414a8caaad47031402056a1956e2d5ab4fcce319ae1bd4668569983be5a62b4ed57b1acd5a6e0eb8684ad33075c36a51c7a38e343ab3ed67d12dd5a5e7a08cdead2b1d5436b8921231d4cbe2ce932ead270b7c1b0c36106455a46a678218ad1f01040218bd0a65b16749965677812659dc3b286d6aa5f0f9400a826b25860d8c08a952ead1b1674b45c7510da556366a68cf3225a56342a44db18dae1b6c3b38db0ad1310440e28170860f24641838910ad0b105c209833105b15a0666994871f0959fe3b482f32649590e00a817b2cfd3bae65b8cbf1976183c775561d855612ba775ccb71dd6330aaf6c37b2001579e6828cfd1e0e339a9ead3d519a154b68808c3ca90f344c37a8cfca7ab10cc64f5231aa0208b28d7c37b199115ae9fa90b517bd12ae255961d0ad6579c75f4b99abda32d22b5c56b095624fc5cc4c03818201025ccd61d16fa4f54369456b89565874a9682f3099e1fd4b2187290ad61d4c3a8874f1b621b6c49f8b9910723d446018d67246233242348ce0973314044108b17928257f22b5c4ab2c3a590c394952d05e6133c3fa856b127e140c5be80730db651b44c38f511ace48c424c896f19c2)) (q (ReplayFast.packedGroup 6 0x1c246b984ff116a5acc2828d65104257f47178d671abe351c4408cc919c2256423496188e13173493784c90dba06aca36801d030e38b40e786df099e1fd4384870509da566440d95b708a65a747064709899e1fd42828819246d117605386590f8a029c2e682f7035e1b7c26787f516fa141440c941b0e1601dcb1d9598889f19f43498f6885ef252c60c89872c161f145be80a70b9a140c0d78c190dba1c5400e85050ad249bc36f84cf0fea113c33e818701260bdcb61923685ef582c3e28b7d014e173428181af18321b7400e8715089e061c048926f0a0a15a433e8dad0dbe3054281801f099e1fd47a882f71d82586c22e94db0436565a227d60b0f8a2df405385cd0a0606bc60c86dd1b5a572c93782f3089e58ec0c1870910721c8c2ff801906be542a384d60b0f8a2df405385cd0a0606bc60c86dd030636b422795cb24de0bcc38449219aa2324c6a38f67195d1c26490870908453066b0587c5183206bc4d1941a9833582c3e280a7035e1b7c26787f5283630644c7961498331f14ae8960b0f8a06bc4d2941a968f1cd467e497f9b8609ea417cd010c1e339a411cc8304aa32e23c4c78f1d451c2616e95de87c70114020868286db0db4a65832286c3204440e8504835f06bc05386cd0b9a0bcc1b083e30e9e1d8c3b087650e12208c2b48559105220d440e868128521e2449a957e8f1320bc3c48dac905f1c9c0da842490471c2405385cd0f8a14123e4d4cb084d131e56c8f4687c70f8c4c681ae87c70f8c4cc81ae87c70d840d780a70e52173417987c5098e394438485030a0a1c9c00f8835103a01c473f962705e24bbc1f14709927206ba263c7c506c206bc05386cb0e52173436f84cf0fea42b438295b90a0a4f1c40e95cf1ea24b6c4bf8b8086c306bc05385cd104620bcac441af983237ac3b182f3014e1b340d78dad22ea57d43c48b470e121ca42e686df099e1fd41b0872920e50d8626387c909de44dc40a96e12bfa11741b051379a76357c67b8d671eae39a496d4deb814e582c5a38c190dbe133c3fa87c5246d370e1a19136968f266c0d74789889e370a0d7d60b1832133c3c481af27161d8c4d341af814e1734b0587890e4e06d40d78c190d9a0bcc2678b470ec61f142128dea968f029c2e6960b183245d439486df1322133c3fa8d652ca214146a38ec110322d1ab28c7f509de203cb2847898f12029ab05c659014d56be6578d6519c210ccb6c4c19a2ea029c36584cf1ae64cb49e388b52bea0064ad787690e521b7c6b3896f18322e0aad7d175014e1b2c9e3932d00321da4adc870f134e029c3658c14a2eb029c17984ab0b9a45d4ac5c6cd238252aaac4c9390a0955fe49d95ac9dd756f4ac58d6087c71fd426795af2b12007c775957f103a09ec1f195b2aaff24ecabf55f58ec21d9400c55af803e20ac408827b09de3bac1f195aeaaff56f45f184052bea5a94b538ccf2afe335aafdc5fd11fd56e63a887550031568e65f86f51971562e6ad8cf91a1a3524b748d3ca23f562c69b4eeb898e007c26787f525fe3bacb0388292b713bae26787f525b62e0c5c08b871fc6021c71d8b0b2c163bacade8f512b453bae3fa80872bf6133c2778eeb1a9e447c68285671ead59766848d1b198e3d0c6394c8f991e400c6554c8fa00645e464744f5a99613d403b564785ba01dab0ec07320761b6a053c94b014d09161f2961d1ddd029e05384c9048a1b4ab1cc36f07ca12ba122c0a70992091425087c5130e133c4cd87292c713a26685862d1a39091612280a709920bcc2508e892c8e132475f876700321d8c00f801d0db640ec03882f5034a4b34b4387c52cba13b441f568792f20ab2b23c9911d13029c26484a10f8a3a2439484cf2c731fd48394e89899e0bcc053824509923afc25086db003a4b3481d81a50f8a37ae39487f5134a37ac7068819106656dc1ee96469c1b37ac1e787f52c72206c6b38ce11aca35646a38c931d1221dc1ee90031c1a32bab1cc7f510760dbc25783e52c710ab61b184af055a0d3a122c245130e5a1ab75c86f2dd31e4445c916eadc30d0c1a387f2ad9f327c1148c82ad0f029c26487c509421ca426787f52d0e41ce6b38d591a8e357c4379072ad0f266c122c0a70992128475f84c7048a1d9c3b180190f8a5a1cb2e84ed106e5b36803883ead0f26441225137867a0c8a122c0a70992128412287f5099e1f1439495bd1ace41ce6ac8d471abe495c80144f585ba0d82122c0a70992128475f86db09ea0914220880f2d9a532a122c4f5103620644078929124205f4263801f05e61fd412284232d9e01d4b4382f0848b5b3400f82450e5212c426786b500ee0be419182c705ba00642ea8751178e313c6578d651ab2351c67b8c931a7621dc3c8917916322c847f18b371616484c42b913720e513d60be84cf0fea13d421687c52db113d61798d6708460b1c27a8f51099e1fd46b28d591aa2351c6db887711922c6459b8852ad9f251c28256cd89e22522b34c62d1e0d542e16e96cf064551361148c9289eb1fd43e484ef09ea13ccb34807700320b74a6d4db197061e5c0438ea289433afc99793c700310b861b18156814f252c25082f30956029c6d882e0a3774d64368962c9b6336c42e08db10da210ac172844500ed128605384ab05e6416405384ab05e612842e094b096bb36c4368962d0856) (ReplayFast.packedGroup 6 0x5a744ea808514fa296c81b886d264a1f1c1e29393299a50b4b47859d023e54ba81bc43306ea22fc4ad92af16ea0d645318eb3010e0c0c6f6839f206e04d41ec55cfab1232bcacb823919c23594a2887c32b9e2e0471d8f872c4a21b436f93251ef24cbc2cb96772b3e56acaefcbff2c99573eac4957f2b2e0eac6a894511abe22fc3e1897112de118c3948bff2b9e2f5cb6f968eab9f167c99293992b6f1b740d5920eab2f514411c87f50d6a55fc416894519ee35646a88d5f117e33846278c0f2a66585c5ba8b6f0eea021c70581af254a4b6c4b8924b0a1e11b44f255899aa251446af88bf047233843fa8cc908d2361c5c18b81010e38ec5418b1b128a06566708d651abe313c5e39533195e589490888411f0e4b5ca3d85bb10da0654163886510d2275c2ce8a4d12020c9416c557fa8a208e46708295128a32baab9c115008155b63cc87d8a9b74e742f28b51010e3cd2a16d6c31ef21b74049870b285909c673394db04e258a2a9bc6850ac619faa9ac17b0dad2bf64d98afc9f7f2a145c1841112e20b1c7df41c183960702a6dc2171ccd51ee2198375082100161298004838307040a15451928a5142a3bcabd25111f0e3e182f6a8a308e44138d67192632bc5288ce0a86310cc77c5385a996544a11cc7c1047140a62218317084530667d0901296bb52ac36b46cbac1a36ea1b6cc191b1508e649e8238848310ac1a78183002d08e6053836d048208e45ae932d0d963b06ad581e12b3d08e69ac82ed262a165c2ce8865047201dc480817d2b5658b25aed3251d822d52365d32d2d86167c365859716ba40a2760c185104a36ec36e962b2b56165c2ce80771d820052992c59f099a218c2fd96c2a62b4d6417682190b3a21941a58900848309046b352ef9d7a25c2120c945048145ee283900b810e06ba732c52109990906120882d06da12648058e6508c625c45c08e3b167235446af8d651ab21e5c4388f8f1b022142805c72925b62e0c5c280871f42354467b8d5f1aca356495290131a3a1d3c69d4e65848220b41b68e65201608d48bd8dbb16aa48de36b86d302fa164c03b517ba95642b4af9500b9286117441295f302fa060c85680770da6164c2c7967f16a939966a88d590f2e0db46af8d6510e21264b6e91c1030a060c5aa96db058e0b74429959f167a16645bb93150da5360636f857b0da520960c28dbb2382109436e94ab215a06d42e1872684831fd41b682410e524b6c5c08b391c76360424c8d511abe35946ac8797210221c4216895284831fd41b68d81048213d60c1845da3822092120c45d0fea0db427a824103fa2dcc24c8401084610b46278d511926357c6b28d59210221c43cb8b7516de40d47c580871c160d5c1aa82d7035e4b6c4b88a471cc913d65b9831d1b02108a22ec36d107a029c3fa89431aa2357c6b28d5910e2360422e900b104a05f403b84f52b8e092c5008c07085a5b128bace3b210113d668586150b1e1b4cab990ad0a0e149427a500b88862804b6a445d9a161174412818502fa2d5403b85930da6133485685070a4213d669d8fa71a39117603a8071238213d40c2845d2b3d360623184772c212096007842488bb3604047436d88ba39fc706882506da354467b959f0eaa1d9469d8d1d1aca1ca44a190a71a1610b437a862d12ba385c783436d88ba2094413894506d93b060ee917486db383473f959f1aa23b0468e900b1286342c3168e0d1cfe567c0c186dd0b2e0db400794772962118cb5a436d85ca0db2805c18316e621a48bd8597246e5362760ce0d1cfe567c0c186dd277e250c847900b1d8148de5b9917b00ee06d4214517b863a10a28bac1b3018d452e85694d8a26f56ac83750ad8e0e5882847ce0d1cfe2eb40c186dd277e19f4839c68502361aca73fd5ab1cfd3f0ea2882409ecf4efc3424ec19cfe2eb40c192df28f64704ab64e7f91c2504a5d6c01928522eb2706c59d1f85117622e8d669b2f11dca9a445d9b2e117439488250fea250cb554deb887245ea6cbc7f5104e209422e87290e9e25144a18d969b8710e44ae4d97978e303c6278d511a16324c67b8d651ab232bc69d86f5119226f44b7824f17062e045c38adb010e38ec58591fb035e3c7484e91550a1621fc6cb4db19b623cc2647c8d5201128268048a5506b511764a188250fea26945048d6708ba3542504c9451412359a596c21d06ee093c4f74a09934a209441387f50d6a2f1c6078c4f1aa2342c6498cf71aca35646578d3b0f2e232437a8c8f199211dc6e18b27165a2cac71d8b39156e2c2c5c2909d1e3a2574722896f234221f443f81cd151a019c1988ac3244e21649728c751412161a6e1cd591aa206bc7918507049619f4a9b86b2991f0f441b982551fa226f45938b2f0e721cec71d8fcf213a3c741dc887d10fe423a60cc599011d2c5e2cc80188e1301d4a18445d9a1633dc6ac8d1d2d3a4e121b0c1851b1106be6a88f351ab1029e05385cd05ee06bc32c836085e72dd45bb8fe31f42323c8a541af88ba261c17982f7035e11748339325014e1b7c3e287f5099e566227fc01903061b7222ec2f7014e117438785cd0f8a14144108819162e029c22e870f1b5a0bdc0d785cd0dbe133c3fa87c524de2df4282963b0ad2206433e92368957036c7c8445d85ee06bc05385cd0dbe0bcc3e2845d0956132436e81ab28da))) (q (q (ReplayFast.packedGroup 6 0x10544198cf7032a351c6a88c4f181e2f1c39487f5125232bc6108d3b124a51d48a54c2189c21e3c39c873b2daa1bd47c98c21111a2dd47f18adb284530863c78fa3271a273c80488d52a6a2c9c5c08c20aa6b138472d8e13284551d6490841506d6423e22193909253249420a88330e5224a4847969c8893225c2244c8f8e721cec8a693eb139e323c4b8539185ca4e447d58b548c43188403b94752a6a2d5250cc4e10f1e4e3411189cf22ae2aec54d83791356142c50c85e10b155a1e655843319b951ae71d8e5b0c821ca443b952f267623244678c45180a51ac6785659811e168ab08c9591f0e5a7aa3ad47526bd488e4988633256607fc10093c912da235420c841113aa064c91154fb9f46273a9afce0d26be005a9b6c01f29f54d7e47096549e8b167c2668f45215d4c5e03880750e0a38949cc9695262e061a9abc6d70da651b47b35317a6be59b44ed5283830e1b5a7d5c23105c60c8a73fc04b0aa52db62cf8b7e93bb167c60a4929814e188449489dc96b72d8437a8b5a952720949b680149243167c7068e7f09fd18863109610889311241b5892093bb4d5c8a5892185ca08ec1914415924a105241dc1bf0f0510564cd8c93032a351c3fa86b51aca10544d7883b2cb21ad44d787291aa23564464878f080254bc5938fd1124126be6a88d591192313c5e38a9312de1c940d7483b9a1606546a38d651ab221dc6498d510fea26bc670883b195e596c772483b8e522f1c6078c4f1aa2356441d8cc911920f74a978b2717023c8c7d58e44935f1ca45e38c0f189e35446498d591a1620ec464878f080254bc490cd591aa2313c6078b27170206bcaaf8e450bca4c5a41dc8770f1e3f445938e5b1c764c3c6db95cf1fe6136c37f8b6c882b10544d78195107610546498d47195e5b144ee96870c8235946a8878f189e2f1c29d87f5134a532c69d96ab17062e047f18e3b12424a0c84e92f700ce2a9427284b7158a0dcca58847719915496860952516a92776b4380a70e522694202969d19c22774a6596dd20b25bb2b62c415195e35940ca80a71a8e35443c78c93189e303c5e3883b0a76240c3fa8d0b2d8a269469d84050dea5b54afa8ce12dbe5b8456d8eb3010e585c28996ed1a3a18b490691db0cd247ec7ef89730392117ab76d6b316aa5ba60c288251c8210ac3b282eb00295b865838b7517064274747896f00ce369446a8acd1af2184cb6cd3270f055b160538729134a1014b4e8ce12d662774b6e882516aa144e9ac90590b2e532a20ac9471aca06540538d471aa21e3c6498c4f181e2f1c41d853b12061fd468589a51a761bd4b6a96d919c257d420a96e10a2634749068e711d1e25bc19c96ec8a2757d43c796d50dea313c6078bc70a76240cb5987650ec2567c470965516aa02acb748b8317022e1c0438e3b1616453403389d3159a5b1446990a50a255ba64b98e9108c633241ee8bfeadc334ecafa8c4f178e14ec48196e11a3a483474796eeadc334ecafa878f2daa14ec48189dd2dd25b844698e8f1706021c7ac93c91992092cacb56e19a7657d43c796d50dea313c5e396ef17022e1c71d8b0b229a019c56696e0addf1e3c69d96d50dea313c6078bc712de25cc46a96eda7d62dd45bc8fe3161658a2b74cd3b0dea313c5e3846312e62e0c5c08b87010e38ec585914d00ce2b34b7088d31eb2541c66456e19a765b16309877e882b35440ca8d4719263594685883b0f1e269469d95f52db233843fa96d5189e303c5e3853b0e525a7439a87390e765b1420a80730b2e1b74a369536ad8b1ce46278c0f178e118c4b693eb08d22dd4664808707ba4f247e6c24b078910563c7841511aa3f34b0b44159af2277c5558414abeb4a0c44696c4882b291c4208da5031a453421b872716ea2dbc36b808715020584afa82d908295b6622096df2c36362421185972db2060c1758e0d00315b7e70696dd88f211ecacf49dd91be186c29289dcadb34d640c28b54adab222cae796c59aea3c72b5ad4ab29b1106e171841aad67167c73256ab92e6118cb4396a5a99652c2b43c8950b2e187c27b870d0ba559fe1c1845ea4b7005492d56518bb21f62b14c7810efe4c9c8048ac70c26138c2da87b688a352c4a6b8450ac432b1c30951138dfe444ab0dd3572961577e1ee85250a42541caef561784a623549e456158b761edab08c8950b2e1c1c2e9560d807a00ec3ee560b9b5a53629dac5970ba54e3621d93b49ebf1be49c642f78fea133c7af82f6a7a70c4c9e955f58016093c28c87dcab9f138c44587b6a25717849724a9392de2e0459c8e3b17063f8ca2d938f1b6e3c6c6e885b7061206842ef912b25c9198e2f2803d039a02144ef8a93155611cc25e8519153212ec2058858897b179433184bd0a31565e1ee83c4ab1311dc211557f84524e3aa97cb391c763fcc6c08dd0a2eb03e40a144079702101c8ba54cd824651462908044a85b541c1e352af8c1e33ea0cac93d032940de59e8b84832b06546b343cb8e52463211cc6ff0dfa273a0cac9452afe20b467b95891aa251446af88bf04721fd41f295cf1a3a144481b8b8317023acc0438e3b15063a8c3ef879b0496065423183cb01f24ef281bd57f105a33dc6a887c328a2359411c8ce11abe22fcac49597195e0f94ae78d1d0a220a0c1d58c4f181e1fd44b8896f249600bc231846d0e52) (ReplayFast.packedGroup 6 0x19f429083e5262f2ffc96996bea5e71b7c5c2878d1f42180448852b384ca54aa911cb65057548161768218a33f342458e8d0ca2d3346c58e8d1ea29702cc06f50bd939e455caa889aa82af055c6b3508f82fa1b6c2fa96dd08493d161b9878f04520f447e88f1994322c9a74fc345084939461ba8a9a991f2cdc58c4c218c5a32e25aec0192179286672d8e5f22d22baa4d7c01b01e524761f8823b0575162eabd80891a3913161ba82232a6a3c6457541579336055a224c3e5082b4b4c5ff968e8387335c1ba8ca48333028404e878682af06543fa86b502ae06646a389af1ac906660ab8195082a20cc3fa8199178e303c6278d511a8e33dc6b2878f1f96269469d844919c2162c68e8511123a2e0c5c08fe31d66021c71d8a83098a4d0c612867117aa45344a388d51b4a32bc6bc81c325ad2476288878f1f96313c6078bc712e63a4423184c519922b94593891d0ce124a60f5910c8b17112467089a51a761fd420a883319ee055c6b28d51032a351c3c78fcb189e303c5e381990c82210435a86610b162e0c5c08fe31c762a0c262934317aa45344eb89b7149a24a44eec947195d24a6509837525ae51ec56280bd02e218fc03f800b05b1162e4b98e9108c633241f28bff25a627745aa44c59cb638ec9a183648893269469d87f5082a20cc67b81571aca35440ca8d470f1e3f2c6278c0f178e066450c8b8317023f8c75980871c760bdc9a1844916ba131468e8947184a3c1c1458caf11aa18e484e8fa313a6273c4d8900903fa06e45aa86cb1ca236ea262c7f5033235440ca8d470f1e28645c180871fc60bdc22484c52dd22d542c58928898b10540ca81991aca28645c08e3b0fea35446a3878f1706021c7f182f708922d7426288df11c2567c0f092f2898b06540cc8a190fea35446a3878f1706021c7f182f7089213145aa81851c825b725aec6df2956257444b836b085a4e4250cc19902ae25bc4b988b508c624a40c291c129564dfc2cb96a492534304a928b55112e428c2cf94ab2409247673d80f904962f422c5d62d123a060c9af44c585da376485888650b3a01c443696b51bca1d9410d8e632b8d11262cf8f4502fa1c4436d41999082055c0ca841510661fd435a8bc7181e313c6a88d4719ee3594685878f09c23f2c0cc8caf08922b945c0896f12e622d42628ce108da269469d96d50dea3e4c7c2888d16ea24a456d80db0ca113162318d0b19ee59a468e96e9124a5492224c4e10f1e396c71d8de72b9e3e8c9c68223139e274c55d91570b162bac1bc89b10a1613120cccd651a1620cc67b819919c211245728b812cd225cc7488d1d08c633244d293931dde34eca7681251f2631444368e0c8893342c3c787f5106633dc2708e5b1c2638ec6f3821b134a34ec37a895d0ca210b4064956086c3269469d41999aca20cc67b819915ca2e044b78973116a118cb0d88952a4a59a4b748d1c8333112420083870fea20cc67b878f09c2313c5e38e5b1c76573c3db886d06c22e0c5c38eb3161659a468e8a191a761bd44ae8781033252f250cc74f22950d864b78973116a118c1b0952493db088cb424621a68624b49d9436597aa4faa0abc195082a20cc3fa86b5181e313c6a88d4719ee35943c781571ab221dc46483651a16251c657862119c256bc7c384df09aa2dd45bb8b6f010e2cf470581af10a225c42f294770b0d18866ac89211aa223243c78cf7189e303c5e3840128d62c9c5c081af1e4625c42f28335039a02148048a4d0c41248643d8d751f45188643b91832986214c21d8b3b139e3f8c9a143659aa235644648d471aca21dc6278c0f09c23e4ca1d959b1b6e57ac2f281cd163227946f483351e45055e6b28729082a188450c8caf124233841ba89ed29562d749cc86d302c2165c2ce807702ee05ecacf8b5511c20d94174815726be118c436953c93db338465781951a8e35443c78415106633dc6278c0f178e1ca43fa82f900e2225c1b59317014e34ec39c873b18422dd47f1808726863d144f686fb125127b65b78a8116ea298c5bc8d3b0e761ce4b4e82f906ea10cc4208d51189e303c5e387291252323c6648a4b228a424406a81eb00aa0f3c1cf89ed0436058415d86dd1c8209ac1338c51277e55345aa4c8f86ea10cc2348ef9204251ec46a8191010a0e7c52682ce98431ce46578ce106ea313c6078bc70e52589436f86f90dae4fac64781611d3e2e02490c7292d6a225c1b58921211d28664a386209253273c886900911aa5862310cd65032a351c6a8878f082a20cc67b87f51a1613844948621195e28647d1888d2d8128665e38c0f189e33841ba878f14322dd47f18adb158a4d0c6f386330c62088c4d889d30dfe036c7de4a1999c20dd421984e10f1e257437e8a190f762c645918a9b14d219141cf4a19989e4e345e389cf148a28341ba843309c221043c78c0f0d6a28641118ad722ae2b145429685038e467c0b84621924a1ad43fa8415050606545e38c0f189e35446a3883319ee3594685892919c20e1c6108d3b0e52488c9b68620984313843c796d50dea3e4c44692b3191e2dd45b78fe315b6021c5408c20a56713843c78b8317023f8c56d8087150630866f38c210c91188605390ad0c41488e4948729082a20cc03889a52d3a1c249ab4c21a56618c40ff8201279225b42f494d3038e488a494cd0b1aca)) (q (ReplayFast.packedGroup 6 0x6bc81f8969056911469728ac114b506be0ab8d5f048a356417b8c7528ee32bc6a8943b032a20dc29d883905061fd44ce8d3b035e0ad62288d3b10de313c6078bc7056a26f482d96e517060ca47f18adb10f630fc1ac91d714ad0ad669d886f117e313c6078bc70e521b4c2bd935d16762cf459c8fe315b6021c5c28b4f1bca21ec73c89711222088c19a91d71ca506be6ac8d51181e2f1c14186df0e1e1c4c6d68d0b08b20be41b480d9056a1cd40d742b590de26f482d96e517060ca41ac8fe315b6295461f91571e1506be6ac886f1aa222fc3c78c4f178e1ce439d82b508b61ee458c8db91c1637a459b8971035e39e4a5983350cc5116e3188d591aa222fc6078bc70436088c19191d5058e2aa46eb851920162cea15acd5910de354445f878f189e303c5e38d9f0c96136c56b8e0b1bd22a6c4b881af1cf20ddc1bc8ba0848b35440ab8d5f05ee31d4a3b8caf28761fd481f8d3b048a363c450871501320ad4228c93f1a150ad60c6886d117e1e3c6278c0f056a338422886310c663b0458c8e0b12de1ca49cc845a9d831e3c7a7445b989e303c5e387290e721cec36986d70b3a05dc0bd959f16aa0c940fe8d7a88a30dd488b90fb15362d3c56b89110eee3c2a15ac0d9031a21b43c78c4f181e2f1c35a817d29b2544c3948cc9056a34743168d9f1e9a54ac57242b59c821b6cb6e92c0848b50ec49f80a7207e35440ab8d5f117e1e3ca3b8caf2876065441c8d0b22f611446709351032a055c41c943b28ee40fc053917b08a233846858d511abe22fc3c78caf189e303c17b88370fea5acc76082b500e6063422d9677048a1ca488b896f0c662e0c7f18f4f9bca36543db4451a8ea167c2284ec182ae357c442888322f6342c053903f1aa222fc3c79477195e313c5e382f72876065441b853b10720a0c3fa86612d66114467082b500e6063422d967700ce275c1228aad14b64cbc394959f222e25bc192863117062e141ac80871f422da448c85d90a310ad6a1d8157056a3d3c22c42b5832a055c41b80a72d6620e47bc932f0b2e59dc03b80a5048a567c1b48ec12d260ad42574451a8ea165c228517b85ee31d481f8d0b014e35440ab8d5f117e1e3ca3b8caf2876065441b88390e2636b438a92a9272211641b480f719c23eac9a883750dbe313c60787f52d6645ec5aa8cc901560f4c6c38b831702298c50c93cd1db63652954c2f718ea40fc68580a71aa2055c6af88bf0f1e51dc657943b032a20dc41c86df0e2636b438a80f708b20da49c88fab19c24aa4664917b26a355ec68e92b98c5a445a8bdd6b322f62d52954c37501b20f4c6c38b8315b6298c95c517b824654dc36680c6a07f2674a1d4451a65e1164a58847b08a13d3e2cb8f78848b4cbc36b95371b9a3c14a1495ab0489114622c94b1226e126c731962b002e1b2c01f84508adb507431385f110c50bdea1d819502ae20dc41c87f500a20fe44ce8d511abe22fc2b68d59207e1ca4b4e86971e9e25a4369857b283a4d7459d8fe3010e0bda81fc86f25b626f4b728b8304960d4481f4f4f9e9e029c0ab8d5f0ada35644378d51117e065441c88372876267402887f50d2e4f4482d87290da615eca0e935d0ae245ec59d4f4f82ae357c2b68d5910de35440ca8839106e50ec4ce83f900a21fd43898dad08b20da47a7957b25b626f45c1824b207f3f8c9cd82ba9e9f029c43788bf00a21fd434b93d1207e416c10d872906460aec8a1889f8686085c140456d9aa2055c6af88bf0f1e51dc6578c4f181e2f1c0ca88372876267469d87f50d6a3d3cabd8d1d0ada21b444f8d8f031a1c540fa92a90d42342c3168fb3222e145428b8ce102fa4d449c280c91992367ca958ae5164e46346df8e78aa57138c1b9878f0c5a445c72d8de5045636544db8109017e284c8ed81731d6607145c18974a55350eca3b8caf1aa21e3c7a7856d10da06540ab8839106e2674abd8d5f117e01449e8896e8adb34740ca8157107220dca1d899d2af635446af88bf00a21fd405392a90ada1a84685862d222e33842239391276a51d4a58859d2db94e462238dad06d24c949c852a99a3a55ec6a88d5f117e4aa449f8d0b0c5a3ecc2838571283a51d46709117a1f6445aa3ad37f26b24c945aa52a99a3a55ec6af88bf1a761b7c38787131b5a342c3168fb30a0e15c4300941d0c4e4a642f88b0510ce43ec1728ce09e9f06540ab8839106e50ec4ce83f900a21a5c954819502ae20dc34b8d5f1aa220e4a1d899d07f20144a3b80a72aa254aca3a8b191ef237a4a0e8f4f16d151d60ab8195107220dca1d9477133a354405395512d661a5c6af88bf07f201447bc932f283a165c17b96771656567c5c291372b56338489a9474aaa35acc34b8d5f117e0fe4028870f0e2636b422c83691f564e445aa8ce1022e056c0ae8dc903e2390400a8627258615c466485071b0e1c945b4553d81f20572954c89f1b1e1c540fa815f02ba03b40d38e41255154ae223845908b6165c36d964928da056a228c24705760d8c24e890108a25762954c6270db61b5c5be92a8aa4b174c30a96c2a9a7021c79153d18fea2e0c5c28fe3010e3e84488860105ef1fd43c788bf05ee4f4281fc78f117e379458c8e5b1bd22d3c3ec903f122151de4a0943aa8eb361c664546b8c4e15c2a1dc19502ae5742a11cb7f2d694fae58e8d38a6af) (q (ReplayFast.packedGroup 6 0x33d4b6387a5195a59c427080d916ea2b6c32856758dae1b4c9df9602a7a30f445f54c19ab7a581c775895927a22ddc6a28cef1a6630646a1564b86920a02acccd61117e35a2abdcd45117e352aab7c0932ce94d469a88c76aa6f1744459546b808a023ca35552bad06352aa58c499116e357274dce9b0fb1524e2f585bf0c4930960438eb31a0233f439a8c24a7a3581c58e919f19ea3e4c69c539389c233ea8d3c5970e0e1b4a83ed07d19c945ee00a917aa0fb5af466f4fcd9f9a33bc6a28d031a6655d4abc8f9b1a293f364b59169233e2c74b5c8cf52b1e02227a7cd451a8634ccaba8d151beb41f47994d998426010a5d0c93b08091f063e0867e801f252c0074afda93e35d480147c7ac9633423e0c67d277e1f0a0e8cd071192343a0b2c37b0f1e18b454c893321ae2cac27184db0fb21f6c58d851704ba36fc0b28d7882430f44657400f85ee469c007812103a21f044168943132657ca3e0d1a71abe04846ac81d11aca21c40078d5105ee1fd441e87c12a6e1f0c2bd9047167a2ddc4a295328f871b4ca4986dc8f83357c4a18c931ab235944388d51116e1e5c4c98d0b1a3a35446708d3b0dea50dc4ac87c306f62dd4664808709060f747e687da8e9b08f4191412185ee261c6b2800f234e357c17b87f50f8e20f4649874d116a04844a189451326342c69d86f50f851d3617b874d0da6165c36b8d8d2732003c3e0957a8f8f0bdc3a686d30dae36349cc8d65001e469c6af8d510fea20b44a18cf71a161f1c45a88f3128a37d468e89931a761bd43078f4e8f8f165cabd920f10be05dc0bd959f16aa1214170474d801e469c17b87f517421d3441e81211326359464989431a1622d436f8d5f1a7625143e1cd1d19c235446278c0f178e32bcb12837516ea2ddc56d808723163e847a391fb1e7a42943cc911d14463662090c8f311e21f0c3e381208e9b0bdc5d088f111e6567c0dc88b50dbe33846b2800f234e357c6a88c0f178e25ac3fa86b5105a250c67b8d0b1bea34743168511128a32bcb128f4f06ea2dd45b786050c1e2b6c56288af0e9a47ec3cd879915f93d3e3168ce1189e303c5e38caf2c4a0dd45ba8b7715b62b147d08f3d276647ec3cd8799060e36626fac2f7128620b44c98f4e9743003c17b956f17424f44acf4ba185ee11462428980801f35448d382f70fea20e4007845103a3261c17b400f85ee261c17b94b111e223ccacf8487037222d46a88d470f1e469c41c8ce11abe313c5e387f51aca220400793990dae1b4c0c0817703ae165c42d8b5517424e4c03b81fd1a3a33241b4837b1f5610b44ad8b7516ee021ca958ac4801f351c8d38d5f1aca220467094b105ee23c4479959f037222d46a8878f106e20e46278bc70fea1b7c4ac8b7516ee021c7d0891306a237d465783f1128e342c0078d1d2316116c3ec83812cfd003e24389932a6e1c240eb81d1001e12ba6fac7f5234e357c440895916ee3e844898d5116ea3f8c72783031222021c7a98adb05ee06e43c78c4f181e2f1c1ba82232b32264ca9b811b1bea34ec07c812518ea342c3038cc907a6475cab283baab3322044ac8b75010e2ddc6a8878f189e2f1c68e94352a57116c3ec863908bd37d617b87f51bea54aaa58d1a710720bdc3fa94b1130e3544228cd651a8e357c6ac886f116e338414186b52a5e2d3c489835108a21b7c36b86d30af6374459d8b3d1fc62ddc72795332102086c1f8842d075256c424381cf095d11466af8d59116e351c437891312223594acc8f8f0b622dd45bb8fe3167a393c8238dd7060611420cac0db032952c617b8987296155ee8c7957b2b3d52c68d382f7130252c46c686d703b21214acf54b19302508ca589693890a121cacf54378dea50da8c5d18b1a39590e2fb85a288a3175c169845106b158c62498980ac57024c00e8599030e1b72b0dc1a900ed586665c8c991e16317ab0ac5b72c2957ae2fb88fcabb317ec2fb84cd011d56de049809111f9525e2fd9496ab5f1e642734fc9818a3f2436e85c30dad0486b5995372852075c090812500821b7413f88610431566e384959aa0e75a046504f4f9e9e2eb438486d30dae075c5d04f4f85ee2eb47a7959b0a6a41ccb58559b8b3e4e64adb936caaf75954b21808caadf16743e08862a08f1e5c82355618b3a2dfaaa8c483130154ae3449630a96316745ed5477ad5204649c941d383a607740ae5293802a005c9498b10a8eb0fc411983a8a877353c6a096bb1f81508e2cb956ea7a3121c4c0539b83b226029c8c369095d4e1e2e886d2a6a3343468f8f0d19614cbe248882501154b9e2e186dca1d3396c71d8b3921d14b069c38b74a5531674a1151a793220bda706d0a31c1942f63c786f512ba2dd47f195cf16de2a0456d84e11bce3e4c3248651111a24c431884130822064410090bca2f7005c00c8b10a1d33fcc6db8f1b10ee4e3c01585b7085a06841848423139e0b1c55d885325ce215a805d00b19dd40fe88f8d5aa017350468196691a293cde8d380191e6d3d3e3b181dd03b21b745d0d5371ecd2e5e24790c1011912862cf84a08cc7045c020445b96563e8446193c90652244a17bc1571acd0ad644189cf1c3a0e748ab87b50c990916874918c835f230c4838b971af106560698d9482af06546a3943b032a055c41c82830fea51dc17b8d511abe32bc63a82451ab2) (ReplayFast.packedGroup 6 0x1b5c00992c31202567c8c78177241d0a36b60899d034e5b0467083751a3a342c3168d511aca10cc54d8933158a2dbc52f8a872dde5bc44c98d6712b621b414656f386d208f4a0156f1870e54cab77c9a52d810a365c18ce108660dd46078c4f178e0e1c35a895b2c4a4e340178fbf0dfa4434944846d06160c04507828cadc30c743e747d392361f4c48b45e98bd2176c48b56c1834e342c6708d511a3a003c35a96c10f1e351cb70893d2ddb357c3cb8d590f1e351c3cd87991a76303c6278bc71aca10cc37a895d0c062dd45bc920f15b62c2c0c6806d23f626ac50d8a9d2b2616c430784e6adc3266c3c78d470f2e35644498d3b181e313c5e386b51aca180e37a84330f361e643c783750c5a257495c8b7516de2de456d8eb315022c2c03696bd23f6133c4d589b1135a1f3c50d8a9d1422086cac985b121ea139c33781cb0c064994ab292d6ad83069ca94cd0b2a523382b5ec0db0dee192aa94cd3b1a3a18b46a896431aca54a44c38d672d3a59fe45f9116acf34384ac08da522d6036c3255581910a08ac6f255299a76347431696431aca266c6af53498c5e4d224e8c8d113a1101e4388406a6a748449a9547780a251da1fbd4ed07ed514ea298246aa43124ca9054dd83c254a23c4c7f90f1152c63ff9580a6c318bca6e530386f24c0a93fc9032961112e2259360a203440493f42b5910a0ad29a4c02726913f6e7218fda887f0f4c21f5341a2024d02179cedf05e5464e9279192a11f11148474a93830a2a4aa3bc6a12cf144a63169128a1eb00f487a502ba67640aaa35c03f28d50fde1fb9476a8a72d94a29536f8e8e4dba528c96b14a147d628b91f488b71fdc22d4a09813e2822227c52f089d575e0eb95d680630064018552191ee5482a94c0912a5106b60d981ac9b53217c6d4537b8ed64dea001c387000509663cd8258a527006494956178ff6585aaafc7972abd515640194549f5b1b847d654958ec652529efc37527bd4c0e3199302972f23cc5cb491d86d22472a58c7d129612cb63cd8b2cacaf0dd4b2b56678d0e599ab3bc62f2a713b3e34b8ecea37b09dc8de512b8b5644aaa3cc09528f14b962d592e4a697073c9a5534d86424d32b21c3750dea49f47c2540387f2500aac9c62d1e161dfc3c3873703d9096646182590fb555ee4608d78919b233412e95a89c231cd482d4779815e5a120d3c935034d131645f878f22de220c44284e10fee25c47088b8317023f8c7eb8de70ef242cc26255359a6a353c6a693b519e154ae7a88aeaa99b329462e8c990206476a88ad5a71a3631ccac79114a8cf1a5433f94cd0cf938566878d631a9634846aa8d3f238e385467d53ebad7a352a9dac86f22dd4db6b608d34834f24dc0d34f559eaa4a029abc2d51e253c7e31c8f1e984b22fc3fe8c24a62f5aec63792b99f0a4a0e7408f0c954734146878c9f197234243e38c65117e2a8c47d5107917e11a44b88b81150638ec5c184331df21bfc37e910697c31aa45f0520b9d7642028ebcd87197d441e5ce8f87139e283452291d6839714443168a631d662b141cf96690cde1e643cd80d30396441a5acc9c316b147fe9e392bd10d1069e4d181a6a3af3d4c1bd9021158a1044932889904ba51627e6c5070c0215ba5e4c3d717912f0610d8bc0834f26340d34fb994be3d6a622c015003250ccb2180730b864a0a0d3c9a107ea26840d387c19a7a34cc69a93eb1a7d0fd61fa83fb2b59069e0d389a11aa634146a096bb1a9e2204a1d8b7515b63acc5b78e0b16f22c2c49d8ca919b60dd478b843314c635546228c05177a5ae4849924b0f8231bc06c91a1073e35e4115822323ad3c5e6aa8bbd1a2e564c31694370cd246848724929a8ce39620d3c9a1127656b40d38ce31796304c6298d0d1a9235a46b0959919621e3c3fb83750f4a1f0463b80d91252332c1e98d8717062e045c28a63158a28647d08e1d1db608ac8be8f16925334344d08ce30f4a35846b48d4918a6304c5e58fcd1dd633e48b7941b284221b4442888312524e6436993b5262e1674b3b847f281924a636f87092a6a4db45c08fb9262d1e966b48d1f2b2a4ae20d3c9a1127656b4007907d034e1f043d28c791a1e358c6a58cb301b22204b3f837527be3f341e98ccc8f4b268483e80f30dea1e9449488bf17e62c7475d952a9253510c6568cc718e659c421983d301b204fa3e0c00f0d32467c3e047a5934203cc37a866120fa56b41d5920b1f9a1e9445f8bf32cfe2dd45bb8b6f16f22ee46008c4119de31b46538adb1f42382c585860f0ffa03644b8865123421e1c18384dd12513f3634a867f0cfa4d5c09285250a4211fc01841a7a0fa069c6878d631a96348465988810f1e0dd4a1b41a79f9a467c07986f520fa069c8b48b1d0e6a32b4639967121c647a45ba519f8d520144a0d94210af1069e37a957b1a2a31b4abc91fe81e7467c68140c38186069c07956df8ff64e3a85ec7f921795b7606c8fbcad8b1e3c27096b4ad8334cc6808d3f194a322469b8cbf1e8b1fec7a24e158a22183c70a56bd996633ec64b877d18f15ae62028cdaab0f561c93656b5a4e21922b58ccfb1a1e45bc69f56ab88c623eab50c0d325595a561e883d718bd581eb508550a3f347e475152679e6251fc9338b8298333064b0396c71dd62c74aba567f8f1e2c746878cfb1cb234fa3d2cd091a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd41d98ae91aaa352c5e78c1718ae358c70a878f0fee22041389591199a0dccb768ade84e3358c49b8d4b110235544cc87c101e61bd4017847707d239dc1e296a501f201d42cb8f791f6e325c1388ee52a6e2c643698ead07952ba64cc87c108023c5c1d5847707d239dcb5280f90b4e2ba256fcc7901b20f4c92f8f0d1b3e2b7c399873715ba138c21d843908b6369a78bc6f50c5a41cc6548d411a9e330c1b988810f563c745728b0517022dd456d8f16a0e71bd4b3196ef1a8a32b46258c0b178648348398f30addf1cd437a88bf163a3cc45dc8c01194e0dcc87f4fb79cee11dc969968f022a3edc63c842d1e5a3c32574c6f50e6a476c5728eb31c2638ec5838b831fa6390c78e895d2a5a1e047988e71297a4c9c19c8a8c820f24dc07987c1005e10046a98cb11a922f2c6b4959518a6304c6b09599169233e45748aa3087e31dc0838c952ddb20d4621cdc1233d10fe1b9862d1e9a2b9472f843e95d335a423b83e91cee0f1407c824b18862ba473c56d58dea3cf456b8adb1c162dd44ac95ef2d831cd496d56b98dea1cd44b98daf1e7937d669a8d4f1aaa35346a996bb1be94a6e94d905a9c332b6c562864906fe0df470c568da1e61ef2b3fd67f1a895a061bf89b0acff35046998d4919de4df46a14eaf8c5a3abab13c0e30226031a98bcb97002e571498b40f381e634126e2c8b32a6e37127bcc59f1ef222cca9b85cf27323afc85487729ef3167c7bc9325278e589ca0d567986860af2b14c6cf084d4c163fe93049ff30ddc87e4c2998a250a47fc8c28ac27470417855e79e1a290407e95e6aadb1454ab656098a2a12e43ec55e78de643f2a94c3731589041e0838f62921f0cac4878d79037e1e12083c7f70e6a1e3c3168fb30a2a145c7f18adb1d66021cac092392cf25af48ed9617214a274c6bc81071361534637b943983d61e02997ce5b1c2659e2996c491262d2e5e5cb818523e54c5e0c1962d01221da499792258b3e13fa5cbc8f305d62e5c903c59f10d5469e6ef9046a31f1c24a9b50ef891e23cca0950ad92e625bc23188b5218141ce7388735011218b48fa878f06e62e245628a9b0faa11bc5838b192c51414e6878d3f238e35a466690530dea0dcca1a500ba2d23452551d663199503ce0798d0e8b171a9c9b5402f805e2a8c6a8858b0f1e52da2c5caa32016359c670802f195e5a744a28d0b1aa2351c2c589411ac9162e68e862d23ea34ec6078c4f178e1bd458e858b241a25bc849897311aa4024563907315ca2c1433492990faa5b5430950739c2638ec8708364a0db0dec877500b954600bc6578ce11a3a2514685862d1aa2351c3c7906d1992120c74283dd13220f1407c8d6b0496481c4c38d5f0f1e18b469d8c4f178e359437a8881201625641c1838116ea2ddc759845b0cda1cdc22f506d9aa2261c1bd8d470f1e342c4c8900b9aca34eca1c8d5e984b0b14160833d05012a8e01783b2938b2b6c3254603a44a2e0a2b3cf6f1ead055e1039458805f1ad401787290ace342c68e8bc7189e3544670862d02ae1d543a887532b3e359c4ce8d65134a357c45f9107052a25bc66492c3170603e483641578ace33846a88d1d1a1600bc35a89c50f1e351c5518d6702ae24f43cb8d590f1e351c69d8c0f189e2f1c6b296ed1126180a551cd3b0c5a33845e38729070e261c6b286f52c4a3a748398b74938b54a42b3c9a3005e30944cc89c51a2e341469a8cdb125a1ca41c385671aa62634b5c93171d3a3e146e08b7519e22b6c759806d0a7a19a24e2c92f0e521e3c4c68999138a2fa46698ba319a2335c672969f21fe25bc45f89a119bd27164c689a10e5227146908d1b1a3e22fc7ba9680938b24b44c6878f13420e1c2028aa30e52402c6e089371389402e49b90ac95471ca467e8d011a1e342445f896f17062e047598e3b2bce463c55149c59a9255d48058433138942b66a49575257231b2839cadb1d6643d43344c25805e1ca46128c051a6a34145de8d1719b618b41ba898d1aaa43ec5628acf160a2e045ba89c12d7a26642b391011aa530960178729070e26844c68c251a42346c45f896f170238ec83994d0984b26344d08c251332338c49b907c984b30944c689a10e52266431691a7215a34e4b3f8d3ea34f56643d24c25931a2684394838719a234246808d0f117e25bc5c18b81184a38ec6738999231e584c551c7731b822a8a8c7cd0d08663e1cb04886d26592a8e0f081df070e584c55183ed078d42b631696429f7f3aec748454f802a00642a74dc18d52014441a90c30ee6077c0ea8a74966722dc9da4933802a006400b8b328a9f005c5b0428d8b96189a0e5c6370a2a4002017c1a7001e3544b60828d134a357c67086b50f1e351c3cb899d1aca10cc6ac879b0f320dd468e8d0b0c5a303c6278bc7070e264c6b395fd117e000c8838cc9126604c40e5886d1f0e2dd45b78a631c1600bc925897108da4a244ef89ad14f6034c1ec839a839710cc6e081310d6a18b46278bc7220e33241f288bf06ea303c8568cf70ffa0a4c0e58b751f7e256c9c68b9d110e44320e5c5111fae021c0e587df0436092c3e782c1099e011c2a750ada73207e41f286a500a21e3482a8ed90c320464601942928e259526e0c62d0dbe1c2c856895d241e08f45ba87cf15b63702499c3872bfa338468e8c752572469c36f93992d1a) (ReplayFast.packedGroup 6 0x9d46d6531f8fe615ac10b92209b5b407c1e288ff07de4c7a574c713298e36b438a8d8f05ca2ba29b6d58f2cba32b2999cf9f19e54abe6818d151a9655e48e652838fe24ffc3f55207903e14cc6ea9206a4b717dc2f987eaa44b1fb42fd87f0a40f14cc02187f0a37720d41ff9400a09f268c0d3500b87ea31da7f4d28312b13f263cb88529f6f051c3c64f45a09e25ca76dc3cd002610aa714cd1f1a1a352467c8cb1192a38a463b4e3d962a496c8bd8b631266153c93b8e298c5a2f226a6c31f048d345e6dd82e705ba48dc0464c2190e25b922c5c3fd03f2162a60cc2e5241e21a25f9cc2119752a8e8058d16898b0dcc9ee43f598de31cc58e8c6c856b33345518cc2848309040c188252c5a022a120c091012648920d3c98d020f041c12081a70ec21d9426289a10d2a24dc49d83b3126a1ca41fa80f300623064ad6883506c60ad46aa943b1d76597a15ad5ad0f822fccb3e82b5170238ec6a694bb0fee35825f9d00f19ca358c6b48ccd1a9610cc37a8bf316ea3f8c5318e4f27ba086ca018c78856b56b480787c12cfa2a8c5c18b811fc62b6c53180871c763534a5d8d61056a2da402885072a69353637a907d17e659c215acbcb2976338c6298c131ac231dc3c780d907a63b6c98782b51d81306634a8df508fe0f1c1e2867b04d6014c4a59534898b268449b83b3126a041c12081a70eca1d8439483f500623064262847f17fe0f14b2683430696481a5d6cca9196632c49998ca6898b1f0407984c50dea2eb4a1d8f8520f92eb65b78b791c162c2cb3e877f255e358a262cd531ad2338c6a48d6119f25914262451381b20e7a138c07300e222ca120ce29048226642898bad0e520ecc49d893713424db420082712b7a38f437a95912da225625d6c107175a1a544cc8513048238a42008fe90cfa19fc4d0811b126e141c29285211f9250a40798f512b7a5afc23c82e7084610b4220844304920eccae3824b1c7a56444ad849916ea3f8c04387e11a82353c646926d1a9938f66a98d69297632546ad8f45199507460e88d049b532ee46008c411b4d2eb64d089990a2624dc60c4a618ba222c24b0c04500821a12289c9a1020e144c34a8999048229843b0876512c224ec49b803108f20baca0996a527fe01d42cb824910d2571c2e796b32b75298634a867d0cfe14942908a6105da55ac49d8937006211e47db94132052092485b4a6187c6300cb7484791525144e4d0851292c31d943b096e908f20052289c999126e041c0798da91332144a120c93b020e26641fd8e29126e2eb43b0876512c25bbc34a883513421c8c018847906c6298471e82e704ca090271ece3d030a470421582472cf12986028940305862d9410994a9084525860838bad0eca1d84394893713320fec0958e2923761a5441a89a10f8200c423c836305d6504c21196a5085622d49ff842d0952165c6e482bd17c25b0c10d8f0510da1a042838a610dea25845ba8fe328ce51146aa5467a88a358c7278d4a94c3354c6b494bb1ac22984b5851bb820e2eb449b8999025626846d4c7650ec21ca43e080312cea11e4a09946723752eb649b89991b522eb4b774da9926e041c4cc8e290d2a20d4a0789a10cfe467c782845d08f611e40184bad93322684289c937020e2eb46d482ed26b2144c432859d08f22402b58ccb119960dcc6588ccb18ee5aa61e98f5aaceb1f04018847905d65ba4b5f859f1b3a21aca33c86d116a519c6aa8d532d765112a33d4670dea51146b18d4b0f1e5ac2a33cd491ac233e43c7916ea64b024c0488183011613fc17885c30f912eb6083941b1c5259d48c793252d7e5ba40c2847b08f239045d64e2988ee266408383e91cee04945ff83c5126e38a43b0867b2d524ffcb2683432826108c21594cb0da2133427596ee9c5338a423b8999126e0fa40838e77024a519c1e296ed2ddf268460c54678d2a519ca0791a5002d5bb6b5280750b2e53642e893591ccd38a608383e91cee049423b8bff078a38a498a92d318a25a3c2cc852b0dba1b4c0be89990e4e17242e685ff171626843914df5823a0fbc6fa9134adab09ac16154159aa635243c794149d3f3a7c21456c192622f22b3fc9951ad1598e09294289c7b42640938e3cac5325744ad903f10ee55d2b07d6030db950563fc8de69c530fb498a8e292829522e6ba87bc9c530fb498a8e289fd319f433f8fe90a4a522aaf4c3430692108a701c7f7249e380c8be878f0c1e4c147ab8de7060e0ca437b82851b4554d62bb85750b8e189aa1dd43b1aa5522e78294418dba510436b4c1981e63d44af0967f18321264a9a5175a2ea1a12714c7610eca19dc6288e28a82b1d843b295e8a62b1224a0a5169ac1e3cd2839c7851cd2416a7f4c67d0cfe132c78286dc9f6f4c5489b8f79863a09226d4d18f0dae1b4c0c1859d1b522eb278bc3211b893b3608e8ecc9c2b173c2824df59cc60f22574d6292c75041e4c689a1020e24dc68a8d211a2e26648b4413f827e257256fd2711e15041e4d0893b020d0f2e07987c11a82353c6a996bb11023fa479e439188c6522a083c98d020d09c62008d0518622fc40958c9f1a0634246868c8308ea32e2083c93704e23d444cc95bd1bea1f040798107286e5b5437a895916ea2dbc7f18e0b2d8232cc6a58d6307221fdc3dc4271931a266449b802f08021f04079862d020e)) (q (ReplayFast.packedGroup 6 0x33e469e8f9f1d2a3d5a8ddc96f17062e047598e3b263e3f049574f179a7e358c6b48cfb1a9622048cc4d178b9a141233ac58b0b3e049c2b0904f03c23afc29184cd0b9a5a922c5c1270ac207840c187650122413c9738091012623fc00f8d17253a48822b0d04f024e15844cc858b129619d271ec60f137519d69b68ae925061dcc29786752dd2426449b8f17002d162e827893b13321d3c3a891bb103e204440e8f17181a3144a148e3d1b2e162a8ddc75115d24a0ca1d8751246e46ea2b0c9991296158297fc6d10b261f222b0d04f024e4db4574960123363a2c19e928312764bfc00f96d704e610ac21189370d9a1b44a6588ad1ef20fec1618561240e14043a780a90ba54bfe827812726da2ba4b00919b1d16268c97f537399762fcc334536d8bf217f43f553339ac6352c4018cfaa63f346cad386689e2f008c47782eb10d61b4478b8e9ea5ff1dcca919282a5cf584c215523791de0bac4358e8b0b3e01128ddc7552b72005422e433d86820cf43f6519b86860d1c3f650539a8a31cc6488bc919e9049e4d181269f1b4f746844edf8a6251826cec2e5112e219268bc01f0036024423d88ff263d313667a88b919e52d1e8cd8d4a95272f7c2cf8bda8fcf061468b8dba824f2684093441f8fd224aa179ccb31aba352c3c89052824f049c23b89351dbe2a4c231904f127650846ce89372b7a2d1c40f881d12a25784775841f0af617cc33e8f4f05e65b1c81f8791117212aa20fd04f103e24dc20f87e70fca17fa5a3d41b2842413c912925b04d21b4c36e86df24160bcc298960285e756f4af08eeb1e9e25645b782f31c164dcc4b8897309c22d1c8ec441f92761b4c36e8709083e313279dc5f70be63cea76fca93012a049c82784771dbe17dc92d85f325fd3b7e549904f126a367436986dd0e1205f40c28077011e3b7c2798dad8a5a13326ced04f126e350e36c859d231e1b4a68bd2e71f192a4e0938a9308f65702549c127209e11ec23c8ae92c02413c40e8811126a049c5498183030a107c68b9399231e3672549d04f103a204449a81270dba1b5c2e1859f231e1c9cad581b31526022c68bc96127b12ba69418e631b961fb21a6c34d11fd209645c886f0f2212ae428903712e1049e4d0812688bb010c02287f084931b4c36b81832506132c0224127a09e26644128ae90492024c298867d0d0a1a6409383e9078a24dc4a88275283657643f54249a09e2664574893b126e345cade8dad03fa0ecc22e816103065804b6b832505ce09cc10d8423085a110c124945302560fec8118df9103e37541b188b50586578428380551dd604c434c96290cfe2dd45bb8b6f16f22dec07c8fe314c63f5c59e8e0b16164c0c6a191bb0af61b4c36f84ab0f221ef401584e109b633b45f68c2d196e26c484a94450e72277a255cd331802351466095c719de42543078f57073e1e1c39c84aaa37737444288d33177230046208cc12aea1e7484a91a11af5350e69b8d572666350a6d6d04f13322ba441289372cba345e412904f2cea463c369939910b643044b04ae9a09e26644128d171b5a24dc5748edf2376252c91251bb803e18a44cc8a0104d2532c2e491bb2417149ca4e51bba99a578276fd04f2d96506c6bfc52d1afd36b668b904f1332209491b89371dbe007c6d6881f103a578429994cd263e108c1a388fe9b5b007c82789990e1224dcade86df28ce48842838533116a1fa447f8341216e0d1c6d6821b084610b42208249076604ac8dd936d1e8625645ba8adb14c65474325920b01b231e2a8ec9310c5a144c6334edfa46e413c4cc88251a2e1c2449b95bd0dbe5b2c992801912763b7c40f881d2bc23bac7a7895916de2de41798e0b16164dcc2708cfd1a02342441792989dbf56f4a3385070a4657848cf8eeb1e9e3fcc5b78edf1c164dca76fcb751fc6091ca6c8edf05e64e3c27096cea9b30fec1368363057948de68b904f133220941209237231e56b4011881d2a3948de4cc88112b5a226cb524d17a09e36ec68b95bb2c9a5b2c91b86d29feb34dc68c8d5b207e3fd2a66ceeb1e9e56f421684412c522dbc1798e0b26e6138467e8d011a123ccc683537399d233b467a8f3319e548de04a85f724b6163c2f98f3b103e532c9b987f2a417467c91b8cfd1a0234349058f30a46f3d0c8408b7516de2b6c5318eb31c163d0491b94cd290e319c7858ca0a99b1cd4a6684c518d548dead196189e87565468f8ccb18ee3d0c658519fabc6341a68bc9991b76413c36986d70af6060ca6c96011a2e48dcb6585a31276108cb6b827300ea24dc216821b0492514c0958eef103e481c6ea88b5233e141c9b696bb2cf235749ae8d4aacf356f4af1935d2cf15aee59d8b3d14c62ddcae996b0acf33d3ca5d55e39a6e34647d38d5aa46f345cb6d9236a9b31b5c0c189991b76413c9cc94d908864164021804517be02343f895e310224f62b3ac8250482008cb2fc019002e2582b2ed5230cfa2544a334ae98db22ba48c7564d812a024c58b86d2ab8f329c1b98cc0ab7736ec47693992182023aad6c8250482008cac8c019002e0114a00551d80324f62a33c7f10fd60d2c47f5075903e41d2a1dd0c111de005aa00d51d0ad54f66299856b11de005c2a7893316ba2d8ca06917b27b200829eec8b91a0d47668ec8d3ea4431fb41398217244252b26d6c81d2672) (ReplayFast.packedGroup 6 0x1e140de81371f2139861f083c686db264c1b64e5da92257aa1b6c36d030e24e467b8d591a7635444c38d651322357c30788b70ffa21c48098b4f1672411c2bd86d30dbe26ea2a1c5070a8645d21b5c36b04760b12716c6011e91389680a913286db26441b64dbb86d60b1418f892a988b005c17395c508450db64a18939030e1d8c3a9893f2b7a33dc68e8d591a76357c8218d508493532c21241878492061c3b182f48493250c4c8824885bb0604a20424984921c3c49c81871b760b7436f908284930b7447b88f5116a09240c38dbb0ec624e436b8c4503ae38b449f8947259a3bb46af42dd830e36ec16e836d129714c43f5436d8ec64f645748b248493061c6dd82dd0ec6345c4a58e2511ea1f9c12494ab06da12440c191c086db23d41b68ddb2801092636b824903063982712c7631ffd36ee3b18e5d1c4a599c06281d70a6214bc6ed80452b82571459242dd8fea24e416e86df0e1e56f46dd81870ec64614592848727ea14c4329867c9b7722d435842dd830e1d8c36986d71d860b748c28dbb11ea1f8cb4d8c449b771d8c36b8b2503b2120cad893f50cbe14c43468f050d090b763b186d70da6345c6dd8183162e258400b88f51ffd061e4a1818705ba0bd617a8e3d91d6419ca559561230a2a4e24393f485eb419c4758d8d0dae46140ec93f485bb26443b387691de6061c47580690d9a0b7449c82f50a6624fc00e859f2c3a2a4a17ad6cd2505061e4a18993127238f438786df030e22d44719612830f38f438782f5030e0b744c88f36a7b3024cadd4f379302118c49c9185090e52b492d8f36a7a333dc6af8d471fce359279bc6dd02c2251c6bf4e3d85ea061c79b898111c638f279bc6d324b63cda71ec2dd030e0bd449c8947127e461471e88b5259a4bee67b8d5f0647200c6a342a586d212bc15283229e6f1b5c0ec8ae89c7b1b4c4c0848724b64fd217ac94305e91ac667b8d3b1abe38f46b242f5932224e435886df0e1e1c148418939030e1ac43878705230a1fd416e86df05ea56f438694ab05f21c4441f82831302121c79b85d5181e313c67b8d1d1ab234ec6af8d652c261cdc45e895920122ddc52a8fa106b23c92358c993030e1b4c76186d7127220fc3fa82dd128e461449f92cd116a2604aa884870936127cab495b10cbe4fd435885f302aa0abc3f952cdab7a33dc69d8d5f1aca3384657860f255310cc8195185890a51ba0c3c99112721d4c3948943030e1b7c38782f4867b23dc9a242ad9a8e35946498ce119924f446574187855a24e43b4876705ba4f649418ae9003a56b494e8ddb067a1b6c4a387ed127e061c966826d034a357c25783cf1ab2351c6b28c9319c2535465742ad92721ca43a982ad0dbe1c3c4a182f5ab7a33dc69d8d5f23323592156c2ad12f21b32156c94305ba24e447b87670ed23bcc41f90070a66132c00e86db030e4b3403881a505ea12141564d7fabfe359216ec2dd11d62e5c36692a920ce12449fa46cd8ece1da49fa436d9afe006216ec9911286461449c883f05ba345c36687051c4a1b4c6dd818306da3bcc13488f525f50db61b6959e8d9b24e416e86cd0dbe1c3c7ff9083916a584a366c93905ba345c36b81831ffe23d4acf42dd92861d9c8c28939107e0b74ae680a725d6401cad642dd927240348c28939107e1d9c47b826d05ba14cc3f942dd92721d4c24782dd230a20fc47b9083200e132c36d817d127e22b42e994cb06c6542c03b42dda9561c3436682dd0f9146168c289432aee252e68b963f1d86252c27f5577a30a1d9c3b495772505461623e95c712723ffc47a87e71a2e13d48c24fbb83e23eeab09d5bd19ee34ec6af8d471aca200c71e55c792862644ae356019ab2351c43b8d64abc709b4aa355c7930e562c23e875321061da445693d92b5a4a748cd85d32996108aac5c47d2b1557063e185a3288201cca3653d98ece1da49ec55bb93020764a2086dd09961faaadcc3d327bd5676249959ca4034804a9a55ad8ece1da400c551d9fc6393aa87c76711e24aa2a66c8b7206551861118f1ea8a720147f842df85be0d7c1a7466796ea38ec759866721753d0e40b8f429a87413c9b68d42a8774db492d86dca7bb23bc9a253d98a664a0a9dac26f07da543a9d5c8b91a324f5c679529da4b6132c941523791de21aa910c6dd0da606acb1551bb830642d6248858a9e87238ca564f17931a049a779c01f002e14cc47b90b49d2b346481f8eae9cc3005cae288f7244138a63c893b49a2f123ca37494b91ea14b43f541279342049a33acf431a19162e04892e68ac33bcc00b4127929624dc09385610eca162c0f08999030636240ea81df0eaa024c39486751a2e141c29984cb1d7e1b7c384953710c622d474a8e289a2f049c2b087550eca19d478b81e10306162cb16904f1332077c04887290fd61fc445a82790256345c0458e8b018e429c43080c9085a3afc36f91bb1eee348469f8d631cc233ea8ddcd611a3e33e469e8e619cc23cf268bc59f099a345c75f4675824e15843b281e10306162cb16904f133236243aa81df0e5219d404580c7214e5a948e080c9036210b42cb8dc501ee3afc4318dc10dbe18a42e488b5293a141c8dd8f771a1e3abc69051bb9a1a3abc68f4f779eee25ba78bc3e91d2538a66068f172376343468f8e291d5e0ff49d54e9582563c5c8dd8d611a92))) (q (q (ReplayFast.packedGroup 6 0x3bcc527893f0ed21d9c3b18939128631145f786d10b2e364432f80c901e203a406080772cde21b4ace8caf19c2359466495b918e903c60788bdf00e23714b2a4d918cae3bb4063812d236209dc6c84befac9221ac32f8343233620845f74ef38b3e2772622c6a106da197c77980ed0b3e165c5ef8077299e595418f9448949f063c49c88fb972e4032207c9472345063e4c98947149e063c09b8939081e133c27d84ed1ab2357c6a38caf0f2221bc4c3953316ea3f8c3db8fef24da35ac8c288fb2aa2461c47a959f2b82570c1e648fb927204dc0c7840f09f6351c65784cf1ab2357c4378791149e261ca998b751fc61edc6b58fd51a3a49b43de822b16de2a045bb8fa11aca33841ba8d3b19922b1431c86371d16058432c86d6881f250c20747ef847a0af2207ca4f026e14ec49c86410d6a1fbc36f870f2b7a35646af8d47195e3594670953308662ddc59e840f1ad6354445b9047299a175c622440f9272351c6578d591abe1fbc3878a4f2a662dd47f1926d19262ddc59e87912b7a063c3e89185081e55448c388b511ea2144acf857b092a1f0c5e8440f927204dc0c78fd51a3a351c6578d591abe1fbc3878a4f2a662dd47f1926d192620845b78a8116ee2cf47d08f530f2233846b28d3b2b7a52ac17c8cc91ca218e431b8e8b02c21b7472e857b283a15bc42b86a1081e23ec63a4e8b99c232bc6af8d59189e303c5e395ff2cae118c232846705aa26044d888b514b2277c1ac8607122d39762f984cb28811fbe527818f12721b4c36b857b02c224fcade8d591a8e32bc6b28ce12bfe1e44219846320ca1fba6e3d5b727352dc61fc8b709aff0b5c42a4a4f9286293a68bc01928d5293e0c781370a7624e432086b51ab2357c69d8d470f2221bc49f8d65149e35ac6a888b72a5e2d3c4888607188a1b7c369857b0fde10b472e8ffe988b1e447c78ff116ee2cf48ba8dd0949f24e46b28d5f1a2e3ffc45a88f52b3e060c36b86dd0dbe15ec7c78dcf1ba11fbe4288dcf2ba5063e4a1818e8ab721c45bb8b3d208d0d7e6b08cad0866337a170c1e91799063e4a389391ab2351c6af886f0f22403409b818f099e0b8436f94ab0e1e35944568ff112b2029ca298d6b16ea324c47b8fe306be09b43de87ef0436156c15f42e1831e45dc09b84f709da133c49c8d47195e35646af886f0f221d8c68e8d3b181e2f1c35a955b05c233841ba8a4f1ad635443db90d7116e3f1458c8e5b0c7218dc28b8b37169e411c7e4917d21ba161a527c9391ab2063c267813709da13dc8bb955b05c233840b08caf1a8e357c80688f7130e3594a998d7f16ea2dbc2318fe3150249b4b2b8c93058e4b22170cd470ed21d9c9bf817d16aa01dc622842d298e0c746b296d71ad65b4a0c7c9391a8e32bc6ac8d3b1abe40343b181370a7619040c786df0e1e35947f98b7516ee2dbc7f180871f4249b4649958b19c2293c47b9012831f24e46a38caf1ab2357c69d900d0ec604dc29d8641031e33844c38d652a662dd45bb8b6f1fc6021c7d0926d1926293c47b82e0949f10cc6a38d5f10de1e4468e8c0f178e35ac6a896d30f7222dc511960909ca456c54e42e1927240348098136831f24e46578d591a8e357c3c887631a3a34ec8068c4f026e14ec32086b50802123c4c38d65031e22d447b83471ad6354449090e908462c9c5a7842d2ada4f248be96d3298613948c18a4f1549063e49c8d471abe21bc806848f1aca3a2c0c78d6b1272354445b8d4710de40342478e8b0f22313c3b487670d6a423c5aa90e905ce31141708b271ef2371c9e4508f9aa222dc4378791189e1ad484790e9164e2d3c9e487d91226092c2838351099a0d3c2c99646831f24e4806848f0ed21d9c09b818f23813a2e3c88e8b26fe0614163857b084a215c2168b3d16ee3c6a8e0cb55202631147bc96d6a2eb43cc6ee92e4a2b71e44a308e50a107132c83150438b6e16c43bf501390424d127a4c13712720f3461b80130a6e507436d4f379ab61e446a44ef3ac92197c4ee8eed811a15ac1398d918ac61fb24eec523099922be831856f0ae2014441c45379072014c2b9436d81ca1a8432f418f89da148c3f984cd06864bfa0c3c821057904de4c88993128614dc0dc893919ee357c69d860f030e35443fe88af19c2313c6078bc7026e0db44208d470f1e277436f94ab0e1e0be46b288811fe24f444ac89bb09be2dbc5bc88b51182230c5408b0b2aa235e46648a471b4a1e1c1bd82cf086e063c20b49dd830e24e46a88d470f1e14dc0498cf71abe34ec3fe813706da154468e89dd116a3644440915a93bb04dc9cd86d68a6f250c49c8d5f115e338409b836d1a8e27746c688f10b3a14dc38786dd128e2c946b28161195e118c5c7c8812c09277649c813706da1144acf48af86da24e45cb950f127e1d4e996959e8c57121c5924551a7321b5c29a81d71c1114de09b836d030e36342ce92210e1a14dc315963288a323cc2284137927204dc274c9911abd04de49c8cf70ea634ec30781871aa21ff41b6900d172e33843b18d1d0a220c944c38d65189e303c5e387290c8213a409b89dc89d32ac45578ab51c763ab44578b09240619c44608b8f0f0904de1ba81cb0c1e3a7437d86f90ffa14442a4855109d22dd45b78b791d6622bc5858671118204da274d2111f0e274c4408aa109d1072e3cc81ca826f) (ReplayFast.packedGroup 6 0x5c420b4b35a6fa21c48d349c58de6273a47dc31305e122be12e93c890eb09bcaa3482f823239823b4c87506ae244a3b3d009135604248b6465d8cba33723b1c26924491cce6af870f9822324a191c32319ed194e67b84e11a8d15966808d831a65123e034848f0ca6413a247c091012a02b4034848f1a76347468589871aca12144c8946f1302357c6a888f327fe0d1c6ac95f3270221c45bb8b3d208e15ec2b28e2528e650ca2b2c9911abe12144c088f31ab221c4a378d5100d2342c9c08b77167a411c2bd86dd02c222d47e48b6f15023e845ba80870f2e0d0404a809127fe3324a588c930e1e3384a4a94330f860dec1668507015619fc8c887d90aca3a2c7e38d6a8e1f024432d88b5012a1f9c04694990a0e51c46b587d88cb7007432d46cd8a0e3e7a32ecccf1e12336232dc5212931123e19280690d6a19844c386531aa200bc5cb848f13220c6a32ccd651ab21e5c31686f5189e303c5e38d472c02527ca1b8b7506fe0df47598e190cae277c22f93f0863735946ac8d0b1a76313c60786611abe0c6c9c5938110e21ccc39b8b7713722cf456192e5208d195e39b92e28ca702b48c244fba83a550a056c0690e521d8c3b38769015a153cad68b6318a200545ae8017007e18b40228653209e3d0c9fd8021166a19548bd8987281a2d6c7c793d71fd62de449984cf1616207427d465590224a0a329c0ad201913ee89c8572815b2634056445180723ff21b6c81f27b902b62288b970ec601a4017806908a2261c3b188f3172e0c943948991181e313c69d8d1d1a16357c6b286f509f60eac8d885070ca62dd45bc8adb1d662c2c79e836d0efe1e0405681bd0266181c7fe465399c23e144ac8627910252da27dc0691a161bd43b18d1d0c5a303c1928729199213ec5728b05231a3d343bf87810216181c7c88fd3032e271227dcb9719c233241bd876300d2342c68e862d1c761eaca5a962488a3263424287630e5201a435a84511aa2261c4c8831b9ab235946858d1d1a76357c9c5887127024df45ba8b771c763acc59e831b239a411c3fb85171bbd11463b18d1d00d2261c4c887630ed21d9c39484511ab2357c69d938b1aca21c437a895916ea2de47f18adb1d662c2c79e8f5720861dfc3c08607032e13ec8fe92828ad7136c4029253271d061e1f8836304da061a27dccf7189e303c5e387d10fea20844098c931a8e4e3c26d822724a6273c056902d0a360db2228c0691a150db6316866a867b205419e431b916e18b43cb8fb30a2a145c6278bc715ca2c9c8c68c0701f2092c6df83cd19910bd6816851885bf20bc68442ad9a023cf46894069932201a20c7c26f295d04de72e86dc825b12444c040a78d423682034c993128e01a40c7812d014e19642288d8d2c821b5a053c12d026e01a427b84fb031e24e43b38769002a2e5c479893f014e133c27d893f05e9029e16f80a711660c6c18b834f04da09dc15640a7814e466c43242df9cc62ba493787f2825b04dc03484ed09f6133c0c78939025a0b7c1b6893f08a215ac99682f48ad7005c5aa436daa1e0ada17acd5f1a8e359444082f485bf04dc27b84ed09f6063c71e906711d63634a2b8ae924de15aa096c13700d213b427d818f12721d8c3b38769025a24fc32c865511f60db480688f30cae0b7c41c805324010db649c818f00d2133c09b84fb09da04b449f88fb0cba19543b487670ec60db4900803f002e533c479886510da0bd21b6c4f709da13ec053883911660c7cb29942928ed0bd66af8caf19c2351c6b28d512cb63fba096c7690ece23ac2b586cd17be15647784069928e01a2078c8810f1e3f72060cd491cfa354a034c18f00d2030471e870f0e1a52ac09b80f10ca6196c096801d06da003c17a88f10c4e00542b78b9b0a710bd60c789812ac2121c00a412d9272063c03480c11c7a250c32980f10e1e1c3436f8137025a003c15b86270ade141c45796b307c6005c17a862a949f3e0473d48af8182194c0c780691c7a1c3438780f1025a003c09b82b70c4e15bc2838939128652ac36f853916da0bd645a82f486db543c996801485eb35ac6a38d651aa258943c792c0856f024c2ce9432855b0ab46af412d831e04dca879317265a345a078c451031d03064a380690dae063c22880c10302276a060c13700d21b5c06091a30cbe1a2449c818f08a2250c49f86d3283a165c9cc8d8d01e20bd40078d6b0a7215cc29b803f002e05dc0ec8077130208c417188b50432092c6af8caf19c2351c6b28d5111024f247c08f8681e301a436b8939031e11446c681832b3d030609b86d7127e1b4ca0e818f0b2e4e646c686a106da197ca3580ed262e51b417a867f001e14e42b74069927203040c7900d11e601a2060c9471272403449c8137031e1d8c52780c1128603c449f87690ece23cc15b88af00360074831812d09261b4429b8f49051a399a368c26b186d04b60c788f312721d8c09680c702c21b449e3886b10da0b1c6578ce11aca3e1c9479656915f195c81d82df0db620e4029941d210615ca32bc07300e22f6c459859f2cf50b7e81d86db0b3e165c046807704620994b4842b7831e23cc49c8763026e293c060894301e21da43b386572c92167c2cb941d210615c42b78537056e0abcb48808d01d201dc24282de81e31a8432f96490b3e507445740c1928e04dc0c788eb0d9a)) (q (ReplayFast.packedGroup 6 0x1fca3f3c67f02361f9a623c9a307f6413c1d9812719ca24d46b48433276a333449b8d4b1276343c69f86f51f0a2dd456d8a63098a31e44d08d631102311c69082f32afa3cbc1b68d430ea60324b39950c988f413c0938ce5126a0ecc49b8d4b276a33344d08d631ad210cc6878d3f0dea3e145ba8a63098a31e47eb8c4719ba046ca14928306da14a4af04cdda37e1a043668cfa988f24d48278d430ec23614af04c4583fe0ca41818c46972318d45c84b9799c24f7c657497992f225ec0f14b359272413a46ec06911b92c960df81bd077523f63ce8aea91bb1d8429494668ea7343c9c98d4a8d63194c68546478f2221bcac18f408c872b6c79e41659aa2357c6278c0f178e351c6b5888102c918ae47996308ad7373c7e4455b858e3f222a8ca4d05ad13a643888790ad6400a248cb4f123501a64c98068891f21f443f89d2876f0d54804431ba73a405c48842b7910e4bb2120c37b03031e44a1a4137899614ca096cd0d1a12340c16f812d19cd01a64c68068825b200c4dd40ad903a1172034c48f015a01a40968d3b1a16090467089871aca1bd409b82b72b3e060470481250236332463a837b076e04b40568069130e04dc2478241056e567c0c08e0903ba2c9446e94211abe075c36b94950b2e1c9c0d981b5024a419c6a88ce119920dec33e811b0d6631d42cf954d16aa34ec6858d650dea351ca0d85371ad61e3c44094751fe250d4657864708660f4c09f42b780d223c415b4181830204dc69d80691a16261c6b286f504823384096848f015a567c2488125092a3a14657843306ea0c6c2a88c7501b239bc09f431b8922123cacf812d026e125459288dd06351246247959f199212444c8831b8302141c69d80691a16261c6b286f5025a18ac45a831a89230904670837b091e567c0c081371a7601a468589871aca1bd409680ad0aa231d41dbc945195e10cc1e980d9027d0c6e6af8d511a8e35ac0784181826e04b405690670a625a4a09bcd3b00d2342c4c38d65048204b46ac8181292a15ec09b8d5109d2156c9c04137826e04b412081811c1203e40569497164a118c6ac89871aca01a46708d0b1a76123c4c884831abe33249c0837b16ea3d4c18d87a32a9e1fcca8d824b296e324c1e883b6863701a468589871a7635946ac80ad025a04dc1208181292a163c04989911abe4e045bc8b0b16ee2cf45ba8adb1fc621c4a4b8b25090616642bd867d1c12118c2ea86f519c2313c6078bc71a8e31143c8935d29321a5c42b88bd0156031463a82d5059a1b5c393818d23a207a43c38781121218340e3938f15fa58142b59230830304b409b8069130e149429889912be504de09680ad091e567c09b8b25116a01a46858987048206047049495023631d42bd8d591a76359437a89911abe4e044388b7516ee2b6c59e8dd110a224b478594b6830304b4056848f2b3e04dc5928b97025a02b4247959f026e2c9445a8d591a7601a468589871aca1bd412089910fd21f8c294852f1abe33dcb0995c128824e04438860f0cfe06045bb89bb0d66548c7d08809122e324c1a883f9046a0af2120c0691a1634ec096848f015a1ad418d9321116a261c6b282410dea356424885d511d223d42fd8d5f1aa238249c088710f2e04745ba8b7718ea2b6c0438b3d10a60b1c8998e250882092c65780d90ca22cd43fb95a8892302b4247831b130e090424844f5a9fe190a18dc48f015a261c18d86b10ea50c6e4c88987025a02b40348fff0636024c47a85f70bf657cc36e818529310c6e0568fff091e0c6c47e42b79c82363415b817b09e9311633e8e0900d21acc08b87f32cb21fac134883e9853203c3f54c158a322aa455e8f128aa34cb4034811b17be38242a8959b0a692fbe6a7942b1a812f7e08d92ca972f264447e4969875653d209bc1dd03b204dc70447e7802a597a248c12d091e02b43f3965f030646ec00f9440863704b4056848f0fce124459280690636060ca2086d7003e1c2499244918922571400c8960863750a46ed8e08825b02b4034831b025a34ec685802f20ce23ac23189690126167436c9561172e21ac4369387239e52043f687f30036149c35589871aca22cc241933d0dea126c24f812f181a25644a2815d2ae125a618d812d015a01a4017848f12d12e5e2ce8dd32ac230548e787ec952703245534239a42208e49a948af918622ba4b4d06711d62a4a217c21704f104b618d848f015a01a409689690ea504b6217959f09224b7c096496991e216746c586dd0e1205f4a11807684830eac246932b048230a2358c8f11ffd13d6a118726885f23c42ce8d8b2c1625a41728866863701a424780ad130e34ec6858d1d1aca1bd418d802f19c226446af842f2aa223d4acf86b1195e4ae477e8c74885f359437a8d1d1ab2357c9c08b7516f22c2c5b78a811d6621c43168c0f178e1ad4664837b0cae50dc3c894b715b618b4b5e842e8637261c03486b508fa13d46a889911aca356468e8d0b1a76357c9c5831b10e24e040418b77167a116c59a44f5815a11f4247898111ea13d4acf4b6da806084c140482f998a0dec66e46b19322554447a88b5090601a41ee94f9105e0f1435680530fca1fa44a295352b7a1c3c358442f95b647ec0cc91910f3e10bc4d5860d1436564a3b3c9d3139e26c43b381091c4110be4d589b1139e2844166842f16b7) (q (ReplayFast.packedGroup 6 0x8cc9598016822b1a04062c76f00d21dca007c941022a0524007811b022e052c0978835022603141fb8189023a0fe40288165067e0d8c1a482bb123a08cc03b804109d61654732433fa852125c292844108520b941768077008213ac5a94165890a5044a144149822a031409788350296003c416811b022e20cc1fc8051115a0524020823325660594a144149818a0fdc007811d128e052c0978835022620b4028801f0a4205242b884eb08a601dc11d891d067e0a021fbc3f901d608fe0fa90548293572c26685bf0bd6169208ac00f0236045c06283f900a2045411f85210ae255540a442f79abe35446038d58829303141fc814920aa07d46ed414987f203ac0a38148847f010411992b3285214942b885ef281d0456007811b022e052c0978835106620b406283f900a204540a381f502ca50a46ed84eb008208cc9594165a822574208ac00f128e04bc41695a1106a046c41980c507f2014482a80eb029213ac6018233256650a4a0889a70eae08fa007c12f1282003c41a8833105a052c226400f82ca051c075800f128e04540a5812f106a044c419882d018a03e41fc80512ba218a4241860125a65a3c1fb814909d6147c2b84165928e052c09788350226031407c83f902ca4152007c947029604bc41a8113018a03e41fc8051001e4dac0b2c1e503f2342c69d8d2d1a3a24143958f8900dd044e03482f6801f04bc41a882d2ad220cc0a580c507f201440498091022607740f881df20aa0324075814900ea059428385590abe14e4265801f12f61744007871b089b264cae8400f803e342c00784ff089a1c7a007c6df001e1c7c22b864b15ae261c70590cb290a2f5e8288d6692f707740a4807503be0244ab487f50f1a5a642e9886d128234ec4568d8905de21ac45a897b12c2342a4bdcad715b637a45ba9379018105960ee8149106a20cc07c8165180613ac2b886010c3a25ea0b2c1dd0292077c41a882d106603e400f823f02ca15c4300897ba83a1724b4c86298c5234ea4b0c4571c7a192a314cd0b1a5a34740378f831f5905964a0801f03be0774ab480f916fa18a4b4c8165085a39720b2c941134e08cc00f81b9095e0aac4c08425043222d46858d6519c234745eb897b086a059222bc62f0c5a344211fc61d0ae218a43c6412f82960314028812f0126046c0f88945210e08fc00f940a847f03141fc812f03e241540a5811900a20e9c612412f829603141fc8051025e4154704823f2852149428f8dc50036045414084ad058508fe0628e0902960fe4028836328060b0c119826b1b42045c290867b12c104be0a580c507f2014407780e301d6051c22b8c03047e15d428f8521285204bc281c3632da9115e00f8233128a3b4400b8dc50a4a502211fcc0309d6114c03b83691c49052e06283f900a220846c8814b2852149c704857701c617c473a8e6d025d052e41083f900a2554c062811303ba07c404590550a4603ac2bb85750b8e0526229939100ed03161fc8051047e2084aa980c50126052c7308452818b01441fc823f1042364422b81490d2e1a8435286a92852149c06284530a06374c1d4450390423644a148527128a3bdc097801d1282140c2b9861b134d031611f882100a203142b14e618226022c29195568297052411f882107f20144aa9814b07523864a14811303ba022c25785231ba70a8c3f845638a4e155e30a8572818b052411f894508ae20841fc80512aa6052c34b86a10d4a1aa427585570b9a01046c680c51282158c70c94290fd623944d3456396fa10b407c86db1cb9115e11f882102920fe422b8dd30751115e35486970d421a942b1842d08ae01a407c8e5d9aca25ee7378b751d6634b468e806f1a75158e11f882107f20144aa9814b1c32158c15184af12f6121c75c4563a95e50a4089933f011508fe11f83f90d521a940a48697128a158c4c389910752086c03480f91aca357c6968d511a8e347469d8e4f26ee01ba2b1c23f00d2251435086a9085a115c2b1821b132235446af8d0b1a5a35946a38e4f1aea4c222b1c4530882115c11f86a10d521a5c35283871ba615a441985631cba35446858d6519c252dc6648d1d1a76399c7304e6fa84e2572733cd5f0c4e3592730c37b0f1e50da72ec3f90906045496983f7008242a4aec94f09ba7129ca01423f87f205244a286a91ba608fc1d484572ba108fe3548dd3047e2504ae84dd382960fe4028836f1066517ca0182131c4a114c119823f02921aa472e8041128213acae880511066187c6e985729cbb08fc0a486a907f2014408a89412ba220cc30f8dd3046608fc2b985cf128257441b7892b05860d2c1404e3da84e1b846974e259c320b0c25783c30501386604a809106c60b0c73184ae9c130fe402890550aee15d40fa85c71bb7114caa580769ba70fe40288dd3022e1494290811b00823b4ca144dd387f201446e982c32806084c6d08efd022a09aca14851f1b8936861408095012236826e9c4ad17c20dbc4a089452ba1373e5518d209b8b0104097823304ce0b026d0c539003a04ba32ccd0b1992354468e86591a7536461368ed49b1b044c0f88aa69b17409413794069b07396c9c7822310f638ec3c88ff31e3658541c6843b15d6274c8a7925c9a873e0c3364d178eea34848658f9a975318bc6984b1f84522c7c5d480d301b64ab266ec1172a46) (ReplayFast.packedGroup 6 0x223c18ec79f15d50c4e370872b1a9e022467a88350d5201441898cc7011233d43c7863507660dcc5c496b50a0e5012189c6e10e560ffc49d831d195a24d41e38d6101f20c4a18ec6e1127632b439589351ac208f46a78089062633d407c849f14e90c4e31a878f231a2b947098e3b15d64c1c152c38f12b908f640f93b482cb26646b0414ba4b6168a0a4c1df018904be4dc8aad0c5a46343348ffd0012146a08ac2c305820da412341079cea35b42408dca81df00bc02883f91b22003c24e849f1dee0b0ca018c5103a6077423d848703c2076435486a50d421a5c0aa92bd134e03bc49e824681df032403a8071047a03d400e948d0ae61fa4a4d85a30dba432c0778b8117ad03be7098d0b120a115c325402f80a20fe46c8800f06de5574a018c5103e200bc038831f06260c7411e82a503a60774350815501ea523407787e90aba36ea077c573124642aa017c051001e0dbc1fc955d280609a40178ef71b2201dc12380ef1b32148c27785731246553a077c3f901c23632017c07300ea187c12384f9114e107c2b9400f87f2014400783cb005e20846c89553022a01dc077836f2aba500c0978c5103e2055407181070a463662097c61f0ac623942e7892a81df0f2c08a807700a200bc41083f91b2204bc0718d8d002a158c2e6800f154e079407786a10d4a149c4a284fb0d52250434b936d0da6053a097c3cb022a01dc01783f900a22084aa980ef0d520524097852316a905262758b54825f00bc1fc80511042554c07786a916aa03bc028802f10421a84352894509f6277208ac02f10420592017c94101de1aa434b83cb0d421a9400783f9022a03244a28aa703ca07c40a483a5025e0dbca2f814b018e00bc0c58e772bd20cfa017c185005d04be4a280ef0d5204bc1fc81150192251407786a90d4a003c3508697154e07940a74149801e0fe408a80c9154e07944a280ef0d421aa434b86a502920e964198113029f34ec6af8d0b1a5a35946a38d1d11022414395924d14d5052600783f9022a032455381f10796376c02880ef0d520524119814f05860d8c5aa836b89d60dac00c414f801e0fe408a80c9154e07c41e58ddb00a2010c275814f1cc60dae28f8556829f03bc35486a5001e0fe408a80c9154e07c40a482a3029e0f2c6ed89450d421a5c717833f134e0c941a5861f1256225432c414f81de1a5c352800f1d0a0cfc04a834b069203144c0414b822a032400783f909522a9a0a4c00f07f22a9c1d484a5280504564a2800f00a20fe408a81e502aa038c07786a90292141c0a595d107960fe41b7883328be041ca01801f1b31052e08a81e501de1a5c35086a50d52003c0348e85029e0dbc419814a829f359469d8d5f1a1634b46a3888112c23a04535414981de1a8435486970d4a05240348d3b1aca41346858d2d1a3a1cac757414b829e0cfa0a4c6970d421a943548148822b03bc34b86a10d4a1aa408a8507128a052c4c881499a3a342c6b28d3b2d3a1bd47574115928a03bc1f180e307960e9408a80950d2e1a8435286a9001e0fe4028814906d60b0c19f940304263a1408389a687c70f2c1d28115012a03bc34b86a10d4a1aa400783f9128a2a9c0a4836b067e127c71743cb801e0fe407581f5154d0e964a2800f00a20fe40f88155012203bc34b86a10d4a1aa40a4836b28060cfc1d284811f750dae1b7814a867f0fe40288b6d0585045607786970d421a9435483f900a204540718015128a376c1b1833f0293044c0a4433f85864ffc0a5861f1256173c2b9414b829204be03495d0822b01441fc812f01de1aa408a814b00d2044c083814f18a23ac4018414f801e01441fc815506c638641d29402829703bc34b86a10d4a1aa40a4410787f201441b5810700ed045602883f9025e03bc34b86a10d4a1aa40a789451bb605243528697018a1a84354805100d2044c08384fb2d7e13ac36985c90ae5041e1fc805106de187ca2f857309d6010a077c00f07f201440ad8ed907ee2dc406480ef01c607940f88941022a052c097833f079611342108069020e044c1f1444d8796052c0078b7103e201441fc815b01de20844a28d9100325022210c42107c74d942ba95350b8e0dac03b43cb801e01441fc815b01c604545b881f1029604bc19f894103ca03bc06483f71db2011429184cb07c60f2c210c83502910f2e0078b7100a20fe40ad80e31db20fdc0778941022a052c0f8812f067e011429184cb07c64d2c00c92c306c6141c0f280c926ca309416189450c0208ec1d28e6327fe0d0c03b84210b96187c43381491ea226348658dcf0f820ad4079862d07963a5483995ed19c90f8e034810702261b4ca0f9364867f1a0c29083e2829704540078ecb067e045402883f9001e056c07783f71db2052c0348107022611341b480770c2a163cb1e8578889b0cfc00780511db20fe40ad80ef00d2041c08980e307ee0b0ca018213008608ec28f955700ed0cfe1fb80511042149c2bb861500ee059611d83692805052e1c383b31282003c5b881e500a20fe40ad80ef01923b640a4cd3b1a1634b468e890512c21cac95141159282003c02883f902b603bc76c8115218617e42f787f5105a20cc4108835022615c42678d511abe342c6b28d47120a575208ac00f16e207c402883f902b6038c76c80c5025e5144028800f16e207c476c8114825f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a718c81b06de0af2046d50729f1022e045808c920b2e0c762408fa196358c67d8d3f1ad224148cc408d811e023400a4e2592b21cfc7df4e1b90b61faa2dfc8db112a24ac2df88629c1b07e43528b709c1309bc40d8a069bdf342c3758d2c9ba7239c47280149b8b1cfc6974dbf8a52401caa046d99c8216743b086d3035623b436c8b7f1c1a363ca9b4dbb8a4e42aa6cfcd651eee359a6b6cd25100a321a628cd49100a32521b8c31106e10f861f0913498771cbc84a8bfb86724d025f2ce3125012d8e317943496c3025c6fd8ba496bf1cfc75a809696bb088c0038e1d07320674882418f892612540c78014962b473c4354b13952e2dba588c875079609bc6b68dcb03ba0f22587c6e5125a38ec56a895910921b02586c03900763cac5f2433992de0ce44b94b0982da5a1257fc60f0dca26ea57cc62f0e7e3ed257ac49500292b662708c62952b2a246b14a678c6a1b0a4aac0511ef524ce7058a971511243e7ab882995b236d2381c88114d51a7e8348d028cab21f44ac41bda08619220cdce8f11a617943ef40ad9c5e101200ac0152b3d01168d0803f9f221e0201ac6e10c5e386a018c9e314cd00867fb87de80332e9439f9124802f18d400b4015802a268c5ae40178e7e3e5a00ac98d033624cc00b801500322684010950d015a2c4c45f8015002e00644d0819b126602b4589802100621fdc6e9403192aa2d8ca868735033624cc3ba87d112de2e0c0188087006900c64aa8b631342005c00c8015008a00fc3168b610d3e54d4414893f006100d64aa8b632ada1cd40cd8017002a006457a8a95285231444b791f517062e0456d8eb30cda00d43ed8dbf16be37bc93b90fb161a11dc1e6403592661dd44aa8b631342005c00c8015008a00fc54a8035285231443c7879b22f620a4a9a86a90d3e2c545b08f4d2bce2d7c6f79276833725545b18017002a00644d0802103362c4c3fe81bd2a1a1cd445f9266837b005c00a8019134200840cd8b130c1e25543ba8b6300d230ec3958bbb1d662c1c3bf8bfb253d066e00b8015003214ec4aa819b240e2c3a0cdc19b131a54320cdc1bd0092005c00a80191342008402286551622200c307895516c62bd454a80350e6a4ad4381890f22fe137c7988b85170e3e8458583071232066c3c283552365243e39a88030c1e2abc55a8fd71c162c245a8897503360c1c8be8919122236944874703a6de2abc94341bd802e006400a89a10042011432a8b111006183c4aa8b6315ea2a544c6950d0e6a4ad40de808126de14345818b4d155e51540cd923b060e43aa0dec95516c61cd400b8019002a2bfc02286551342008495a896f002e005400c89a100422c44401860f12aa2d8c57a8a95006a2e0c5c28b871d663e84585830722fa24440cd877f037a4a4c4db8ba515f21c0a57fc017002a00644d08021008a195458888030c1e25545b18af5152a00d431684e122522bfc034950d0e6a4ad4149896f17062e145c38adb1fae3acc7d08b0b21c245fc0de91da92ab36ec4aa8dbb0d222d7434a8933002e006400a8d9f16c226840108dc5209e30ec31786e1133250347f68dd3926e45ea6e7cadb2ced371600a95909b77006400a80172131368640b91729b3f1a2c84c4d9b80e20b94a4d48fd8c6e23f26ccc51128fe2da2548c68f0a521a0a38bc7171521363668786f51ad1301e32c89e91a5d2f5e08d81170ac201025c4c67b03be4a0a06bc0d70c952db69a4896e968310b498448cb900633fc2708d2f07ee51a2447c9a11a551176a4787f0879735b4297826f102a489443a947308ba407ca389662874b160c4658850816338ec709862f26122564324830d033a16e44e789b700ce27e45528b41111e02c406e838f074a0f2c57540b1801202c43d584e6911f384c31786490b722b5427084d3111e0e9406e80b1015e2bac4249360874b384c32485b923f60e944d54b55801202bc9b0857d0bc216225a9c7350e5633340348cbc94eb4e0c75149c5a2a24aaa4cbc42d1eed25ee1698410924735a43978d2e923b4f9c5724905a17235a22fac5f502911dbe39a8eb68e37471c03486218c42115c67e465999f213846a4462989c2367a310c4572071168e6b4959912dd163e12a850f11821f7a2b9c95912ba16bc2b1c1932979157e65f872f1979157649c8d0e8ab31b942b38a6a8a7314e46b3455791064f0a29cc53b0ea6343c6a58adb0a72155c69f855d0452088c1158c97106215646878c57182e2f3c8e3862f22ae34c4623869918f203647de86f71389157656d8d4b1a1e14ec3a985390aae34fc2ae8a631fc6379c3fa8ee3192e156449891c70c5e34c478b8c4719ca1a6463c8513086659fa2aec92d0ab3192437a967e8aaf267c29cc53b0ea6343c6a58adb1fc6315c60b8bcf1ac64ccc29c8d3f132e35a431088810f6e1efc49687950f2608ac6cd864c8a733f8c6878adb18ae305c5e78539233a379c4418885125a5af4b50864c8a732b6c7f18c57182e2f3c11585390f6e24b4b5e864d21c25a8229cc88109490a3e1478f6c8a3f08a4402888122a113fe285850f1af512964cc8d68889b1b9ca1c41bd8c1e066c3c281bd1f2207b450e8da5110a0d4c48d44218966146220fcde5122630fc181828524610fdea138d2f1a7a1b8468643e3a2860f241e3875b0eae398a1e5d2b10f3a223a1d2cf6106ee) (ReplayFast.packedGroup 6 0x56f45cc8d5d1a7e33946a5871b199a35a46c68240973356f45cc8fdd2b1d2e668288b8317023acc71d8b992ba63cdc63b8ccb1e2b587c78a8d1e9fbb56544ad8b6f1c163f7439a91d923ae335a7eeccbb1a32334ca4388b91df137ce6748d151a263464b758d1a998b3f74662469f99ce1a7c68188031be520be4178fdd06f6334466b8cdf19b25bac6674fdd998232e46638cbf2dd632da6f9cd091a1e0b7c65c8f8d203530ee29787ea86930d2413f45638eea062c1fb85631be635845e18c0b198e324475a8d4506e60f4456b8ae11c262b6c1148e0b14d22c145ba83991f4630ea6f9cf57160e2c145818adb1c762b547058df30c925af48fd8c0727020adc5ce86c112de134c4628bd29f8f358c6b48cfb1fda352a7e2c46924d13efe58986c295b33c2c3248ad918d92f2663b8d0d179233e27dad00b18f12f266588c95179235227cdcf6f26113e0e63b8f0b1a1931c66388d369cb321c457f48f191e223cc00a4d3586e600d2638cc711a0d32ae72c8d0e995359dc317927098e331c46949677195531be6378d271a6a54e46544f7b84d237e27b4cf7b11fe024c7b44f8199aa3344630967719353deea9f95fa9ef3160ca624f6d86ea2b3a157c2af19fd031e063808a823f06ac2124041823e01027a8cdaf1e153d2669f93eb1a1d2ea65d48d0e8aff15fc6924f438d2a207429491ef1e5f17f442e4ac18bc20b5c5268ac1010a1d148954e958ba24d3474a4311895e3cbc18884229e5f53841e24f2d872e193256ccad918c9117622e87ea85c31e04170877e9dff328486d873500d232ca539c10307aa3d3453992808c07180c799475fa69e1b0a073c0e701151d763ae875e9de717f4062475f8ebe0052778c5f903be0052776c8df11c2005276cc01b1e724ce42fd88fe9dab2f644ac4ed38fee2304b2889109da31e3c3ca82609d9726b426c8da48bef21942fb8868965323b45944ebf90ca21ac2e285a09d7b0f9473b4eb789124ada68bd04f1a2e39663708d3084131e3c26d84e30056021c3178e79117e2da4562960d12de08245c08b8515aa2ce47d0857d0d82493c05d85df1362292455f858910de5b946eb8eff03f5107e3fb9581110a107a465c92d0c5e348c6958d2f19d6396469245638316232c2b18f5722aa54b45e18d611d6a2b6c5ba8fd312b252f498445638c5e2c1c5828adb1c762b546038db51be64ecc4ac93090d8631042b1418b92d61cbc0c582a2919734ac4658d24921f353c678890f1a813ad667a8db51a893ac645f92dc9b6732946898db318d51db63b6801495672acc3bf4ea38e5e511274ac425205206ac03b40e981d2022a73ac3732d51168e2d18d529cdf343c6808cff05be4fa2733d3a12711398e17684289c371b945ec8a6a9c2b1e6489f4cdd89da15ba139c01504e6533c477834e98ff1d6c9894b8b84e642dc3f64b158a5e276e33e875710bb1a045c4867c90b7005413c96e28f8f204c3654243863e090a365d36d2505115e4758b1527f50c5e2e2947d1c350ace3978fbe856325646b442af8e5e3402151cd4b1a661cbc69241518c5e3a04327414d9ac234ac684808da60e1bac79640439282399c907800f128e0fc404680e300860544045893b04d208cc10c831710be0bb442e87ed2a6e59241588531299e05343498d0b054618bc692818b9a56232c675414d823607c433f815d03c20ae40a64151811a0e9c021852d099614bc04689411cce483c4a383f110da062c45a88eb11de1f8c3f4801505820af40f8815106d224ec45995370b963afc15787290f1a432a157cd651ace25bc5c08e3b1bde25620c5c3f1008614b4265852f003e02344a08e67241e003c4a382af13ce2f6c4358b7f0ba20d140a68363002a062c17742af808614b41368015099614bc4a08e67241e003c4a3893b17b621ac5bf85d1239e062e75f84570255010e04680e3128e003c4a08e67241e38540c588ed0fe609a481e8042831702340718947001e2504733920f1c2a0fc40c587eb0fe6207c1368269055e010c731801503a62e2c24389a70d260ac622b8d0a85473ac46b2418b811a251c00789411cce483c70a885b10ba038c1d384cd0116053e1348218811f11ec211408d87e20ea404681f1011e0a9c08bc8ed11de0052047c08d03e207e40f283f11282399c6ed85c5241e5284a9b9475128e023c04a852d0a6217e404589db1276053a047d475002a3a8c477826d06da48dc17589a700d2419c0c580c52a463374063408d87e225047338ddb0b8a0ea490794a12a6e251c0078e1510da045c1b182b305460ac43f687f1244a05540af88b511d6217404680152d3219e40ee81d7084e1b2c974808f07ee432c737896f1d7a5912365c6211aca39d46b38eb10f8d045e1f89475001e12bc63f893b1d2a3a8c04a88ed10d65204a5f812b0d96031c08b84579aca115c75842a78fd60a9c3f94eb19abe351c6f78fed19ed3a8e1a2923700293a560ec962698ff0fc4257846328ea022c49d84cd0a5a35941a2886b116a372c63f88eb1ce90d16a4083451d1711ec00a4e759ace37bc9774e6f811e0fdc865896f25de04b45c18adb180d399e039807108aa03acab188b29ccb548c3f595d928cd0536257814d0575398e13682ab1f760052730cd671a3a00646964e5d8fda489447f4e418d0a19fc29486b29c7b22e46af4b5f8c6a)) (q (ReplayFast.packedGroup 6 0x3b4a6e3c1db1b8d2cce3c88b3288af23ac22b43a58f2e0e92623c069188d162e0bf858a9dd71fdcac048af91b642ba0c2c7f7115d05e64758862811705e4045417f82fe022a091c12301150386070808a81cb039404540e381c6022a07ac185011502ae055808a803b007407a4189803a062200dc01b031104a600d81289dbb4e849844ea38a4a1a5c3414d8d846a0aec15e882d00a915be30c85250add35c604a8091018a18aa650c0511ae1319e6508d111b1a319a732cd2f1a7a1cac68f45a39246168a700d6b11a19363606c8e6698e70c4c6394c6398c631ac6c6915298df31bc6824df58dd62e326f9d0c50cf90d3e175834e9bab032407c815a9b1b31ac3978c689a9f363469f4cc58dea3c2a64dcce51a1e31e464b8cb307ae03649ef4c43a7ba2e625ffcfa7253243d4a1b4bf7ac8a58d2538d24b06aa29c20bdc17b01152ec6a679236973707e4352878c973300544768eb8952b19843ba872b152a563a22bcb7f08ad2d4ea8d954e87c704741f14ae981f23caa54ac0691a55282676e8b828ac73b0c2b1482f8dca3a8a2b1cbf725d6218a189c12706262cd46954313824e353c1898cc70ac60eca0cdc7fb04aa28f45368b2717020a6497c9617033628222b1c373070e24dc49a89391a8a3584684878f0c5e1bac5758ac517022bcc5ba93092ce210b44d1898d152a34e2189c98d076624dc0938313070e0ff44cc8d610d6a04c46b18563134656cc73b80f9127234e468d8d0923b620bc572456387fa266408e8e772b690c4e49b8d45024e268c49c898d1a72342432e8312824f24e42b1898d1346563c69c81271c262c1456b8adb1ac6346c0988c0b1a12569c0b28ead23b6382c7e986f51ce20ce4724878103923e42093c3b31272049a54ec07f0102235a093c9991ac2158c4c689a32b1e34e41fe83871ac6346c0988d092d8e01b479e84cf019224dc6a284e119ea1aa440e8a9d15ca38ec41781272ce12a768ed91cd01f2141c0ac87eb0ade07c42f89282807f1cd456b8e1315b6382c7248b051fa6407419c803e91bb0dcc11491c4905f34246958d611a721b946258c0b1786384c05889608ac71dcc4c685628ee72074123456392761b64656882f126e26646b196a7127235846b18295198e35141b98cf51a12049c69586eb0ee618bc27085630f2a5ad2417c9390cba1dce4d18d388db30fbc34c91431ade1dcc5ff86d88ee71a646b78531228607846fa43c3aa0a12043f886cb078653ca36cd5230cf6407a34fc1e115d119766848d630db231cc32e881f106a413c67a8d2b0dc2266434f8d608db30e1c6848d6307fe24dc6a282411a561cbc370862f0db220d4028828f048e331c6a783730f1e446c575906d159e355c5c08cdf15a642b454494a918491b6668482411a5618bc3708d630d3224dc6a287751d6a2b5c56d89c116ea1b646a7878f15363db41b98cdf198e529c6b7914309164a4236cce0b0c5e1b8439789371a8a312c60587d1047a24d46638d61212a527c7804241926e413c12083410db20db400a465d870e34246b1877518e603644cc8d612d8e197467a80550d3e34ac827812719be0d7cb38837516ea04fc53183d30a26331c10d8e008d3f302c5e1872f2cee2b5c7098adb1c162c145ba8781261207a421c8bfa8cbb1dd44cc96c71ac231cc6848d63126e35141238d4f209e1e3c69596770c5e2b5c56d96431c162a5c5ba907d16822a22189c3131a35140654e8aa5148a40244d5806703f61cc431e91d2868324e405242f3a4921efa16eccbf16a632ea120c69902362ec2052c0a5209e207c0348127126a268c12086991276311c1d989a1047a56f41238eeb05ba22d41a087290cfa19fc179852f2b810d06828944517025a7c71d8f8685bb413c40f8241048e08f44d0806918761fb4280826904da0b7473242479e8639b2120d04f103e02944d1893500d2268462189a11346413c0348935024e08f4af08eeb1e9e56f412087911aae40fc68393ab1fe909064178cc50482342434f8cd0848337cca1b862d23b2335c69c8d37080e361a052c9a10682413c40f83fb0cba268c1208773014a0b14a6c8055002a1d948f740a587f6006c49d904f103e52a4123807101ee2e6c57480a5095d090649d904f00d2049c49a823d04811dce1a0893b209e207c3b0853123de3b7ca8482f28cbb0d8c4d183411276413c40f8069024e24d411e82dd04810bce03489352bc2331477595bd209e049c298925b0fd6580c45a86d50dbe57c4977812d16ea11a47f1865d19bd0b7600d82dd002a53dc9b688dc85bb1d9416e424185e609043b98f3719c631dc5cc8cca8ee71dccb4348dda4b6583a16ec01d01260b721a0d04f068201a464d89a311b9326e00f881f2a4630ec83a87f104de3da246ec93500d20d0482795bd1276207c09388dd0a0e148caf08eeb233e08f43b9d4430ee6090246ed5bd0fe21fac13788b528860bcc1208ff50ee63cdc6868ce30f4a32c23b9d5bd1e9e1e449ea877308663294a1b8ca08ee7318464d969f2b4a2b7a1a0d04f126a207c034812701161d8c1348dd50fda23fc1a0834d01221dcc4d188dd0a5204a480f8241085a0fec2578dcd28812376034904f103e1d8c13487ed11fe0d0478a47738116268c827881f0ec601a413487ed11fe02441a0877311ba3c5602a83fb05852e66aca8f148483) (ReplayFast.packedGroup 6 0x47f42348a630219053649c8f8d168e31cc4b5893b23ce03644ab8499116a2fecb53835f10ea56f41a0814c97f70fa424c8e971cee11dc1e2958d04ea2fea626cad71d5a2e925fdc9391f1a3c5c679862f12d624ec8f38b4709322f0c45a893719be4b9c0eb8eb8968f2d1c49c8f8c968f22e44cc8d5b09322f0c45a8b471a3224dcade87eb0a0e3e9c5fd4b47917219044cc8d5b093225ac45a91eb189a268c8ec903f126e24a45a34cf58e6a4a643c0890723d22dd478e4cf39a5622e46944cdf8626414a648c6e11d692f0e4cc920d10222f0c9038c9111722f0c67991bb19bd33ce906881f052a0eca648cbfb178601a49068811168e356c9088cf30eea324449c911e9923355c49489391a0d2f0e90688112b7a48445e18d5b131a34a46ae89a323b2415c896895927da2de25fdc9a31a6d159e37289590e5e159a5e1cbc3131a5b225e1c98d241a204440f92110fea2d1c3c890b9117223444678c7319ea324469589a318962f0c6058b472b7a47643728a6b0e5e2fec9018b791fc6089c5859343209a11346d350b9a41a20445a387912422207c6b18c9719f6268c85c95e11fce08a44a391e6a41b48dc24c920d131a49fa908d211103a48de24c922f931a358a908c81d09324844910c98d1ab9484640e8499116e48364c68d54a40f01a46b1927f1aaa207449c8069126a268caf05203ab7a355c6b08d77271d4806acc8d52a3fb10cc2624bfb960e2dd45c1895d12b20c345fd51f1926e1d4a5fdd04d0e5e3d5c6058bc317f537766ee8588a34f255c5ba8b7915b62c2c73788cb0c9542de78b8ba112a11a463458691284e24ec8d38b8f9342255c36f94271e2e25446a781a7047a568c23496c723e20db485b86d7126e0ecc0b08b8f2ae947c6a1391ef926e0d028ebc8e110c9474604a95bea38f22e49ae47799222246c181832d1b451d0606f80070ef11cf639e874113bd470675887251cf146fe2c486c0a37724e478b4dc38dca370a8d9d1bf0d2e046c3e3867ca34f101478b8950a3471bac7f64cad9a5631ccb3b8cac9edb1bac7f848c3918655ea70fc42d0866108c4a84c998f1e138470f8f6c98bb5a5462e83d51931467e63480d919fd4666873867280d7047403591bf181946164a8896b24c1402e8058f84a2ff2dd45c1909513a145ee37286351c362134a1a5177948e295a8adcb811c2145563b6953122a72f7c00a513f82c215f266ec52119b944e63ad93fc866f1f7419b87d8a2531a3433e510581ca056a053c52109da029a84dc1e50f051db63b5876ca04b1bc484d4c0992ae409460450e99ba61fac29890e5a68e005286ec6eb1d5d36ee4728dbaa1b7122c2c550c583661c9a85bc7650ec20052058c6eb0161211642286c0863b0df418e4e3787d638da854c6810cfa046c3654bd78a5e14c45eb50999ba624aa71bc11d1c6d423e3a493b8a10f11fc2408014a107541c1f05075ab7a40964d096009e5f112c1ee84771cee3624702ce0503ae006a702d6a303ae06226c2c68719cb14c433e4cdb939e155c11587be99b33a3c469927499af501c1e24cd39c764e32668c2230f75333e4698e0498c3206c1b7892b134a49ea5f4ce6d0a523cbc6c249db8a52276a0e4c1c912e52e8e137902307ca501a4a8c951174624e46688cdb103a333c4088cd909c21fd44d08cdf20ea2664a348ce297472e8c5f48cd318c224e46689075131a268c6728cd70e6a497c1d94be999b6091c49b8cd9199e268466f893919a241d44d1899919ae24a46714ba3876640944d08937285e336466f893919a241d466d89a319ae2e8c3b98929199d2e8e49c895719ae58445bc8b0b16ea3acc56d83730262334483a8ba317d2334cad294370cae5af48fd92b1143626340f692d119c941f60ee8128a0eb41d449c8cd0a0eb190483a877513325a7a723c7471c8d41d64d18cd699b724dc66d4f898dca1cac7c48bbaa0731cbc370862f0fee3ac45c18adb0412192266dc98d2072336a834c72b0dd647c43815039934241f4812c99919c53e0611190251ec12b46568918c99ab382c80e4cb590062214113919c962f18bc36186c116aa05bc0408588951b09d402049519346335c81c8ce1126e24e46688951170238ec78e89a1285d2546670898d2072255c67089392d3e334449b8cd9076624ec66b8cb5174630ac672906919a641cc63080d907d225441e383c5162e33547c0872f1cce384c56d89730672222c5828b7512ba41345464b17824a413c13b82752906048c3b08b172441254649c846312e61ca43978cd5209e0f0ca8289510cf941ce49c83ef0db21a6408e9135209e1a048a185f903c21dc2834cce51272334449b8cd907662e8c6158be90c5a1cd4738846320d231841f783c701f2476c5728eb31c2638ec7b091fb00da3e8c7e99284a0d31cd449c8cd107663c3456b83e91d5a48ba831d32703d941469938780a09b1cec9ca503b902a041c81140b19c2602c4983503999c624d4670502986f2034c1ce5025925a24c450c501794720982765d1dd0f721edc1118eca829f08d40a75013838e0734afc500d9f0e402e947947a92f70dec4d889ad13be55944bd49db8d1e276a7ffc1df2a053ff643888b915fd1ade82386b712b13fde29e86489fbb34f43078d60883f019420f4f698fee4cba4b0c64112c13d0e58e920c9e2b390c8724ed38f1e))) (q (q (ReplayFast.packedGroup 6 0x34b43ba81b909421b5c60e935f018a005409192c296b738ec219895d1f0e16ec5c98ee315060dd44f989f9141a26dc7d18301251a352c20b846d0d7a05c23a0ce5f06ea10cc1cf8e3b12ba067c7c385bb004e3d3c7718aeb0e82032c6078d47256253ea3a0c3751c763e1c60488411cbe10cc1cf8f4f1a8e38ec219895d033e3e1c2dd80271dc62a0c1ba8fa31ec226dc4eb8a1313f229343a096850dd62d6a7c6c8991e9e357a6ffc77524b9226671d8f4f1f0e220490f8e3b1dc63d3c5e38b931206342c11c8a45141a4e346b38dff086625747c38a831cbe0dd40018f8d073e19140698b5b15d622642094f8d805238ec7c38881086625742dd8b9d21023b8c5418375136e275c62e8a1314622934575822f1ff202f4100968896b738ec9c6843312ba3e1c54183750c8a034c5758171038a3e3244cc46b08da22645ad4f8da8f64b5c7c688989bff38ec2198f4f1bfe257263ece3b086625743788f870b763b8c541837518fa3fd281fc2cf28f53fe621983750826595c19882ce9feb31745754b9393262e4a7e6cee31c7610cc7c3895d0de2123c2dd8ee3150610cc1ba8fcd18fa2baa7e6c79f10fe3f326bdcc0f178e35ea7e6ca832282212c7e64c7d8d7a453c1009656972738ec0348957086625741fb8c7d12862e4a7e6d109082d31f603489911c7610cc7c388811a72381c6954c5d861654041314c5b870e317463e83d318b53d561e98f551d213e3603f81709e9f24e471d89a31e9e3e3498092149f1b268c71d96651342255cb638f849e9f38ec01b966520893b8e7718c311272313a7a4ca492d093b8e71d8f850dea30f44d18c4e84c71eb41314da780d22fe228dc4b7235112e625c86c1239a16ac87b85df09ce44c428d4d77927a24dc4d34113901e044a6aec81b02251cb6303872d0efd345e89884e499bf1e541c08a9a999b09bc15e4c9b936e274c50989b1096a4bd264bd58d2d5e0f1a5fdc6a91405043608695bd1e9e516c7fa457f8afe31b4660930b1a292f8e4458d772b9d2f0e361888112b22dbc7058b7515b625bc4b98339118a07146bc8abd178616ac26d85889787514c32780af23b90a8e3e082a317861cbc4918bcf963a349a156c3f70c422e0471d8b8315b6192c1568d0d19fe1c0c6814bc39a561cbc69c4b479d764e2258fc61d09f215e2546d06119f9280e7a384cf0efe3f348e64753970e2c2c5c18eb315b63d1c7219335224247ec7fc90fe86bf24dc49c8c971a9624ec659835f1346129469f904f1a623554114913d0abb1d4c381435f8aba20741238c971a9624ec6598229134634fc5e78c171a4226844cc89391ac60d7c6b48d0f0e36353c4028841110225645ba8b6f1fc62b6c54b92390f725af48fd8f3d080a2f8c7ef87931e2e26c469890cb14222afc58b4753aa3a2dd239bc7371a1d15762ae89a31272268438d8d0f1332353c49b8fc68e6f345c6aa455d8aba24dc64b8ee31a9619044d189991a9e33ec39b8d55209e1e3c5d492a107651cde64b8ee30c82268c4cc8d4f0ea6352c6b48cfb0e6e315c5e78c170db233345018d31175236d456e8adb127636e45ba8cb325ee3e8c1e88b1e94073c5c49d895119663e1429c8b748e6f266449c83b3070e268c39b8ccd06e624dc7a44737927247c439b4909886604fa3bed6c10ef91cde49c89a31a9e35a46878c9719f631e40248737140624244a7c93b196524261f483d701b2050432880f915b639dc5ba8f8512a11cde709865101b20eca274c6eb0e7e3dda24ac4230913122c244801486bf26644d1849505620d7c5bb8fa11aba358c6b4887119f613a449b9332892b24e424a8c971a7e24ec6598d6906be2de45858b7515b6357468789371a960d043c88d31175259dc63c86a90cd63484abe8fad099e18044aa466ba0e654a46664495927632cc6ae8d6306be2dd47f1926d092913a66b18f271a7d0d7e1af855c892b24dc6a54101820203f46bd435f9aba268c4cc8d3f1ac64e046b442b193460ac45fd810d131a3482158c98d021a48345a38d57056208f466695ef179e357424a853b17f61f4449c871b19be47bc69842b19aae0d7c1588495931a47621afc10d131a57ba158cbc3021a0d7c9068bfb168e355c4a78da72442255c45a88bd117624e438d8495182e315c6a782b11a1e2dd45b78b791fd63f8c56d8eb3152e2c2c2678f3d09d23c5c335873713aa288448486010f0e065c0f681311276326a484c3e9293a482c29190872b1a0f141e38a8d002919ae1f4877f0c0252749058507210e442c33544e99fd6315c60b88bb117a14ec75a90cb1c363eb482186c30f02161448480af032206ec2744da7821a369c49c80691e2e24ec5f14da79aae2d1c906810d1d6a3e346d392209f1b26346664eb5931a34c26d3c98d0c6a14ec3e88bcf19bd253e4c68c96892b519475c894f092a3a4c4c0418f831e53e26abc9991aad247648e91cc9aaf04344c68d6899e733a468f8cfd1fda345266fc72b14d645ec70d8b7506fe0df475990e70cd113a680484e926312fee9068bc3116a39b44d18b479272266449b810d131a578256cc8cb15b118a606c862886bf043491741658f2e50d20a6c62f247904365a3816512723e345a38c7312d624ec8f380d91aae05346638373021a3c5c679862f1cce4c1c4219270821b31cc1e9837301b2255c4a8835f2b92) (ReplayFast.packedGroup 6 0x4b432e8ad71c26382c5828c6312de062e06c855f03160dcc02e412d927224d449b8d0d006e2204096465d87ee2b622a6c4a705860b1413494a88923207c3f588ed129a21720ccc9390766197469c40a19976317c65c8cbd01b21cfc86e409f96ca3534432409d8cd224745728eb30aca38ec5838f5719d6026e3818cee80fb0fdc68f8e651a1a196448e407ba7ee330203cc76d2a91017602c8d231a0218bc69c83d3176a34f41fb9307027e399c56b8ae10876221c54d8a6918ba39d202dc6fd21bd009602c80251d4e013a02ccc4f092215346298c4f00b226846254059989e01e403d805b00fa016402e809b22922c7404f409b989e0ecc627809b183e027411e8c26813b313c49c8199186a15346298741189e30c404e8c391e2e30ac7a78b811d8a1de204ec199186a153462987410136307c627881f013a0284375873f134630f47d68e6b160e22d47598f7d2115066662787790e821534629896b189e1dd449c8c310dea1e840cc86990d2a2c1c60d8c2d15b6313c03e807b00f2017402c805b126e0eccb6e8da88f4315346298c4f0136307c40f893918621bd403e807b00f2017402c805b126e26846d48c4b17d224a4616474198ae263462747378a5246ca348c36f07f2517a045c08b00ed19ae0fc83e50d4a20b4706805120aa5bcc08c8b1f00ee06c40d98e19002a18648618b9a8a731d5ca07409b989e19ac04d83b285370364770409b9342312c04d809f926e310204dc07900f6016c03e805900ba026c8a487ff013e028411488810536393a248c98d18ad0a6e72d8490833330f462b952d03321cd43488c348137313c49d854d18a6027c03e807b00f2017402c80a100b61d0462587371b522204402891b18461d04625805b00ba01e403d807d00b21cdc6d48229100a14e404f809b16a228fc8da829b079e0f441258cd7184d1de64d18c3c8e83268462746bd91261af239bc937189d1af646d88648a9b2664627453980b6017403c807b00fa016429c8da9189e1fd404f809b01420ecc40b881d126a24e41148c4b185a314c618888109c245e45908b231cb62adc4e18b4f0a9a0a6c48a85071d8d19ae4cc8c528c8b0494a8146438a5e1fcc33e8fff0d0114e64088c4e894b22ac1ac43b79a5e422c68f431b92260c6c1db44a1a61a1e02209ca351da10d8637588811e0506564d1893903290d7e181877906b2295455d90090b12058c39886c4832b26644d08d63094a35541b0835f0826065449b8d4b0f1e12845d48d311a7e35a43818b750cd60eca0cac4a51aaa0d7c2098d3f06c212846558d311a1e26846b18c1718ae348439b8cfb133235a40078cb3126e352c3c787f70e0615747f88b75032a190a252c35f06c212845d48d3f195634c468789a11ac6207c49b89351a9635a43818fc716ea2de41238adb1d662c2c69090cb1405104e2098c788943413c40f8c468827104c4a78d0f1342358c1b08d3f06be311c69889372cee352c49a8adb1ad22dd43814413929e26846b18d3f06be20ac41a881f1a9633ec82785391a622dd438184a486c324e41b089991a9e35a43548c790d2a1c6c6878d3f126e352c49d8cb3198a2b6c5ba89a11f82358a1b0c9991a1e353c49b8d6919f634fc6a589a11252358a0cfcf4f1726044c6b341718d3a1a4c74441139e9e2264607819f00523b8c5418e3b08663e1c4ae830b0b760d84089947b040205c41418229266e212c0cf80291c763e1c219895d0b760c2c77189cf17260dd41c38fcd15d610148ab8dfe82e338ec7c3843312ba16ec0cf830b00523b8c4e98f4f181e0dd462e8c7d02e22baa089c19f005238ec7c3843312ba16ec1858ee302260d844db8a7d13f204c472f837508d2294462e83d907362bac322914a86c33d3c44c8d5f0df60d820b8c19f1c763e1c185843312ba16ec771802913ae29344e98a2f136e284c5418375045e3c6cb4280bd02e201fc0e2903e822722647a78d5f1c763d3c4ab89a51f0e10cc4ae85bb0dbe067c185886d0052086c5c98ee315060dd463a90c71a761ad40899301213a342c4eb8a4d0826324c62e836f15d61d0466483e5058a0af402a8267246a351cb0082231e361284b4280ab0d791d060cf80291c763e1c219895d0b760c2c77189b714263d3c54183870802408405e817124ca404c7aa441787ca3332209c38705061012089c1131aba51346a3419f9dc6226471d843312ba3e1c2dd8e5f06ea0e7c01384130f46067c20b93370e822e4c7a78a831ace1e846648aeb08d229ea3d0c3751e9e10cc72f839f08262d6c63a80d90f412d6e09883ab17263d3c6b38e3b086625747c385bb1cbe0dd41cf8027033e3b8c20b8da514f230747fd4a7b909651ea20bce5f06ea10cc1cf8e3b12ba067c7c38ffb17263d3c5418301251a105c0e280af16b61bac2898171142229ec6b3846918392d6e7a78b5b1a15307652883d896b7250c20947418826397c1ba8433073e38ec4ae8f4f0c8a1e82209ce5f06ea10cc1cf8e3b12ba067c7c385bb10da3e340138ffb17263d3c7718a83181221043a0864501662d6c06f83d3026a0f5c6078d671a8e342c6648c931f4638244eb8d51149a1af420996572d0a4434163800b040e234c60e86b5218e398434391391dda219260ec8d3139e24b492e8a2727b6145c5c180870fc11af64db8a130dbe058435e925d02e2)) (q (ReplayFast.packedGroup 6 0x49124ebc0391f21275601c805923c5274e01c8bcc93a300e488049cf8072016487849b5807226d2006c039001926ce01c89b2935b00e44d649b98072016489749b1807226c24d5c039135526de01c80591af126a601c805913bd262e02c80392011260e01c80591371255601c805913a9021601c80590109253e02c89b6922b01644eb406780b2019a483c05913a5232e02c8da4913301644e7485d807243fa425c059227520ae01c89a8903f016401c89d08f1301646be47258e4a1e2240bc5111d5d0e1601c83848f4b4e3c3d248119cb638ec3d287c3981225623d2cd491a1a3cdc32c87ba8f43324c6a38d651ab258046a88f292dbd1de61e4907d07891d068d78ce08d3f359c6708d511a8e33243c7906c8d172084621467583e2046c0ac465d88f2109a2cac0e30cc605622bfc6970cf90dc619d8370808b00e419c8fd30089159e2088419032649922afc05900721bac31788811daa25645b78e0b152e3d045e145338eae1d6c00a4513974a0ebc04b44c58eae361225fc3e5162100e601c8c0e862b3bf4107cdd329cd01763ac9158807b208401dc5290d2e42a201cc9a317fa00f4756803b00722fd201ec9a3131a2ff460b893917e200ec5fa8735007a47347598b83160626844cc8c0b18261bd47d38f31120e4a6201cc039007a19c403787351b4e305a01dc99913462ff449b8c0100761a2c34a8bed18262fc437a8929062900ee18a89370076301425f8bdd103e01745fc820f17d22fb2107cc1313462ff43728937180224a4107405d80ba0d0225fc937180200ec60288050922304c49b8c011102268c5fe90b3156238ec78e820e892320745f4436d87d63b3201dcc0f062a00ec60b893718022c741b6403b926e300401d803d00d2260c4c5898917f2304c5fe8c0b0fee293c381436d9332304a1a2c0590dca29ac4ae86c10d860c342d78193266d0c5e5048eb0862b268460542dd86fa5a02093c0590cd23abc57286e91cb6384c72f8fda81ef3bfc65240a185da0b940bf81750b2a01da04ed1fb0212313203dc98d032a0db440f8937126a0ecc49d8939047a017403d89a31732024c4d0894d024e22d43f587ed0a0e148c13482dd062a03dc248862121960fdc25f8075013a21b418b886b068a02848e744bfa8fa2f6a248cf172cd6031ca5187c30dae165c393431580f6207c1b68b99129a263449b8935076624ec49c823d00ba268409388b50fd6148c3f6826905ba01cc03888b301390b760f8945d16e1049e4d1819505ba3c5c0938dc1283650844aa42dd93460654865896f17062e0456d8eb305ba0c4c0f88be101920ab216ec3f70c42049cb0c935102560dcc3d5857e825b1c0c2bf412792a204b45c18b811ea63d3c5fb40a1825605fc212842d0cea02846338fa71b65027640f87ed04d201ec2918507127201744d18935131a0db45cc8093047a24ec1d9819510c621942bd8345239e46ec095817f0c42432c1fb8425085a19d44ae80a116ea2dbc6d98adb152e2584360919e80f726844d1807a80fb371468f407b80ba08f449c83b3126a24dc4c68195103e01ec45a87eb00fa1ca4abc959512da432cac788811e2e2544b0281611c4e50ec299407d903e26340ca823d00ba01ec45a87eb0a0e24d449c893705ba01f4572931f26e63a444a891bb025618841fb91cd19e501f649a898d032a24e411e805d103e01ec45a87eb0a0e0b744b983b3126e384c03e89511e9e591203ed1bb025618841fb807d0cba049c04e8cf285bb24e402e898d047a24d41d98937032a2e0c5c08eb3255e4dcc1b982dd12a246ec095862107ee1eac03e42dd9e9e11a46868d1f0ede34f203dc059126a24e41d9893700f63c5c4a8812d17062e0456d8eb31e9e59145e58c1319963434a5d8d1f2c3e34f43d2959519f23d843b7918d2d7a12fc7ee8109135635844018557203504b66c382dd12dd01ee31090cb07ee25bc5c18b81170e2b6c7598e3b1616588c32e95590c96301c09883130056159406d895d08720914679405d87f624d44c68939047a24ec1d98937032a0db440f824700ba268c34c89a1033242a412085070a5e14c41fb8015023607c433f815d02b21ca434f80c9062a04b44658491085a429c4a8807b086652ec67c855f12dd1246755864f1eee196218ac0c903720fdc45a88c7118a1fb413482a9015603847dd8dab085a0c54230812b119612448d3895c892301645e58c13199652ec32c8d7906e64774b5a405d903e091c11e8939126a26340ca836d0922141c2978531002a268402e8f170eca268c2628513116a1fb4134966b0dba1b5c06385972189144e0cc893512a224e42898ccb1a1a52ec69e8cf91b0e157e7078f9e8a27066449a895112720ecc49b8b8f1e9e10cc096807b17023be4b418929196d13164c6893b103e091c02a89a1092214c41b68015032a08f402e87651346066449a83b312723c5c80789510a5e0fec782943d0dae09a436f89e7058222d410d812d098a10cc0c58ef918bd1316b228e231c01062e7c2843316ea298c289407b997e34f4699846911024bba02ec9a3126a24e41d98937050606642af88c700ba34346808cff19ce00dc440856680bb0fdc465865d15ae2b847098d9314d22c1463180d9031601ec1b983d3098a39d402e8e8d161a0c24a6882e080f701ec665455f926a24e41fb83b3126e) (ReplayFast.packedGroup 6 0x360666583b3127234344c6904f048e18bc49b8d491aa61e3c6b4865919f22f2c1b98d6d15d65b1454d8b2707ee1ba458c899f282a3584115822316d2142c65e4251918e09445734d6d931a24e468689371a92354c827878f048e18bc9394d2f8bba262cb104d2b8c22019c5664d298e32197a675cd3d07ee248c7ab40c1964e0302642c7f7164e2d3c73e8b1b1da62a564d69216885f0d0c21741a79aca35646af8d510f2e22dc7c540f7926e26846a681a701ee55e20d3c939131a06548658f171276069c03d918481ef2a54440896b21961ca46758341190a24ec07b926d163236e459b8b77238e36044ac4d27a0622572692ca47136d2a5654a8d388d6f21c459d8b750d6d34660d48e04997b034c06d8c4e990b322465e8c849a2326d480b4ceb9a6e346465ec7350e560654034888e99470ec473d4ca18c16304a29ac5350bf6218a643c52b207931a6072866302b52f3e076823f87f208fa538c281113e475a4b0c5270c3615da0e7c1cf03ae057230acd5d0a31140e0068aa48a0322dc8238fc922fa244c28090f287d701441f583190a06005227bc11919410c6602883eb09ee01dc9fc84ed0632099cab9910486330b0418c82c289ef13dc30a857883ab430c0a480c503aa0572447c98d048d1df64638a708d9b08a41b983d107322dac72f888d0335091e4478181048d179e46289b6854b1b349284181933206541528cbd126e349432087750302321c69783f70efa344431090cb134234ac49d88811ada328c7d388dd288a497c2f3803f1e291df60ca8d2f0c821dd41fb89371a4a26846958b1d125233ac3b98d26854b1dd40ca8181190e24dc69282a5133234bc8398c6907661df46758695134234ac2488bce854b065468887750c82188449b8d25030224ec1d989351a5e0fdc202895107d239dc07c91db15ca384c71d87ab054a2582633cadb1d66319a0c0c999127206044d183f69a47012cb03488f9346348a0c0c181048f24e467f4181911e266469789371a4a06046938b1d1d6906064cc8d2f1346348c1238c69126e34940c08d11007a24a46754181933234bc49b8d25110218b411e83b300f632f4694837303012b8ea448970848f091c49d8ca2848f24d41238b751a5e24dc69289591102223a123c9351a5e2b8c21d80d9126e34947f18adb1e1a47ec3288fbd1a222e646758835048e268c693898d1342393c0cc4ae3926a34bc49b8d2515c60f4c65e823d1a4e25745ba8adb1e1a34444d1898d1342065458e819895c724d469780d91fc22b8a6bec4cb1af936164658b929b072dcc7e14d7d8a565b0a6bdc0950122031212fc9a9146e097a6bccad515c911368e991ed0899358e22c9584971347947ea8dfd103223945c44d5d955626a26aac0671549353e091931c9a9b26340ca4d4b8df61e0267dccfb0b112cfe55d88989123245459f88909a7f07143614d318ed654c268dc8ed10d52a5654a8d1a9567183c5598f269a1f1a3403c4cfb957a26da268c67f035a13421e0c3c1018d2bd62498af499e703b40db4cdb8f2e22fca6d896f17062e040438b390fb2177c8234cb3856232ca666c09507ca421c75041a18342279a659ce3d1ab132ae6b28f1b1a8d0e461e483c704960e4264dc85d12e532363a08a9a991721fc43e88988dcf34ec68e969d0e5601a469646c98d921b145e186e7120d31f651b89a88243324c0908cc898f3198c33f4c679616280a631c3d306e62e0c5c08b871ea638ec58592f11b8625745d4846f212e09745734c5d85c601da022cb0700892c0604e863523ea0dcc0e58c5d007e2c043cd878f10ba26c480e8c5f867226a262ec63526ea2bac562847115ca2c145c08b910089315e2af8d408ae72bcc5ba8b830d861b04748857298a726840794c4f9356226218dc98b11310b766468b1d191500e601c82dc824f00e409340598072016418d435f807201641af4c4d80b235ea625c05918b9311e02c9336988701648754c418072016464d473d8072016439e475380721d4a2d9c0590b6502c601c80590161040601c8059020130f602c8cda977f00e402c8bbe918700e402c88c2987300e402c917e8a0300e402c850092f700e402c897a986b016401c8f789863016401c8eca833700e40cd4c2d80720164752403f807200fa560c03900b22b0220fc059083d155e02c855696bb01645ae42e180720b82615c059007241ea27fc03900b213fa5b6c03900b22db2097c03900b204ba613c03900b24a122b9c0590ae5308e02c80391b05307e02c9230983b01647b44767807201643b3423980b208e2247c059091d10fe02c843e88a301642284c1b80723c7a60bc03921f9304e02c8da2981f0164883436580b200e41b241af807201640d74c0b80b200e47604c0780b24b82602c059007242f24f2c05900722792600c059007255925fec03900b244225fcc03925612fde01c805925f92fd601c80591f292fc602c8f428ef7016401c877a97db0164a5e4be980b252ca5f0c03900b23c025eec03900b2434a5e6c03900b243e25e1c039229d2ea601c9340973300e402c8d94972700e47294b8f80b2484a22fc05908bd11d601c805908e92d9602c8fd896b700e48ea4b118072455a586c05922d52b6601c91dc94f700e48c94a51807201649444a4f807201648b04a0980b200e488649e780b249724efc03900b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2b54b3b89590f864c24360886d085a15ec9ac89a1106a0fd41ff8051022a44dc14041998ee6049c0ca8641051e3c5c447872f0c5e0ecc1c38937106a14ec4b78973116a118c17090ad13420feca098199013e0a0445f8c25236e01443818e8118dd0b864d092da851f0ecc09381950c8225447a78b81051e0b8439781810ee6413a170c9a10d2a0654248967c851f049c1d9819526022dd456d86411e9e2e045828ae5070e20d437a80f71d222fccb0c8bfb197509063d58b80825b19045c18b811d6638ec096911483870ce41704127926e26844ab8127131a1f02093c9a11a7234cc44081c30c82049ca1382410d461aa4635893b1fd23292120c127111e268469c8d3311022ed41208d1301ee26340ca93890abe2dbc6448e0b002201ec69b42418922070a093c069032a190409341c3934234e40e18391111d070e69c81c30c8209041478d1284833c5c4a8806904822e82147c6411e2e25440348195126e34cc4408ced100615945da86610c5a4f5c07b82930dfe1bf414789731412029421a8c89044e0bca147c62d11022e0c5c08fe315b63acc71d87b70c9a0a3c11c41c3876626844c68d39070e31ac320819507220ed44478f1712a2070c7a78a6d17020edc65f823d05290ede1e996ad08d24bc49258bbe87231bac317839119d90ed66768641209e223c31786eb07233fb490a4247886e2822104c5850b020b34627407d934201f2060ca73087d01f606089391a1a24dc6a4898d1ad2358403e8695134634f42488d53209e168c15183910fee091c1fb8b83192a24ecb178fe30412498a1c8c93b19620e446658373131a268c69e89391a1a24dc6a48d53209e168c3c78de3048d0e4603e893b196226344d18d3d1272343449b80a5047a091c1fb85a320e618bc6d78f8280fb24e403e898d1ad224dc093cf17014a24ec8c2407d931a35a468f89392c3e35840608d0d126e3524123807d024e20d44d18d3d07ee40e46a9823d19960ab41db930b0a0e31dc82f86a907da25ba156cae51d66384c5c18f470c96136c5b64127931a35a403e8d611272343449b893b19620e4463b80d9024e48041564127927203044c6893b196234341c88c7701b2325449b8d49048e347cb0f8d6118a235a403e83d7024e141c40e905f127226346b4807d126e0ab64d182ad12dd0e4649c80c1131a24ec6b4807d048e347c68683fd0d520e441da83e3103a268c69e83f7230a0fb496e8973116a355c82f84632182504c2938c9704f10fb65c18c67170d0f8e6b08937131a35a41f18d48876b0e444c68d61126e35a403e82471a3e35241da83e3a382354a1dac98d1ad2347c06089391a1a20743f887ed0a0e22d489291cc87230ff449c80c1131a24ec1238d691a3e358468689371a92092c4d195f71a7a530481c8ccb1aa620743f887ed0a0e22d43b783b500310d060bf8424851f491c5fc40c1927632c41a0839107de24dc6a483ed181a58bc1f1828f0182360449b89391a1a196467c8d49131a35a468f807d133e0fdc044891d1aa6141c6d043e3926e352467c8c95100e30341a0839107de24e4686898d1b02091c31786591ad22f2c6b088290d4e0f8c36c8d1f0c5248e43dd8bc5196a1e5465e864d15ae3ab40fc953d174918a63178b190c522c821f1c391131a24dc6a4893919f2360412388290d4e3254403834107de34346b48d5324021e3c57c83e287db0d041c883ef131a36041238cf91272343449b8d491ad208f46a9878f0ff20fb4900882915f21a9c1f1c3e31a3d0fb61c88d81068233e449c8d0d126e35244c6899f1a7a0fdc491808920e6347a1c8c9391a1a26346c082470c5e0d0449b865919f235246b48c77127632c45e480d90c9a2b5c6f4823d1aa63264671839107da53021c8c24b1cf24062060c9391a1a26346c082470c5e24dc1c880c112762f22060c9391a1a24dc79b898d1b02091c6a48cf90722325440386991aa635a48028af91a3e0d04060932319c51a661c889391a1a26346c082470c5e0d0449b87a517921a6436c8d1e8f4b03046718d811e5e0d0234cccf9127234341a083ef126e35241c88c95100e303479b8d5b131a3604123862f0cb235a4658962f25421e941fb8b1916421a9c314cead13822e946ea864c87230d0411e834107da24dc79b898d1b02091c67c89391a1a35246b48d53200a1fe457c8d1f0c521a6408e91430e520e42314ccf9126e35246a987f9131a35a4802893b19620d041f68f37127234346c082470c5e196463b805501b218a432695bd15ae2b744188de91b724f245e09414818324ec49c8d0d018226346b48d8100fa365464a89371e6e091c3178341196243ec572823d2c9d03066ca8c95127234344c68d81048e18bc1a08cf9126e35246b4893b19620dd46b686d90d3235bc6a990052a56141c3fc80c09adb0d0449b89391a1a196463b823d01b235b26cac9371a920a0c6ca893b2c5d365649b8d4919f2201c4c68d811ab624e412387a5164227044d18d0d07ee36d26c0c9a31272263449b8ceba16e0296052904e905320a46b040a580f602921a0c98d199624dc49c8d0d19f235246c08ceb192a24ec658807b06e6356c1a08f37048e18bc54d8b191e124062675c9a1127233ac78b8d61131a091c67c8939126e35244d1882990523432675c3b3050626344a8838724c120a61fb882919d5) (ReplayFast.packedGroup 6 0x85c2c88a00851f495cabf40a593463c5c49a807d006a26340ca893707662a8c641803712765b3c56483e91cee11dcac694c1049609d41478a8d0c4218a41d5840107ee34040528b6f0e064112147c07d006a18a436c8773024a048c6328ce70a9e0f5c0248807051e0a741fb8d01147a38ec4088a6b2a06166c9d64ac9926a01f401a8937131a314a551c93500fa00d409540df81be0e7a545c95119c129ce0ca8d66940716142c08c4e8e3b45f444c43c191962b220a9c11d22861a14297871d226a0f3480f8153078205fc8de43e187c22bd408e876b1d45274e292801493a3003451249c1a08613924d9c2dd0b0d267e11189b0932f0de44d8494d88fa419a493c4632045248e6218784923b4a9c2b3490f84de2ca4460d0872045223e3ed87df0f32146241acd5d097920c619a8c2c9053218c93d892a8cb7196c33141ff83fe08ba40ec439188506be46081ae8523183414847ad88de4e8a3d2c1a900351ba60ed90b48d53181446089108d4f012c4d689c88d4712542c8cd19085502861f38c9681170bac17280a1002a1644a3c808a8bc3214c42a879d0b5a178459f85868d3311e474546959116232a32ccb2503dd195639491588c53223c6964239a496262c11c44f79b9a58e21f5c6a1179e0fac0f884f68baf1ee42d7c39312b5168e299922c88bf042422f4565a45626a2293cc3f06fa0ee2280cc3f04c106760ce8c0689c3244c5118c1289233464211443f9366288221ec79b13610ffe26d87af00722a6a1fec235102a512a1fdc8db12550cde3c78e7b066e097a1fac37901fa032c8d64111927232e401a8110874b411c1d285850a010fbe5838b7517063f4c3bf895912ba27442da8bec87db38ec56a93b087c7283c04d43b7837200520a6c14d1a150ed61b98e208723021452d43498b021ba43604313924e12ba186c6f90ca90b8619c8c2c85bb26c455f4137a4b604da15ac73f0abd0a8e5a38096803b0074331428f8eae3b7a13fc4e1100e400a13ec27d04fe0d241a590c0806b268c01a423d8f1e08f2140c5d70bc626ea122ca970af908f631786f50e0624a444087f70aba2dd45bb8e3b286a3fc410180871f42116c1bf84db09c600344d68ed3190a2b0c4db88b70e62162470d41c3a39a47ec87b812683332dd47e98b9d04890606a90876c825b1bd47cd8f56824f473472190f51f5900d64c689a1006902967058a9712e602944b740f78e5e382c54b897306724f6c36181c51859029619c86c10d8607142f18c2c806b049c320893b126e06644a880350c5e10140528180806b049c37a83b3006a03dc5ba8adb1e1631cc0cc895108662dbc54b819512ae190449d8937025a492c2029093047a0294151888f12de474c46281a593ae3dca0ccc127006a03dc5b78a9716ea2b6c0ca864112760ecc09683ab0dea100478b888f195a18bc39786c312e625bc19c81c5118a30b207bc1950c8224ec1d9812d0dea2574980842d12a23c5c447862f01ee32b486a8a8881ef19041d9930112a23c5c447872f126e1bd43e1884112ba10e4216909d12b224ec38182b707d239dc23b95131c3e05846e48e05129a15f40d28af315aa12bc56d8b0506e259dc07b905518d904b637a8641170238ec56a8f4f12ba25442168f17111e18bc39786c302c2544a086cb8716163d5c6748753193900d649b8034813702bc0c8816e806b00d409381950dea0434447862f0e5e026c0cc8b9f196e3304661812d0f1e40443fc8ad715b63f4c7e5888b111a382c54b88cb12e60ce436181c5136d066609381950e5e18bc37a819917062e045c38adb1c762b5458589590f86257436086c30b5e21040c9830d01ee36d45d38cf1122a1e3c5458ac520da0dcc21e4199824e0654397862f0dea25bc45a819915ae2b6c54b8b750d8225649d787c283330654093872f12de1bd44d0872f121e22fc648409b824e043444780351342026a096ccb71b6a330204dc93b0fa20654397862f0dea026c096896f067221040cc81c31922331c56b909517c1070e37a895d12b20c344628703056e33046539095213a36a20ccc1950e5e1bd40968b7516f22b6c5858c911eae2e9c677855f00f6320204dc6f517062e045c38adb1c762c2c6488f57013504b61588f750f8504565c08f4f076504363208cea81ef33bc5dc8f57188d023e2c28038806b049c08a808f13420654320904f111e1cbc4ab86f5126e24ec15a8bad06e600d4098831305ba0f4407b8b1d117e0954a228bb91eee25bc5738889110e10ec5c3846f08e2310c4e990be81ef2ef462b403592ae0ad41b9872f0c5e1bd47da8c5b01b23c2c56f8e8d006a399c09f8ad71c261eb4185843b1c162c140e18d44811f1dcc49b881d022a049c0ca86410dea03dc4d0810d1276461478b808f0a4e148c096896f215a22d43f68ebf05d609e2096c641024e065449b8115134224ec8c28f17111e03dc40e86f5170204b471d86a906261c0c1f68d14811f11743f587f1042e22d447693ff132e023a08ac199022a049c0ca8641051e3c5c447872f126e268403d810d824e1bd432089570219066608a8127032a19041478f17111e1cbc31783b3126e20d44ab86f513420ad45518373171a2c0401f83f51a821aa415687ab160a280a08ac127032a19041478f17111e1cbc31783b3070e24dc37a877303322e0c5c08adb1c76)) (q (ReplayFast.packedGroup 6 0x69e01a81a68e8300d43a04989806a39024bfc035189905c601a81708d3f00d434f4951806a4a5a4a4c035202524ee01a8d9e927300d497d42f7806a0bda49bc035172d1ac601a86b08ca700d43294323806a0c8a29bc0350a6d1c3e01a870e926b00d48c548fb806a5a4a474c0352ba1238e01a9532907f00d4b12483d806a57f241cc035230d20de01a8a4a904700d460847f7806a3bea355c0350d551fa601a8c928f9700d469d46ad806a1ab23e2c0351ab11f0601a8cc88f4b00d46af47a1806a269a3b9c03512911d7601a8cf68eb300d468e46af806a1aba359c0350d651c6e01a8d0a8dd300d463a46a3806a20f22f9c0351aa116a601a88368b4b00d46a34591806a20fa2bfc035107115ae01a8d6a857f0afc1fc8054815b4b0c23f80ac89eb0ce422844918d821b1c0e38f6a891b222ca748e1b160a16a43bf43e9a19a18d405b9229159e2b4c36143d18a4a15fa034c0690c521db41d982eb23e610b4433816112ba15ec58986c4826f04dc3f540e98c6a50d2073c03501d2039c4a443b38eda25f483743a3809248fa19dc94309f906066de93cf05d600543b68180842f00d403486291a3a18d43738d65218e1b020c0c59b0be6198c3424111806a0e8c034848d0222085c19d83e9132206043148d5f186e264c39982e6874701a4797421780d2044424680950d460d1c9908217132635ea158c8212335085e0348111091a02543518343068e4c844c88759186e0ac2088c035091a0f34088826f030258046b28277203e4b9c0b0821713260ac601a8d5f03021ccc03486291e5e0b9a10bc03500d218a44c788e31a76431c9908a6b0e521db45b78d1d152e299a088c035091a0f1c1e6818100d2044410b8a0104ce10ac1d9842d0746371c4c782851a8e431c6498caf04521e82088c2b1091a0442158c48d078e0ac41e6433ba5ce0f4424842e7806a35946ac8d47192634ec65790791aea55fa0c0c56b226612340c083cd0686280419d8ebd05cd0cee2b59133091a06041e68a0106860bc40e8909f06763af44bf433b806a25144a1856b1ce605842468181079a44cc1a1828500d218a44b5833b002a3c4447a871b26421ca43ae94df284e1b0c5798ad315b62de46388f8f1abd0cee2468181079a15ac8998a0106860bc403a8069128639cc142896b01260d04374833b0b4a4c8438d87e9099a133c01a84f48ad712340c084a3078d13d66ac8d5f1bde3fac685433b9b8e13d46de42e784f6238c614880f264217e4a6e94ac8303123403481810b22108a0c0c069091a0b9c1e88343030240542124181806a01a424682e707a20d1c990833b012a5a8c70280730b4a264c6bd81810cf6250c26684ef0f961f14311892b2be50f4697382f100e23812173c48d00d215ac17383d08ad755ac1d943d1858e264c034848d07d24f9414283d1264222d43d28773024a005447480351ab2431c6a88d5f1f1e21c42b547738ee60a123d2d4e503ae392a3b9c1fd01f200d40348629178e356468e90c70dce34ec31a90cd15ca3acc56a94e90d861b0443f884915d63f4c05d8a0287a301a424683e927ca077c3b6812987ce04a2158c34305610ece21187a508550b7e1bc8a028563128c21142af8f9e25146c14285806a35920cac8650116218a088c3cd1d7a09ea079c0e1018d029623e83ab2642264c726937b0be901f65db861080f7260c5a54037806a3d3468e40359276268c4d08939022203cc29d80a512a224d41d9807d033e00d45a78d0905be00dc440880312220ac403d87f6822b0a146224111966a0f440888939055e327c4c680a512a2067c582877501e614ec4d08e6e8223268c6a6896b1332268449b87c081e724e407983d119cd03ce4c689371272044408a89a101e5045649d899900fa00d44d18d010ee633f40ca80a512a2327c202819f04de2e04a318eee822324e43b98111133201f44d18939006a33f40ca80a512a2340408a8ec481e72664079477393321dcc4d080f380fa00d407947f7814a25444d192948dc701a431446c98d921b8c36246d98a0e3a6a366c7391f9518868268ba8842b2e0c61c8f3083a3085447d419b9a4a0b5a052c939033624dc310899500fa302401a80a51312065478b81d119fe20bc8204621933224dc052807d006a24e44c680f288eb2c6c1d240a5927202921fbca4d03f5029605283d1806a0aba052c9a1014a26340ca87731346339c680812b19063424404819b1a0e3c5c3148ffd055f266403e40a593420294088812b1276327c1b98f170c42320c0cd8d071a123e64813419b934624e478b8629108202940888401126a01f41fb8035175634040958c830db2208c49b8d0312761e3c64f96cf06e60f4423a8d091322065415786cd087610e40cd8e5b1c76397c70a8aeb24c63d7c31e889900ce29144d58aa504222d7427282db18c60ce236cc93712723c5c49a807d006a34144c68195055e34043148d030fee1b649e790ad10da2046a748b808db3029408889391e2e18a449a807d006a3404682898d032a340c3fb83f71276327c1b9812b19060f44b678e870db2387c21794468fef22d446d882f1102342236cc93500fa00d449c812b1e2e18a4052846308fa1a64aa2819511da2ca43f98cfd0a0e2d7a213c42f2a8a109a078c7f701e117c62fe85f10f19153e31a8c330cd9029649c80a487d3) (ReplayFast.packedGroup 6 0x7f400a80f50a4a3aa210ec6310c663a3425e8aa9128a26b4a1f8b2d176e08747dc435b8f2e446c5628aeb0e521cbc39d873916762e0c5938e45185a557c198880110b215ec6ef86d30dbe5ad214bc7590dce5b9a026cc1115161fa43e285f30f2e00d45f9871b03a221bc2d287cb0f82095460c846308e211bc0268e33137a3c8c31786330c6218b439c8b27165e26dc4d4897f1cbe2ce47e78abd13fa3c4c163820125aa50fc0908f2b1cea043a026c7c110de16940e88c1908de11c43f485f304aa2fcc38d87c50f963a3440087ff182e52eca5b86f5183e013406d843b027d013643e887f1916123c48a898b1396296c39c93db009a0d6c88d8b83149e28fc14b4c1f81b21e5c43e86f5027e2b7c21d86330c62322c59a898b1eb638e49ed4c198fd217cc3e08255006a2b9c60bc945024130464b5886f0b4a25142024bfb858e4b520cdc33103352f3e07a86288cb7450c33f8bdf0cb52f2e07a842a8b770dcc54581110f81131e2da85bb0b72131c94c41d190de07445458375296d114649887590dce13d433641d190de2f3c5f9871b03a204c443787cb26460f9c23b86e708a21b8c5398bcb050a1bd41e389851d662c1c5c19051008911465f9871b0f961b842288b67130e05844cd8a7319661d7a228c7cb17e61c6c37081d126461b9c3ac83ab026224c449787c51d1a0a14088887114e602c45728b0517020fa48c683392342423c2284bf390de2fb64a185a483a321bc0e88bcf8f820dcca5b48458e5e0fba0e8c86f0b4a25145e7828510de16943e581d105c31bd450141d183a22f3ca1f8375151604445398477050a0eac374893110de16943e587c505c221147858a0392861c6a422c375151624bc3e58e8d15ae384c56d8e0b166e2c145ba904d12ba207c216896f08461ca41638859053315ec36941d1979e50fc1ba8a8b022229cc23b828509261ba4498886f0b4a1f2c3e28e8d10da1b7c4a1871b198a2b5c56e8e1315b6382c4df8b0516ea4684826895d271a207c2168389071a322c4b895130846262c0d58dcd064a0cd419587272c7207442e687e90f9e1fd414c42e194e60de41bb8375050a21fc4988e8d0e5e211450186c115aa2c145c0904d23420b844b94845850a24c4812843b16de24ec54b8844979f21bc5e5c93d0b491d7e498872f0ebe25ba122c24515ad2f263948988978f062400d80e2885310a474f81d097831f2c397862f22351e460c1842482a7054c168cbb911ce519212bc79105a2088c12b8a14977b1acc33e4bb98eca1d8400a4bb7879e0f5c89a86e8976b0f5c37440d78dee035a4c2c0f9023a476c3ac486f8f4617d62fa899b20e91c963e285f3006a1c94708462b9786241a066c0cd0055189e29286848beb1f143d2886f0b490ba6a1f8941287e0ba44c889452b79124e3e288710f490ba6436943f132223ac43285f504ee18ac24982e92a3e35ec4c282850c4e1e922fac86d132623ac0bc95511d0a1db42fa4bad8a322aa455689ad04b2260a5d5cd73190d0fb6375862f07d92e9e0ed80149743491c25c4b9f8eda0494aed4b978c5e49f49844b8d84ea335a5b6c9130b6a24625aec30b0029129638286d2805300a448d41278e56049a156c73f0559030631680c086bb12941ae405f80c2017a248c93109212cfe2978d7c862311dc1884195a79e06523b8d5e3167d1c860388c188d6b1ad43b8471f8d6a1c8200dc6b50035062635a81888db71ad438f45a18d6a1682314c6db0c511b5e36b8628962f59ac31440f581ea18a20bdc17b0c5116662cc86288e1b1c3431447118e2218a238ac7150c511b3e367862882ef05dc314417d82fa18a20c1c1830c51164e2c986288e271c4c31447658eca18a23aac7550c511d463a886288e9f1d3c314470b8e1618a2383c7070c511c1638286288b3b167431447618ec218a22cfc59f0c51165e2cb8628900b1ff43ba890312ae22dc72c86e30f41153600f852f08b90d7e481856a805300a41af41278dc2049a013c027188112363758b16883f1be424642ad8c6a0ab2060c7350181017e02f841e851f2014147425188de0942251c4a30a992d5699d8c3086230f9c188445f8dd62d52077c82101dd0d967af8364848f10d412343198216117a18ac6a10631062e1ba818a836b206418a411f836a047a57ec87715f90d2631783488d531ff43544b5380ea358a5a5c027197904067468100967f21d45a94b0f8e5e2c3a59ac029185500be410802e8b1f1ffc2c7402b8056309a589c029183d2c060158c168ed714ccaf2447f88fe43421e8c76b07a1028684380a095f31a845e74961903225820c7c821031d2b3e4108ba2959300a46254aa381224742546c68919b91c5e1ee942c8adf1a3c2b7469b8d361c5a533c82d2de5292e1f88dda8a731b846da4107902a041a185c68f0a71022e176808a84c70c2c1314a3d89de37da500c1bf18591b4e36986288dab1b5431446dd8dba18a224cc4990f4a17cc3e285a520b640dc6eb49a78f4a1f2c2f993050eb9268e3d285f30fd21ffc17b49a18b4a29cc2f988bf1d1a1c6c34f8e030c622d6c52b8aa90a321764881499992c656aa4cac7a514e617cc2d293f308d23ec2494c6f5125103ce33180f282273a440898b80806b00d4921414d806a0532090c03502411cce01a87328dcf00d4373498f806a32aa4c6c0351919))) (q (q (ReplayFast.packedGroup 6 0x2e0c5c08b851ea6021c71d8fa1173a244c488860b182609743ef83bf0a0e144407c87590d261d5c3414bc1879e1f04039943f07a61ba40fc8a73182a0634746809502420a0c60f87590ee20cfc2f9875d0ffa22fc288897117062e045c280871c763e843ef8b9d1226244412e8ca08ee34db447687590f8250fc1e986e90ee21a74352871b05462f023b8c8ed0eb21f04a1f83d30dd207e40498121079e4dac02887711702025c5e0477191da1f04a1f83d30dd207e40908e3b12b21b7c3b8878c983f02543498757183e23b45db4c1f83f20cfc2f9875d0ffa22fc4b892f325dd2fce43688a3114e2294449899117e630664d287ca97e729cc3e28121104e0dbc3e083cf287e0a141b983d30dd207d45f98c1518221d8476485f3006a39143cb92ef170212ac36f819f0af6305e36a817d151530562318469095e532c5454c118eea1b9c3ac89731e8a2e042168395086638ecb5c8a8b12b21c6c0be86df19e52fce397882f006a45ec76487588ee317b43b84bcb80ee05f436b4bc1826e2dfc1e586d2976f20543498c3b2a8e09a463c4bad87962cbe2ce8b2d8ea21b4a433d279073d17c63c686250bd617c44334b0d8d262c52577c73b0e7225b448c830711560e441ae4a958b2e1b4a527c11b03e2074c0e7876503c5007686c801c8b8f1a5c5b8811b00a2386419f801506d24fe429280770b8e15da51dc69702be37243148b7d283a15c2517c59d10c50d2e348883306de0d2c19f88e5005d268e419836f012a186c84c833e90ff2a5473d487d8c96194431784cf0dc615c48af8a7290df2eb45b4485982fa18a2424d0ed1e811ffe3ff87e88c471f143d282850dce41fa2ecc21b085a3a1a2c9c699084909163768167048a19222b0d58d2cc60f1a264c59309925b8403b454781ea1b5a263c8072371123e29784cc87971c1c385807686b709bc5e8430188de262a168c3d30dd101360268153092626741424153934a01360268152857f18bc360857d0b0a139c0c88d54809b01340ebc99114e5074636091ed0f01054e0268a730926261c142404d90de0134a5b410788ba4a0c0928716809b21bc0eb804d10de169440787c503a22fcc083830115160f2c764871b02a618bc0df86990542060c3b2814b8dba1b5c2e1814a854300542b0919b179506fe2a682d11dd1054e2d2880f07963b2443683870e361f2c0a987290e5e3ba4a5d887f10fa1bd434c81bf15b62dd44ae842d084a108c07a818316e65b5a0dfc6f5198a192432586e9099e1cdc157875d03fa134c5a5415387961c6c3e5835b15ae2c0c51d81bf17062e048c88ac515aa1e7c4248a4f0b4a203c1c387e90e361f2c78586c10dd2054c39b81210eba0afcb5e864923f6192c3bf8547166a2d2c2a282a0837f0d6c5818ad70e3625bc4b98339119e5af45278f0b0f0206fc4eb43cb92061c6c3e58e8d0eb21b9c31684c706b62b5c5818a4f1e8e087442e877f243225bc19c8d2f0a7a210c800435b9c162a6c421896e8603041c00042bf90fa52ea083c86f020e075e24994ba820f21bc2d2804d128a50fc40a8bf30e3607443e587c51d1a041c0eb87590dce52ec5d187c10c5a1bd410a885d158a210c79841d788c64d1c40a8ec9079600543e0846915160afc134858b25ce14bc0eb81db0d090afe40a8df90fe214bc0ff82350b1507fe1b782bf1c61041e2d29347128a50fc40a871b0f9627f437a821d1d9207fc00a87c1020e09bc0928bd0843b1f2c74687590dce326a0ffc7cb0dea0dbc2d2886d128a50fc40a8e8d1d9200540ff88b5108630e449589ff18761fb4562862304d218bc2e48b1717721b5a0ffc87f05063a344b893cb170610b4219843b14c62a2c247847b145e3eec37483d31cea07fc573404d90de169449e886f0b4a07445f9804d043a1f1438d85f3052e0c044a2943f050600d43e5828506b61f0423b83e5078e4c54969812502462ee497380150b3205f429586d3283213321adc7971d1a0d6c5c08e4527b642542378983131626dc5618c8b271a10ec06d8b7516ee298c8c88ac5167a0e7c5ad82011e250d6e37a887d10fe21c47468e131c7648f49c68c8b091e232c5888aef06b639149ed909508de26da1adc25b1d1a2e0c5c3808716162c6c72b880d0a8214fc328877f0f0e036439d8c4286032a2c43785a503a22fcc10e87c50be61e5c01a871b0f9624f414286f5128a50fc41f964308662ddc31986311eee4f2c59e873b0e72093e235898312fe2b0c9ab421d8f8a17cc5e0871a809b304454587e90f8a17cc3cb803517e61c6c0e8886f0b4a1f2c02683ab08ee0a5c33093230dd20d6c3178631043a416c5c18b81170e021c59c8b0b29a2093c4de8e5710020c0404188591829093e746824f1622322ca5d43018f8a17cc82d8b8716162e0459c8b83010e1e5c01a8e8d1346395c18085d90efe293e37a89fd93360a12180c51915522ab455e89831e2641341808b0c843b1c6c318863307562a2c3e58e8d0e761ce4425821d185a26a47228aab1706021c7918e57100212f210ec71b0c663a343e587390c621cec4258729052e4c8c3748477064a216410e853b100201243598f230cfa2cbc28389c3128a45a4a1f8bb700092166163833125b2108c142842d0dea4f2a10ec75d0e5218bc31886330f2e3a3410e8e57164e2ce442c8f130af62b0c36e800d0306) (ReplayFast.packedGroup 6 0x7d460a87c5031a1ba4746886d0506078434c8a8b033e10cc7c39605201a2e047a28b75038e0b3416a82d312e23954531898b136e213c4f98a2b158a08bc5ad80bd01bd07860fa836f10da12bc4d2842d088a247c4ad8f4515162dbc39486e7201a382c20e82c712e200549648034835b053c49e87a1127a0a140a787a514e61f04a1f83d30dd20aa44368121079e07e40d6801506c61c2c5c088b1095e118c0f048b1879e21b4a1f893d029e0a143e083d30dd207e415481ad002a04841b1870b17021e9453988b1151611a40f048b1829e24f4539886d050a10b44ad8b7916de2dd49a683cf287e1f041e986e903f20aa40d6801502420d8c3858b81064a1e941b984452996483c2e585c50f8a3b9c7a083af08e21ca43c6869d0d2605c438d87591c922b148c887710f3e1b544bf816101a6278a385ce3b033e256c545842d08f212ba0f0c971116a22fcaf185f2835b1f04a1f83d30dd207e449e8285029e1e945398373055221b40908283037207840d6842d12b62dd45b78f531c161c2c44d920f299606a45458469201a25cc92591651caa1ca44d481e3146e03e495383be8e17053c49e8a7310da0a140d6842d12b62dbc7058321269a1f04a1f83d30dd207e43d287c511623d042e585c50e521e3434e8693184e1c6a0d6c1210f820aa4a1f83d30dd2053c53987a5127a0a140f081f910da0f3c9c881ad241e01dc3e28a610b961c2c5c08e3b11c61e449c48a028e1745c47a08a8b0e521e443c680110d261d620d6c3cf0f8250fc1e986e903f20484154814f14e61e9449e828503c2024443687ef17021c2c34985330f9a06b433a470b8eb21c2c6c392dd11531e4454547ef8f8250fc1e986e903f238ec0cf895915161b7c0ba879119e64e2438d470b831a06e474688c7118a26dc3858b811c76067c5ce89591516232c37787908e171d64385846920ee2a2a385c973012e1ca438581770dad07860dc837310da118c34c81e11516067c2198f872c0a40345c08f4516ea3b9c4b88e552496459453187c5116a25544db85f3241e284c5238bb7031a0b3c3ac839f0e7e46023e6c11b0aef1a5c5b8414f930e264414282a90dc61f04a1f83d30dd221b409087a513261f2c14686e514d62de45858577029e1ca43b683631eae1d7441694030f9a18620a7c86d0f4a0f3c09082a90f8250fc1e986e911f6264c3e58577050a1b8c5358b771f420a340a7835106d20d8c25680150236078c3f785cf0c321d743079065122d1fbe45888f920ce2a9c4c088b5134d053e43687a502420aa43e0943f07a61ba447d89930f9615dc142814f083a005419e85f326aa1f14458880514ce1d7220ec1f11f76046c190961b03c5053e43687a502420aa43e0943f07a61ba447d89930f9615dc1468285113617142e787c50c321d7440285f3067a123c00a81f11f76046cab381e30b1610740a7461980a220b49f04577850a1b8c5358b7916162dd47598adb0dca1f04a1f83730f461d6431a94351286049c38d43538b961892154c86d17e60aa44c389930f8250fc14283d30f4a3a3437185d50f9615dc3ae8a030593183c3728a6b16f22c2c5ba8adb16ee18bc7ab96bd260e19248fd93b30f0e1cc41cb839509a6275c0f68c4314360d4c4d582c9142d15de3e0943f07a61ba41b986e3012a024c3d18121105a250c38d857711ea53222bbc6e10c5e01445358b7916162ddc7d08b751d662b6c04a85f3067e50d41a881270fa61d6430085250d2e15da0a6c051012a00f429286970be60cfc82a857721860d446e486010bd6245c36a814d169d0aa61548bf30eea35da30bc59d0da5125e028882d0c321a9482a90c321090aa65398bf30f8204841e787a5287e1f2c1b983d30dd207e415488a9241e0a143e28cb3092e1c8c2f989430e362f043f7807714c2185c2e28b9b0f1a17fc3ae81710a0e1ff4a0b47ef8f2e21b403a8369182a4bbc25586df0dd60a6224bca7317e6483c65987c511520a143e0943f07a61ba40fc83730f4a0254049886d02420f3c40a8c2b00ea0da43f78321182a092c13484af12e24bbc24b8b8317023d4c71d83bf210210ec4a186df024220543e0943f07a61ba47468a730e362f0437586fd184a1d6458685469857483c3e288a9050a2fcc3e0943f07a61ba40fc87a514e601dc53086170b8a250c38d8bc10f1a1a4c613c7a50eb21dc43694c258c5a0dcc08483af12e22e0c5c091911c760c744d58c1f973a226260bc62d06e63d0483f8b8317021bfc75991911c760c748c68b9d0212313a3b8c73f0ee12f0639487510ee31bac83f42a98f961f04a1f83d30dd207e45f987a514e6024c4368121079e01cc0388bc106a226744588285183e1d64154936b0d3a1a940b8871b0eba0ae42f9881511da1dc41d78bad0e7e2e941f68ae485733a3400b8c0f0e161d442ce8c1685530d4402882b905521d7491285f3117e1ff44898b4d1c163ac45d643178e7e18d42888316983f04843e5899d050a1f04a1f83d30dd207e41b98a730baa1a4c3ab8c1f0be622fc612846f08e22eb44a1871b0c5e4e243758b75286a2b6c3cd879923f625fa612c97125de2e1436f8fa10f1a180448b4c1f902a14c48544bc1933a0f3c3e08073287e0f4c37481f914e63054038818d06e62fcc3d28e8d10da048414188b1050a2f043fa882d267a1d742f988bf12e2)) (q (ReplayFast.packedGroup 6 0x14c41a945cb9cb6384c796919c860b042c084897e822b0aa4539812105061f0406f85a5287e00743ac85cb12721d741b987a51d1a21b445888f9114211c43a4901d02162e0c5c28fe314c63d4c7598fa1077e30fc48f88bf04c228d4519873514aa246c1ac8115060a1ee41cf924715b1247e09087c101be16943d2801d12720aa45398283287e172c4368735122123e630288c51efe391a458c86d118e4ea45c28fa11e4e1c02450c2a914e6048414187c101be1694a1f801d0eb2172c49c83730f4a3a34098886d131626dc4f98a550e6a2284458862d0c6e18e44d682230f722c645918e5b1c1629a45a7891b06ba0c14030914b073d22c654c8ac51b723e845c187b9123608ac1ae48a1826226dc3ac8e8d125a254456c8d8f021206344eb899d0eb21f2c3738d430f091cd600e875d0f4a183c380c99d0f95172e49c875d06e61e94746886d050a22b458e80190b96382c6c98ead203a391c9d4898b135226dc52a8a370e020e4c111822b12b609841ae8b75206a1cd456286370c7225fa39ac92d15b204241df896d0cd91c063d28e47131629544db828512721d74746886d0e020bcc3df84390876396c1ae88cb169e182c48d470193162bdc14289390eba1e94098886d099e1ac432984df09aa22c40308fa31142275c3808b790c1e1cd4a8b48b193163a3444c843b12b62dd47f18a630f720e7c3ca88a59d1a262c4bf80cf11312286436828512b22de45858b7514c61e9417c84392a6e22cc1cf85c501921b4c32f87290d3a3d5c3e545cb96322dbc5a68fa312b2256c1c9843b0f7e467426f81a1119641247928a57118e0d6200cc28506e61e9474685590dde1bc42e58b1916de3e8c4ad8899072600643dc810917f100664658019118e23144db847116c1172e7058ead0a25156639f863510820a143d28959288a50d476a8b6f116a231c46287930af6382c5ed901d0b4e33ea154c01d10da1b8c1548499930e264c242c2850eba1e943e586e70ab10aa606f801d12721d742d283cf05521c6c4c387a5050a264c49487ca85530aa423ac9930f950aa63468987050a1b8c3d2943f10da183c38186e515fe2dd45bb8b79116a3f8c7d08b0b1e4a0d44154846108c611f42428a8b00f2581480681670be605b40b582fb16aa230a230c981095e1ca484d42a9915a09c4190846108fa0a364c090ef0ed9026698189ac803b026400e80df130e22b20dbc6350dc2463432580f91525007604c8987079e048406f809913261f2c371853b0f8250fc1b987a51d1a1694436828504e21c0c3728b7516de2de47f18adb1d662a5c58581b7003a1a8434b871b0eb2085c37381c3286d06de14286e30f961b943818b79161607940f8849f11e23ea200ec6e300a241545b8801d0eb24dac31a848703be2a6c833878f0be5007602887a510da00f400e85f31a6245547f7828d11f6133c2b8867b26a9026609080df079e02644ce82a911d1027e4ce88ac813329cc29d87a5287e3a3406f85a510da1f0409087cb013e06dc04c87c51966254425c85cb0c5e18d439787590c8e3d04b72803d17062e045c285f30932021c56a8b391f42116c17d84748b9721b41fe82dd8a763a3431686330c621d6401e85f319b6321472d8b391fde1ee48e3822305ba4b9225cc37315d62a6c54c90d7169e2e0458c8b3d12263d046c387b910f6214c8e388ab017f088c5604099836e04843e080df0b4a29cc04f87a5287e21b41e78d8f0132228457c871b017e1c542e540bf8f9614ec1b98e8d10da18bc39786e1114617cc01e8759017e02749e682ad15aa12e457548a38f1e22fc88c45cb95f207d402887a501c2172c34b85771476575c427c67b0dad172e54587cb1d1a1d64373862d1d8a1a7c8368b83170a20847598fa12782476c32b83510212246c4898ad90c0e231c4db41b782421f0406f85a514e6027c3d2835f007a172c0db47a783ea1c5407041b78242037c1af803d0dce1d643e58a730f8250fc1b985a5079e02fc7098aeb12a21e9c6c7809903ea2be438d8f470c9a1b7c0648aa72ad206da2e5c759083b18b41fec93f0e3502fe5728b811e8239c43e283af1b1e476c57c871a813f1f2c028853b287e0dcc3d28e8d10da0f3c14288ad11d2208401e87590dce107405f94370e361a843858b8112de3b1473888b51516118c860809f058a0da445985cb07f91c2ea1b8e5b1c762bac7d1895b1ebe427431b806707262a94339c4e50f7902fe3738759163a1f2c29d83731d1a0f3c49687930f2a1e9c3398e131c7653a40368fa312b2256c7af909d0e36241c36f83950d4226c40ea86d70212058405f441d8f4a0a1458e853b287e3a34436841d0ce6396c71d8fa312b63c747af909d00ce0e4c552902a8ce724b45728b811c8e4254738937113520ebc2ebcaab241219ca20ec8ad050a0144a1f83730f4a21b41e794370e361a841e98b4f170225bc7628e71116a2a2c23190c1013e0b141a88369123622cc30083fd8b9e15e21e9ce5b1c76175a154c03d00a207e43528e0d26d6074c0ef82a9269a4e44a9b42a990421e34251861d272222ca070c17d1cc606dc070859f0c510786028905516e20ff46018523147906b63c88014829f1a5c02885770f9a057c00a801d0362386206fc2a90f461f0409083cf287e0dcc1e986e9029e29cc0d6836f1146229c4528893050a) (q (ReplayFast.packedGroup 6 0x21c56a8fa11196253c4838067123227ec5098ac318260ca403f83bf0bee0bb4459886311da17cc12c8e15178626c42c480b50d8d22ce2bd9479015605bc08786c70cca1b123a6c36908860b943a648b183f2228434c88b108864e42458c1f9079622b42cb94cb01c201da456d3c7002a1d5436948a18b3a1c845d6487b937622244438085136e296c46583590876349c48c474b81061d2a408c18303c51f9e01193cf10c616742cf85970d32005439ad4cb0681179e46385e68e234ea484a85e712dd1afe84e86fb22b91a6e9d4909512de23144eb45eb91da28ba2e8c81b21d1173e25488628b97014401e86a503a64daa0f0c1f90d4a0782017c02f0126268a2d7d5a9075a25c22a2c8631b3a12a62cb807686434dac0ef81dd0d3601dc25193908627071c4db8bbf02da1afc56c8ac4861314cc3f342d183063bb40ca4257892e053a076c96f1c5a1dfa06fc7b70f7e1e541848b12803b0aa400e899105a21f2c12b82a9003a266c14280df287e169443680ed06261c6a076c121055200744cd82d114e612a43e58285287e0f3c06f836f064221b43e08545112a428c0fa80ed182a16bc7a28973085a10cc5c08a8b29d21c4407045af8e521cbc38886d31d86197a2a2c121055200744cd82d114e612a43e58257050a0f3c06f836f06421d74a1f8e8d0b4a21b409887c10f8a254428e854516322c846dc8fe31c162c2c5bb8c391f463d7c84e89710a9711bc23889de8a8b400c3de87f50ff2086c2f982bd215209a4136852f29ee039433a451d8f961d741b98e8d079e1d643738725042a206c28e44a985a21f2c12b8121055200744cd8285079e037c1b783210eba1f04a1f83731d1a16944368991124a29cc189871b0d1a1d6437384a90f8a254410a851d958a3f8c7eb86370c721ef410d839304460b147a289ad008e11bc238854b136d12a63ac886d079e225485181f5182a30444088e7086271bd478e8b751fc62b6c3248651125a0e5c3de42d18552269400e4257855200744d282a9003a264412b40e981d21d6212bc3cf02420aa406f801d0f8250fc1b783210d621f2c3ae85a509be133c4cd82851d1a21b40988a73124a095c34683130a3a16bc85187c512a212a449083d305a22e0429e9147212a1e1437d8c4289531a343fc85450be64fa49a38bb9095116be03981f501da305432f897310221c4228ec0df079e0484154801d06de0c8435882570d1a249453987cb0eba1694394872f095217cc3fc91290a0e4efc16890a30e221b4a254d0a917ae19fa189c0df079e0484154801d06de0c8435882570d1a29cc3e0943f0f961d742d284df099e266c1428e8d10da2c145818e3b1672382c7d18959213a29ac84a80670dbe2b0c32f80ed21461f144a8881f12de44ac428425794e60f3c09082a901be00743e0943f06de0c843e5875d0b4a137c4cd82851d1a1d643738257160e2c145818eb31c76382c66a8fa3213a39c419c88cb075e26dc286867084af1b9c3ac8a73079e048415480df003a1f04a1f837306de0c843e5875d0b4a135426f899b050a3a34436825703ca07d46a58785214615143e28951042a24845628fe3120e18e44cf87b884af0aa406f85a5003a04844cd943f079e0dbc190875d050a1f2c3e0837314e61b9c254851d0eb2135426f8e8d10da04c418984631e8a39c45af93e3087210ec5c18c110216042448388992146310c4d887c52476095c4c5451d8eb221b41e7853f0a7a4fa43c281e50626118c7388c111702428c4a883d289531b9c3ac8a73079e048415480df003a1f04a1f836f06421f2c3ae85a509be266c1428e8d10da04c421684a912b63d1460a8b7516de2de41d7846f08e222547f18eb31c162c2c33887c50a7e451c43d86fb13bd0c86028883327820c7c16242d18552007449f828501be25443e2943f0b4a21b409083cf14e60f4c5938b811e6a17cc40d90a91d924d1c2978bd7002a19fc33a872901ca25bc1348e2a85531f04168943e822b396c08a427397062e047f181159c7616bc3df409f8eae339200ec1150cc20aa453980df003a24e43ae87a50262169443681210506027c4968273133a1f2c307893f0e361ac4318916f0f6e22fc4628b21156e3e7c2a9851d009640b44e34273813e24b408a82a914e6037c00e89390f4a50fc2d2886d0f8204841e78285115a23a41e98b810f4207e43498321098a0d4c2e584cf04e64d34a9b85d10e0a4e441b48c150d3225cc54586bf2c0909ce262869303f231fc3c6865f002a1ca41b1826d12e6190c231827301c9172e49687b71fe236e436f8b7718fe59944ad8015151610b41b18699095d0c8608a869303f224b406f801d12721e942d2871b0d6218bc7f8874f0dbe1e3436985eb06a5027e08a82a914e6037c00e943f0b4a1f0409083cf013e1e8400e875d0f4a0f3c09087c101be1694a1f82a914e6045404f87cb0c1e24e4098886d050622c41908ab1169e2e047939095118a262c49f89c70d6239fa190c0df003a24e43ae943f0b4a21b449f871b0d62172a04fc7a503f21a4c04f8841133a0a1447487350e3613141a983212a6e22cc63f85c50b9e0054247865f17620392190c86d05f201d41b48321095e305434c8a8b033e10ccb329605201a2e047a28b75275239540e38fdf1a4a0b6239ac75d0f4a0a144748fed0dbe1bac3a7867d0f1a) (ReplayFast.packedGroup 6 0x2d3c59380190dc61d743d28e8d0f8222044018f8716ea2dbc7f180790be60614769878f1bca3fbc4c6822309aa18f44dc897f08ce581203cc2850f4a22043ae880300321b8c03c809f95fe11d203cd43f15160a143d288811f0e2dbc5408b751fc61d7440187a3086600643718e8d003a0aa43e08121079e22d403c87c512a24e3c801892111764d0c11184d517fa58142338e510c7a25ea03cd43f15160a143d288811f0e2dd456d875d1006067c5a78b050dc6264c0bc88650f961214163860f0dca14e4792900d0e360d44231868d08c23c4403c9567200e132c2d04019850a1e943e0943f06e63a3400e82a9024229cc3d0877503f2045445a8cb3117e231c46285f3034205c42d2888105e600643308693013e0aac5458469033e10ccb32960517023d141898b7485571a4c011830880330a143d2888110c60f3c3ac926b00321fcc3f38597055621945458c15058e4032179c86327ba04dc3f68269016909ce349830884b311a48064171902a05c20d0c7f5127205c6431833b0f9e08d49ee80b5026d04563d08a73050a1d743d2943f1d1a007415487c102420f3c17c86df022a1fd43fe89390be605c44a1871b0dfe1bac37e88cb03420efc12c897083430484154801d12861c6c142943f1d1a1f041e78b81170e067c54588b103421f14394874f0eb230945684259850a1bac37f87a51d1a0a0c234846f15160964394896f17022e1471d8fa1056e304c458804d122d096636f83910343250c36986d709fa060c3e78235253a151a0b8c7fd0be61fd40fc8285079e2e744448b7516ee2dbc7598fa11c1625bc4b88d870e52118c1d78a8b02e2245c1a888b3182a12bc12c8073099105c630085410f1a05c4349866f0eb1045617c86df05521e840fc8a73050a1d743d287c1287e0dcc746801d02420f3c08a81a108722e74444903516ea2dbc819830314c63acc7058601077e0e7c4b789711b0e1ca41d78a8b0f1a1a740b886930e362b143ac86eb01a6142445889ad0f3e1f120d0c2a914e60a14a1f801d02420f3c0d08b81170a067c7d08a8b04e624440268391116109ce142943f14e606845c0819f15162e147d08b3917060aa400e87c102420f3c302860b04e60bcc1c8c6eb14050bce746806715861dd414287c1287e0dcc00e82a902420a0c1e788b113ce1f1402691912d2e161c609832710a909ce141843b0de209cc1c841a18dbe0aa40fc8285287e3a3400e87c102420f3c9d4896f12e2361c3948a8b0a7a068430083bf0f1a232c34e86ff0e35068629e8e8d02620a0c17981a08a7b1bf450142f388761bc48198273916201320d0cc1316ca232c48c89c91a45045617c82a90f4207e43ba8a73050a1d743d287c1287e0dcc746801d02420a0c2d288e9110209cc8198911072a0e4c21c843b16a22d3c5a68fa11fc604541e98e0b233a2f1426f892d0f2a25bc4b881a1120e1ae41d789d9136109ce14288810dbe1dd43ae8e8d0c02181430582f3072210ec21988cb15160efc5c18b8104e63acc1e986b10ca614f44a8869d0b66008c3c6908b0a661d621dfd3a912de2e4c4b8439192b640d45b78e0b275225c41ae847107210bce142888108722e741158b6f05e6382c358896f0d3a290a17cc7a114e60a143ae87a50f8250fc1b98e8d05520484141891f0c0a182c1df85a5064622044ac92ef16ea2ddc23784711fc6298c7d080851316244c52d835900c20be421c8303187a0e7c26786b101921a7469443bf8f8250fc1428a7328622a2c3d2801d055204841e78925077e1fd43fe890d0be61b1ca228259046a2a8c1348e5c877f1e9453989250c16181414287c1287e0dcc746801d055204841e783bf12de41fc49d8b8317021f1421c843b010e2b54363890700ce2c6c70a8ac3178646fa1dfc7a514e6249430586050c021f04a1f828528622a2c15481f91d1a007409083cf0e521cfc3a287590d261e344cf874d0e321c6c3638683077e2c9c5958e3b170a2e7481293a91b0a25c2341c3ad04ba4bbc9e589b7111210ec46543bf8c5e1ca430583730fbe141c7fb868315ae2b6c07c8e0b1b262dd41df93a9173a40945b246c78f4617cc40a86c6933f0a143d282a90f8204841e787c5009a3e3c9778b7516ee0eb40438fa105ee244c40a825906a222ca492c60b0c0a1f04a1f828528622a2c15481f90eea00740908283079e22c43e2804d1f1e41fc9778b7516ee1ca41d7846f08e23acc7d08b3d130602144f28ac314b62494b4b835106b2305417d870705322152492c5410a1219bc2c3892d10a1247e3e0943f050a29cca188a8b05521e840fc875d0f4a007409083cf00fe1fd43fe8939100617cc36387c5009a3e3c83f92ef16ee1ca42318fa1122e0d442578c15088a22cc12c870709931b4c2648546916708d413482bc8d8f17cc142943115160dcc74688411162008c43d825912de24eca228b83170210e421d888715aa253c0338a130d8d21ee11a826924091b1e56185f304b202d43ac86350d821b0c56284c30b12294c0408329800e05ba05ac6930a6602d212cc7290e7e1d6434980b5961a31e203fd431151607e47468131050626ec02688810b4a22c43a6807f016a2e045c28e3b1f42458c4ae40b5a75225bc3a2874310f501fe4dd804d28622a2c4388889110e0dcc74684630d3225c49e585d517062e045c2843b1ea6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16949e084ad064624fc03c871b0dc20ab40db8daf0a250c8e3e0943f06e61f144a8884880f301d40d6859700f10bee2d287a5287e1f043e2804d12a232cc25c411592ca261c5398121055200644ce87cb12ae01443d287c1287e0dcc2f988bf022a1ca439786e70d2e24fc38d86d3283a17042cb85790c3215c43e2804d12a252ec3fa850705ba505a08ac5f312ca261c53982a90242006402887a50f8250fc1b9801d079e04543fa882d0b4a0cec19182fb099e13ac2e085690eb2191c184841d0f8a4dac5b8869f26b2517219dc8a30c5e0ff2191c5f3130e50fc1b982fb0eb2107488d87c50b2e5492184c98702420f3c24f84ad127e0be438d92d90c5a1a7a17dc5f3130e01cc4ce87cb12ae01443d282830cc224fc164849f095a0be496c8a8b1d2211a44ca8b83170a2e1c0518fe31f422c2c12e825b13410be644f9222828f37240a384250d022a2c283899485931a5c02894250aed04564ab94b9022a261c53987a50be622fc03a807302420aa400c899d00a21f04a1f8373079e16941af93c10f1e127425384ad0b8e24fc3ac871b0c5a3ecc14b869f0a0e1f1421290592aae03d208ac5f3130e29cc03a807302420aa400c80510f4a1f04a1f8373079e24f42d293c11146129c25686350b8e1d6203cd1ff10d2473c160401980321c0400c83fd00f229cc3d280190eba1f040ac89650229076e172963b0d321b3c3e441598e5e18bc3708f57160e2c145818adb15aa382c32486c11e8225bc38884dd09a6178c8674115822a01e45398019003a0aa43e08121079e056400c807914e61e944ab875d0f8a32cc71494ba82b31dd40d68a8b08d2259c2f58641127a076c358815883b70d8c47789992cda4f1c257859703ea01da0acc641002a07c40ec86d70e522ee40ef89730eb21aac5c1862d02b22b6c92a41d983b605dc0ec86d3272212a20d6c44702db1f9c01188ed026f1a640d6411580f229cc00c89570eba1e94a1f8e8d003a0aa409887c102420a0c1e785f3133a1f2c08a8a8b088e24fc38d816d29762ccc6cc87c50eb244dc09b86e117721b4c36b859d1202065209bc60f117e0b2409b9305160e0d447ab87870e521cbc0f286d3095e0bce2ce869882db183c45f87fd12ae50fc74682a902621f0409082830dbe05b41648137160e2e0c7ab81bb95de25c209bc8bf0ffa183c1648307260a0bcc56d8fd7010e06ec8fd8b1b01b604dc51184d70d4e154a164c60f117e1ff45a88b5715b6021c0dd8b0b23f6036c7ab87870e760b22179c60f117e1ff47938ab316a22d5c39d8adb010e06ec58591fb01b61e1c164c1a1143e07b20b6c8bf0ffa3a344208797009a449c793873b16a22d3c043930f02d906ee0438adb117e1ff48fd864b125a449c39d816c822b1d7430785f3117e1ff44ab87c1287e0dcc7468121050611a48b2901b17062e045c2804d15b6021c5418fa1108224fc58d9305060e045438d84190822064c1ca8137030b1bcc5118650826f304c0c28890822b406c48c8307009a0c9c1ac884122ee0b6203cc9870033006414287a5003a01e423e81150b4a0c8c4408137132601a637182850eba1e943e584850dca2bfc45a89810e5201a209bc2850f4a04542d288810646006403c847d0dc61d74a1f8e8d02420a0c3e2895112420f4c5a789930f96183c37287031fce2bfc7928ff116de088c45a88bd11760d6426f8a971302295452c8c130e52262c5e186bf03761b0a08ac01900f20a143ae87a5003a0aa409081150be604dc3e2880508e904de4c9812d0e9a17cc23e86e3050a1d743d287cb0dca3e743ac876d130253bc47880a903e2046c4bc817500ee04dc7b381678dc6174c4a186da826f1704279935902fd04b617588f310c9045600c807908fa0074090833d102a045402688eb02f2419c3b68136822b0064371828513261f2c3728121067a1d743d2943f1d1a0aa4098848514d6343c5bc871b1616059a03cc01913261e94142801900f2169408a8151025a2224090833d287e2a2c0cf8b050dc61d7474682a902621f2c24286e51a1e1c6c0b3c72d05910546142943f151610cc17986e2825b50fc545843302a2048419e8475287e2a2c0cf8b050dc61d7415481310dca4b143ac8d0f0e3618bc372860f16de2a045ba8a6315b650fc545819f160a10cc7468431276604b43c389491885054609088150dc650fc00e821b072e1f3c4a184cf13261c6c3e586f502a24c2208ac285287e2a2c0cf8b2700321b8c3ae87a50f823a3400e85f30ffa04540268887111221c40b382fb116a219416382f92cad0bee545819f164e10cc1b98b1b05f2595c96b968506620eb42338a47239226da17cca8b08661b8c5438b7b05e7381c23a41a1963605b43cc89b082db2c6c3ed87d904ba13fa0b3c7fd02d6059c0b688cb120e230c58d89b10f32142c3ec41158f4a1d742f987fd050a50fc545819f169e10cc00c86e30f820dcc74682a902623e1c3548b75022a4034b0281a106660c9c81a41a182da05ac5318433136e26a44fa80570f3608045cb8866822b50fc54582851f0e2dbc5408b750f4a067c5a7875d0be61aa43fe80790b4a2c9c21980190dc61f041b98e8d003a048414183ad08ca119c17b898b1352295408a965702da015c3cd8b971405015e5e18057136104561638865116a40d417d835880f30a14a1f8a8b033e) (ReplayFast.packedGroup 6 0x60443141b18be61e5c3e288f110ca218c0c0889f05820b0c1b192bc833307c43e6419380ea0f3c09082a9003201e453980ef13261f2c37182850e361bac3d2943f1d1a04c43ac86e7028e4c1c1ca895d1ee638ec0f28ae5036d051e56b8e1315b63ab4582819881df01e45398943132601e453986e300ea0a143e586e50552048400c80510a761e943e0943f06e63a3400e83cf0b4a22043818b7516ee2dbc7f180871f422a5c0778661007a45542f9835f06c615743c78fef1da6086c1119435096e0aec31e824b10fd03be37182850f961b94074821712a21e3c2bd81790be501e603a8285003214ec3e0943f06e63a341548121079e25ac03c804d196603bc2d288e912a200f43ac81470e3605343e58f310e162e020a6c6a115f200f4410805103f20c8470641478552048400c807512d603bc474803d0eb2208403c89510b4a32cc02687c5050a1e9402887c1287e0dcc1e782310ee250dc56287cb16ea07e435285cb11c64dac251879081df01e4659804d0f8a01d414287a50552048400c80510f8250fc1b983cf14ce20b44a1871b01de41fc7a086f50dd62e043e58e3b03f21a9458f814711c64dac03b94cb08f61fba077c82d14ce0144a1f8e8d01de1d6437387710c5a07e43528b1f03c241549b580770be6074c0d88c0f115103be29d943f06e63a3401e86970be605343e581f920aa03bc0d982c8829b1e5c9c086f50e761ce45ba92ef286a2fa4043846f106a395a0a3c1f9079603be0a6814e80f301d414282a902420064028801d079e01e439480ef0dbe051c4a1871b0dea1bac3e588b103f21a9470695d70dad051e07786df00f21ca403a896b0552048400c88e9007a1d64373873f1c1a55a436b40ef80f21ca403a82850f4a25ac00c943f1d1a0aa43e0812105060f3c07785a511d2220401e89590eb21b9c5b7873f0e8e1d240fc86a51c1a382c82a80f92ad24ea406489b7135228dc0a3871b0e0a1b5a0a3ca0f12b22dd47a98a6315b62dbc1b9862d286a193c56c8ed10f5e2784a2c839f032605ca077c07900ea006400e82a90f8204841e789430e3603bc01e81e10dcd03be3d182850f4a25ac29d943f1d1a0f3c2f988bf28622a2c07787a1105a250c533805103f21a9458f88b100ee3ac424b814f0eb103be1b98b831702021c71d8b9d271a0adc4ae8899120e0e548168aa1022a12f44968b1104b61f8203cc84100ea0a143d2896b003214ec3e0943f06e63a3400e82a902420f3c03c8661007a23a42f987a3128622fc38d896f17062e0456d80871c76067c5ce938d056e22644838a0d148a40b455d8aa101de1f2c37a893b072a0e4c08a892d0c622c4412d82110fc20b6c0418518822b2b6c56295af0c9d03be5458ad5108222c431786eb1c2a1234325407980ea0a143d2896b0552048400c80510f820f3c3ac807903f21a94706936b03ba077c07786df0f1a187408a85a511d2220441084a3272201dc57c87ef0e362e043758e9101c22a2a08ac019055201d414287a5287e3a3400e87c102420f3c0f089430be61c6c31686eb181e22c454540ef80320aa403c86a5024201441e781f926d601d414287a512d650fc00e87c101de22042d281e1128617ccab7871b117e50c44b78a8b17020fb445840ef80f21d6403a82850f4a00643e0943f06e600741548121079e2564a228b6f116a22fc70585f31d22078454585a50ab21f9a03cc75900ea0a143d2896b0552048400c80510f8250fc1b9801d079e1f2c03c86a1128616944748881104236440ea80ef12b21564a228b6f116a382c3f38e91151503be36f86e50bd61b5c0e7801480f31f2c3ac8075050a1e94a1f82a902621f0438d862d0dea00fc32596bd072a3dcc4ae8ebb0d3501d61548121003201443d287c1287e0dcc00e83cf12ae26743e5807508b201e42d280ef130e29cc49f871b022a0bec0a387590c5a08fc0ec83090d3e038403b939105ca17dc34c41d9933a1f2c02888210d1606b40f88a8b03b211a4314876f0a0e13ea11fc3cf0dc240e415685f30a261a2c5c181f115b606da0a3c2fb0f4a00f42f9814702b718bc45141478d2e01440a381f5047e2dc451d8dc9109d051e34b803d00a201dc1648369093e0be47d5814710d2056c2cf866285f71f2c02887290e5e1b9c36986d70d2e293c2ce8dc90cb6005411f91372775045649f871b130e29cc03c85a502420aa400c899d0f4a50fc3e087c5009a2544659823106460bec08a86e684631e94317862d05ba1d6408ac03d0ad503be49f898714e61c6c03c85a500ea0484154801d0032267402887a50f8250fc1b983cf022a1c5403b836901de00f434b82c905f207945a9823106761ca432d433b824201d438a8077003a0f3c154801900a20da403c80ef007a0be45a9821b0b4a17cc3d288bf06be1a5c52786df133a1f2c19d896f1cd62e0c3008fe315b6021c8b3887c867700744b583230d3e0cec2fb801481df048403a871500ee0da44b5807908b20aa400e8019133a01443d283cf0eb21b9c31683231f5603bc34f82f903b717dc0ed433b8e2a01dc04a81da81df01444108d910bd615b400a80ef1f75045636f87cb0e5e18bc38f88a303ea06cc2f98aa7007a03e43ac82ad00dd01e64ab94b880eb24f415480190242045401e8759083a00744ce86e71042261c53980750f9601443d287c1079e)) (q (ReplayFast.packedGroup 6 0x2cb2154c0550b520b1211fc24b10721fe44de4231881e197a104c1cd276d079613a877883bb3a344d4897f10962aac85287e1100214620e7c931081a1b0a0d8c841009a3a34428820910a5064e42087a514e632cc799911717062a2c7f18ac524da0dcc3f48e970f8105b63d288030f4a3e9409bc98714e504a627689dc80e711dc13a83c502520f3200fc01f2162376403985a0812b007c04a936305e1048637487c1055234d4a1f410b809a1f1453985f3006a416c3cb95a91e6a33644288fc90e760cbc25d861481df215c42988cf0b0d039615d82bd10660152067c6eb16c501d61a688ff068e4b52022c44102d900be0118136803b22d43d28cb3117e1f9c2f9401980ea039437387cb008a1b8c539812100320dbca1f801d05521f041e780cf00a200bc419834b0d220cfc49582651336180430f828501de29c401a40ef92de01e45c38a8b1616532c3c281e51c31033e077807501ca1b9c02286e314e61d6400c87c10eba042c45a819311b6033c2f94193821622d403a80e50dce01143718a73024200641b7943f05521f040a981930be6374c4b78b811c76266c142807912b62a2c21681b0832701143718a73021622d43ae80ef00ea03943738759019e1f02085c75d01de01d407286e7008a1b8c53987590032007415481310f8204840c987c5021617cc01a80cf8a223d8c7598087019e19c2085c1530f961d641b7943f06e6206c4cd892b050a1804a1b871b17da1d641b987cb1d1a085456286390dce1d74759828b1fc6147426f810b0ce2143429f87b907a6088c5c089b1212a317a085c3af021639c47a28b87087210ec58589228327006400e81210326039402286e30032266c142875d01de01d437387cb14e61d64a1f8e8d003a0aa409887c1024214440e787f5104e16940ea81dd160e2dd45c18fd31f46152c73841dd9d66021c651867081df01d407286e7008a1b8c53980190f8250fc1b9801d05520484077892d005e0d2c34885f3113e446c43287c481df006409081dd0462209c077423181ca0114371875d125a01d437387cb14e61d6400c943f1d1a1f0445a896f17062e047598e3b1e0e19b414585f30212236c3e289fd0f3e37ac186909d189d03be00c801d0242266c14280e506de24ac93d81dd01de1d7449680750dce1f2c02286e314e61d64a1f8e8d0f82218c3e2879f0f3a0854759866d1e960c143698629064a17bc5d341dd8032007409085a512a21e3c3fb81938be6318443140ef8dbe03ba0c0c03f00d903be00e80e5008a1b8c3d1892d00ea1b9c3e58a730eb2048400c836f0f8250fc1b98e8d055204c4a5d8943007e1c6c79e885d072a3dc407640cf87621f82022c01913fa01d400c89030f8250fc1548131132229cc06780e50f961b943ac873f0c6a3a340228eb30cae144c5c08b871c762b5458794e9161642746e1834511164652072c9a50031033e15487c1287e0dcc00c8075132229cc3ac863502622b144d2804597061d6439f87cb0dca425402240758032264400c89a5079e0484154801d003201d407781810be6266c142884114e61d741b7943f1d1a1f043e58193039e1fd441385a50f1e1b340ea8061019e06dc0729095136e232c7d1888d04563f92072c01d03b200644cd828500ea50fc1548b8317022b6c0cf8a8b279e198c07a80c70192039438d86b11c7d07662cf8862836f11bc46a825d15c5033e84e8b6f1c161eb484e8b6f1c1642541b9878f16ea2b145318fe30df610ec0c686cd0cc226dc4aa81b7178a0e7c6f380cf0c7d06de5238841059e15145458469201501863c786cd050a0dcc74686e50e5e3f140db80610876409449d8b7516de23545628e0b0c7a18ec84a897f136e1e2411189ef148e0b6a0dbc72f0f1e075436681b716ea2e0c6e1909506720c6a0dbc78f03aa3f8c0db888d04561ee20dbc3730f1e2b147e28915120e06dc5268bc311aa0b6c111825b142907567af8d752685074e12d8210836f1cbc417896f036e2e0a0e7c36f105106de043878f0ff2222c5628b1b0c5506c623d8fba8327266c3e58285116a3bb446f807903e2046c5458699095e10b40c981e303061b94397893a83271f2c14287290eca1b9449d418186de206c4d2814fa2e616fc88783fa81df29cc00c82a90242054c07789a50f96053c4cd82850302064c45a8dd311ce20bc08d847b177220420c9c121003203bc0a7881b1876252c34c90e51f5e162a0c0c1f10ba1053e090801d003203bc4d2815314e601d43e08a8b08d21f2c40d836f287e266c1428079086658147e28f45116a0584394892b18c21fac36a85c9221d03be00c89fd14e600d42f9801902a61f1403a875d287e0aa409887c1183203bc2d2814f170238ec1708958829f20bc3cb909527b625c41d6846f136e262c55e8a1b05c225645bb8b3d10a238ec9ed8b05164e56a472b85410a161e1c83180630b0d03be3cb87f907a62c9c5c085ae80eb048400c836f287e007415487c1079e00bc419834b0d22066419f94031256227c132964b1322266c4d1861f14e60a1403a94a910ca00d403c8423151501e60cf908c80eb20cc533894300ee07d40a740198f8250fc1b98e8d003a0aa409083cf0f4a00640288075050a01e453986e301de1c6c31786eb13261f2c0c98661007a17cc11e85a5105a06640d89643286a2a2c02688f110ca) (ReplayFast.packedGroup 6 0x261c49e87a50b4a29cc0258cb30f8a1f2c49f871b1c521d74141804d0cc250fc74680472a4e14742f9856b0dd20bc45458375037618cc318857716322b5c5818a5f081a302a023c7a50b4a29cc0258cb30f8a1f2c49f871b1c521d744a8804d0cc250fc74680190f820dcc02385f30ad6056c0db8cdb09720b7431986310dd232140c28f810e7625fa023c7c106e61c6c2d28a730f961e9401e88210a521ba406c8ca90aa614a44c480f91e0a1b742bd84fb238e011c59d8a05028106167a0864717022e1c50c8b0b29a22e62025c93d00961f2c0c2893f0e3629cca1f883d088e4c8c20885090dd22b5cb3b4185a87e012c3f485a504521ccc53987a500321f041b9893f0e3606142f982550f1e3c6473c418594e6012c41e893f0e361f0400c943f0fd2169411487cb0f4a137439781590c5e1b84090875d0d2e14a40c2811702361a020c2c5290e66477c125842f10d615eca0e8b7d0d8215c45798047147e0a72025c93d0f4a29cc152890f0be622fc1d5893f0e360a0c3e5943f0b4a15ac3c7856d08222a2c0c281fd0262147408e83d90eba02b453f860f17722734342804b0db107f6a1f82a50f9629cc49f871b121e17cc2d2856d08222a2c1ba878f0ad61e941f282830cc23a343748535037614ec31986310aee2c6456b8b0314be1034605855710da2c440fe822308fe1eec5dc84cf041a10540918627210d103606c86f708625344328904d04461ce43da897f2496116c5c2418594e60a94a1f87cb127e1c6c48785f30b4a15b42088a8b0f1e15ac3d288bf1d1a061428e811d0eba02b48b786cd1772220c442851314ca2e148c48a0912e10616a1f82a50f9629cc49f871b121e17cc2d2856d08222a2c1ba856b0f4a22fc14186611d1a1ba406c85350a7606ec31986310aee2c6456b8b4d14be3bac0c291891c3a10322bbce0b1bd24f6c849886e83771e3c45f88a3158a2b7c3bb8b51170606ea29ac93f0e3650fc3e58a73054a243c2f985a50ada1e3c3d288bf0eba1acc8b7886d08fe2ee433e93bf167e14d22b6c78f0f4a22fc397862f0dc2056c88b875f151605845b342a5927e1c6ca1f80190f820a9449e87a514e617cc45f83730f963a342d2856b0f1e056c0388a8b08d245945738b83170a096c7f18a63158a3e84775918916221c720adc72f02b50a9600c893f287e24f43e083730e3629cc3e587a51d1a16942b6803d0eba194c49c815900e22a2c1528e5b1cbe3e042549189125a2c442ab87b6854b29b45588b81054912a672d8e1315d64384b5e84a88adb16943e083730e3629cc3e587a51d1a1ba406c856d068a01c43ae865312721acc54584692396396c7098e5f1f024d9c7de864d231208ac379840c8adb1cbc0ac96770eba2b5c7b284ea8ad32b6446580cb04560e720afc3f303ea03ac0af4345868a208429485538eca1b2a031d1a10efe1e04697806313ad152e84385608a8320841f5424384860b868438c9684874f4c2fb82e1048514f623b92d88a3b047428e81992586274a289c11d16562ad48a186850d2e141c289435b84de25cc4b78463116a0d6c3f980f90a0e46347cf8ce88a3b1a5c6b7441188ee2d9ca6b92d905d6022c20842f187ca111c23b8b671b9a4b64666939125a60bc2208c18302fa00546c7807710c617f4208451396d22fbc68241ad9b1e06b2286c4470f4d01c622380708a172ee41a3409b8dc242543888a0f0135142631786e1126513f677388b908c62fec6eb44eda2ca4324940837b08d224721a2cf7b23c21a2c782943d03b7167c36e407183b6258c89b83471772429c77980711b360d121a3c617068d13ae4108e6c88cb26a461f922a841b167c59f84cc80e3111c038817d10b208342ce846483b71c543898d8f00ee0b940ed44dd92c606b226bc6391359134656c87b6899744e45ae44c98e7e2e945ca897683c30fe40f044a989521932256c00304164322254cc3d01a62fe214ac3ab0e7e423c04b833908c630b48118294894f3d048e387290531127e26286871faa134224ec5c10b41125e0378758857f1b84317864b0eea3a343ac86e7258a06f415f410f935a043a246c731164a1e02087c9fb136e043c1da447b84962ba2233c04d26221f12108c25b05b6084221ece15087a2baa232d0a701891186b3491211601116635e93472579083620886d70e2a01da0dec6f30379026e3178e13013502de3e58e8d0eb21b9c14b929b1c2247d405b8b8317022b6c7598b3921c247347e488510a2a08344d9441d86762baa04dcad50c96026c2be44118e262a52207ce43175d00ae26d802b13622ff4376873d0af910365888898878b060c3aa86d6876351943f58eb90a46436a1d7d2cf1a550e4e30e84f907250eb60e68830872f1d3c33e439187220e5c4778532872f0e443228a90872314a48d8839084c320846c5420b8416098219ec71b0eb218b419e434b96da0d2a1c9c5970ba50e46299915886c705f403b435f93ca25ba1a6c75500290d2e6958918868f00540c186d6868b363c2e7407b80f6235a19ed3a70dd10cee1bb8996864b1b9c3ac87d10dc620e49fd83238a0e4222094c59b02510c864418f208637167c094430d801212ec5ee43098b2e0b4431442fb92721d743d285a50f8a1f2c3738fa485f31ccc0c7856a85c33cec68d42c3a1e6215a160c77f0e561cbc69042bb8b32))) (q (q (ReplayFast.packedGroup 6 0x9ee010828514d62dbc54b8e8d0b56136470d86c90c7a07144bf41e780420a14746890711962f0c4db90950aa5068e01087cb14e61cbc20088410f1e240c1428e8d111609ec5ba8b6f16f22dec0438e0b161633646178973079a01860d18c2d00c200841428d2f27d1068e010828508761b940f38163212a068c3e080d508190f363978e0b12e62a5c445888d0dca019c2b68ac3136e42540e2856501ed09ee01082851116223443687cb0dca10044208a730fa2240c746909d12ba15b4216838f00c21f0423b93232a2641642118dcd05d658e413d83cd2a32048c7768bab00290e3e4a78a13120e1cbc3c7838f160a2c9c5c08cd9185e12464b983c1107626da1c7caa10f1e396c1c78e1515d613946688bc2871f2b5472f8e5b09220e3c1c690f326cd14f62b1816d0d321d8429e419180421e3ca1f82851d1a2a2c1ba819f08662c9c5c08cd9185e424c4d48085136e27dc52685710aee256c49b89c516ea2dbc1678ac51502595c0c8914a8aef10cc1ba888d0ada427437d8b6f027e3a1c540819113d915c60108285287e2a2c2198e8d0ace15b44ad8937138a2dd4065822b1fc62d522b6c88d0d29159e21983750df6035409f441d981238ec59c90250f8637ac42886ef120e161435d841c84cb05b42b182f30c51029e344836f00a20fe434883eb014e09922abc55702da4e12108c3730f1e241c48a8bc3149a088c108414d844605322b2c63b0dca1624362456382da09242abc70d112a0c222a9c6e501ed153e39486dc884b05b42128e9f0d322ee429ec59d0db90cfe1f284772096148420a4265867e0994634453597721b721a9c68708fe0d4a24fc24b03fd11ee6fe847b23bd0efe1df891886a714cc33e42ab80420274262856305560d4c34c94131d2a31fc00a42ab898a008c15588650a66127c1728d2885db2c549ee8533002a19fca1e82ed2ad5149e6c98e0b08d22f944b940b9849602e4795451788d2432472a85270ac9066e111819a8a27167c435435b90da0d6c604431584461ea40a6c38d18362baa08cc09d07f22be47068051029a364408c83150029053e436814f181101ee7568e0b0c6a1cfc96e8e49211e0ce403d450d8682005227dd43d03c513de4a882d11535137621c822b22a1132e4db85e70bba211a21ec62f087912e6982888e89530364058444780421e82218c5e71225104628c87e0830318b40c0440da6461ba21fec4f72a250d6e46d87e685e30dd41b98a8b26461f0216ec39b1d06257a168c02106ea16ea152c47715150a7637e8be2852b10ec37f80db027d098621c822b138906b608e92c30b4505b60be90a305a105663a7867e8183167c24740a38e9e456204ec0210ee5017e1b7881b1ded00864ce89410041012e3fd88070be62e243ae40479e7e1ee464784fc804324fc49e89870b4a1c6ca1f87cb008e1fa402f87c11d1a29cc0b6899b00961e9439987590dce20f431680c10dd202742868d8f035a00742f98255014639e4010846f08e22c9c28b8c1d136d027631683730dc20564156809d053a42220b6c71b287e017c3e080470032266c53987c512a201343f485a504520dcc3e58e8d0f4a1ccc65982511f3249b479f8a19212a25bc319863116462d3c39c897f14d21da470e80db14f5017e4cd805e826f373c57940b79b7620642949283037e3ce43b28b170295017e49e805e81371d6431a87cb22461c6a02fc987128229cc2d280470fd21e94a1f883d0a7a0b1c02f8759009632cc3e2926d191e375a02fd43f14e616943e580470fd21e9402f95870f89017e2d28047107a104431a8a7316ce0584223943f0f961e9402f85f3127e1c6c3708509055a3a645818ad50e5a01c65c0829480bf104481c83fc808f266c49e8137127e1e9404d85f3117e16943c780470eb21c6c316805f009a02dc3e2405f808e1d6438d862d0f4a026c2f988bf0b4a1e3c2b58e8d02da26743e586e720723ecc03885151516445c4b788a3287e2e0c5c28b8707060e040078fe315b6021c7d08b0b13621ba487093c900be534448340b7933a1f2c81c80b682db17cc3ac87a50eba24fc38d899d0f961b9c5a4409b927e2674023809b07ca098449c898714e63a5c54586e70f9616943ac8e8d0f4a1c6c358862d02da2504a1f8375095105b65588ae517020d6a04dc5a5133a05b404d87c512a224fc3e080470dce1d6409b871b0c5a1f2c3d2896b0c06064c081943f001e1ba204dc93f133a261c539816d0a761f0402386e70f961f442d287591d1a1c6c316809b23b64c2c33481090dd2003ca1f801906e60a740388a8b1d8a11a48368b8317021e543c98ad91ea62a0c4d88a3521922844256832f0acd0a7674687a50dc20a74562906d15e62e0c545844715110a7687b8ad90d824d3c388409b808e1c6c37387cb0eb21e945728eb317063b14545809b00e105b6023899d0dce1f2c2d2875d053a05b43e2429d8f8226744c38a73054a04c449f87cb0f4a1d74307804712721b9c2d287591d1a0a0c38d86b1053a18b40ac810900e22a2c762906d17062fe47eb89c71cfd0a964ce89870f821d7453980470eb21ba4081893f053b1f2c02387590f4a1c6c0ac91db00e23acc4828a8a83fb169438d86b12cc106ee39f854e808f266c023418587ca38dc02a8ef4808f2504023415b82764322023c99d008d050634784ca808f) (ReplayFast.packedGroup 6 0x20e539943f04f6044c20295110f81008ea1f827b1d1a19042f9878f0046100404180b90f8a00d47088b811c76079a05cc401014e2dbc705897308c6158c3728635286a02ce1b980f6814f256453586df04c9020e200878f04f63a34026808316de382c4b984630096158c37d8635266203da041c27b1116223443b804d08021e3c746909d1132291404187c106e606dc16d80a717062e045628c1b0446074a053d3db203a262a041d09d0ada222c44684011206190423b804b17063acc2ab86e517760e3c4ae404b9116223444c88770802240c9ed833913164c9c2b18f890745008ea1f827b1516064443b88c9034500360068446803f09b4477847905d64b1a006c5a5013a003400f804b0fd1007e04e85a5001a008c2f987cb14e61fd404180a71516007c4a887c5287e09ec74695110f820dcc5c4875d01661b943978a6b105e50d4a748b7511a2233c31e863b14da2c145c08a6325f225fc111839908722ea2059c75d06e609ec74680b316ea2dbc5bc8fe314c63d4c5628e0b25f202e4134824908724afa134c27b08761bec84882dd1d0e1ba4064821b07f21a340ff8675215209b413494f68493092444c873905fd02e637c84df0c121ef42de821b0446130405c42ff97ee29bc4c5424992e625bc23188b517ee30ec7d7889901ea169c12440b386e6198413d8e8d0c823e8c7af8ff3213a1b7c44c854703362e0c5c08fe314c62b143de839d0166146c513419ba12a207c4b789710e720c0200fc7f511b645cc29e8ec9009630ec34c801f0fd20dbc9ee85bf0e6a53da053d43f0b4a09ec04e819f14da3e1c5ba8a631bda2ecc10d87e92a221f048648b89093d020e2d2827b009a4aec025814f0fd1008e3fa8a730f9650fc13d86410fa21e3c3fc87fb0eba1fa434480a7004601343e28035010620bc20082ff16ea2ddc5b78fe3167a382c7e48dd127b6416c72291750e761ef4115819a85ff10043ae866104f63a347d18f5f213a245403388cb149a2ab417f8b831702021c59c8fc91ba2460c72b85df0976146217fd3db20b6391439d833f136e11bc3e040238dd21fec3f487f90eba1e3c3fa943f04f63a3442080230106100429e872f14d620bca748b7511a623543eb8a6d1702298c4b9846307821f041b992f9077a26a44db80fb00ae291c1118a1507320bfc16d43c1879a112430d8a8c81071ba43fd87e906de1fe43ae878f287e09ec7468a8b126e0dd40cf8f8701962e045ba93db2126298c5628ded0436088c10887c107ca039413580830e5e18ec19c897e8107198432089d1177212c40414211833e29b403c87d72191020e2249531210d00ce13d819f170225cc089846308921f02011c8410ff61fa43fc890304f63a343d98023151614f40418b7516de298c70580330745020e397827b0dca3a340118a8b111622343c78903213a15b403083a317022e1c58583c10baa020c1e687c106e6084456243cd9d7a11fcb3143c19d1a240c13d83c127d1020604081e907821e0a1d1c56d0e5e1b94445888d27b60ce41e083cd136e2c0cb6c4061960e2e0c9ed83390921008e445888d033e159c5c0856d27b6424c50493a3136d00363308a730f96169404e80610be6008c02687c512a20034a1f85a504f63a3404e83a316ea2dbc7f18f531c1655fc9c790030fd2086c11195110f820dcc97c8a9b096e02e4397882f0c7a0ce4467897e8173206c33086411712274405c81fe87471694a1f827b12423a3404e8f5f1fe64274535891500ce1b7c52d8ac30a8e4e3c58c8b231fc6382c59b89c317121d741d187c106e630e454d896f1ba21ce426085868747240ca8893230fd20e8c3744547843608a43f4881b171207fc136826917721b5c369854703064a72006ca730f9650fc2d2827b1d1a02743208a8b126e0dd42198f87138a2dd41118fe3158a101480180b3096e54440068a251f8a1f02011c09d0b4a01842f98a730f9650fc13d92bb0af214f4372872f004629aca748b7516de2e0426e8fe30eba17cc46d8841120609ec74689730b4224b43dc858b045206343f488af0b47428c63045a1952e34fc5f0458b9fc64d0c3dc87b7120e088c26a8bc306762b12011c7cb04f61b9446d92bb0b4a21b40a793cf0046065443187e90af608a4213842d1d0e25744988bd8884f544c21387f316525454a7b8699068115e604e85a500c217cc539943f04f62a2c0cf8a6d080a206ca888a0702cf1f0412590c8829f0dbc40d814e804300840b345778042188a2acc0210ab11216010848480d30084034415180420542073c02101cd085e01082168223008408842e780420b9a138c02104e115c6010898e834f00840d34565804224ea26cc021231d12ae0108708881b0084474428580422f6a13dc021050902fe010872680c3008453987cb287e0a1474687d10f1e018402687c5006a24840d181e716ea2ddc5b78fe3010e2cf47058db70f7237447e48c2f017e25ba0f3c82f12421e3c7af8ff3213a1b7c48a88cb149a079c39487390e761b4c4db857b0956374419a94d31675079e82d89bd1702460cb5b41a38f1e0dd40cf843300f22dac5938b81138a33647918c2f2126088c12f4061804229cc3c789030f9650fc142864110820644200853d0e5e068ca748a6b105e2c145c08b7516de2dec46988d512e63f8c26e87b90f6e088c13d806103cd)) (q (ReplayFast.packedGroup 6 0x343438a73287e169413d8e8d0046098401487a5081a131402880c508021a640ac87e904522714216905903261f041b98251015610ec4ac8b7516ee2dbc7f18a631ea63e847058a970f7245e41ce92f9125a132c50788cb0b564bd2055c1930802014442086870dde1bc448a8899120e293416d819b17f202ac58a86430fca504c13c419b86e608a43dc88dd16462f0c12689f083271a1c89c876b022e504a0acc09d098a1a1c00f82ed0a66208433e87e3055503163d28a73287e09ec545883d2cca243c5b785270f81014626286870e0a1d3c25280a302b21b5c2cb8ec30c4a197c7db8230805326940064023801a169413d8881134a1e9200ec1c70d81003600686e30f9650fc2d2827b013a00743d2870316ea2dbc7598a9700461ccc49c88230ad636fc3ac82170c6a15ec27b88eb16fe00a443540258b5612d46ee90f2804709ec2d2943f003a1e9444087cb001a1b8c3818b7509ba2ddc7d08fe316de3a3404e80230be600943e284f705ce49b49c786350c7a18ec1118759135629546df875d1e4e3c9445e8358804b02742d2943f001a00743d280230be609ec44087cb0dc61c0c5ba84dd16f22c2c5b78a971d663f8c3728e8d0c8223ac01286e7042e12147ab857b16fe21ac14285a7005208a428f902b08763552014c75911d61b8c3e587e9064a3c3c410868b05621f042918faf090e0bbc5c883410dd2014425140258be623ac420827b0b4a1e9444086e30e062dd426e8f5312d625a43e0847b0eba00945f5851f151610b41d9894c804b1c0c5bb8fa111023c94793832d16f22c2c372835914aa2d0c39688d8804709ec44087cb0dc61c0c5ba84dd16de2a5c5bb8b3d1f423f8c746864108b6393c7f7822300461f1440283a4804709ec3e586e30e062dd47f18e4f0446021c5bb8fa111023b4c7728fef08b61e3c5b78a970dca3a3432088410052008c3ac82170c6a3a6487984b5158a02ec28140238dc609ec37288810e062dd47f18b771f422dbc54b878f08b6393c7f78ee5010e3b4c42080290eba1fa411184dd16f22c2c5408f531d1a34c447d8023087610cc1c684e1151650d445a83cd0c7a18ec5e189810f8225fc4838729164a465a011c8410dc609ec7468023004a2a2a014c60f0642135401440258dc609ec69883cd0f820dcca1a863d0c7643bc1db897e80470dd4a1a8bc313723d2200ec991001b29cc3e5943f0b4a09ec746809d0c8200343738759004600943d2840d0e6624e4440880300962a2c74b87c106e600743e289510aee3ccc0c982150df21bec5c086371fc638ec2b88fa300ce226455283150ce500762068e970f8209ec2d287a511021d643738a730f96007c0cd831b003a2e0471d895b12b210b436f8347214e031408b859d1bb22f3a00ec97312de42b4231801c833709ec2d287a511021b942ac401d916a40bc00e831b10be3a545e740b39f463d7c84e88ca809709ec21981131e8a249c3e04025804600343ac86e714e61f2ca1f85a504f63a3404e8641004a1f440418a8b0322029c3e2895100962e0c5c08fe314c63acc71d8b390ae23e8c7af909d085a019c4a78899154a27e418a87bd01661f041b98aeb11fa0e748a584e50a7e42ea059c5a5013a1904a8884770fd2108c40382c70585012e04e827b0f9629cc00686e70eb250fc01180250fa2020c5458191014e25443e285a51d1a19044b9833912de22d446780b316ea2ddc7f18a63167a012c3e08373203a2b148bd82ff1352260c04286370c7227cc5618a4d1362088c70e87bd07324b9421c843b10ae452c8c1866680972a2c3fa85a50756544461687e90372201c039804a816729cc373896f116a027413d87cb0eb21f440418a8b287e064405387c50fea1694746881f037240743e0951100e61fa4403804b87621d72012c7590dce29cc3e585a504f63a3432085f30f1e1fe4012804d0f8a00d4708945b17062e0437c86fb1fc638ec59c85711f46374444c8067062a2a94b46402583362a2c3fd87e90ff21e3c3fa87590dce29cc3e5827b1d1a190405c888d11161ecc0258b8317022e1c5318f531c762b54585909d129e00944fc80b30f820dcc575839d0c6a452cb55856281673a3444c8a0d15161d7448187590dce1f2c13d83eb0aae1ba4372808107ea05bc74c404b92e6118c0258563213a10ec37d863516de02cc743419b8ff61fa43fc875d0fea1d643738a730f9609ec7468375033e08445728b810f824f6c4b9833912de0fac1b287d50dd22dd433881cb14c604041118dec8047008c223414d94ae0534489907106b1053646385e70a0211c41dc4023801a1d643738a730f9650fc2d2827b1d1a027401187d101062a2c0c880a70f8a25440778b7516de3f8c705938f2afe0ce44b782230fd2233ca8887c106e6407454d89b70c6e135a077c5a5287e09ec04e87590fa2064405387c51242254474685711ebe427444c80ef17062e047f1814d271d03be13d85a51ebe50fc04e87590fa2064405387c512423a3484e8899157629ac2b8842d12a225cc4b7819b08c6207c3e081b92a22544c03987e9084603d4abf82c709622c6459b80ee814f240c42080a716de382c4b984630ac61b9431a85a083231f4448185a504f63a34436804d10ee0d6c46d86e50c6a218c2bd86c115e62b545698eb317022de419c896f213a15b45a291f711ad) (q (ReplayFast.packedGroup 6 0xdb41b78827023a2ee43429135210e17ec29585ed1256229c0bd80f284233bb42cd90af088a068a0eec1250d6900a64c8802883a3148475441bf860a175c4d4419b89160b2a0a9cb4712dd023613d930715ae2cdc31785f31d1a1f1402680350f2e023454d8851087210ec1bb82de829b08941d041379c2612a4983411f89f213bca6593852b1205f4b4580f481fb18b43cb8e13167248f45208f0d10a20ddc1bc85b7096a2c02076c8010f2e02c45938b811fa2333c05540b19c762ce44ac88510dbe0a62014c9a5005101460cf8b8114da0dd4234807925f2425c5df402981fa053438d862f0f9629cc397827b0dca50fc076802900a21014545811f0f8a054c09b8f1d105e53a470d837706f22dbc46788d1170216144bf8a9712e607142be4051829a1c6c07e87cb14e650fc746827b005203b4407836f00a23a5c3e08373026e224c05841378c5e1cbc13d87c502a620bc067884d1c3501463178a730e5e09ec372943f0fa2240c545883f033e10cc934964316de29b42b285a11086014207ec27b0f96053438d86f514e650fc01480ed101e240c07e84051516047c04881530eb21b9c78e862d1f4e2dd45b78b7915b63acc7058b0b00da3c348478339228e018a07ec27b0f961c6c37a943f1d1a00a440787a301fa054c78e8b7516f22b6c7a98b0b00a23a5c05f87c10eb20dcc5ff405186de50fc13d8029101e2a2c49b802d01b2086c3749403082e014205fd347177202fa048cec9037e1a6415080910eca02fa08fc80f11b61af444987e710c62dcc92d87cf1ae6127205fcec90d3200540c186dd0dae047c2e180be81fb0dbc40788db11260fec07e87e708b21f3c2aa8f0e81fb203c46d80fc81db00a40a68249080a50fc539871b0f9609ec37a87e90be603b43e28153006a1e5c78e92ef16ea2ddc5b78adb010e2cf470591fb1f924f6c708905b06621cec61681dd06e64642076c7cb04f61bd45458e8d0f4603b45c18b81170e2b6c71d8cd316163c744ae842d087208c2076ca8b11261f2c13d86f50be61e8c9ed80f70f820dcc84a8295026e066c3ac821d01da3cc209bc62f0e5e25bc19c88b510c615ec0e886c1026e275a0cdc16d03361114a6585450b2e238429a419b8336084207bd3db07560854317872f01ee25cc19c8b0320a230b20cdc19b06ce2ee2124c14d14e61c6c3e5827b0dea17cca1f80290492100412787c502a600d43cb8f1d25de20bc5ba8b7716de2cf4705885310a24f6c82d83310af61ca439d8c2d136e1b743698373157a05f4255919100ee169c2c3424f86de1f2c13d86f50be63a3441387a3112606f43e083730162093c3ac86e7043a21744b780ed88c622d40ff40b1920603b45c18b8115b659dc05840ed8e5e1bd44b780ed116a0fb4582424f9126084421694cb1d0e0c2410d85cd0f9d08460b6819b1cc61d845dc8a710d3223841a741bd91260dbc3e5827b0dea3a3441387a3012a1d64373862d04222e0c5c3885d15b63acc585837706f201b40de846084230eac200821101da154c581424986de1f2c13d86f50be650fc0148827151620fc1ba8433033e00b45ba8b77027e29b45728b051702086c59e80d301b2424c9ed86e907f2500c15e824b21921f044c282490f8a00d43cb905d1c8a464412742498f96224c07687290dce1a141e38efd1b9620a2118c9031082311c2da85b90efe1924394862f03350856449821188ee05b40ff842b116a21842a7896e83ff05b4b16886510c615140ec82eb0b3a1114286409591261d3423b83cd034611242fb80952995079e1e681a30892532c2cc852b09e613320e9c3e508ee0f349c293630829068e23b932307f9066e0b686dd0b3a164a0a6c943005103f644988288157391482d83ad1e45025e1b988812cca067c12c8079022611a45ba8a6d17020ccc46296052d5a0c4a018c35308ee0f342958448804729cc0068775287e169413d8e8d013a19040118759006201343e2826118462d3c5c080290f4a32cc0088f411c8e244c38287491156262c52a835d24da2c64045cb37094d00c6011875914e60034a1f85a504f63a3404e864100521e94206888104c202ac0b38635029a1fa411489c5087600c43e0837304a223742ac87950f261bbc465889900ce064c5fc8aa5170604247f18a631ea640ac1ce83bb11f211c4452403184f616943d28881029a1fa411489c5085a100474684772a26108c0b082e506e2022c98d86e90062169c142807702ea045a018c881138a10ec31a8261119622644838097238a2fe407e80cb00620e7204bc6350e7e2204497833b0f722c6472d8e0b1d5a2a5c5a78e47012e0ce4265830d289d053613d85a50f4a22041308b1d1d1a0a0c74b87c106e6156437786f1119628d40c98b83170a3f8c7a98fa10299064e96e901d0bcd059e38283c5165e045c00a8699282502ae13d85a5287e29cc01180290f4a22041308b1d081a21043ac800d1d1a0274545883d06ea59940cf843300062dd45b78a6d170227147f18a811c8e492c11180ab0f82031431a8097158a294456c8a47161103163828b2f118102ae97c851680a3059c0ff402394e600343ba943f0b4a09ec746809d0c82008c02687c504c2308c5a78b8100521e942068cb31e823b9c48988470e52176c0e6832b17263f544c5875d14aa21cc1ae88cb045210ec4e24023813a) (ReplayFast.packedGroup 6 0x1e942f988bf081a01843ba943f04f604c40d680e505e21f043ae87fd03421d3c07084930f8a1e5c66d80b114da2c9c5c088cd25f20d7a0d0c7fd04f60a5453988bf1d1a18bc37582570e861d140d08b831702298c7a98087158a38ec70a8b1b056e4e240878ac9205106863fe88bf275226a44db813b16ea2b6c04391fb0341095e13d86eb0c5e0a5453988bf1d1a25bc2b2815317062e0421c888714c62b144838ac9205210f2127c1ff0e3629cc01487a50be622fc030943f04f620f4545819f00f22e043e0896f12e206b41f2872908c61ba420a80d903d224dc36f86eb0926167c369423f9d622e0c04388bf0a220c5c3ef80f9049609546cb87c0844722743a641ff8052250c206410d8eb209ec37a802914e61e94a1f81ff0a76043210ec42705d6197210ac0d90dea257409f8b7512622b6c662421196ea021c44741ff8dea1d4a0f4c3751211053621c814c83cf0f9c0fc8e7701420c44a6094cb04ea1c1c15d957283c70274262854a83bb4564294875b0f8d072e9938c4881674ea49d280b280d712fc03541c994d625643758d00837b03e45e441a58d1e08c433e41a38d1e08c41cb4191860e0d7448c418b936e0d541a5417586aa30b209dcb9d056e4e344654137839a2a3c57d874b08e504ae1e28b2f002903de4aa89a91442272c32c939681c30fe40fc88b1113a483c1e5844501c103961fc81f901c903be3a4846d12e5039641682570591036e3688df281ab0f9498a811109060f343b694ee815311dc1e684490ec2166429581d122222ef2010c12d08fa41643b6898129de23c40f8811b17be0d040f194e3277e02a46f0802102ea1c8403b40bd8906489a059c8cb18260efa056c439045d029e3758fbf12b1025624194a681070d8c9c240618052111a019cbb5287d00a64d28991005200cc00c95110fd250fc1eb86e9079e0184407808315160284a6f8b8d11ca55cc2968c28810700a401980192a221012030ca73005200cc00c95110fd250fc1eb86e90f9609ec3e883ab079e02742d288370452020c545932301425304a6f875911ca09d4ab981910a5a029c3f587c50fea4e3c6ba80ee806726444d280330052006413d943f14e617cc3e587590dce025437483d70fd201844a1871b01b21bd479e92b915ae2a2c70581bd1c221f12030d43f00520f5c3f485f31d1a09ec00c809d0b4a1e3c03087f90a221c9453a8fcb11aa02b471d819f01662a2c4db855703d23e22056cae5164e2e043388e7b12e603e4125846317a101862d2878f0c823a3413d80ad151601843e2804d1c222e0471d870b071215c2056c78f06ea067c21981cb160a2e044b98e8f14a20d9454f8b7513823f8c5318ac50c7226b411187bd073e03542b64095812a00cc37387590f9617cc539943f00520064056875d017a1fa4202880101b61f1401a8db081b72a2c13d80290032250c38d86f52cd237ec07b40bd8be614443e5827b017a01347d38a02817b144409887cb04f6250c38d862d0dea205c0de876f23ea0e5406d8a8b08da11ac0d240ad812a00cc37387cb0be629cca1f827b0052006407284051516250c38d86f5015a1f1401a829707123dda056c6f5120602b407b80bd1701039629d87a302621b9c3e58a7304f60eac481828312861a441ec871b049629f437a8af1101a26f43e281bd151610cc10e88d50ac9025609880330dce1d643e585f314e650fc746827b013a16943c780950eba1fe428887250d9a29d446a80b90a221f2c539827b005200641d583d90506101454585571f1228045af40b994ee29e44c580b316ea2dbc7598e0b039219c204ac6e70eb214ec2d2878f013a1f2c539943f1d1a09ec0148019012a1fa420287fb151601842fa87c507a6456a030c78f0756240c2ab80b90dca18d42a9888b111a2dbc84e80b312ba01841c48ac48197108c97394cb03060dac07a40bd9c26103c09b40ad88ee224c0ff8efd1dd9025641983ea806726940148019287e29cc01980ad0dd20f5c3f480bd0196250c095809501b20232065c7cb006602b405e827b0dca50fc374883f16ea2b6cb3b8a02817b00a41e78019287e1ba41eb87e906de093c41387cb04f6079c54589430e361bd40c5821b01ca0b141358055177208c43428125024600542cc81d0815b00cc2f98a73287e00a400c80ad000304c43e5827b07564c8c545800124d2067c141846b08da2e041ec93db131629da056c3cf14e64c8c0568a8b042a0002019c7cb0be629cca1f827b005200641e7809d0b4a1e3c12c86e907ae1fa405e872f0066032c3ae87f90d9a075409d83cd2982066c11f82110f8904ee397827b0dca1ba4a1f8e8d151620fc93483750866438c5ba846b08da07ac09d8a6313162264115839e819720cc1188689151a37c433e861b03b900ce2248033054902f6a1f80290dd20f5c3f486410f963a3413d866100320eac130875d017a2a2c23b83cd034611243b0859929961c3436940bd8f1e1fe43668375033e10cc5938b81185e424c4db8955148e02cc5ba8b6f14c62b14540921d066e097c27f8f23019602f41cf822b2d09098611886890cfa11fc5dc4259879e451476b85f904b23a4c35a4259a28a2ee4056c11d264602b4545424f84ce36320f3c47703cd0926464879723223c4c16a89b0846314842929087089108760cf8b81160a438c9938062842b))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c37f86fd06ae281446592410289013e3a788151d2e013c049876324b6113c07a86dc809f2054a33852f0296060c07a8015046a2a8a017c02914e650fc13d883d151601e481d87c08047006c002806100460384a65804f114200ba027c0e12996227490783cb01d9008e0118759003600143e8802914e61e94a1f827b107a2a2c1418375033e29b45c080ef2496391c04289551472284c81d87c102264a0425684ed0cca5772011c01b000a01843ba802914e650fc13d8661027a20f454584bf00a21f0200dc00500c200a4539943f1d1a09ec01189390036013c3e28cb312a210745c092dd12de19543ac404f80363a3413d80290f4a008c387806114e60014a1f8939159e1f043ba85a50fea0464374809715160dcc440882302b21d642ac81030c6a1bc4377804f25ba2e0c5318f53158a0ed479585690825013e39f863506e6200c3e88e8d04f622d446388c51216013c5c18f531d662b147ef92f10f2606fa027c73f110225cc0c98463119640bc7d1843904560b1c1878b7a80373a3413d80290f4a008c387809d00c229cc002943f12722b3c3e087750b4a1fd408c86e9012e2a2c1b9880310461f44051870502ce1d643e28cb312a2040c00d8e47203a0bfc25389c714362cec0278a0514c63d4c84886590285006e1b98b8317023d4c5628b3911fa0ed479586391bae081c6884005805229cc3d2943f1d1a09ec2f988bf03fe1c6c00287590c5a006c54580ab1d621dc439f86eb17021f140a9856515aa21b4443888908761b040d088990af61f0455d96c306e6175470a8588815750fc01487a514e607fc38d800500362a2c3ac862d0be622fc206806104f602ac3ae87fd0a220a4c7cb87490282124c3e292a5032245a45938c2d16720cc47e441418eb21d743d2871b0c5a3e5c3a482930a221ff445f8e8d04f6020c3f480e102fa1f041b9825504a21f7c4db8b271c7604ea070c7070281020e3ae87a50e361d643168f970e5209ec07082230d5e0f2c0a0808300ee1f040fb82b929d5050644d8597114222b2055d43f00521e9453981ff0e36001400d87590be622fc206806104f614ec0c584930f8a06443e080fd02821fa43ff8e4712de25c40558749185a021c1aa8b5108cd06462f987970eb218b4746827b06e60a5491e8935286a446c5c08b750dfa1d243a382ff183d03f63e2802904f6124c29d871b0eb218b43d285f3117e1e8c3ba943f1d1a1f0433586e901fa47d45728b4f17020cf44b88c2d11560cc448b81a71f9210ec21c8b3b15b60eba0c5c53b287e00a43d28a7303fe1c6c002801b15161d6431685f3117e103403087751d1a09ec08a87e90ffe03940be87c106e6095412882951c662b9c3cd847103222d445ba8b83223a04ec723818a83233d4c0438f2b06321f7a0bed4cb01060b94ac440e58e0e03920a0c0290f4a17cc3ff87e9287e29cc0ff871b000a006c5458759117e10343d180611d1a09ec5c18b8115b6298c0438e3b214a55b45ce938d056e2d2c4838aa10676139c1cd8a41085a1ba40fc8310822b088c1e580e5299601dc076c17d1d3e04aa072c89b0725006e3ac85f31d1a09ec1ba819f08662e04077924b1c8e08e45ba8a63126a0e6c3cc879b01a625fa002c1ff0e3629cc01487a50be622fc2068061287e093c07287e90ffe006c3ae80ed000a09ec3178a73117e3a341b9825504a20a547198ae70f321e6c23881150e8626dc4bf813b01a64e8208ac27b0dd629cc45f8e8d12de15940a98b830872221c04388990b1e262a002c75d08021c6c539827b0f824c8c0d086e90e861d1406c8049260e2b5c56e8e0b137e25c40028c2c81db100401487a5117e09ec3a7813d092603b43e2401b80521e942f980e50ffe1fa412784010cc207fc38d8a73117e10343d18061287e09ec29d81910dd604543e0801b09261f140a992ef19b61adc3a28c2d010e557a08ac62f14e622fc746827b06e6095412882951c662b9c3cc879b08e204543a18983136e2ab4108813a822b09ec375862f14e622fc746896f0aca054c5c18439110e2d2c4838aa10229006e0148a730f4a17cc45f81a10e521a3c89c867f0cfa0c2c0a0852105d63adc09184950352006a0d0c27b0dd629cc4b78565170210b456a913f2a25064620080290f4a22fc13d874f027a124c3e2879719b602c45938b81296202aa09ec1a1027a0bcc390413d8342110c85040e5849e100433081ff0e3629cc01487a50be622fc20680610eea50fc13d80e50dd203640c884930f8a1e5c09e875d0ffa399c66d874f01622c9c5c0896f12e202ac9d4847113c904f63cb80d90506198453988bf0eea3a3413d8259027a1f043a7837301620a5412e8be714da2c9c5a78b8108724bc44b789e50bd217941ae8c131cae295437e825b162250d20c8c71b0dd203641418a73117e1dd4746827b0446068431786eb027a1d743fe864b15ae2b745708adb1c1637a47d08a0b16ea25bc4b88a5d271a04ec3948745143a295c4db81ef03220cd42a187de827b18bc06c828314e622fc3ba8e8d04f614ec12c87c106e60a5412b87430e8a09744aa89a9136e28844e5813b03de013c5ba8b6f140a2fd407d813c84bb09742378ae684bf02144db8a5b02760d645bb8fa10695096641683cd08ee15bc277844883431d3c1e58a9517950396141824f0cc207fc38d8a730052) (ReplayFast.packedGroup 6 0x1e8c2f987a5287e0a0c06a87c106e60084374812119520854785879b08722b5c709882b045e364c58280fb1456123439683b51315008613d802900121c6ca1f802f000a03543e08373052a0a0c23e86e30f961b9400385f30f4a0fe401b875d0ffa015c0108069085a221c7438ac9172d015e436889b241e29aca6581f516ee12bc7d0804f86a23c9201bc47d033223c4146402f800a1b8c004871b0c5e09ec3e586e50052001c3d185f30f4a50fc7468a8b107e0dd40cf8433005a07a4b218b7516de0a545728b05169e085406987990f2e1e6c56d8a81024e1ba402b89ad0eb2292401787e90ffe089459a9685052205ac461402f9d1a17cc3cd8799136a28c44d6827b287e067c5a787cb00521e94141809504c620ac3e0830305fa1f4ca3d86071801008e24987c505a2059200dd0590bb24812004c943000f00144c9800c800b00a453987a5287e3a3413d80050fa2006c3d18023005e100400487590e7e02ac38d87710f8a007c3e08373000e0a54027401f94e600a413d87a50ee21f1439f8635287e068445a88c507da2b940384009803e1fa401784010046006c0028061005229cc3d2943f1d1a09ec0ee875d101200244a1871b0dd6014401b84930f8a054c9c489bb25de1d0c3a28b771f424474b4b8355172630b44658373052900de13d8a7303ba1d743f488090dd6014420087a31d1a00dc3e0837304a20a5402787430e8a26dc09d88cb16ee3e8488e4051910e182c4dd404f90821bac31787d102a625bc443888917062e0448a894f158a2b541f68a130afa1b0408b84c303720ca45144037806e068408b8729024a53f4a8c400994e600a403080050036008c01781dd0eba198400f87e908021e8c3e887750f4a50fc746827b116a32cc45c88c7118a250c38d862f006e1f041b98295000e25b43a285e71316021409d8a1b16ea2dbc5028f53158a382c1dc824d14524ca4004829b139d001e1b982950dd618bc46288c7117222d41f68a6d17024be42f38085141e04ec5ba8b6f158a2a5c2be86c102de130c0038a28806f09ec4a1871b0dd618bc03584770dd2430406c8e670c9621b456d819516ea2d0410e401f805e008c00d87a3000a01840148a730f4a50fc74b87c1003e1d6431a873f009e1d7402892dd17063acc01b86e914060fe431a837325ba2e0c5628eb315b61cfc746827b0dd6054c8e68f4710da43d429f807e80a31d6439f8635050610043e880290f4a50fc13d88b51966231c462805102e221b44a1871b014e0a8c73381c507c6179a028c7590e7e18d41b986e9020600dc5b081bb15da11c47e780851e5628e4105404f84f6250c0f0871b1bea1ba200fd43f000a00bc74b87c106e60a0c011801b0f4601840148a730f4a09ec027801f09261f1402887430e8a02ac38d86eb2712033c9778b750f3a1e7c2378a6312fe26dc0699029145a02b409f4051809e09ec0a98a02803f3a5c3e08373102a0a0c13d801f10f602d44a186e90e3618bc14a80d9260e399c56b8ae1110e2a6c5348ac90739013e40a88b518761fac7d795e30a6253dc299869903e605fc27d402f8046006c002802914e650fc13d883d1516067c5c0802f0eb21cfc96e8113116a21d43e0402f84f6067c5368815097e1f0403c8c592191008e00d8005005229cc3d2943f1d1a09ec01187c5196600bc200804f0eb2025c3f480ab0e3618b4039875d052601441b9825101260a543a4809880a329cc039875d009e1d6401480ab0e3618b43d28293012e1fa44048061000a006c0118cb3005e10043e2827b09261dd4a1f8e8d0f82079c37480d9009201443a480cb17062e045c28adb14c63acc71d8fa12766053402c938d1131032e7738c2d11560cd44898b59053d01ce055871b012e1fa4027875900c2001400d802914e6008c659802f08021f143d2943f04f601cc3a4874701961f041b98251052a0262065c81308ee079c02980cb04ee466c76d40cb823e11dc4098ed90196427c1574073809e1d64055871b012e001400d802914e6008c659802f0f8a1e94a1f8e8d04f63d045c08e3b210210b403980930f8101ce4098477023e56243c88b73233601cc84f87ce8157250c00d4097809e1d640308005003600a45398023196600bc20087c504f6124c3d2943f1d1a3a5c3e0837312861c6c3168295012e1d7414980930e9202649d4846f17062e049778f531d66464471d831d0dfa2e743b340998c5a0dcc746827b136e283c09d817316ea2dec8c88ac50f3e0c1404c409784f60dcc38d829505061d643d187d10eea3a3429d81e10dd203640818be70872024c3a48747012e2e0c5028f53076a03da04bce8d04f64ea417f825f1662202a049d07f0dfa305a027c061000a006c0148a73004632cc01784010f8a09ec24987750f4a50fc746866101461d3c3ae804f0fd22024049837304a2250c38d8295012e02ac5c08b851c762ce40588fa1173a0adc7c785e10f3e244c48a83f681573b9c23889e50bba4e7481989bb169e10e437e8b39016224542f0879f0aa1025e7a0907f18422e0436f86fd06ae2ce405886d3122a1e7c2bd8a4d1afd024e051875d1012198420087751d1a09ec3e0806b12861ba438d80d9009201440498b831702281471d814503824e3409d92588127202477381cd026e04ec5ba8b771fae3e8490d8175122501467a0907f1842)) (q (ReplayFast.packedGroup 6 0x56bc520400b800a002401987e90dd217cc01487a514e622fc003800100320f3ca1f8e8d04f6002c3ae87fd001a11dc0cd83cd1d7a00c4a6084150baa1d5c29580f90e36092c258867d01b2006c375808d260e399c028884103a62b5c570888902c206246f48a9726c24c0c0c687db0f362f4a00dc52b0eae04f415d85990e461e2a006c0070be600a43d28a73117e001400480330fd2002c3ae86e900021dd400c83cf287e09ec54581ff033e10cc38d8ab1169e2e0406c89712496118c23684151dba1e9453988bf12de1ff4330827b13ca177428786a90a9221b424984cf0419002e0028019000250fc13d82591286068c545871b0dd610cc2b28729034900260148a73000e17cc000800500321e9413d81f900161d743fe80090eb200343f4883d047e0c4421694cb01c2124c3e2963712b500362f9800b0eba00243ac851100521e943fe813114e622fc0028019075650fc746827b050607fc1ec871b14f229fc316813b23ea3e5c5ba8b6f0e92021c7059369010900260148001000a00640d68008801700040fc85f300521e9453988bf000e001400c827b0d4a19ac3f487ff107a4c8c1888759128610b4a65871b09d2000430e85f300521e9453988bf000e001413d870701ca1e3424987c50e5240d414489bc800f00040148993081900060028019287e00a4000800700c2003400d903b0016000a00dc6e70f9609ec37186e50f4a1d74242860f10da124c74e817911d635c454581950149002ea1f80290f4a001c3d180610dc6000400681310a76250c38d86e70eb21f2c13d86e51d1a051c005400780021f2c014800500321e9413d85a5000e1b8c372870316ea2dbc5bc8fe3152e2c2c0068759042e4b1462a827b00521e942d28881013a1904a1f87e90e6649b48bc82810049003600289690031001e13d80290f4a1694440800500320004a1f8a73000e1b9c00680330fd23a5c0258a8a801b001c373875914e609ec01487a50b4a2204002801900021f2c1e7943f026200343ae893905f623e482488b5118e006c2c8883d0fd611dc73b80a1218214b4ab9401b87563a3413d828304de0f643f985070171003600386e714e6169404e80050032000401483cf0f4a50fc13d85410fd220f414794c11cee02843e28275025255ca003ca7304f600a43d285a5110200043e58005003250fc003875d1272183c00680330fd23a5c4878a8b19664aa2006c0010052001400c8e3700134c8c41e4007800a0064a9391c3000700cc3f440018f9600a400287a5287e3a3413d85f300021b8c37280030f4600243ac86e71f3a001c38d800b15ae384c0a38ead160a01bc09c878080171c6c3ac86350f9609ec005819f2c862b9458281268013001400c8001000e1c6c05e87cb04f61b8c3728005003250fc37480332cee1fa456d80d516ea20fa003c94300071f2c13d80010dc617cc01480050f4a50fc2d2856b0f1e2204381855d07a62dbc1c58b4f00061d6431a8a9a800750fc2d280290f4a1b8c13d85f30aba08a43f4821b110215ac04e800500320f3c04a80030eba013c1544003800a006424183cf082a1a2411880da800317cc3e580290f4a09ec539840d117e2c744a1871b00021d64373810d1e6100063e5827b12861c6c37a80290f4a29cc45f8005003250fc000800700122a2c3ae819f0866000c30787fd224e2d3c5c08aef279500063e5827b0dea0004397862f0dd23d444b740098f9609ec4a1871b0dea00a43d28a73117e001400c83cf287e3a340038a8b107a20fc1ba819f086614745ba8b77160a2e049e586e915b62cf4826924b27b6118c52891fb1352105455e81d10492167c3e24007800a0064991803301521fa2002c0051326001c00286e300521e94a1f8e8d04f61f2c00686e50f46006c24987c505a229ac5ba8b6f16f22b6c5318a971616002438d862f1e163fac8fd86e900421d7439b86e7042e0afc1a4858508722c041108e8680431b948fd862f1e160a543078f57276600843c38731103a0e62010c6e50c1e3d5c9d987870c921cc462181ed09a6088421f401b800a001c475800d0dc609ec3e586e500521e94004871b0036253439483ed15ca2c147ab875d102627fc3f583230eb1006e00286e300121c6c317800711d600343d1827b0f961b9401487a5287e3a34545815106ea067c2199643005a07a45ba8a6d15ca2c1410a820501a62b6c093875913fe25a43ae87c10e5a123432484d3021d00264a1800c800f00144c980070f4617cc00286e300521e94a1f8e8d04f61f2c37280090e3618bc01784010042006c3ac86e71f3a002c56b8147152e497c10a8e990f8210b4a9d400b8dce1d6438d862f04f61f2c3728e8d00da026cb5e91fb001653a476a8ae5160a16ac0e184b5286e0ddc580400b910e22240338aa509ce002c8908d79004d0086a1f827b0052008a00dc0050cc200bc23e86e300121c6c317827b0f961b9401480070be61e94a1f8e8d00421fa43ff801b0dd23c2c56b8add1c262b6c6f48fa1160a2dd43968a6b027621b455481af025a1db44c088f1037226dc1aa82530971006e01487a50be61ffc002847d0dc609ec3e586e5287e0bc4991827d003600dc3ae86a321de1db44c094ef116a23c457f811b10da1a146f082ae806f0f44877876d22a5008601780050dc6002438d862f04f61f2c3728029000e) (ReplayFast.packedGroup 6 0x3e4c36681d52d8a30140db888d0c6610dc4658907136e27dc84a8b83170e2b6c5858651209a0262033c27b1d1a1f2c38d86f50b4a1e3c29d800f0dd2035c0858b8317022e1c56d8f53158a38ec58591131e3a3d7c5ea80f300ce1ec45888acd0ca2096c0ad84a0821709ec37a84690b4a424c9ed897111aa1f5c4c1898b159a03cc5ba8b7915b63d4c58590c928b204d409c865109c61282079c27b0b4a3d7c02c40d784f63a3437a85a50f1e06dc14e808917062e045c38087158a38ec5858059209a2c44945898a811309ec74685a50f1e0a740db846921264f6c4b9898b13062ab402c8b75010e2b145f484bd1cf5016613d8e8d0b4a444c5ea8898801309ec7468a8b0f9617cc2d2878f14e60eac002871b0dea00243f495f500b21d64373862d17e203b456291f521260ce456d8eb307060e044ea80d708a1016613d85f30b4a00243f487fb0f96001438d86f50cc201643e287c316ea2ddc5b78087167a382ca52810a80b302d402c8057210e238407991a50686144c6a7400984f61f2c002871b0dea2a2c2d285f300121d747c985f502261d643738088822711fc02b805991be0162004ce8d04f61f2c38d86f50be616943c78a73001e1ba400487590dce18b45f880ed158a25cc8f484031ee5002613d853b016a1f2c2f985a50f1e29cc330823108fe2ee402b85d50c3600243e2804d006a1f0ca2d92ef16ea1cec231846b010e105477789830962092c5568410817f206c05f403d81ce01140958e95079600f434c410f843e2f0c54d410d82ce111a083c097032a4f3c10e41018ada26da073c47905d6039a07ec74508e225ca000c15f0001011e023800081bf13f400040038006037a03ac075000103ee17c8000808b011400040f780060ba2079d597000103b600183ee81d7000c2b940e7a5aa0002072c18f0001038e9f7800081c3000c1c240dd8b2a000206dd0830001036638b800081ab38d400040d381c60002007c00f0001032e0c38000818f000c60340c5abbe0002060c453000102f6225800081733a1400040b79c5e000205ac3dd000102b622a8000815703ac00040a99b120002052c00307b50286001822c813b0ea400040998006037204bc4410001025611d8000812708cc000408d87e20002041c3df000101fe1f9800080f30e9c000407380020fcc22086e31c6a11f496a93d306e20ea425780eb03e22f1a038c00108821092037c0011a622bd496994ed173e0f1a035c54b0eae028c2c8804b009e2e343e181230dbe0aea00bc0010d26005c1cb83cb0a6208dc5c5827280872eb401ec8ed0b3a2dfa01bc74f0002003c01b8707152900de00084530a0a010c0608037007a06cc0d5947501e501a640d952706de0612030c751069901663b0859d0dba185c0d590ae80af0004b3187168013237c004404b8096243c2c8401783f21d3c34980170f1a524c36a40198de20062012c00107ba38bcac680130dae1d54012404f80020f741e48e2f0d0a12048de404b80020f745c683c31c5e158409188ed1875005e00083f30d2607e4aeb8016806f17ac025874f04e61a4c0fc86d7152a23bc01b85f080971b8c223403d8002114c03b8a4b06d2106c071403783b200dc03b966d05c62c5c00a403783b205dcb2a817a8067000422983f30752038c0758c5c806300041ee80270bd60b82017c8db10364d1c7d7917318762ee4a7b943d162e031c36e80e70b4500b601e8344805320844ed402780020f742f590870e2e565cac68561002609d400a804103be076a012cef10d95007e0008023036a007c35688190f86302436f81c91746014c4b087170026052436b4023800220641ee8b8d22e636ec107852300821c5a00fc00110320f745c685292a4e007a010d2bb016d007e0008ec9020d006e1f08000803310dc4af4017800207e41f9869302b9001e0018006801b2514000400b80064c240ce9306801316742ff40078dca2112002c9470001000e1c380018002264c003800500320024001803320761fa2001c00900061d6401480070002001400c903b107a250c0f3801f0e3500260018759005229cc0038001000a00643d2943f04f602742d2888100121ba401987e91d2e2b3c545875d1272067cb3288f915ca2e045ba924b0016031439f8635174a0a2c7ef81008017000c01487a5000e001400c800900661fa474b8a8b14e609eca1f819f1702492c3ac85a511022b3c49c875d11f203bc4c58a5508661f14659892106ba40d2004c09d0052001400c800700020f3c09881f9001220f418880a1298239dca6582752ae613c42c68dac801309ec01487a50b4a2204001875914e6001c0028019075650fc1418e97159e0f64545875d127229dc0cf88f91702492c077898a8007001c00080050032002403584bf000500260028019000e00041e781e2800f00044c980070be6000400280290f4a50fc13d8a7300121ba401987e900161d640ff871b0c5a00343ae87fd002e144400d8a8b0106124c3e292a5282e2c9c1c4906a80371ff48fa88bf06ea067c8fc8ae5164e2e043cc879b277a492c080400d80121ba4a1f8001000a00cc3f4800b03fe1c6c3ac85f300521e9453988bf000e1e8c00c83ab0a76003454580fd022a1cfc0d0400d8be61d6431691f5117e3a3413d8375033e4ae45728b810dfa423c4b8823914a22dd454f8adb126a))) (q (q (ReplayFast.packedGroup 6 0x42b585a500161b8c4c987cb0dca17cc3c78ff1099e1c0c5ba8eb3017203e424180b50da24b4c24b8123190e015a005c001001a1032003c7a5000300344d2899104f6001c00286e70f96008c3ac800b0f821c6c00086eb0c5e16944818a730546020415694e9041211bc9858b051702018a003c9a504f6002c00085a5000a1c6c3e58007004e1d72003c27b0f96002c01187c1000a1c6c00086eb0c5e169400392bb13221f144a88a73293e033c397882f16de0dfc1be8ed511a2233c7058585212a25fa005c9a504f63a3401185f5132229cc2d2888b111a21dc3e080050e360004375862f000e1f4448187cb0e5e0204075875d15b64aec3ac802100f610045b7800a804f07247408538804709ec01380050e360004375895916ea008c3ae802f03ad008e56d80230f8a3f8c01385a5000a1c6c003827f2a221fa2017c27b000a1c6c375895916de382c5ba8eb3016a001c01787592116132428388b5215500be05a80071b76152a011c27b000a1c6c00086eb000e008c35889e8804f09ec00280070bea008c35880f714e6169443b871b00021bac3e88903004e1d647a3807b15ad009e13d8e8d000a001c2fa80230d621d7470487e901ee29cc46d85a51116223443b886d016a1c6c00086eb0c5e1f4448189a50a96041c3e585d5151614e43978ad715ba384c56d8245171e382c54b8ab5160a15b45048abb168625d43608781143a2a742c481ed0976131a000c9a50001007e3718a730f822a2c23487410dd201241ea866102c23c143428507098e2ac45578ab91506382c6c98a0b0832072c5df832f2191000613d8e8d0dc629cc002871b0f961bd401386b100021d643738f4715b603b2000c27b1d1a009c00280010d661ba43e5871b0eba1ac437a86e3003e1f0453985a5005e1fa41ea880715fa1f140388a8b0e8211a429391cb16322b5c5b787ab235603cc3188633043e26aa017c27b004e000402a80050d621f2c2d2871b000e206c046836f029e00bc1628f1d12a2086ca45400184f61f2c002871b004e1ac437a86e3003e1f045398131000206043ac400184f601fc0988005004e1ac43ae87cb0b4a1c6c003803b0fd230344038afd0f8a236c01f87f32a2a0134019800103ea19e40aa4033800e236c85190af10ca165c9e98032809b001c46d80ab00f2034c85782190b2e00ca01fc00711b601fc00f842f10d621942cb90a3112e030405593c5013900ee13d86610f96001438d80270dea1b8c00f87c114e6001c141814f005e3c743e28951017e2dd45b78b7915161d047a98e0b161611a46c39435212a46845fb863314ee02944e7402784f63a34002871b0f961bd4371801f0f8229cc2d280270dd200ec3ac86e726163acc076403b84f6169400f80270dd2001c40c80050e361f2c37a86e30f8229cc95d87c316ea2dbc7a98e0b00761fa41ea803f01222a2a01fc005000e3a440de9280807709ec371801f14e6001438d87cb0dea001c95d87c316de382c3e08529103202fc545905f1b0d009e746827b000e2064002871b0f961bd437187c114e604c403f800f00761d64373862d01da00fc7598f3d0cd203242838021012e02743f8821308b9008613d862d0dea1f04545874104823b1200fc9a504f61694002871b000e1f2c37a801f0eba1ac4010805500be1fa44038afd0f8a009c4368f1d16ea3f8c56d8f5c804309ec002801f0d621d743e580b50b4a1c6c00395110fd2201c57e87c50062428c12180ab015a027200fc27b000a1c6c3e586f5000e007c0da8b7516f21ba458580210eb21b9c63d4021800e01a4010403581061a2403740079322001a004c27b0e361bd478e92ef16ee118c59e8952800f00344d2827b1d1a00242d28a730f96001c2008097000a1c6c2848ad716de3c747af888d0015001e13d8e8d0b4a00243e586e514e61cbc01a88410be61e3c4818a8b000a1c6c317869f20da02043ae804d0fd2001c09880870eb22fc415691f523b60fa484984f4800f3a3413d871b0c5e2a2c3e5872f0dca16943c786e900ce001c7bb8ac508121d7a043cecf01b50136746827b14e61f2c38d80810eba18bc39786e50b4a1e3c481800f000e107c3748adb158a0134226930713d20e0c1c084db019a26c423f888d157e015c70d85d50b11020613d8e8d0b4a14e456d800680cf3a3413d8a8b0e5e1b942d288d311aa0204446888b00ce021c4b98b81170e38ec58586211c0d021e746827b1412091c0f58f72810309ec74688d511a616943fd872f0dca1e3c53594e916ea2dbc5c08fe3152e424c4b98de5039e043c4d4406784f63a342d2888d1116019c5c08b871c762c2c8a680810201019e13d8e8d1116223484989731a5e0d945048b7903d642fa01ac27b14e61f1401a945a809b09ec7468a730f961cbc37285a50f1e1d6431a800723ea3acc562908907d23c1c1c08515135626b45638a510c2639c473482c080132694746827b0b4a29cc2f987cb0012001438d86f5009a2e045f88e3b0eb201c43e1404d812e01340b680710152518c3ac404d84f617cc3e2804d006a1f0c7228b7708c62cf42ad8422801309ec74687cb0be616943c78a7312062a2c00487c10e82001438d80990a76019c3f487fb04aa02245c18b8117e2021c5628e3b1eb21f7431880f311a60bd204cc27b1d1a1c6c37a84690b4a1e3c3ae86b10ff2) (ReplayFast.packedGroup 6 0x24a43e580030b2229cc00b875927ae1b7c00f827b000e000454580030e66169444087e90efa1d7447c871b0f821d04234803303fa3f8c7a987930f2a46741829459050e0eea00fc00b016a010c84382e10049005e000800b000e09ec38d85a50eba24a43e5874f0006164460686b10fd2012c2a68017003e1b5c36f8fed125a514a00bc00b00021a4c0fc807f002e0372009c0071d1a09ec002871b14e6169400187e90026008415a87588043001c13d800b14e6001438d85a51102004c9c48b6f1c162a2c01087c1005a3a4432a87ca8043002c0038e8d04f61c6c2d280030fd20e443e5872f0abd004e000827b1d1a001c29d80050e362a2c53985a51102000c39987e9108200a43ac862d0efa004c3e0874108d200843ba803117062e045c28f53158a38ec5418fa10f261e5415b805922262f5452289ab11960b64084841928b20eec0b48289086100c6000827b1d1a001c23480030e66169444087e90efa18b480e8e47131608e40198ac716ee2dbc7f18f53158a3e8466f8793060a51641dd8289050e246c3df84e30c2100863ac871b00421f2a009c27b000e00040058a8b00061ccc2d288810fd21df41d580b50062010c84382e101b256340f2801300c2005436e859f008100c6003827b1d1a007438d87590c5a169444087cb0dce1bd478e80ed16de2de456d8eb31c163924585864b23b6423c3c08133025d00a6003827b00161c6c2d2888100061fa405185290f963c745ba8b6f1ea6382c01487c11d22494482583d50d2e1ba2014c00b000202d4018854b09b21d8430b4003801a09ec00385a500061b8c002871b0c5e1bac01b800b000e09ec00188eb09d61d643718993001e1f2c83486e88007003400080071d1a09ec5398023050621042d28003007600d43e080050e3618bc375938916ea2ddc5b78fe315b63e847058a97275203f4014875d12721ac48ce80190996193c3ca8a2d157a1344050806508bd00a65398003000a1c6c01d827b0016008c9c48b751d662dbc01a87c1012e003c28486e90f9600a43ac873f261500d6005827b0046408c1378005006a118c38d8b2905461d6201dc0071d1a09ec00185a514e6008c4208a8b000a1c6c31786eb27122dd45b78e0b150200ec3e0874108d200b471293a91b0e3a4466f80fd1caa179c1898a472042106421a82d88077001c13d800b0e362b3c01bcfed0eb900b6003827b05661c0a001c02d0eba000c002871b0016001c13d85a5125200f43e54035801612248114003800200b449c8a73151600d43e08741000a1c6c358803704f611a42d2802305064bbc6c386fd0dfe2e0c5c08fe31c76000c4ad403780160004003827b011a1d742d2871b12521f2c35889390046231c462803b0eb21d3c01b86e9007e3f8c56d919d0f6e086c4968fed0c9a1b7c0648a950182027201fc00704f63a3423485a500460a0c4208a8516ea2e0c15b805922262f544ad82391d22291400180ff038e2c6420c8d9302ae0b6201dc001000e007446288c70e3624e42d28023050618b40fe80330f261e547f18f531d660c1433694590e92119201ac00704f600b43ae85a5000a1c6c49487cb0016010c460402d94e6002c13d8acf005a1d643e08023001e1ba40818035007a00143e5871b24663c7201ac00b003a09ec56787c1005a1d6400786e9020614ec2d28283151600143a0871b0c5a00d46c38b8317022b6c7598ac51c7645b43379209205a016c02c4035800e1d6438d862d0dd2040c2d288c7118a00cc7a98eb3158a516419e8c7d1da100ce003827b1d1a2dd45c1901d0471008e003827b110200342d2401d8fa2002a00dc27b0dd618bc00e9360803309ec00385a50e361ac47b6400b801a09ec00085f300461f143cb84930016006c00c8993005f00043e087590b4a1b8c3e58485007e00cc00786e88033001c000827b00161b8c00d87590c6a15ac2f980230f8a22dc3cb84930222038c545824b05ee2c9c71d8b39247a00641c183810361006e13d8007000215ac2f980230f8a22dc249800b0dc600ec000827b000e19842b585a50be6008c3e288b70f2e124c00586e30a7600d4017800b0172006c09280c51326001c13d80010fd215ac2d285f300461f1445b87970926002c37187cb0dca26eca298601099e14da017c27b000e0004005856b0be6008c3e288b709261b8c017803b813e1d72017c007000209ec330856b0b4a17cc01187c5116e1e5c249800b0dc614ec01780358f82264c746827b000e1f2c372823d137603c47f886070c1a10842598d16805f000413d80071d1a1f1424986e3022202e423f80351516049438d8b5d0c5e1bac3e581c90ef62dbc3988bcc8047003400585f3004600ec2d2878f005e264c01fc00704f600043ac85a511021f0437187cb0dca00cc07486e900e61d0201dc00d000e09ec2f985a50046002c371802f0eb200ec3ae8361004d00ee3ac87c10dc6003c37484750067001c13d87031c2e2e42017ce8d04f6001c3e086e30cc2264c3e5823d004f001438d4023801a001c000827b1d1a002c37189930f961b9424180b9075617cc2d2856b0aba2204381878f16de2de47f88a971616133c01187e90afe089c10f80270eb2085c31a8e990b5612d4a1a8bfd01760382013c27b000e1b8c372811d024a014c47889810e5219ec33b8f570aea1d72011c00704f6)) (q (ReplayFast.packedGroup 6 0x1f041ff8a48802b000c0038013004609ec00780110b4a001438d86eb0f862ddc59e8b751fc64e3c7d096971bae0c9c5b78a9712a23fc44dd85b100161d6400b80ce8017008c13d8007001e0024000801100161d7449c809e80170004004800f000609ec0058013000e00442d2852900321ccc00d8dbf1ef623d447b871b0eda005431786eb0d0a1f0c7f5943d16ee133c4ee8b3d0af64d7200cc02304f6001c009800300123a34007801112a21694002871b0c5e1bac3e189bb1fe22dd45bb85b109b63f8c7d08b3d271e5a5c6eb935d064e0c0c00c82010b06100408882d70f8229345248039010a24544da810502c603444f54019800609ec0078023002600240058e8d0b4a001438d86eb0f8600444a88b6f0c5e2a2c5e6801900ba1f2a00cc01304f63a34003800f0e621dea008c003000e004c0008009004609ec0078e8d003a25442d288b5117622f4002871b0c5e1bac3e18b7516de3f8c56d8eb3152e3c243ae801101f61f0400d875901d20df41bf801f09b60c1401c801912fd007e13d800f273e1c6a00dc00b0fea39b2008c013000e008c13d80030012003c746801d0b4a001438d89510dd63fc426d87c316ea3f8c9c788791e121d745b78a971d6618bc45e88bb019e080c0088759002e04443e083ff06fe0c144d480198e7a466400d40178012002c746800f04062a2c3a0838301ca00ac11387e88023003c13d80130006008c00380050e361bac3e18b751fc616949c78951019e080c7f884db1e121d745bc8b0b117a22ec45a80110012003c011827b0c5e035423e816113021ca4053401184f60024005800f0e361bac5458741070601748e1897f0f961ba43989394801f1b8c004c00d0002000c003802304f6004c7468a730012004465980050e36054c3a187c10dd64bbc237874513524e245bb8b3d0b4a25449ae808f019d00260068003000209ec0118013000e005c54589510b4a29cc002871b00121fa4399829d008e089c0078b7716de2cf470580de801f004c001800104f63a342d28ff32ba61bfc06340098006008c000801304f63a3400380190eb2005c545809714e600446598951000a00243e5871b0b4a1f04141800f0eba24e478493d7053a2c646dc8e5b0dfe382c5bb8b4f0165003e00580010006025c0078095012610a41e580f50576148c03a82a6801f002c001808d001e208404b80cb013a018406186dd0152052c2cc86988033000c0058001004609ec0098007002e2a2c04b8a731966254400280090f961c6c2d280a30e9e1d7449c86b101623c247f88b8116321b7c0454017800609ec7468023000e004c00089510b4a00443e08a73196645c42348b81080e4bbc4128e3b167216b4ae98bd51bae10dc44c82d51622009a008c00d0002000c011827b000e004c00589510b4a005c5398cb31d2e02d4a6087e91cee09d400c80050e361bac9c4945316ee2dbc2678b3d1c164d74008857b0eb2123c09140198016000405a8017298209d423b80bd012e3a5c00295892a260dc49e980f5088e4c6c9ad809c802f003400180131d1a002c000802304f6001c5458017003225442d28a73196602d42a580050baa1c6c31786eb27122dd45bb8b6f1fc62cf45e68f0910a64d743a2872f0eba0b4c1668581186a260ca938437159a1ccc308903280330004001827b0026001c4a88a7319661d640088635080d005e006800315162544002871b002e0004001800704f63a34009802314e632cc3ac862d080e391c0778ee704722dd45bb8ac5167a102c42940178006008c000800b04f6001c0098e8d016a1c6c4a885a514e632cc2a587610a62013c33e811d002e1d7449c86b30d623c2414e8ff1163236e472d86ff166e2ddc5a7885300d62f54b4b82d30506304a00bc003001600047468007002609ec05a854b0ec2013c08e86e90b4a29cc65980a32a4e1f2c399877b27021bd47b7904c80271f14001c00d0026264c003827b0b4a220400986e3002e001438d86eb12b22dbc54b80190016005c0098003012e039c23e894d214e416442d401980161f2c37189690eb23a640b080d4802f004c00b8993000e09ec3ae85a50f9624a401340178026264c003827b1d1a007429d80130dc6169444087cb0e061b945ba8b6f15b63acc54b80050e3618bc00b80190eb21b9c017809b174201b200cc00704f6000400580130b4a220437187cb00061c0c5b78a97002e001438d862f11d614a48ef8457085e15ec4328e1b04e2171439480771b56419c18f88fb0936551404e83d1135d005e00588eb12d255446b8821712fa15ec05b8ef108ad004e13d80070b4a005c3ae8013000a1c6c31791a2802f001c746827b0016001438d8013002e1f2c53985a500061fa42af87290e7e45643ac4017800e09ec7468a730b4a000c3f4872f000a157c38d4013802e002c000800704f61c6c0098a730b4a220401e80e7008a1f2c26c86f51e3a142c5ba8b6f16f21d643738adb1d66382c585862d211e0ce44b7864b23421e044c58cf5032e286c831401780160004086801380023a3413d800714e6169444080030e661fa44208a8b000a1c6c009875d0d62005c31786eb271200645ba8b6f125e1e4c3ca855f0efa3f8c56d8a810e861d1465a919d0c9e262c042897f015e034444c8a4d00a20b3c4b68418802f0004003827b000a1c6c2d280130eba) (q (ReplayFast.packedGroup 2 0x14ec00a80fb0f82001438d86eb019e1f0c1bd837d06fe2dd45bb8adb1d663e8459e801f1bae4d7426d84e30b06439c01c8a49159607ec03e8916802b003c13d8013000e000c0048e8d00161d6431a801112a21694002871b0dd61f0c7f88b7516ee2dbc7f18fa1167a4e3cb4b8dd704020054200811103f6) (ReplayFast.packedGroup 1 0x3400080090046003c001800b0931000e0008009000609ec009801d1d1a001c011800f00161d6400889510b4a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476674 : (runProg 6 (evenMask 217) (s2476674,get4 s2476674 0) p2476674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h60 h61 h96 h122 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476674 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2657,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3432,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1428,Z3965,Z1428,Z1428⟩,Z2011⟩,⟨⟨(R u7 Z296 7),Z2764,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z950,Z3589,Z950,Z950⟩,⟨(R u96 Z1566 96),Z4036,(R u96 Z1566 96),(R u96 Z1566 96)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z481,Z2857,Z481,Z481⟩,⟨(R u6 Z1067 6),Z3757,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1743,Z4115,Z1743,Z1743⟩,Z2351⟩,⟨⟨Z619,(R (R Z3263 u123 123) u125 125),Z619,Z619⟩,⟨(R u57 Z1234 57),Z3882,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2683,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z850,Z3472,Z850,Z850⟩,⟨(R Z1475 u89 89),Z3982,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2788,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z977,Z3635,Z977,Z977⟩,⟨(R u96 Z1625 96),Z4053,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2264⟩,⟨⟨Z513,(R u128 Z2890 128),Z513,Z513⟩,⟨(R u70 Z1103 70),Z3782,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1774,Z4131,Z1774,Z1774⟩,Z2377⟩,⟨⟨(R u6 Z653 6),(R u128 (R u96 Z3308 96) 128),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1295 u58 58),Z3910,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),Z2511⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2700,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3512,Z892,Z892⟩,⟨(R u96 Z1508 96),Z4001,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2117⟩,⟨⟨(R u65 Z396 65),Z2812,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1001,Z3668,Z1001,Z1001⟩,⟨(R u1 Z1658 1),Z4070,(R u1 Z1658 1),(R u1 Z1658 1)⟩,(R Z2297 u61 61)⟩,⟨⟨(R Z551 u44 44),(R u122 (R u121 Z2979 121) 122),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1146 71),Z3817,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1805,Z4147,Z1805,Z1805⟩,Z2395⟩,⟨⟨(R u7 Z695 7),Z3337,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1356,Z3930,Z1356,Z1356⟩,(R u70 Z1938 70),(R u122 Z2578 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2742,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z921,Z3564,Z921,Z921⟩,⟨Z1532,Z4018,Z1532,Z1532⟩,Z2170⟩,⟨⟨Z448,Z2836,Z448,Z448⟩,⟨Z1035,Z3715,Z1035,Z1035⟩,⟨Z1707,(R Z4087 u60 60),Z1707,Z1707⟩,Z2330⟩,⟨⟨Z580,(R (R Z3184 u58 58) u64 64),Z580,Z580⟩,⟨(R u96 Z1191 96),Z3839,(R u96 Z1191 96),(R u96 Z1191 96)⟩,⟨Z1832,Z4163,Z1832,Z1832⟩,Z2419⟩,⟨⟨(R u71 Z732 71),Z3386,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1404,Z3947,Z1404,Z1404⟩,(R u7 Z1973 7),(R Z2620 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3437,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1434,Z3970,Z1434,Z1434⟩,Z2022⟩,⟨⟨(R u71 Z303 71),Z2768,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z956,Z3602,Z956,Z956⟩,⟨Z1571,Z4040,Z1571,Z1571⟩,Z2251⟩,⟨⟨Z490,Z2865,Z490,Z490⟩,⟨(R u6 Z1074 6),Z3761,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1748,Z4119,Z1748,Z1748⟩,Z2358⟩,⟨⟨(R Z628 u69 69),(R u128 Z3295 128),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1270,Z3886,Z1270,Z1270⟩,(R Z1875 u5 5),(R u128 Z2464 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2687,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3486,Z860,Z860⟩,⟨(R (R Z1479 u89 89) u125 125),Z3986,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2796,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z983,Z3644,Z983,Z983⟩,⟨(R u128 (R u96 Z1629 96) 128),Z4057,(R u128 (R u96 Z1629 96) 128),(R u128 (R u96 Z1629 96) 128)⟩,Z2269⟩,⟨⟨Z522,(R u128 Z2903 128),Z522,Z522⟩,⟨(R u7 Z1116 7),Z3787,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1780,Z4135,Z1780,Z1780⟩,Z2382⟩,⟨⟨(R u70 Z667 70),Z3317,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1316 u89 89),Z3916,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1909 6),Z2545⟩⟩,⟨⟨⟨Z161,Z2706,Z161,Z161⟩,⟨Z897,Z3521,Z897,Z897⟩,⟨Z1512,Z4006,Z1512,Z1512⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z421,Z2817,Z421,Z421⟩,⟨Z1005,Z3690,Z1005,Z1005⟩,⟨(R u65 Z1673 65),(R Z4074 u60 60),(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2302 u61 61)⟩,⟨⟨Z557,(R u122 Z2998 122),Z557,Z557⟩,⟨(R u71 Z1153 71),Z3824,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R Z1820 u44 44),Z4151,(R Z1820 u44 44),(R Z1820 u44 44)⟩,Z2401⟩,⟨⟨(R u7 Z703 7),Z3352,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z3934 u60 60),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2583⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2751 u113 113) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z928,Z3570,Z928,Z928⟩,⟨Z1547,Z4023,Z1547,Z1547⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z454,Z2840,Z454,Z454⟩,⟨Z1043,Z3721,Z1043,Z1043⟩,⟨Z1718,Z4103,Z1718,Z1718⟩,Z2334⟩,⟨⟨Z592,(R u128 Z3198 128),Z592,Z592⟩,⟨(R u96 Z1200 96),Z3861,(R u96 Z1200 96),(R u96 Z1200 96)⟩,⟨Z1839,Z4167,Z1839,Z1839⟩,Z2424⟩,⟨⟨Z746,Z3403,Z746,Z746⟩,⟨(R u96 Z1408 96),Z3951,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u7 Z1978 7),Z2639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z3445,Z814,Z814⟩,⟨(R Z1450 u61 61),(R Z3974 u60 60),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2033⟩,⟨⟨(R u71 Z311 71),Z2778,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z965,Z3610,Z965,Z965⟩,⟨Z1576,Z4044,Z1576,Z1576⟩,Z2255⟩,⟨⟨Z500,(R Z2880 u64 64),Z500,Z500⟩,⟨(R u70 Z1086 70),Z3767,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1754,Z4123,Z1754,Z1754⟩,Z2362⟩,⟨⟨(R u6 Z638 6),(R u128 (R u96 Z3299 96) 128),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1277,Z3901,Z1277,Z1277⟩,Z1881,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2691,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3495,Z872,Z872⟩,⟨Z1487,Z3993,Z1487,Z1487⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z376 1),Z2803,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z989,Z3653,Z989,Z989⟩,⟨Z1640,Z4061,Z1640,Z1640⟩,Z2274⟩,⟨⟨Z527,(R u57 Z2928 57),Z527,Z527⟩,⟨(R u7 Z1124 7),Z3793,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1789,Z4139,Z1789,Z1789⟩,Z2386⟩,⟨⟨(R u70 Z676 70),Z3321,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1330,Z3920,Z1330,Z1330⟩,(R u6 Z1918 6),Z2553⟩⟩,⟨⟨⟨Z187,(R Z2721 u61 61),Z187,Z187⟩,⟨Z903,Z3531,Z903,Z903⟩,⟨Z1517,(R Z4010 u60 60),Z1517,Z1517⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z428,Z2821,Z428,Z428⟩,⟨Z1017,Z3701,Z1017,Z1017⟩,⟨Z1694,Z4079,Z1694,Z1694⟩,Z2317⟩,⟨⟨Z568,(R u122 Z3092 122),Z568,Z568⟩,⟨Z1163,Z3828,Z1163,Z1163⟩,⟨(R Z1824 u44 44),(R Z4155 u60 60),(R Z1824 u44 44),(R Z1824 u44 44)⟩,Z2410⟩,⟨⟨(R u71 Z717 71),Z3373,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1377,Z3938,Z1377,Z1377⟩,(R u70 Z1951 70),Z2594⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2755,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z935,Z3577,Z935,Z935⟩,⟨Z1553,Z4027,Z1553,Z1553⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z468,Z2846,Z468,Z468⟩,⟨(R Z1053 u69 69),Z3735,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1724,Z4107,Z1724,Z1724⟩,Z2339⟩,⟨⟨(R Z602 u5 5),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1212,Z3874,Z1212,Z1212⟩,Z1847,Z2432⟩,⟨⟨(R u96 Z771 96),Z3410,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1412 96),Z3957,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u71 Z1994 71),(R (R Z2644 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3458,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1454 u61 61),Z3978,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2042⟩,⟨⟨Z315,Z2784,Z315,Z315⟩,⟨Z973,Z3621,Z973,Z973⟩,⟨(R u128 (R u96 Z1617 96) 128),Z4048,(R u128 (R u96 Z1617 96) 128),(R u128 (R u96 Z1617 96) 128)⟩,Z2259⟩,⟨⟨Z506,(R Z2884 u64 64),Z506,Z506⟩,⟨(R u70 Z1095 70),Z3775,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1768,Z4127,Z1768,Z1768⟩,Z2368⟩,⟨⟨(R u6 Z647 6),(R u128 (R u96 Z3303 96) 128),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1291 u58 58),Z3906,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2695,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3505,Z878,Z878⟩,⟨Z1499,Z3997,Z1499,Z1499⟩,(R u57 Z2080 57)⟩,⟨⟨(R u1 Z383 1),Z2808,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z996,Z3660,Z996,Z996⟩,⟨(R u1 Z1650 1),Z4066,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2280⟩,⟨⟨Z533,(R u122 (R u121 Z2975 121) 122),Z533,Z533⟩,⟨(R u7 Z1130 7),Z3803,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1798,Z4143,Z1798,Z1798⟩,Z2390⟩,⟨⟨Z686,Z3328,Z686,Z686⟩,⟨(R Z1344 u59 59),Z3925,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2726 u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z911,Z3547,Z911,Z911⟩,⟨(R u96 Z1522 96),Z4014,(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R u122 Z2160 122)⟩,⟨⟨Z437,Z2832,Z437,Z437⟩,⟨(R Z1027 u5 5),Z3708,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1699,Z4083,Z1699,Z1699⟩,(R Z2326 u125 125)⟩,⟨⟨Z576,(R (R (R Z3179 u58 58) u61 61) u64 64),Z576,Z576⟩,⟨(R Z1184 u32 32),Z3832,(R Z1184 u32 32),(R Z1184 u32 32)⟩,⟨Z1828,(R Z4159 u60 60),Z1828,Z1828⟩,Z2414⟩,⟨⟨(R u71 Z726 71),Z3380,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1400 u32 32) u60 60),Z3943,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u7 Z1965 7),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2759,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z945,Z3582,Z945,Z945⟩,⟨(R u96 Z1562 96),Z4031,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2205⟩,⟨⟨Z474,Z2853,Z474,Z474⟩,⟨Z1057,Z3746,Z1057,Z1057⟩,⟨Z1731,Z4111,Z1731,Z1731⟩,Z2343⟩,⟨⟨Z612,(R u128 Z3245 128),Z612,Z612⟩,⟨(R u57 Z1226 57),Z3878,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2439⟩,⟨⟨(R u96 Z784 96),Z3417,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨(R u96 Z1418 96),Z3961,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u71 Z2002 71),Z2650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2659,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z800 1),Z3433,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1429,Z3966,Z1429,Z1429⟩,Z2016⟩,⟨⟨(R u7 Z297 7),Z2765,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z951,Z3591,Z951,Z951⟩,⟨(R u96 Z1567 96),Z4037,(R u96 Z1567 96),(R u96 Z1567 96)⟩,(R Z2221 u123 123)⟩,⟨⟨Z484,Z2859,Z484,Z484⟩,⟨(R u6 Z1069 6),Z3758,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1744,Z4116,Z1744,Z1744⟩,Z2354⟩,⟨⟨Z622,(R u128 Z3291 128),Z622,Z622⟩,⟨(R u57 Z1235 57),Z3883,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,(R Z2459 u64 64)⟩⟩,⟨⟨⟨Z35,Z2684,Z35,Z35⟩,⟨Z854,Z3477,Z854,Z854⟩,⟨(R (R Z1476 u89 89) u125 125),Z3983,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2059⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2790,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z978,Z3639,Z978,Z978⟩,⟨(R u128 (R u96 Z1626 96) 128),Z4054,(R u128 (R u96 Z1626 96) 128),(R u128 (R u96 Z1626 96) 128)⟩,Z2266⟩,⟨⟨Z516,(R u128 Z2893 128),Z516,Z516⟩,⟨Z1105,Z3783,Z1105,Z1105⟩,⟨Z1775,Z4132,Z1775,Z1775⟩,Z2378⟩,⟨⟨Z656,(R u128 (R u96 Z3309 96) 128),Z656,Z656⟩,⟨(R u122 Z1308 122),Z3911,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1901 u69 69),Z2541⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2701,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3515,Z894,Z894⟩,⟨(R u96 Z1509 96),Z4002,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2122⟩,⟨⟨(R u65 Z399 65),Z2813,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1002,Z3670,Z1002,Z1002⟩,⟨(R u1 Z1659 1),Z4071,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2299 u61 61)⟩,⟨⟨(R Z552 u44 44),(R u122 (R u121 Z2980 121) 122),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1148 71),Z3818,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1806,Z4148,Z1806,Z1806⟩,Z2396⟩,⟨⟨(R u7 Z697 7),Z3339,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1365,Z3931,Z1365,Z1365⟩,(R u70 Z1940 70),Z2579⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z2747 u113 113) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z924,Z3566,Z924,Z924⟩,⟨Z1534,Z4020,Z1534,Z1534⟩,Z2181⟩,⟨⟨Z450,Z2837,Z450,Z450⟩,⟨Z1037,Z3716,Z1037,Z1037⟩,⟨Z1710,Z4088,Z1710,Z1710⟩,Z2331⟩,⟨⟨Z584,(R u128 (R u122 Z3195 122) 128),Z584,Z584⟩,⟨(R u96 Z1194 96),Z3840,(R u96 Z1194 96),(R u96 Z1194 96)⟩,⟨Z1833,Z4164,Z1833,Z1833⟩,Z2420⟩,⟨⟨Z735,Z3388,Z735,Z735⟩,⟨Z1405,Z3948,Z1405,Z1405⟩,(R u7 Z1974 7),Z2626⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2671 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z3439,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1439,Z3971,Z1439,Z1439⟩,Z2023⟩,⟨⟨(R u71 Z308 71),Z2770,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z957,Z3603,Z957,Z957⟩,⟨Z1572,Z4041,Z1572,Z1572⟩,Z2252⟩,⟨⟨Z493,Z2866,Z493,Z493⟩,⟨(R u6 Z1076 6),Z3762,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1749,(R Z4120 u60 60),Z1749,Z1749⟩,Z2359⟩,⟨⟨(R Z630 u69 69),(R u128 Z3296 128),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1271,Z3896,Z1271,Z1271⟩,(R Z1876 u5 5),Z2472⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2688,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3488,Z863,Z863⟩,⟨(R (R Z1480 u89 89) u125 125),Z3987,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2063⟩,⟨⟨Z368,Z2797,Z368,Z368⟩,⟨Z984,Z3645,Z984,Z984⟩,⟨(R u128 (R u96 Z1632 96) 128),Z4058,(R u128 (R u96 Z1632 96) 128),(R u128 (R u96 Z1632 96) 128)⟩,Z2270⟩,⟨⟨Z524,Z2908,Z524,Z524⟩,⟨(R u7 Z1118 7),Z3789,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1783,Z4136,Z1783,Z1783⟩,Z2383⟩,⟨⟨(R u70 Z668 70),Z3318,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1322,Z3917,Z1322,Z1322⟩,(R u6 Z1912 6),Z2547⟩⟩,⟨⟨⟨Z162,Z2707,Z162,Z162⟩,⟨Z898,Z3522,Z898,Z898⟩,⟨Z1513,Z4007,Z1513,Z1513⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z424,Z2818,Z424,Z424⟩,⟨Z1009,Z3691,Z1009,Z1009⟩,⟨(R u65 Z1679 65),Z4075,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2304⟩,⟨⟨Z560,(R u128 (R u122 Z3089 122) 128),Z560,Z560⟩,⟨(R u71 Z1155 71),Z3825,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R Z1821 u44 44),Z4152,(R Z1821 u44 44),(R Z1821 u44 44)⟩,Z2404⟩,⟨⟨(R u7 Z704 7),Z3353,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1373 u123 123),Z3935,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),(R u122 Z2584 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z2752 u113 113) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3572,Z929,Z929⟩,⟨Z1549,Z4024,Z1549,Z1549⟩,(R Z2192 u44 44)⟩,⟨⟨Z459,Z2843,Z459,Z459⟩,⟨Z1045,Z3722,Z1045,Z1045⟩,⟨Z1720,Z4104,Z1720,Z1720⟩,Z2335⟩,⟨⟨Z596,Z3211,Z596,Z596⟩,⟨Z1202,Z3866,Z1202,Z1202⟩,Z1841,Z2425⟩,⟨⟨Z752,Z3405,Z752,Z752⟩,⟨Z1409,Z3952,Z1409,Z1409⟩,(R u71 Z1988 71),(R (R Z2641 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2676,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z821 65),Z3446,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1451 u61 61),Z3975,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2034⟩,⟨⟨(R u71 Z312 71),Z2780,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z966,Z3611,Z966,Z966⟩,⟨Z1578,(R Z4045 u60 60),Z1578,Z1578⟩,Z2256⟩,⟨⟨Z501,(R Z2881 u64 64),Z501,Z501⟩,⟨(R u70 Z1089 70),Z3769,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1758,Z4124,Z1758,Z1758⟩,Z2363⟩,⟨⟨(R u6 Z641 6),(R u128 (R u96 Z3300 96) 128),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1280,Z3902,Z1280,Z1280⟩,Z1883,(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2692,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3498,Z873,Z873⟩,⟨Z1488,Z3994,Z1488,Z1488⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z377 1),Z2805,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z990,Z3654,Z990,Z990⟩,⟨(R u1 Z1644 1),Z4062,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2275⟩,⟨⟨Z528,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z528,Z528⟩,⟨(R u7 Z1126 7),Z3795,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨Z1794,Z4140,Z1794,Z1794⟩,Z2387⟩,⟨⟨(R u70 Z677 70),Z3323,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1333,Z3922,Z1333,Z1333⟩,(R u6 Z1920 6),Z2554⟩⟩,⟨⟨⟨Z188,(R Z2722 u61 61),Z188,Z188⟩,⟨Z905,Z3534,Z905,Z905⟩,⟨(R u96 Z1518 96),Z4011,(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R u122 Z2155 122)⟩,⟨⟨Z431,Z2823,Z431,Z431⟩,⟨Z1019,Z3703,Z1019,Z1019⟩,⟨Z1695,Z4080,Z1695,Z1695⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z569,(R u122 Z3094 122),Z569,Z569⟩,⟨Z1167,Z3829,Z1167,Z1167⟩,⟨(R Z1825 u44 44),Z4156,(R Z1825 u44 44),(R Z1825 u44 44)⟩,Z2411⟩,⟨⟨(R u71 Z720 71),Z3375,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1378,Z3939,Z1378,Z1378⟩,Z1952,Z2595⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2756,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z937,Z3578,Z937,Z937⟩,⟨(R Z1555 u32 32),Z4028,(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R Z2196 u59 59)⟩,⟨⟨Z469,Z2847,Z469,Z469⟩,⟨(R Z1054 u69 69),Z3737,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1725,Z4108,Z1725,Z1725⟩,Z2340⟩,⟨⟨(R Z604 u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1220 57),Z3875,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,Z2433⟩,⟨⟨(R u96 Z775 96),Z3412,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1413 96),Z3958,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u71 Z1997 71),(R (R Z2646 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3469,Z845,Z845⟩,⟨Z1457,Z3979,Z1457,Z1457⟩,Z2043⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2785,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z974,Z3623,Z974,Z974⟩,⟨(R u128 (R u96 Z1620 96) 128),Z4049,(R u128 (R u96 Z1620 96) 128),(R u128 (R u96 Z1620 96) 128)⟩,Z2260⟩,⟨⟨Z507,(R Z2885 u64 64),Z507,Z507⟩,⟨(R u70 Z1099 70),Z3776,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1769,Z4128,Z1769,Z1769⟩,Z2369⟩,⟨⟨(R u6 Z648 6),(R u128 (R u96 Z3305 96) 128),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1292 u58 58),Z3907,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2697,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3508,Z882,Z882⟩,⟨Z1500,Z3998,Z1500,Z1500⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z385 1),Z2809,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z998,Z3661,Z998,Z998⟩,⟨(R u1 Z1653 1),Z4067,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2281⟩,⟨⟨Z539,(R u122 (R u121 Z2976 121) 122),Z539,Z539⟩,⟨(R u71 Z1139 71),Z3805,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1799,(R Z4144 u60 60),Z1799,Z1799⟩,Z2392⟩,⟨⟨(R u7 Z688 7),Z3331,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1345 u59 59),Z3926,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2729,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z3550,Z913,Z913⟩,⟨(R u96 Z1523 96),Z4015,(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R u122 Z2162 122)⟩,⟨⟨Z440,Z2833,Z440,Z440⟩,⟨(R Z1028 u5 5),Z3710,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1701,Z4084,Z1701,Z1701⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z577,(R (R (R Z3180 u58 58) u61 61) u64 64),Z577,Z577⟩,⟨(R Z1187 u32 32),Z3833,(R Z1187 u32 32),(R Z1187 u32 32)⟩,⟨Z1829,Z4160,Z1829,Z1829⟩,Z2415⟩,⟨⟨(R u71 Z727 71),Z3382,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1401 u32 32) u60 60),Z3944,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R u7 Z1967 7),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2760,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z947,Z3583,Z947,Z947⟩,⟨(R u96 Z1563 96),Z4032,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2214⟩,⟨⟨Z477,Z2854,Z477,Z477⟩,⟨(R u6 Z1060 6),Z3752,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1733,Z4112,Z1733,Z1733⟩,Z2345⟩,⟨⟨Z613,(R u128 Z3246 128),Z613,Z613⟩,⟨(R u57 Z1229 57),Z3879,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,Z2444⟩,⟨⟨Z787,Z3424,Z787,Z787⟩,⟨(R u96 Z1419 96),Z3962,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u71 Z2003 71),Z2651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2660,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z802 1),Z3434,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1431,Z3967,Z1431,Z1431⟩,Z2017⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2766,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z952,Z3593,Z952,Z952⟩,⟨(R u96 Z1569 96),Z4038,(R u96 Z1569 96),(R u96 Z1569 96)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z486,Z2860,Z486,Z486⟩,⟨(R u6 Z1071 6),Z3759,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1745,Z4117,Z1745,Z1745⟩,Z2356⟩,⟨⟨Z625,(R u128 Z3293 128),Z625,Z625⟩,⟨Z1237,Z3884,Z1237,Z1237⟩,Z1869,(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2685,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3479,Z856,Z856⟩,⟨(R (R Z1477 u89 89) u125 125),Z3984,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2791,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z979,Z3641,Z979,Z979⟩,⟨(R u96 Z1627 96),Z4055,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2267⟩,⟨⟨Z519,(R u128 Z2896 128),Z519,Z519⟩,⟨Z1110,Z3784,Z1110,Z1110⟩,⟨Z1777,Z4133,Z1777,Z1777⟩,Z2380⟩,⟨⟨(R u70 Z661 70),(R u128 (R u96 Z3310 96) 128),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1312,Z3912,Z1312,Z1312⟩,(R Z1902 u69 69),Z2542⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2703,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3517,Z895,Z895⟩,⟨(R u96 Z1510 96),Z4003,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2124⟩,⟨⟨(R u65 Z405 65),Z2814,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z3677,Z1003,Z1003⟩,⟨Z1661,Z4072,Z1661,Z1661⟩,(R Z2300 u61 61)⟩,⟨⟨(R Z553 u44 44),(R u122 (R u121 Z2981 121) 122),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1150 71),Z3820,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1811,Z4149,Z1811,Z1811⟩,Z2398⟩,⟨⟨(R u7 Z700 7),Z3341,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3932,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),(R u122 Z2581 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2748 u113 113) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3568,Z925,Z925⟩,⟨Z1545,Z4021,Z1545,Z1545⟩,Z2183⟩,⟨⟨Z451,Z2838,Z451,Z451⟩,⟨Z1039,Z3718,Z1039,Z1039⟩,⟨Z1715,Z4089,Z1715,Z1715⟩,Z2332⟩,⟨⟨Z586,(R u128 (R u122 Z3196 122) 128),Z586,Z586⟩,⟨Z1196,Z3841,Z1196,Z1196⟩,⟨Z1834,(R Z4165 u60 60),Z1834,Z1834⟩,Z2421⟩,⟨⟨Z739,Z3390,Z739,Z739⟩,⟨(R u96 Z1406 96),Z3949,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u7 Z1976 7),Z2627⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2673 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z809 1),Z3441,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1440,Z3972,Z1440,Z1440⟩,Z2025⟩,⟨⟨(R u71 Z309 71),Z2771,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z962,Z3606,Z962,Z962⟩,⟨Z1573,Z4042,Z1573,Z1573⟩,Z2253⟩,⟨⟨Z495,Z2871,Z495,Z495⟩,⟨(R u6 Z1077 6),Z3763,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1751,Z4121,Z1751,Z1751⟩,Z2360⟩,⟨⟨Z633,(R u128 (R u96 Z3297 96) 128),Z633,Z633⟩,⟨Z1274,Z3897,Z1274,Z1274⟩,Z1879,Z2483⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2689,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3489,Z866,Z866⟩,⟨Z1481,Z3991,Z1481,Z1481⟩,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z370 1),Z2800,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z986,Z3651,Z986,Z986⟩,⟨(R u128 (R u96 Z1633 96) 128),Z4059,(R u128 (R u96 Z1633 96) 128),(R u128 (R u96 Z1633 96) 128)⟩,Z2272⟩,⟨⟨Z525,(R u57 Z2926 57),Z525,Z525⟩,⟨(R u7 Z1120 7),Z3791,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1784,(R Z4137 u60 60),Z1784,Z1784⟩,Z2384⟩,⟨⟨(R u70 Z670 70),Z3319,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1327,Z3918,Z1327,Z1327⟩,(R u6 Z1914 6),Z2548⟩⟩,⟨⟨⟨Z163,Z2712,Z163,Z163⟩,⟨Z900,Z3524,Z900,Z900⟩,⟨Z1514,Z4008,Z1514,Z1514⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z425,Z2819,Z425,Z425⟩,⟨Z1013,Z3696,Z1013,Z1013⟩,⟨(R (R Z1687 u105 105) u113 113),Z4076,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2306⟩,⟨⟨Z564,(R u128 (R u122 Z3090 122) 128),Z564,Z564⟩,⟨(R u71 Z1156 71),Z3826,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1822,Z4153,Z1822,Z1822⟩,Z2406⟩,⟨⟨(R u7 Z706 7),Z3357,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z3936,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2586⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2753,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z931,Z3574,Z931,Z931⟩,⟨Z1550,Z4025,Z1550,Z1550⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z460,Z2844,Z460,Z460⟩,⟨Z1048,Z3724,Z1048,Z1048⟩,⟨Z1721,Z4105,Z1721,Z1721⟩,Z2336⟩,⟨⟨Z599,Z3231,Z599,Z599⟩,⟨(R u96 Z1204 96),Z3868,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1842,Z2427⟩,⟨⟨(R Z760 u32 32),Z3407,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1410,Z3955,Z1410,Z1410⟩,(R u71 Z1991 71),(R (R Z2642 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z824 65),Z3454,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1452 u61 61),Z3976,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2038⟩,⟨⟨(R u71 Z313 71),Z2782,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z969,Z3613,Z969,Z969⟩,⟨Z1579,Z4046,Z1579,Z1579⟩,Z2257⟩,⟨⟨Z503,Z2882,Z503,Z503⟩,⟨(R u70 Z1091 70),Z3773,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1760,Z4125,Z1760,Z1760⟩,Z2365⟩,⟨⟨(R u6 Z642 6),(R u128 Z3301 128),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1281,Z3904,Z1281,Z1281⟩,Z1884,(R u57 Z2497 57)⟩⟩,⟨⟨⟨Z88,Z2693,Z88,Z88⟩,⟨Z875,Z3500,Z875,Z875⟩,⟨Z1490,Z3995,Z1490,Z1490⟩,(R u57 Z2076 57)⟩,⟨⟨(R u1 Z379 1),Z2806,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z992,Z3656,Z992,Z992⟩,⟨(R u1 Z1647 1),Z4063,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2276⟩,⟨⟨Z530,(R u122 (R u121 Z2973 121) 122),Z530,Z530⟩,⟨(R u7 Z1127 7),Z3797,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1795,Z4141,Z1795,Z1795⟩,Z2388⟩,⟨⟨(R u70 Z679 70),Z3325,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1339,Z3923,Z1339,Z1339⟩,(R u6 Z1921 6),Z2560⟩⟩,⟨⟨⟨Z189,(R Z2724 u61 61),Z189,Z189⟩,⟨Z907,Z3545,Z907,Z907⟩,⟨(R u96 Z1519 96),Z4012,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R u122 Z2157 122)⟩,⟨⟨Z433,Z2824,Z433,Z433⟩,⟨Z1022,Z3706,Z1022,Z1022⟩,⟨Z1696,Z4081,Z1696,Z1696⟩,(R Z2324 u105 105)⟩,⟨⟨Z574,(R u128 Z3095 128),Z574,Z574⟩,⟨Z1170,Z3830,Z1170,Z1170⟩,⟨Z1826,Z4157,Z1826,Z1826⟩,Z2412⟩,⟨⟨(R u71 Z721 71),Z3376,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1383,Z3940,Z1383,Z1383⟩,Z1958,Z2600⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2757,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z939,Z3579,Z939,Z939⟩,⟨(R Z1558 u32 32),(R Z4029 u60 60),(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2201⟩,⟨⟨Z472,Z2849,Z472,Z472⟩,⟨(R Z1055 u69 69),Z3739,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1727,Z4109,Z1727,Z1727⟩,Z2341⟩,⟨⟨Z609,(R (R Z3236 u59 59) u64 64),Z609,Z609⟩,⟨(R u57 Z1223 57),Z3876,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2435⟩,⟨⟨(R u96 Z777 96),Z3413,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1414 96),Z3959,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u71 Z1999 71),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2681,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3470,Z847,Z847⟩,⟨Z1462,Z3980,Z1462,Z1462⟩,Z2048⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2786,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z975,Z3632,Z975,Z975⟩,⟨(R u128 (R u96 Z1622 96) 128),Z4051,(R u128 (R u96 Z1622 96) 128),(R u128 (R u96 Z1622 96) 128)⟩,Z2262⟩,⟨⟨Z510,Z2886,Z510,Z510⟩,⟨(R u70 Z1100 70),Z3778,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1772,(R Z4129 u60 60),Z1772,Z1772⟩,Z2371⟩,⟨⟨(R u6 Z650 6),(R u128 (R u96 Z3306 96) 128),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1293 u58 58),Z3908,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2698,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3509,Z884,Z884⟩,⟨(R Z1502 u32 32),Z3999,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z386 1),Z2810,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z999,Z3663,Z999,Z999⟩,⟨(R u1 Z1655 1),Z4068,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2283⟩,⟨⟨Z548,(R u122 (R u121 Z2977 121) 122),Z548,Z548⟩,⟨(R u71 Z1142 71),Z3806,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1800,Z4145,Z1800,Z1800⟩,Z2393⟩,⟨⟨(R u7 Z691 7),Z3333,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1346 u59 59),Z3927,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1926,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2730,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,Z3559,Z916,Z916⟩,⟨Z1525,Z4016,Z1525,Z1525⟩,(R u122 Z2163 122)⟩,⟨⟨Z442,Z2834,Z442,Z442⟩,⟨Z1032,Z3712,Z1032,Z1032⟩,⟨Z1704,Z4085,Z1704,Z1704⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z578,(R (R (R Z3181 u58 58) u61 61) u64 64),Z578,Z578⟩,⟨(R Z1189 u32 32),Z3835,(R Z1189 u32 32),(R Z1189 u32 32)⟩,⟨Z1830,Z4161,Z1830,Z1830⟩,Z2416⟩,⟨⟨(R u71 Z729 71),Z3384,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1402 96),Z3945,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u7 Z1968 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2761,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z948,Z3585,Z948,Z948⟩,⟨(R u96 Z1564 96),Z4033,(R u96 Z1564 96),(R u96 Z1564 96)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z478,Z2855,Z478,Z478⟩,⟨(R u6 Z1063 6),Z3754,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1741,Z4113,Z1741,Z1741⟩,Z2346⟩,⟨⟨Z616,(R u128 Z3247 128),Z616,Z616⟩,⟨(R u57 Z1231 57),Z3880,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1857,Z2450⟩,⟨⟨Z792,Z3425,Z792,Z792⟩,⟨(R u96 Z1420 96),Z3963,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u71 Z2004 71),Z2653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3436,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1433,Z3968,Z1433,Z1433⟩,Z2019⟩,⟨⟨(R u71 Z301 71),Z2767,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z953,Z3596,Z953,Z953⟩,⟨(R u96 Z1570 96),Z4039,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2250⟩,⟨⟨Z487,Z2862,Z487,Z487⟩,⟨(R u6 Z1073 6),Z3760,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1746,Z4118,Z1746,Z1746⟩,Z2357⟩,⟨⟨(R Z627 u69 69),(R u128 (R u96 Z3294 96) 128),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1269,Z3885,Z1269,Z1269⟩,(R Z1874 u5 5),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2686,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3481,Z858,Z858⟩,⟨(R Z1478 u125 125),Z3985,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2792,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z981,Z3642,Z981,Z981⟩,⟨(R u128 (R u96 Z1628 96) 128),Z4056,(R u128 (R u96 Z1628 96) 128),(R u128 (R u96 Z1628 96) 128)⟩,Z2268⟩,⟨⟨Z521,(R u128 Z2900 128),Z521,Z521⟩,⟨(R u7 Z1113 7),Z3786,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1778,Z4134,Z1778,Z1778⟩,Z2381⟩,⟨⟨(R u70 Z664 70),(R u128 Z3311 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u122 Z1315 122),Z3915,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1905,Z2544⟩⟩,⟨⟨⟨Z141,Z2704,Z141,Z141⟩,⟨Z896,Z3519,Z896,Z896⟩,⟨(R u96 Z1511 96),Z4004,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2126⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2815,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1004,Z3689,Z1004,Z1004⟩,⟨(R u65 Z1670 65),Z4073,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2301 u61 61)⟩,⟨⟨Z554,(R u122 (R u121 Z2982 121) 122),Z554,Z554⟩,⟨(R u71 Z1152 71),Z3823,(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1812,(R Z4150 u60 60),Z1812,Z1812⟩,Z2399⟩,⟨⟨(R u7 Z701 7),Z3351,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z3933 u60 60),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),(R u122 Z2582 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2750 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z926,Z3569,Z926,Z926⟩,⟨Z1546,Z4022,Z1546,Z1546⟩,Z2185⟩,⟨⟨Z453,Z2839,Z453,Z453⟩,⟨Z1041,Z3719,Z1041,Z1041⟩,⟨Z1716,Z4102,Z1716,Z1716⟩,Z2333⟩,⟨⟨Z590,(R u128 (R u122 Z3197 122) 128),Z590,Z590⟩,⟨(R u96 Z1198 96),Z3854,(R u96 Z1198 96),(R u96 Z1198 96)⟩,⟨Z1837,(R Z4166 u60 60),Z1837,Z1837⟩,Z2422⟩,⟨⟨Z743,Z3401,Z743,Z743⟩,⟨(R u96 Z1407 96),Z3950,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u7 Z1977 7),Z2630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z811 1),Z3443,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1442,(R Z3973 u60 60),Z1442,Z1442⟩,Z2028⟩,⟨⟨(R u71 Z310 71),Z2776,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z963,Z3608,Z963,Z963⟩,⟨Z1575,Z4043,Z1575,Z1575⟩,Z2254⟩,⟨⟨Z496,Z2875,Z496,Z496⟩,⟨Z1079,Z3765,Z1079,Z1079⟩,⟨Z1752,Z4122,Z1752,Z1752⟩,Z2361⟩,⟨⟨(R u6 Z635 6),(R u128 Z3298 128),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1275,Z3898,Z1275,Z1275⟩,Z1880,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2690,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3491,Z868,Z868⟩,⟨Z1486,Z3992,Z1486,Z1486⟩,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z373 1),Z2801,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z987,Z3652,Z987,Z987⟩,⟨(R u96 Z1634 96),(R Z4060 u60 60),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2273⟩,⟨⟨Z526,(R u57 Z2927 57),Z526,Z526⟩,⟨(R u7 Z1122 7),Z3792,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1786,Z4138,Z1786,Z1786⟩,Z2385⟩,⟨⟨(R u70 Z674 70),Z3320,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1328,Z3919,Z1328,Z1328⟩,(R u6 Z1915 6),Z2551⟩⟩,⟨⟨⟨Z164,Z2713,Z164,Z164⟩,⟨Z902,Z3525,Z902,Z902⟩,⟨Z1516,(R Z4009 u60 60),Z1516,Z1516⟩,(R Z2142 u58 58)⟩,⟨⟨Z427,Z2820,Z427,Z427⟩,⟨Z1015,Z3697,Z1015,Z1015⟩,⟨Z1693,Z4078,Z1693,Z1693⟩,Z2311⟩,⟨⟨Z566,(R u128 (R u122 Z3091 122) 128),Z566,Z566⟩,⟨Z1158,Z3827,Z1158,Z1158⟩,⟨(R Z1823 u44 44),Z4154,(R Z1823 u44 44),(R Z1823 u44 44)⟩,Z2409⟩,⟨⟨(R u71 Z714 71),Z3372,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1375,Z3937,Z1375,Z1375⟩,(R u70 Z1950 70),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2754,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z933,Z3575,Z933,Z933⟩,⟨Z1552,Z4026,Z1552,Z1552⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z463,Z2845,Z463,Z463⟩,⟨(R Z1051 u69 69),Z3733,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1722,Z4106,Z1722,Z1722⟩,Z2337⟩,⟨⟨(R Z601 u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 Z1207 96),Z3873,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1846,Z2430⟩,⟨⟨(R Z763 u32 32),Z3408,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1411,Z3956,Z1411,Z1411⟩,(R u71 Z1993 71),(R Z2643 u113 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2678,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3456,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1453 u61 61),Z3977,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2039⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2783,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z972,Z3620,Z972,Z972⟩,⟨Z1586,Z4047,Z1586,Z1586⟩,Z2258⟩,⟨⟨Z504,(R Z2883 u64 64),Z504,Z504⟩,⟨(R u70 Z1093 70),Z3774,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1763,Z4126,Z1763,Z1763⟩,Z2366⟩,⟨⟨(R u6 Z644 6),(R u128 Z3302 128),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1283,Z3905,Z1283,Z1283⟩,Z1886,(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2694,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3501,Z876,Z876⟩,⟨Z1491,Z3996,Z1491,Z1491⟩,(R u57 Z2078 57)⟩,⟨⟨(R u1 Z382 1),Z2807,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z993,Z3658,Z993,Z993⟩,⟨(R u1 Z1649 1),Z4065,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2278⟩,⟨⟨Z532,(R u122 (R u121 Z2974 121) 122),Z532,Z532⟩,⟨(R u7 Z1129 7),Z3801,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1796,Z4142,Z1796,Z1796⟩,Z2389⟩,⟨⟨Z682,Z3327,Z682,Z682⟩,⟨Z1343,Z3924,Z1343,Z1343⟩,(R u6 Z1923 6),(R Z2562 u58 58)⟩⟩,⟨⟨⟨Z190,(R Z2725 u61 61),Z190,Z190⟩,⟨Z909,Z3546,Z909,Z909⟩,⟨(R u96 Z1520 96),Z4013,(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R u122 Z2159 122)⟩,⟨⟨Z434,Z2829,Z434,Z434⟩,⟨(R Z1025 u5 5),Z3707,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1698,Z4082,Z1698,Z1698⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z575,Z3158,Z575,Z575⟩,⟨Z1176,Z3831,Z1176,Z1176⟩,⟨Z1827,Z4158,Z1827,Z1827⟩,Z2413⟩,⟨⟨(R u71 Z723 71),Z3378,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,Z3941,Z1389,Z1389⟩,(R u7 Z1962 7),Z2601⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2758,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z942,Z3581,Z942,Z942⟩,⟨(R u96 Z1561 96),Z4030,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2203⟩,⟨⟨Z473,Z2850,Z473,Z473⟩,⟨(R Z1056 u69 69),Z3742,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1730,(R Z4110 u60 60),Z1730,Z1730⟩,Z2342⟩,⟨⟨Z610,(R (R Z3237 u59 59) u61 61),Z610,Z610⟩,⟨(R u57 Z1225 57),Z3877,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,Z2437⟩,⟨⟨(R u96 Z781 96),Z3415,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1415,Z3960,Z1415,Z1415⟩,(R u71 Z2000 71),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2682,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3471,Z849,Z849⟩,⟨Z1468,Z3981,Z1468,Z1468⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2787,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z976,Z3633,Z976,Z976⟩,⟨(R u128 (R u96 Z1623 96) 128),Z4052,(R u128 (R u96 Z1623 96) 128),(R u128 (R u96 Z1623 96) 128)⟩,Z2263⟩,⟨⟨Z512,(R u128 Z2887 128),Z512,Z512⟩,⟨(R u70 Z1102 70),Z3780,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1773,Z4130,Z1773,Z1773⟩,Z2376⟩,⟨⟨(R u6 Z651 6),(R u128 Z3307 128),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1294 u58 58),Z3909,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2699,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3510,Z886,Z886⟩,⟨(R Z1505 u32 32),Z4000,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2086⟩,⟨⟨Z391,Z2811,Z391,Z391⟩,⟨Z1000,Z3665,Z1000,Z1000⟩,⟨(R u1 Z1656 1),Z4069,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2289⟩,⟨⟨(R Z550 u44 44),(R u122 (R u121 Z2978 121) 122),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1144 71),Z3816,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨Z1802,Z4146,Z1802,Z1802⟩,Z2394⟩,⟨⟨(R u7 Z694 7),Z3335,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1348 u59 59),Z3928,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1935 70),(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2736,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z919,Z3563,Z919,Z919⟩,⟨Z1526,Z4017,Z1526,Z1526⟩,(R Z2165 u105 105)⟩,⟨⟨Z443,Z2835,Z443,Z443⟩,⟨Z1034,Z3713,Z1034,Z1034⟩,⟨Z1705,Z4086,Z1705,Z1705⟩,Z2329⟩,⟨⟨Z579,(R (R Z3183 u58 58) u61 61),Z579,Z579⟩,⟨Z1190,Z3837,Z1190,Z1190⟩,⟨Z1831,(R Z4162 u60 60),Z1831,Z1831⟩,Z2418⟩,⟨⟨(R u71 Z730 71),Z3385,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1403,Z3946,Z1403,Z1403⟩,(R u7 Z1971 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2762,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z949,Z3586,Z949,Z949⟩,⟨(R u96 Z1565 96),Z4034,(R u96 Z1565 96),(R u96 Z1565 96)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z480,Z2856,Z480,Z480⟩,⟨(R u6 Z1065 6),Z3756,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1742,Z4114,Z1742,Z1742⟩,Z2348⟩,⟨⟨Z618,Z3257,Z618,Z618⟩,⟨(R u57 Z1232 57),Z3881,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1858,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3427,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1421,Z3964,Z1421,Z1421⟩,Z2005,Z2654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476674 ok2476674)
