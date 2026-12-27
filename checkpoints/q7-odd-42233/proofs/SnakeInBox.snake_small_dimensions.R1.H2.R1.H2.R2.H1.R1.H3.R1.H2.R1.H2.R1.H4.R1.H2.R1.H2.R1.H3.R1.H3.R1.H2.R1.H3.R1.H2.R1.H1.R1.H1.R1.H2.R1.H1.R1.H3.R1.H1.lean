import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2475092 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 10920688686960707141640) (lf 16643981412) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7822338331541218279556) (lf 1117024664621220008)) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (lf 16040468655) (lf 15906480331) (lf 16175194319)) (node (node (lf 1253527) (lf 15704563818) (lf 1253527) (lf 1253527)) (lf 12819308711) (lf 14295793812) (lf 16846250203)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 2089183) (lf 3285391))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 48933703852041) (lf 8781713157805590528170)) (node (node (lf 1187977) (lf 3506547) (lf 1187977) (lf 1187977)) (lf 91882494582086001678942224) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 101715094462601) (lf 12080701492) (lf 101715094462601) (lf 101715094462601)) (lf 12953526425) (lf 51133398278171) (lf 9445872513899808129212)) (node (node (lf 12953329823) (lf 11275108392) (lf 12953329823) (lf 12953329823)) (lf 17114341567) (lf 122060556337312) (lf 3326221))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 1044949476249731208) (lf 68727060930605)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 12396716465226540220432) (lf 9445818464106941382832)) (node (node (lf 119857371906203) (lf 16644104312) (lf 119857371906203) (lf 119857371906203)) (lf 4228358187) (lf 51133398294605) (lf 140204578824383)) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691323553) (lf 59930162520133) (lf 3424537))) (node (node (node (lf 9887797121271134814212) (lf 3277149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 1053962173398221003) (lf 1135037413930401964)) (node (node (lf 99516339658901) (lf 10201636888) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 48933972369477) (lf 25233924214)) (node (node (lf 12684894365) (lf 14228267092) (lf 12684894365) (lf 12684894365)) (lf 8389107765) (lf 14832804045) (lf 141304224751857)) (node (node (lf 810740302977712260) (lf 139651399532616) (lf 810740302977712260) (lf 810740302977712260)) (lf 1017924579749298371) (lf 16040648871) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3391797) (lf 548883) (lf 548883)) (node (lf 1333091880732508168) (lf 136355146301546) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1630279) (lf 59930565173323)) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 14832738501) (lf 17114718443)) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (lf 12013854871) (lf 1818822) (lf 208915598770268)) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (lf 1135012671898615964) (lf 14967070927) (lf 3482023))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (lf 7181033515) (lf 12101460473106039095304) (lf 62129722712165)) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 14966989007) (lf 132507192107217)) (node (node (lf 828746454143238280) (lf 13422878792) (lf 828746454143238280) (lf 828746454143238280)) (lf 16711622809) (lf 50033349713947) (lf 69826438225983)) (node (node (lf 7084274890716363292816) (lf 138549740404776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 17114325151) (lf 140752254009504) (lf 3260687))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 58829979639883) (lf 110016824881924623630434348)) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (lf 1482931) (lf 16174948559) (lf 974899)) (node (node (lf 2214830101) (lf 17046757502) (lf 2214830101) (lf 2214830101)) (lf 1414164371881738282) (lf 68725718605853) (lf 1153061709118554302)) (node (node (lf 55528894275619) (lf 128655746220096) (lf 55528894275619) (lf 55528894275619)) (lf 7121298999747529801888) (lf 1603340847750594628) (lf 3195163))) (node (node (node (lf 1286277) (lf 3342687) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 5436448843) (lf 62129856929871)) (node (node (lf 6641530511650192507012) (lf 12080685108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 46734814781461) (lf 141303956185273)) (node (node (lf 14832607389) (lf 1187940) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 16980353181) (lf 141304224686273)) (node (node (lf 1324083581831888902) (lf 131955623329876) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 46734412128323) (lf 130857454583974) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 138554572243056) (lf 128105521160359) (lf 128105521160359)) (lf 13893181639) (lf 13355938164705535475786)) (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 1695823) (lf 17114718383)) (node (node (lf 48929945329673) (lf 17046741118) (lf 48929945329673) (lf 48929945329673)) (lf 101167016493206) (lf 14899789974) (lf 141304224768221)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (lf 4362592287) (lf 14967087313) (lf 3178761))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 110514274869385) (lf 59930565189709)) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 14966972615) (lf 132507057856689)) (node (node (lf 1946378259) (lf 14630838362) (lf 1946378259) (lf 1946378259)) (lf 101716973658265) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (node (lf 6644080675) (lf 116560312827956) (lf 6644080675) (lf 6644080675)) (lf 1441187619047702576) (lf 6778806307) (lf 3178773))) (node (node (node (lf 7379382255801213173892) (lf 3391829) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234469) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 46732801155093) (lf 57349) (lf 46732801155093) (lf 46732801155093)) (lf 1466515) (lf 16174948553) (lf 1666396739890462770)) (node (node (lf 6241361941) (lf 11275477032) (lf 6241361941) (lf 6241361941)) (lf 1414164371210584090) (lf 12839492372788972978204) (lf 141304359002353)) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933327044768) (lf 1603340847750348836) (lf 3178785))) (node (node (node (lf 1679533) (lf 3391845) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 6241787981) (lf 69826438324271)) (node (node (lf 7822230220957885309060) (lf 13422862408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163571364) (lf 12544200349672429731860) (lf 16712007864)) (node (node (lf 4228128799) (lf 16107315312) (lf 4228128799) (lf 4228128799)) (lf 68723570810925) (lf 1826911) (lf 17249018049)) (node (node (lf 11745435815) (lf 14630551642) (lf 11745435815) (lf 11745435815)) (lf 55530505183301) (lf 16175145129) (lf 3522857)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1695943) (lf 130307900334283)) (node (node (lf 139273) (lf 3359091) (lf 139273) (lf 139273)) (lf 62125695672361) (lf 7449747535) (lf 62129856946225)) (node (node (lf 10330573015638421454856) (lf 10201653272) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416622761) (lf 66526426767385) (lf 141304224653533)) (node (node (lf 10625473221738958618640) (lf 105564391079976) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8523341871) (lf 14966988961) (lf 3195149))) (node (node (node (lf 581639) (lf 3424585) (lf 581639) (lf 581639)) (lf 1417261) (lf 936859236700815496) (lf 68727060930661)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 6107127827) (lf 15704580202) (lf 6107127827) (lf 6107127827)) (lf 136902151184553) (lf 1126021967399051418) (lf 141304358985919)) (node (node (lf 11476967587) (lf 131953475846196) (lf 11476967587) (lf 11476967587)) (lf 106115691421873) (lf 1925347) (lf 3211543))) (node (node (node (lf 630801) (lf 3539285) (lf 630801) (lf 630801)) (lf 12685025453) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 83418980840616371454885892) (lf 1187845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 29140480991253) (lf 5704933395) (lf 16779067570)) (node (node (lf 10537361557) (lf 12886089792) (lf 10537361557) (lf 10537361557)) (lf 4362575901) (lf 14832853149) (lf 141304358969537)) (node (node (lf 99517145063587) (lf 128656283091016) (lf 99517145063587) (lf 99517145063587)) (lf 13356277955) (lf 15637995687) (lf 3195173))) (node (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (lf 7449600047) (lf 7315628109) (lf 140203907735787)) (node (node (lf 10268893331) (lf 14630821978) (lf 10268893331) (lf 10268893331)) (lf 846777897163456660) (lf 121510330671253) (lf 16980599019)) (node (node (lf 4228112407) (lf 16912621692) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 1827035) (lf 3187075)) (node (node (lf 1368227) (lf 138553095848026) (lf 1368227) (lf 1368227)) (lf 97926681079912863791333380) (lf 136905372803273) (lf 3260715))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 1333091880732508196) (lf 16912449636) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 918844288368394372) (lf 1925227)) (node (node (lf 647215) (lf 3309933) (lf 647215) (lf 647215)) (lf 11745452199) (lf 14027432133) (lf 16175194287)) (node (node (lf 10671546515) (lf 16107044869) (lf 10671546515) (lf 10671546515)) (lf 12819308695) (lf 120960574849172) (lf 1144052860663447770)) (node (node (lf 12819112095) (lf 105563317338136) (lf 12819112095) (lf 12819112095)) (lf 864795044384964764) (lf 1826975) (lf 3350935))) (node (node (node (lf 73733) (lf 3473729) (lf 73733) (lf 73733)) (lf 8560118009301034107016) (lf 12101460473106039095364) (lf 9224444023324234301610)) (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 91882494649641645491191824) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 6789122479188201341064) (lf 12885426183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711688377) (lf 52232909905995) (lf 1139548160517701820)) (node (node (lf 106113677893785) (lf 128654135607336) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117039) (lf 140752388325536) (lf 3162383))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 1663051) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 3539325) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 14027448525) (lf 9445818463007429755056)) (node (node (lf 1286173) (lf 16912449543) (lf 1286173) (lf 1286173)) (lf 4228358171) (lf 68725718605909) (lf 140204578693311)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 141300197744817) (lf 59930162520101) (lf 3473689))) (node (node (node (lf 1286289) (lf 3342685) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 1053962173263995074) (lf 1135039063399170220)) (node (node (lf 117108525703317) (lf 11274616837) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 48933972369429) (lf 206716307161176)) (node (node (lf 14832378013) (lf 14630469649) (lf 14832378013) (lf 14832378013)) (lf 8389107757) (lf 16980353237) (lf 17249050873)) (node (node (lf 810742502000967812) (lf 119860995244116) (lf 810742502000967812) (lf 810742502000967812)) (lf 1613893) (lf 130857454813382) (lf 3227943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1333091880732491784) (lf 138554169589866) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1468216364241534982) (lf 59930565173291)) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 15906480325) (lf 16040943823)) (node (node (lf 48930482233367) (lf 16912449541) (lf 48930482233367) (lf 48930482233367)) (lf 12819161239) (lf 1818774) (lf 208915598770236)) (node (node (lf 14966579355) (lf 10201366552) (lf 14966579355) (lf 14966579355)) (lf 1135011022027194524) (lf 17114587355) (lf 3514795))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (lf 7181000739) (lf 12101460473106039078920) (lf 68727060930667)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 13893198023) (lf 132507192107185)) (node (node (lf 828750302635278472) (lf 14227767303) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288703145) (lf 12765570287955625001034) (lf 1720444884563640414)) (node (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (lf 1144019871287591070) (lf 1859683) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 58829979607107) (lf 110016824881924623227781164)) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 12148170915) (lf 14027432137) (lf 811091)) (node (node (lf 4093911069) (lf 10200743953) (lf 4093911069) (lf 4093911069)) (lf 1414164371881738266) (lf 68725718556749) (lf 1153061709118423230)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595545776) (lf 1603340847750594596) (lf 3244315))) (node (node (node (lf 1417349) (lf 3514795) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 5167996997) (lf 69826572574799)) (node (node (lf 7822122132367603810436) (lf 12885426181) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447573) (lf 48933972254741) (lf 17181909224)) (node (node (lf 1302559) (lf 15704342545) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 139103053717709) (lf 17249050817)) (node (node (lf 11342766243) (lf 136353669906516) (lf 11342766243) (lf 11342766243)) (lf 55530505150531) (lf 130857051930790) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 139654083887216) (lf 101716705222821) (lf 101716705222821)) (lf 1646791) (lf 13355938164705535475754)) (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (lf 62125695688745) (lf 5436465227) (lf 9372026984762365821102)) (node (node (lf 10330320810210796666888) (lf 1187847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954029718) (lf 66526426865737) (lf 141304224768189)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 8523358271) (lf 17248805085) (lf 3211529))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 114912455614601) (lf 59930565189677)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 16040714439) (lf 132507057660081)) (node (node (lf 50029725442067) (lf 819207) (lf 50029725442067) (lf 50029725442067)) (lf 136901614280873) (lf 12765570287405265141786) (lf 14093884494345342271550)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 1441187619047702560) (lf 7181459523) (lf 3227925))) (node (node (node (lf 7379454313395251101828) (lf 3424597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992683) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 46732801187861) (lf 1105925) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 8855378520966094717072) (lf 2056419)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 14832853205) (lf 17249067261)) (node (node (lf 88253503491431971867082756) (lf 116561655005256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602263833815416992) (lf 15638225095) (lf 3211553))) (node (node (node (lf 918828892453732484) (lf 3424613) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 7315529805) (lf 13503521126143666798638)) (node (node (lf 1237015) (lf 14227767301) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 12544182333624451366932) (lf 140754200363192)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 68723570810909) (lf 69825364451407) (lf 17248952513)) (node (node (lf 1384615) (lf 128657491050586) (lf 1384615) (lf 1384615)) (lf 55531042054213) (lf 16712016073) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 1646665) (lf 138004616011947)) (node (node (lf 270353) (lf 3391859) (lf 270353) (lf 270353)) (lf 62126769446957) (lf 6375989323) (lf 62129856716849)) (node (node (lf 10330573015638421438472) (lf 11274616839) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12416622745) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 10625612834976808796176) (lf 109962437656616) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8523341855) (lf 17248805025) (lf 3244301))) (node (node (node (lf 1122439) (lf 3457353) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 8560226109437932765320) (lf 62129722662989)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320592) (lf 62127843434573) (lf 9445818464107210014896)) (node (node (lf 10404368998033204142098) (lf 16107044871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 1126020867820175514) (lf 141304358887615)) (node (node (lf 12013838499) (lf 136351522422836) (lf 12013838499) (lf 12013838499)) (lf 106115691421857) (lf 1859779) (lf 3227927))) (node (node (node (lf 237573) (lf 3359067) (lf 237573) (lf 237573)) (lf 15906250925) (lf 129207314768067) (lf 1135039063399416012)) (node (node (lf 99516071190675) (lf 1089553) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 6107586627) (lf 8523817079)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 8389140541) (lf 139103053766869) (lf 17249067249)) (node (node (lf 99517413499043) (lf 131954818023496) (lf 99517413499043) (lf 99517413499043)) (lf 13624713411) (lf 16040878279) (lf 3227941))) (node (node (node (lf 253959) (lf 3359083) (lf 253959) (lf 253959)) (lf 11879702699) (lf 14027432139) (lf 132507192090831)) (node (node (lf 10268893331) (lf 819205) (lf 10268893331) (lf 10268893331)) (lf 12819308723) (lf 14765695172) (lf 16980599003)) (node (node (lf 6375596055) (lf 17046683665) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 17114587355) (lf 3195139)) (node (node (lf 1433767) (lf 139652607492186) (lf 1433767) (lf 1433767)) (lf 117111478853827) (lf 136905372803241) (lf 3309867))))) (node (node (node (node (node (lf 286727) (lf 3309873) (lf 286727) (lf 286727)) (node (lf 10920688686960707141640) (lf 17046683748) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 954873085387358340) (lf 61030211084363)) (node (node (lf 9961593105864873607174) (lf 3342701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 14832771277) (lf 140203907735759)) (node (node (lf 1237139) (lf 16107217008) (lf 1237139) (lf 1237139)) (lf 12416508055) (lf 120960574849172) (lf 2072701)) (node (node (lf 14966595743) (lf 109961363914776) (lf 14966595743) (lf 14966595743)) (lf 1135012671898681516) (lf 17114587343) (lf 3416479))) (node (node (node (lf 172037) (lf 3506497) (lf 172037) (lf 172037)) (lf 1400875) (lf 12101424440460528091144) (lf 9224444022773874507946)) (node (node (lf 1450129) (lf 3375481) (lf 1450129) (lf 1450129)) (lf 91882494649641645356941328) (lf 100949364644900102929465414) (lf 1657386792661942320)) (node (node (lf 720660063086346376) (lf 12886007872) (lf 720660063086346376) (lf 720660063086346376)) (lf 12416524441) (lf 52232909905947) (lf 1153060608667254972)) (node (node (lf 12953329821) (lf 131952670539816) (lf 12953329821) (lf 12953329821)) (lf 140200686117023) (lf 1153043565163184288) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 50032947060803) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 417827) (lf 14027448521) (lf 974947)) (node (node (lf 1946378261) (lf 16912539772) (lf 1946378261) (lf 1946378261)) (lf 4228276267) (lf 51133398294557) (lf 140203773386943)) (node (node (lf 29139809902627) (lf 119859653066816) (lf 29139809902627) (lf 29139809902627)) (lf 106115557171361) (lf 55531981545509) (lf 3490073))) (node (node (node (lf 1417361) (lf 3277151) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 1053962173398212802) (lf 1957999)) (node (node (lf 117110136316053) (lf 11275378728) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136010772) (lf 51132995625029) (lf 206716307161176)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 8389107741) (lf 14832803997) (lf 141304224751809)) (node (node (lf 810742502202318980) (lf 14227898452) (lf 810742502202318980) (lf 810742502202318980)) (lf 46734143692867) (lf 130857454813350) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 139653681234026) (lf 97318121824421) (lf 97318121824421)) (lf 13490512067) (lf 61030076801099)) (node (node (lf 1302663) (lf 3375473) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 15906611405) (lf 16040943791)) (node (node (lf 18143619751945) (lf 16912523388) (lf 18143619751945) (lf 18143619751945)) (lf 104465954128038) (lf 1622166) (lf 208915598639164)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 17114587343) (lf 3547567))) (node (node (node (lf 1220741) (lf 3227973) (lf 1220741) (lf 1220741)) (lf 10994736874783114616866) (lf 114912455614661) (lf 62129722712141)) (node (node (lf 1812111379) (lf 3473785) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 14966972619) (lf 132507192074417)) (node (node (lf 828750302635262088) (lf 14228185172) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288703129) (lf 12765570287955625000986) (lf 1720444884563640382)) (node (node (lf 2617548835) (lf 105565196386356) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 7181475939) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307651620) (lf 12175256455500821782594) (lf 139104396091627)) (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 132505178579145) (lf 811059)) (node (node (lf 6241394717) (lf 10201735192) (lf 6241394717) (lf 6241394717)) (lf 1414164371881672730) (lf 68725718556701) (lf 1153061708313116862)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595545760) (lf 1603336999258325028) (lf 3277083))) (node (node (node (lf 1417373) (lf 3195235) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 6241755211) (lf 69826572574767)) (node (node (lf 7822230218758660702340) (lf 12885991488) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 101716973625493) (lf 51132995510293) (lf 140754200363192)) (node (node (lf 2214846491) (lf 15704662122) (lf 2214846491) (lf 2214846491)) (lf 68723839311917) (lf 139103053717661) (lf 17249018097)) (node (node (lf 11342766243) (lf 138552693194836) (lf 11342766243) (lf 11342766243)) (lf 55531042021443) (lf 16712081641) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 138555109113976) (lf 128105521160357) (lf 128105521160357)) (lf 13893165251) (lf 13355938164705535279146)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446959) (lf 5436465223) (lf 1974385)) (node (node (lf 10330573015638421454868) (lf 1187975) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 104465551376534) (lf 48933972287513) (lf 139105067180253)) (node (node (lf 35736342749209) (lf 139648178307096) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956079) (lf 14967087265) (lf 3227913))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (lf 95669055742114) (lf 128107132035269) (lf 68726792478797)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 16040845519) (lf 141303419314385)) (node (node (lf 6107144219) (lf 1106020) (lf 6107144219) (lf 6107144219)) (lf 136901614280857) (lf 1126021967399051466) (lf 141304358985967)) (node (node (lf 6644129827) (lf 12080414772) (lf 6644129827) (lf 6644129827)) (lf 1441187619047604256) (lf 7181459491) (lf 3277077))) (node (node (node (lf 237585) (lf 3473749) (lf 237585) (lf 237585)) (lf 15906218155) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 83417800140907063963435012) (lf 1089543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834789) (lf 6107603027) (lf 2056371)) (node (node (lf 85837127663781805736280084) (lf 12080783412) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4362575925) (lf 14832853197) (lf 141304359002305)) (node (node (lf 88255274378863047984037892) (lf 119860189937736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 16040927431) (lf 3277089))) (node (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (lf 4228243495) (lf 6241755205) (lf 13503584176538449985582)) (node (node (lf 17044108140563) (lf 14228168788) (lf 17044108140563) (lf 17044108140563)) (lf 828761849185206420) (lf 12544200348022960848916) (lf 140754200363192)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 69825364451359) (lf 9482770506747171700928)) (node (node (lf 11745419427) (lf 131956025983066) (lf 11745419427) (lf 11745419427)) (lf 55531042086981) (lf 16712016041) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 48933703852101) (lf 9224444023324234498250)) (node (node (lf 401425) (lf 3424627) (lf 401425) (lf 401425)) (lf 62126769446953) (lf 7449731147) (lf 1657386792662171728)) (node (node (lf 88520954929301) (lf 11275395112) (lf 88520954929301) (lf 88520954929301)) (lf 16711622837) (lf 52233044189259) (lf 1153060609606910140)) (node (node (lf 10805829789) (lf 116559507521576) (lf 10805829789) (lf 10805829789)) (lf 12953575599) (lf 14832771233) (lf 3260685))) (node (node (node (lf 1237127) (lf 3490121) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 1044945627757707400) (lf 62129722662957)) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 62127843418185) (lf 8892402629997261095088)) (node (node (lf 87421711769747) (lf 16107233392) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 1126021967331803290) (lf 141304358756543)) (node (node (lf 15235063971) (lf 138550545711156) (lf 15235063971) (lf 15235063971)) (lf 106115691389105) (lf 1859747) (lf 3277079))) (node (node (node (lf 368669) (lf 3391835) (lf 368669) (lf 368669)) (lf 12684992677) (lf 981897982156300482) (lf 1135039063399415980)) (node (node (lf 117108257235091) (lf 1187973) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674136125476) (lf 6107586579) (lf 2039929)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 4094074925) (lf 139103053766861) (lf 141304358904001)) (node (node (lf 99517413531813) (lf 136352864600136) (lf 99517413531813) (lf 99517413531813)) (lf 15235326147) (lf 16040878247) (lf 3309861))) (node (node (node (lf 647175) (lf 3391851) (lf 647175) (lf 647175)) (lf 11879702695) (lf 13758980293) (lf 132507192090799)) (node (node (lf 10671562903) (lf 1089636) (lf 10671562903) (lf 10671562903)) (lf 12416606375) (lf 120960574849172) (lf 17114816747)) (node (node (lf 6375858207) (lf 17046839422) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 14967070879) (lf 3219847)) (node (node (lf 1384489) (lf 15704342628) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 132506789159081) (lf 3457325))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 1333088032240467976) (lf 131957099724906) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 954875284410613892) (lf 61030211084331)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 15906513101) (lf 140203907735727)) (node (node (lf 1302679) (lf 16643981317) (lf 1302679) (lf 1302679)) (lf 12819259543) (lf 14966907031) (lf 68726792364093)) (node (node (lf 10671579287) (lf 116558433779736) (lf 10671579287) (lf 10671579287)) (lf 1135012671898681500) (lf 17114587295) (lf 3449251))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (lf 7181017131) (lf 12101460469257547055112) (lf 1941613)) (node (node (lf 1712273) (lf 3408249) (lf 1712273) (lf 1712273)) (lf 132503030849709) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 828750302635278484) (lf 13422362631) (lf 828750302635278484) (lf 828750302635278484)) (lf 16711622825) (lf 52232909840411) (lf 2089087)) (node (node (lf 12953329817) (lf 136350717116456) (lf 12953329817) (lf 12953329817)) (lf 17114325167) (lf 140752388227232) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3408207) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 58829979623499) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (lf 417811) (lf 132505178595529) (lf 974931)) (node (node (lf 6241361947) (lf 17046683655) (lf 6241361947) (lf 6241361947)) (lf 11584834534455200006170) (lf 68725718605901) (lf 1153061709118554334)) (node (node (lf 55528088969251) (lf 12885721152) (lf 55528088969251) (lf 55528088969251)) (lf 106115557105825) (lf 59930162274341) (lf 3162395))) (node (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 1679437) (lf 69826572574827)) (node (node (lf 117110136348821) (lf 12080021509) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447603) (lf 51132995624981) (lf 25233924184)) (node (node (lf 14832345237) (lf 819217) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 16980353229) (lf 17249050865)) (node (node (lf 1368103) (lf 128657088397396) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 127558517047462) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 136355548954736) (lf 128104984289447) (lf 128104984289447)) (lf 13893181639) (lf 61030076801067)) (node (node (lf 1695879) (lf 3408241) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 17114718415)) (node (node (lf 48930482233365) (lf 17046683653) (lf 48930482233365) (lf 48930482233365)) (lf 104465954128022) (lf 14899789974) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 4362592303) (lf 17114587295) (lf 3383707))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (lf 96218878664867) (lf 128106595147973) (lf 68726792478821)) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 16040714443) (lf 141303419363505)) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 12765570287955624935450) (lf 1720444884563509310)) (node (node (lf 2885984291) (lf 109963242962996) (lf 2885984291) (lf 2885984291)) (lf 35738221944865) (lf 6778806339) (lf 3490067))) (node (node (node (lf 6198790635083801870468) (lf 3375445) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 12175328513094859710530) (lf 132507057873101)) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (lf 1466531) (lf 16174948557) (lf 679987)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 1414163271698956314) (lf 12839352759550854397980) (lf 1148555359906676926)) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595480224) (lf 13134568224772871192612) (lf 3490077))) (node (node (node (lf 1679517) (lf 3375461) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 5436448837) (lf 69826438324303)) (node (node (lf 7822230220957683957892) (lf 13422362629) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 12544200349672429731908) (lf 17181909176)) (node (node (lf 2214846487) (lf 16107044881) (lf 2214846487) (lf 2214846487)) (lf 68723839311901) (lf 9298154428528259072156) (lf 141303956250817)) (node (node (lf 11745435815) (lf 139652204838996) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 16175145161) (lf 3506473)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 139654620758136) (lf 128105521225897) (lf 128105521225897)) (lf 1630403) (lf 13355929156955920744490)) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 6376005711) (lf 62129856946257)) (node (node (lf 10330573011789929414664) (lf 10200743943) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953526453) (lf 66526426865689) (lf 139105067180221)) (node (node (lf 35736342732825) (lf 98967321215016) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 17248805073) (lf 3178765))) (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (lf 128654538801323) (lf 1044949476249747652) (lf 68726792478765)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 8781650092566125297862) (lf 132506789224625)) (node (node (lf 6107160603) (lf 15704342535) (lf 6107160603) (lf 6107160603)) (lf 106115288604825) (lf 999920078253801626) (lf 141304358985951)) (node (node (lf 11208532131) (lf 128654940913716) (lf 11208532131) (lf 11208532131)) (lf 1441187618913386528) (lf 13060772240729089523746) (lf 3162391))) (node (node (node (lf 368657) (lf 3490133) (lf 368657) (lf 368657)) (lf 11879686309) (lf 129206509461699) (lf 139104396091597)) (node (node (lf 83418980732527781374738436) (lf 1106053) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661834773) (lf 5704933443) (lf 1859763)) (node (node (lf 10805813403) (lf 12885426193) (lf 10805813403) (lf 10805813403)) (lf 4362575917) (lf 16980353243) (lf 17249067257)) (node (node (lf 95119098552483) (lf 13422592072) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 16040927399) (lf 3178789))) (node (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (lf 7449468967) (lf 7315497029) (lf 16175194347)) (node (node (lf 1252017190627065862) (lf 14630469637) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 846776247694688404) (lf 12544200349672429617172) (lf 17114833147)) (node (node (lf 6375596059) (lf 16912449553) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 1576312102422429726) (lf 3162371)) (node (node (lf 11745419427) (lf 136354072559706) (lf 11745419427) (lf 11745419427)) (lf 97926090784102505085681668) (lf 15638012073) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 44535120437257) (lf 9224444023324234498218)) (node (node (lf 663569) (lf 3473779) (lf 663569) (lf 663569)) (lf 91880723694654925561987088) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 101715094462613) (lf 12080021511) (lf 101715094462613) (lf 101715094462613)) (lf 12953526441) (lf 52233044189211) (lf 1153060609606779068)) (node (node (lf 10805829785) (lf 119858042454056) (lf 10805829785) (lf 10805829785)) (lf 12953575583) (lf 140752388325584) (lf 3293453))) (node (node (node (lf 1368199) (lf 3539273) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 1044949476249747592) (lf 68727060930637)) (node (node (lf 801725406134829203) (lf 3473789) (lf 801725406134829203) (lf 801725406134829203)) (lf 434227) (lf 12396576851988690042896) (lf 9445818464107209818288)) (node (node (lf 86871888846994) (lf 16643981319) (lf 86871888846994) (lf 86871888846994)) (lf 9150449853405299277976) (lf 1810525) (lf 140204578824415)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 141300197744825) (lf 15772442787) (lf 3408153))) (node (node (node (lf 630829) (lf 3440987) (lf 630829) (lf 630829)) (lf 15906218149) (lf 1053955576194228418) (lf 1080994218401956012)) (node (node (lf 117110136283283) (lf 10200743941) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125460) (lf 1744981) (lf 206716307161176)) (node (node (lf 10805813397) (lf 14227767313) (lf 10805813397) (lf 10805813397)) (lf 4094074909) (lf 139103053766813) (lf 17249067201)) (node (node (lf 774711505958748292) (lf 138551887888456) (lf 774711505958748292) (lf 774711505958748292)) (lf 13624729795) (lf 15235342503) (lf 3162407))) (node (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (lf 12819243183) (lf 14832738507) (lf 17114734831)) (node (node (lf 10671562903) (lf 15704342533) (lf 10671562903) (lf 10671562903)) (lf 12416606359) (lf 14765695124) (lf 17114816731)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 1827023) (lf 3227907)) (node (node (lf 26940786647049) (lf 16107044964) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 136904835670185) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p2475092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe161c3806d07092b563b48b7d155a195c56a4b7d8e3e1c742b68b0496f70c7c5bcc1f304412ab61be8aac96ef1a0c0fb85e496eb0c7c1864b73834a15a42d14b718e361c742b48aac96df1d1c3a583a514a52d2e20c8b4a96db123403985690cc11006244840096d712242034b698146029c2d34a3d96ca196432b8a3d00e62d9e1be871e96cb1c6c38e837b14792d8e022811a947b157c51e4b6187461a1c3a64b5f87421bdc3a54b5d86f20bca5adc4110bc52d6636d86de96af16540924b558afe167a5a9cb3d09e52d4615a83ca969f07ac1884b4d95ee1b7a41dc89510752ce62bf840f0a1d202659c880896971a042f14b498e562d1e462878f168b22943704b4383f20c425a0c5ab167f10242f54b3d8dce2cee42888a696731e1459bc8a70dc10cd619a86ee966b16e42f14b3390a213da587c1e706212ace54a88b694e329c439547ad95320b92085c335154d000e001890702161eb4013802515661b241708acb90122afe3c288a70dcd2ace5598aca8f5b000c483810b01e62afc48785810dce22b43c4883b0f592afe001890711ce0b2408580f30db61b8c452878f118a2afa3d6c7ad0a212b9e24b8b0e957f1b6c55f838d0a160c542bf8ae6956f0cac5744aaf86562ada3d6c02900462aba3c1c0850f061eb2598c36106952a2657e872a91a70b2c3f2c5bd0db11f0e36784f280071f0c0018a7d11d51f0e001877111d51e0638086d884030a74105416f863a1bc2001c10b01e6236446980250046000c00088d10a16143420484b1082623bc3e1811b02de160c04a826501ee2a243de88e30f021f940f482008f8700a401187c30f1220ec2134b2f81e629a255dc3790e3d29ee55d88b08217042c53d89069577081c3f8c78d0fe1042e0858a83962a23aa085c10b01e62aec55c890f07262a0a573c8d911a607ec57347eb91561faa57eca9510dd2aee08580f315fa2aea573cac901292aee55d8027004a2cbc4738ae70d920b844048a890f0a238c40f876d076a0a744814ae795ce2cbe539831d0de217642864b2d964a1c32573c8e70ec61db44858ae712052cae5528a629653195c32c815f00e52c9e0d28b058cae2c12592ca1f10152c8e50f8852964307cc2f24b1f960e1fa258ec58d0d1e1d1a58dc4130bc52c660f98aa894f703cc53d4afd87262bf258bc28901292c5619187710ddd2a0e5798a82962717b43754af3863a1bba541c8e715060d544058af307652c46586881e961f12643954b0d91762022585c5790a152c2654a872c95db2bb44034b07917621c2582c65900e52c0e45787c590d61f12580c5f30dd52bfe2fc86ea95fb1d5c4874afb8826143a57cc3ff09f52bde3c388a894f7146453d47c791661f1a57ac8a915e722ac4104af18f0e22a43704a9b8bfe2a6a557c40908262aba577c72f09461cb23d2c08502761e943e4c8b50f912a5e3718a970e5d2bb63c788c50e5d2bae1bc831707992ba615a83d095cf009c012836b05ca201c4048ae710151fb63f683b10f12208a573c78f0f0a1e1c462881f117a1cb41d886990e152b96164831d061d2b8e1ad870c95c31e243f64adf8da2201c463889887fb0ff427d4add865e1bba56dc31f06252b6633f874895af105c2884ad58ad61c6a569c70d15a3229c567c8bb11712b2e4048a82958f1dc43754a71952a201a100c19311b2009c0128023075a2b1c56588e7057e0b8440487850fd229c41004acb859229cc18e830f03f62b2a544c32703e617d41888a89082e286a53ac029004a29d2566c2bf05c12b2e1d58ac98b06142a563c7570b02169c28785a3094e104c24286eb0bda134a562c32f0dd92b0e2fa8a9a95831bec29c4abf8e5e15c42854abd85920c5c1874abb921e2ae62c0850a95172a2c3f64ab7856a0f4a55ac6650bc92ace3c28ab1914e1b8a557c42711dd20463c68810955b0dec0394aab914e22ec40482e095530b2418c83108f171e2c42b4aa78ec61bba552c4f3154721d444a88549543215c54fc86b101d2a7641b88519176214254dc3330de12a66522880c952f229454ac8c711892a4e2e68a4b0dc92a4645488ab11212a3e2c58510951b20ec545c89511592a26469802105a20b3c00f47e391461f8a543c34910271e3c4094a858eaa1c6a541c2bf1503009c01282e094ff1d9453ec3230ddd29ee53488ee8fdf1fbc41ec78b107929e645686e694ef104c2f34835914620d253ac4d509e52926524880894e70b2418e831094e30a744818a6f8bda29b63b686ea94d70de438e4a6988261432533c7cd0ff3221c3fc4a65857e0d8416e4a6387e61732530c7570ddd297e26a86d0949f11fc5274a538966294a52ec6910966025252dc5ad0c52184a52cc6db0e59295e2d6862f0c21295645b887b918e21ea529c28d012929462de801e949f120438d4a4d8d0a1d443a34a4b90e2292645d88a6944f289c0054a4781820b82522c78910e9290e2dc86d894831dec0054a3f8f0a21442784a2f801607445174a3d8aba01ca51dc61f0c4a098424080729473070c0e04a378f4a28d603087998efa1e62519c77901961dde3bb800a9463002c517c0610eee22cc3cb46558caa194c0394a1b8dae286a516c63914570dac3854a2988261422513c0850ef622d43d24a258f4a0212511c12f018202fa510c709143f1e1c45e4a1d8202143250dc1f30bcd) (ReplayFast.packedGroup 6 0x315e2c2874c98ab16043a54c5386e61c32628c0cd06e60b7a627c15105bd3136255861c8f3f0184433879e98971b2c2e44c498c561c2a623cbcd15662fda622c1a5079d1dee3bd800a8f330a7c0308799100520b6451882c9887030416f482b916a20aa620c4090bc522e645d88b90e1530fe2c5874e987b1dcc26886c098771a7c385865d959e223a32dc65b00e21972418c8b310610fde2e585d10b5e0fda61cc7010c3d30de0f9830c986b07e418a4c3380de01b432f4c318ab61c7c617c5390a6a09840ad8a4f00e52f262de8bc8985b0a741c983b09857159c2b48072985301bc0388382984f06441d54c2585ea0bc40b280ea98470e7c07e830e98430d6c4e4489b91361b4254eca9d084d2c5e01f8b16949b1bdc2c68a4c983f00b4018850094bf0fcc52f85c9148a227a60ec18d0a211e8e45987a298372a6416e4c1987b6117a607c02d02ca2c12605c02d0062140a5edc2bf05b92cf6317870896470a7435348738c720fcc3848b2309dd214e45588528f8322ac439456f91561f02031c56f0aae2cf44ba856f065e14fc2a98b6912c2142c454877117b625344ac897900ca018c6058955063a0b241c482f298170dac0688b91117a22ac4058be1857e0b7a41cc8ab10712cf638c8c0e918b16e44b647198aae15ba388c6890e8d15be19780a70146018c03388c50ade169c3b38b3d18061dac388871912e225f44ba89590db60e4c5f08b470e592f86045806718162f82462c5631189305e3a8867f180d304e5a3872e97c319945f049158a323042462c32f014e028c03385a712f225a446e89150a7e303c4ba876d0eae1dc4285897112fa256428486390e1222f445b88b91156231c45d8873118a207c6098871082e100c280839306b602dc39683b114a2007c332829d12a217d460ac1ed0bc9304e032806311ba245436285cb0b92070c1f1841702020414280801f01d20b3c18e838905e1303e19780a70146169c4b489790a7e303c36d85090a1625f4209875f020225744ac894d0a322b8c608cad10dcd303e05380a30b4e1b8451088a712e222ec3b988b915c62562606c5190dcd302e22e8c09882e1422603c6f70e8d301646686a5112722544494c038ec6169a600c7630dd51e1e34e878711212ffe2898bfd8dbe2cec2774b3d8ea6169a54fcb3d09e1215e42b8a9f05bd2fee1c9872c97f318a45df47a78f4e02125afc75516bd2fde315870897eb18a42e54bf394aa184a5f8c6270d7d2886370863914412f8e46288c711191e3e072812c865f1604197897917c625d44be8bf10ae214fc2c9878f168a256418b895517421b823c7c0a501462fcc462878f116e1c341a983d306b625625f9c0a501461cbc1c683d1072625625f1cbe30b261bba5f1c58112fa0cbc4bc8bf10ae214fc191831d12b225541b5870d17c622da5f8c581065e25e44be86db12ea21c44ae88a9129a164c57986ef0dd6255419183270bda25644a8897112d20a740228a2d039e230c3f8820a9153028c0508101065204aa197c563065d1e1e3c388a90dcd2fae209843e97af030443a4aeb871a19943a4487587c61402197c581065d21c605380a10f13104c2f9843e8c1b0344170432f92fa2f5c4b085710a7e164c2bc896515d625d419782bf0f110cbe26a86ef0dd617cc4ae85ed12e217d44a88969065e189c314896d0df21c741a9860d0f121e160e782dd1532298a306c6270d8a16b44b686f90b861c741a98af312aa0b74403878f0c190cbe1978959053a1e140e7878995e625523c2c3f30ba221c443a87850f121fa4447885504162a8e353842109dd0cbe1f9832f067625544a681cf01a2145455185d095d725f42bc896512c21354575895517ca2fac4ac4bef871a1cba5f6c6db0dc12fae36d853f17d22e544a64be9814602845f3c101064204aa5cac51717292e4e5c986e48c1b216c44c88c50a561b4439584430b561834332861d12d92f9636d8571168b2d145f1c78f118a2f625f0c66712da2f762dc861c95d725842c98bd712fa15c436d80a301422bac3c788a517ba2f7c4a6810102552f7e28b86e297bb0c6c371851712992bae36d88c50e5e0e345754bdb80c62374080810501d52bae36d80a315d625645ecc3930e5d2f5e03380630af215ba528c91511ba16ec5284bd5853a08225e9c29d0d3d2f461f984ee979f0294050832716f12f36333872a951316b431486671512172a5e5c1f90bd52f260fc85e695472a8c27b4bc78df6155c38f4bc5918a1e3c43785ca97871b8c5e0c8a70f0a21c42e54bbf8b5a172a5decacb05c92eee37b871a957f2afc438482797320fcc552478d8f1a209a50fca1f10e52ee618e82c905e12ede18b83d2976b0fc42e44bb38ece1c925d8c62f0e152ebe26b84d914612eb62d6863107ea17225d5c35305e12ea62d686290b9129060cb80cd02291dee45a877a8efb1df41f68a40946f28dc0424ba7819a0b7a5d2c2bf06aa0b725d1c62917311e5e3cb8060944328844544ba1914e1e1445c8b9f86c21c325cec1f316e92e6e06884f097330fcc2e44b9786c21c2a3bccaa50b911dde3bc8776972b1b7c0688b93915e1e2c2784b9186d61c325c7c2bf171b034416f4b8b8b922e265108872970f021433987ab10ce22225c2c6c5039e2dfc5c1ca990b952e061c9873096ff1b240688841839e0b821c3c8b31081)) (q (ReplayFast.packedGroup 6 0x33ee4ff866713f933e64e48667139533de1f984f696cf1bec2af8b6699eb320c4704cf3839e172a678c4d719df16cc3d74ced857e0d7c675c0d305bd33a60c283ce99cf005c009803e99cb01141044ce38f921fd4116834f015a04ea670c0450855337620b85ea99b716b43188612993316b43388c989913322437d855b0e3e0d4c66d8cdd19be156c605896916e222744fe8bcd13fd337e0e7880917b533762ad8c0b12ea324c44e8bcd141d336e37d855b0e3e1c6c130838302ca13fa66cc1cf0ba1322637d855b0e3e0d4c15f8c8919b2232a4a2c37d155a293c245853b128a140a644c55b1816254461785710e5e0e4c4cc8b71113a32244d14cd99016335e16f8cd5818213fa3d2c2730f4930be37d871f185e1c6a669cbbf13cd334632a871c999f12b460c4c318df6156c38f871b04c2302c6188ccf02ca01cc527853b128b02e44a24ccf8ab613fa64ac4d50dc6229c4528851102a2a54277852d0a561cbc395813708d6127464a4ccd8cee178a654c2bf1951332e1708cc98d9613a42e64cb98c3a32e43904cc795320b82662c4d709b21dda661c101024d3306068897e997f32c440c84dd89ba002a65cc443197132f658682e10182205427f8cb50a7e1b2c2964cbb91da25644e486f90e3a1c7c2b686548c9319240308884997314fc2974cb78be6278265acb07161a17345eb82e0996704042854cb18b66136c40c4caf83862e92656c9a7193a283a655c101061d32a61ae8ca783960b72652c20b041206b40f44ca389ba136c09b8a2699430e4c4e24c9f8f1a233a64ec29d07611bd619d86f49937281c4e58971120a2dc264cc5cb144a18c451a4c97873632561cc8a36992724244ba8b71141132462f686ec991f1bbc191832913051e860e68357052e089c3d04c8d86521bba645c139146132265e689a4990f24444be8a0d13a22dc637c8c810ada15ac32a8b7092cb259400b8013002a206a642c2bf1031320e19d86ee8f4318cc3d04c818df21c6c38f837d0ca931fe0f3820898fb293c1f0848b09121c6a63dc3f509dd2bb61c98aed11430d544504c798b1a163c00b4c7786b60ec263acad1176131ce073837705e531c6022820a98df0a1c14581c098db07dc2f54c6b94022ec45044c69808200f42864465895a119251ec98f164625fa4a0c941129328343178a04928b062c09f4941941a24f4502484790d6211c49ec5ad0b91247648e8a070c5e27fa49cc02f005a0bd249ac5bf05961b62498c3ff087124b61fd8438925316ec2f1492585e60be416581de9243028401d491d8c5618e44fe4919934e26ec45a8a00921b14040b384fa91f30b3436c48d7820a0c3a463c2b904b6093c30f48bb973e1c2431c89b4916b0d8431c88ab164a1c2a459c041007e17aa455c1cf14c9228e17a82f304ba077a450c2bf113f073c16e42558c3a0954312489d8df628f200fc905003d226e47a889a913323b444c4895921a2252443c909110d21b6488886c90d72404435486791e2219a42ec8e910b9216e470885a908f23f4423484391ca210a40dc8f91035025646e8094807700ac01d404f8056013a028c02b00a1012604c8048808f0264023404b8132012a024c0330091011e0198046809700cc025409591ae025200bc0170129005600a80948027004c04a401f927a007a44dc92d003d2266492801e912b251400f48879282007a436c949003d21ae49c801e90cf24a400f485d9242007a42dc919003d211e49a801e9087247400f481b9262007a046c08d003d0106020801e807f00fc00f408f811e007a01ec03d003d018640d8060810b219c042479d910e1e723bfc8870efd002e451800a8fb7228c3ed47bb91461eea3d9c8a30f651e5645187948b6f22d42db4829916a210a3fac8b50fe91f6645a87d88fe722cc3f947df91661f7a3dbc8b30f6d1ebe45587ae903322ec44d4815917621723ffc8bb10291eae46387aa8ffb231c42d424d905209323e7c829103105564358154816b21ac05a47a1912a1e82368c8a10da11ebe44e86d08f57226436847a9913e1b422dbc86d0b6d129642384a4849b1ffc12647a18ffa09320aac7cf02a902d63d780b4810b1eac042479d8f520212030c7a100c11e6e3cd80608eff1e74030400b8efe002a5b7c04116dd28f63b48a3c986b0b3c61a4c238642308a388c6fd0e212d863ae8b6096ef16f45bb4b738ed62dca52ec04114b90a8e04e82a28543027415042a5813a0a920cdc09b0335066604d819881af009406b40d9804a036214fc09d053d074e01381d283ab009c0ea40f7806a03da0f4c03703d1102e01c840a87f300a41fc44bf813e12fa024c0230091011e01180468983027c260404b8046012a06ac02501a92f3e37e8a42880300c42004b6b8bea2f3a202c03116d5014e0188404807700ec02944d3814e134a074c02d01d103b601680ec81d700b407540ef805a03ba15cc0a505710ade05282b68353028c0d4404f8076013a028c03b00a1294e0208a5281e300b407842bb814a0aea0f2c02f03c9101e0188406880700c420141e3805e078a0efc02f03bd078601781e0983311f460c4c67883217aa632cbe30e59318e2dc85ea910322544404c61882610da45cc8b90dc5317e16e880b9156202a43ec8bb10f922e645c88a698bb133c2d24c5b8c9e19440394c59883212da3d1c7a30109) (ReplayFast.packedGroup 6 0x36646568865127e25cc4e683931b9521962b886e111621e346d38d931b2115de3ce8a2510ca15dc26a8a3507de36be2a084ee9b4f15c41c98d90995b366415f8daf127e25cc4e689dd07260d5414e8045195a208440f881d0fd6202c3ff8a9504160824654834b06922bbc39681c504ee05dc6d34daf857e1b8445388ad114a22bc4588b0d112620ec54a87c50f1a32a45408ba71ba62bbc3968d930cda255c49189c10a3236ba6e9c39312ae248c4e080450a3237546e94d99857e283c49d890312de272c1c983550dc2229c4528b0d0ffe2a546548ba505be0d2c1a48aef0e5a07140bb80ad028a09cc042879d144a1dec3fd87cd045a32c409d47bd9bba1f544e688ed12b21b843de88a513062a54397872b179a0e3433289c9193e040420b8d99062a07ec28585831a25327e2dc86010bc51f561c98d93193e1cba3dec6e1168a229c45288af12ae248c4e08a950f8a1cbc395839b073219ac3ce87bd0faa37326eeca0f1bb72d144e54dd992421dac50a8a111ba336244ef88a7115a22944578b0d112620ec54a87c51ba2373c654890b12ee250c0228519174e37546e9872d0cda36ba6ebc7d5033536be02285710a12142c20480f30852046425e81731b5d3756573849f0851374e3948c97097a1a7423b8ce09ba3362445787c5114a2a5445389df142228544bb8943075a2484397872b07360e64335879d0f7a1f546e68dcf93262f9e0d38be69b9b2c3428c8ba71b0f066c6c343c99b6a0f226e5ccad06aa36a6410881f103a202c3ff8a9519522f6c1a58da9069137264e188a113c9347e0d9822c87930f2439788cb119e2bdc3c68d890ed61b84656c9cd06aa32b21e4c3930792232c57b8d890ed61b844e643c987260e641cd841b057e1cac1e489cd139623ac4ab89230cd61b846b887a7114e22b43ca87e3160e2c3457089c71952073c66f835f192e370c31d80490b96347c10343c98e560e641cd838d08361dac4a18977142a284433586e11ae21e9c45388ad0f2a1f8c5708dc5132601240d38321194a0a441e483531b8f337c5014dc5961a2c1c485897712860afc6cb8a031b87073c31d82e10b9603146924c058cda0a4c6024dc186c636fe320870a9b7b09b413b82089b770a8c1228db986c61c2a602cc050e5936de163834a9a430a6431e81cd1a4111f627d83db87b611f4201482b905628d40e683f69b6b15c45144db3881610a26d8c4d509dd36be6cb8a249b5b06d46a24dab9a4a172a6aac2bf0a7e147c27f834b018235526acc79f0ff60d8415f8d589b532bbc39681c502ee09cc6d3ca250cce35e2592cb25173d36965cf8d9d964a0b7a6acca651ab236726d1c2990c821a7a6d0c025004e0b8a6cfc09d0d49340611286650cda08b43fd879f1a0225aa6cec34f038a08b26cdc04519c210a41f2840a9b330b4416788989b2f2e9c6548a349b2b0e4c6c9c3551939364665989829b1f12ac22f4d8d85a21b626c5ca090b5a2802420c0c1108136263708a148c5b12f4316869c8b7f0b3c2df86d89b0f01145b18119018a03da6c2c52d08da14ca59fc1e7167d360e0228426993319bc64c44a1808a12826c0c1fb0bd535fe59a89fc989f0afc6274c99839e32623d2c2bf05be0d2c1a480cb02ee1e92627c35f189d35f623c8a349af728946bcc7f5045935de2048d758852256a5d3c2bf06be2e9a2dbc0090b6d35466a888ca9ae70d8c385823f069135c61cd83991449128657384a1085135be5f689ba9adb0d241a682c7027535ae079850a992b2e4c45380cf159e32541b1870c9ad325540098017002a21726b3c67718711116222852a9acb229c45287ff152a0d2c28f872e9ac7262c68b89d69ac3354c5cf4d5f86c20afc16f80c11abb2e7c6adc53f09fd05e60bc8171023135660ba8d389aaf0afc1b08b9f0e1611e4543854f028e05441a58d5585be218640588168a9f153c3bf88609aa722f46a8caf717d9353e40888b117d9353600a8886950f0afc5434d4b85661b0a6a4c72b0cca17bc2dc86bb0bca30e413e82b3037d351e27f89e49a8b182c1164003804a008c00181169a8704040944d4189fe27aa69fc5b90bc934f65ed8ca91a7707145184d39857e32a416f877f015a1f3409d4d33857e0d8469b8aef119623244058acf0ffe33b46548b9f0696152c69987c70f2d34de15f83610f3a1e8c3e68d37173e1c2c2a5854d0f2e2a1e654823f150e201a69bc2bf117a22dc40588131a660d2a69ac0d305c534ce15f8ced05be032c09d4d3189b2032c27845f98bf21bca4a2c22d069d0fa63d183e91449156e37d855b0e361c7c4a28c2e9a5f16b44db4d2d936e199c4dc4d2b819e046a683c53f1a0d34a61f9842687d31e5c1f4877a9a4f17bc58d477d9a4a1eac2e682c50ef934962d885af0ef5348e26c80f69a43080c2e58d1f8b6207a2434c78310d215da68ec47509e52d9e26b84d90ef508d614883d0837f06fc11a4b6596ce19545b24d1b85c216b456f4d19859e0b444364d17820229a268acd1303f214442c48ce69a2707e420c8ce69a2300cc01b82069a1f026404e820a9a1b0fcc27786cb14c5342e13682770405342637188a710a22e4c27b8cc507ea1e5a1f4c4d707d213ba683c3530e3d3416678822c96cb1bec5b24d0391522532680c5b9187133fe1f985d099fb23b4582865519f1299e09d8a670459))) (q (q (ReplayFast.packedGroup 6 0xfcc06881151a4613ca250c1311352269c6da89a5057e12844ce89a110ca268c5e685ad1196232440c87c115ee2ea427086de90cb1dac47289510f7b32042b488648f53160c2bf8ce68e4315fc28444a18ed623944a8856309f62dc44d083e313460f265d48afd179904c609883c9057e1ef224fcda91b250f2609889210792128424f8dd11429127e15f8a890ae2127c4ee857713d6280430081cf0e42282433385ad14c61e14437887b152a296c1a0872c8e4327741f982bf12e624fc4ba8909120e15c45b289f70aea13543d485730e4220344038a4510262a543d58d1119b234d439685b10c7a289464b87f506be04d46a2834e8e43073c4b9893f120e0afc170872101a228946b88991180a069c25c85a68f53073c4b9893f120e1994251866d0b7217940f38a250e4220345228ae119b21a641014721839e0afc6548ced05c228d40658d111a4a29143d445778ac62dcc2d1859f04d213ec0d380e90906006c201449f8ae2248437088a7115a22944288b0d15c220ec54a8d35193e370c2bb86670e5a0e6c3908be716d2275c24f89e496d32dcc134850b1477041407447218dc2229c43e8cdf0682296a2bbc6e1115a2b846e18c9f114a2a5469a883b114e2c344288b07172628ec5b4872d0736127c64d85730e41127e65482bf1502144c676857715ce127c6ea8423008a0fcc5f3898a8e431b844528a950e5a229c5868b93115a2b844498b0713ca279c64d89e319be1be4573855706a61c8434e4b698dc2229c5868b93115a2b846e18c9f114a2a5469a8ca9057e2a044288b0709462da42ba8d7f1b3d370e01980371266369e0e782069b3f1b844568ae1193e229c5868ca9057e2a0458389e51256337c512835f146a18ec1f88cd896d32e4c2b88d9f0a26369c4f889f3039e337c1f98d0d0df22da26d3c5710b6d367e2db89e294770afc5868a81160e249c4eb89d3039e34441708cc9147620626c3c09f1b3d35fe2898ced0aed34d61cc8d1d8cda1cb264fcd0f039e259a649c1a706420f325b4c35319b214fc390c6270e412a265b48a01039e2a245b489dd1402073c4b9893f120e324c50489eb07e6327c46587c11016344451d8a62993f277449082bf0e5619945f38991193e0114068851508120b84213883d101d304e0af85a896d3248437088a7115a22945838b0d15c220ec54a872f0e562f34332866b16d2248419786011826334626f8ac116e1304e65482bf1502326c6768cd1039e304c6888d0f192e2f9c48b4cd193ae24cc4b38d7f0a26325c20484bd07de108a64dc9e518262f9c4c34b698dc2229454a872b0cd61cbc1cc839b179a229c45787c5075a276449b896b17ce1e8c3d3898d0fa21eec6e6432f865e2da2560c02d006223d42b18504865f028c053832f0b5112865078a1113b61b844538b0710a22c34250857113fe0afc0e782e1018225bc481893b0b6e27d413489e90a2634345318541147716bc2d88d1c8943283c4ed86e1115e1f144528a95115a20ec4538b0d12de24ec1d689210e5e1cac1cd839917ce263c5d3851909421e8c3d387d10f76361a098c3c9026228ec50889cf1b120e4c57a8d92947736d451d8a0f0faa273251dcddb0faa1b8447589571246229c4528b07161a2a54654872f0e562f3433589c719be0d4c1af8cbb192e34444e141319b6a04c2432cc8104f60dec61545b796e6155c4638ac1034204fc05e8b0a816b135415f80cb027202d213dc6f919a109a62b184fe846b082c1038269054504c620d83c910ca04c44a189771b12229c45688a515c22a54397872b071a0e6c1cc866b0f4e28943ca87e31b8a264c02481a7064208d46524131857e04c42db8991034e09ec46587c11016326c4f588c713ee135469a87ae918f155c2bc85a284f725d4484872f0e562f341c6866514120c841e686f90b720f441be8a3b04f6231a6ccc4bf1b2301844264d3592e624fc4838a01039e16bc2d88d111a39348615f835f1a69347615f8ca919da0b84519ca330f2d34461fa863b19b116de20d82bf0dc2229c45688a5160e2c345708a9515021cbc3958bcd071a19ac5c985b71ac6073c68782e11992032c688877d1ae116de4c381a713ca0c8466f8353079904c615f85b70262347439741318b6e0afc098872b1a3b232c3e0880b193627ac06882e1195b073c5004c9b8ac613ec6498a0119330f8c5d4413187320e6c4b9893f120e0afc33286670cd6324c5048d710f4e27ac2dc87f50fc6034450081cf05c220344038a4515c2204c69084130bd6079c101869919b2172c1fa85b11a4a325c116813106be0d3a2dbc3ad057e1b8445388ad114a22bc5838b0d15c22a543e28a81174e1cbc3958bcd07360e643358b93182624cc4f289671ae21e9c3d180d10a2e1eec3e882e10336071408a8b6701ee16dc40c4c13974e0afc5408ca9039e343c17080d1125635c46e18c9697270afc2b18b93039e33541704b9393fa23f44b48b7090cb283c5088c13120a25c41c68865131e069c19083cd06f62ab461584cb0b51219659b8b0d160e21445a48ba719520e6c4b7890312760eb415f88651ae2325c64c89e901a2145c17081c516ce34745c94c9992de240c49d8c9b193227fa432c665071a24144b884910cde281c20986f90b7227fc2f58cdf03f607e41a988c719ce06841e743c9857e0f246ec87bd8f7a) (ReplayFast.packedGroup 6 0x2a5453282df19520d241a5872d15de0714065817704e61e9c042800b0ff63412222c361057e2e7c385854b0a9a2a1c3cf8a351106111432388ab100e204c54a834906961cb457786d182ee09cc5124445857e11144058cf105be032c69e4445902e232c5d0429393d225bc481893b06c20afc14988bd116e202c4098a9514ca0b7c654834906961cb457781c5018202b40bb82730f4e02140058b650ff627d4116852519dd0a4e4f4896f12060d845cf8d551aad09be1b082bf180a111439788cb1192233456787ff11262e7c3858dc106920d2c31f86390c56259c40582bf06c20b7c53281c5028e36843f5877f0f3e28d43da87fb109608b403f80830cda0a4c1378d390a861b443528c8d8412011425f47d58c721a9a222cc0507320e6c3ea8361057e32fc5418d01191a22f445b880b10261ff454a8a6505be32a43958bcd038a19ac51287f5045a0d3c0a280ad146a338c3bd854719461112680cb1512ad32361b0870b0c5618fc5cf853f1b821f5445a8a83197e0e6415f8c8d192e19ac39588cb1192202c3ff82df1ab203042a18d46997f2c544914c8d87320e6c15f8c4f028e20344038ae110262a541a7872b0cd61a64646822d0ff61fdc6888084991b07140d98202980b0d8415f893b120625bc467872f1196232456787ff173e1c2c6b983490696051c23c879f11061e6c4058361057e22ac53282df0c8e0714056860b001632fc678854e919f0e4c58a89ca90830f3413e82590571127e08e8841093d1f3e2ba857306c20afc5cf8dc10a3e151c2a4834b146a1f3c51288cf1a6925161b082bf10262a541a58d3515de05dc69b49198c721a72420c84112320d8415f86e1114e22b44528acf161a1ffc4498a95173e1c2c6e08da105ba34d462786270c7e18ac0e2894506920d2c3968d6502ee34e46808962928b313c15f83611b421ca46c387971ab21fcc28f894497430d24303872c9083283c1b08cdf13fd127e08e849f1bba1f5464689cd12ae1b844528a950e5e348c395449f823a0d8415f849f10821cbc46588c90fd6202c57b8acf0ffe2e7c3858dc106920d2c31f862b028e0afc1b08da114ca0b7c37081c512e628d43cb877f10961fcc3da822d00fe020c1498c0504de34e425f82090a860114368484187320d8415f8c8d15020b7c65480c11082232c4648af7159e1ffc3708b9f0e1625cc29f8c4f0c7e18ac6ac85431a81210615f8361191a0b7c060839907361cac5e68d4512e621043708ba1114e2b3c6ae4d459232348e3358ca9057e2a041cc83610dc2229c4568acf15c22e7c3858c4f0c7e1a643cd8c971a231f8c0198ca499fb151c2a48c96974325cc4af86e10a862e8264dc8b70ffa14aa420ca65038a32a44b988410dc207a44538c9b0fc1330e3e788c299370afc1b082df159e1ffc5cf8c4f19c5323640888b10dc22462420c099013a25cc3708a8b04111b4609c813501ad127e507849f13d2353c1b082bf05be2e34060898f0a0b069c1908cc2893f0d8415f8d4f05be030427f81318a7e358208ec131093e26a44d2811d108106d63c586d0823b15c43b1891b129e0afc53f899919360e4c1aa899f0ae615d408e899d09aa14144038b0d10262a543d5881f069234d439681b507622894333829b1af114161aa82bf0a0a0b7a432c1a70b45210653f899906aa0e4c15f872f1196202c3b182df018209a44ce850581a232344bf44358ec6158c28285a90b4612a424186eb086a134a24fc131057e219458a8841128625dc50889cf07260d5424f484199fa1d8c2b88c9b10822034403880f161a29143fe8a95103e34d46ca88eb12ae248c4e285730aea271c51281cf0aee20a44e486f9023a270c26a8d110efa002405a8139089e03cc298850f1602106429f859f0e36194c269411d8ec6158c134850b1a4604742d14d238ec6158c134850b0b4602dc0af80e890831d8c15f88411b92348c1aa88a1171a32344c54d23857e271c0e782e101a2323a420c2bf10820d5416f80c104d121064e3884104d133f64e58355072625bc49d87630ae20afc64d89f50ae615d467e8807161a204c54a881f06920d2c39683b10a4a09cc14b87ab144a183c0da8d7899fb22844ff4c9b8aae1bec2d1871b0e3e05841308382990314546944bf989fe14042b08b71885e2da61ec840296cb154c27f4b4791fa1ef44fe4a898b5a1e12432c13110ca2a2450887d5139d2a2654487d50ec6323c54487d5138e073c3b182bf168e232c3e0880b0aee2f6c170835301a232ec4e14b47839e1d8c3958bcd160227040228b47138603441f982e1101a29145708cd90d32082a5a3c9c90df20cbc2b18cbb0e3630a467e816115fb168c576c5a90952134a544c9cb15da27fa432cb15026115de0e78bf889c32a8427944a18ee22c02098c131129e246c4d389a5094226641c98b470e5e34d43968aef0cce26841aa82bf0dc2229c58687ff174a0d241a581c903a205dc6bd44a1826226944d3891b11ca238c4a8894f13520afc3b584a1133613842b88577133a144c36f88a7114a2c1c4288a951a6a26841f98ba913462d944cf85730aea1354512881909e6032c69244e1934e26944cd89210ed60eb448d88e512a2253c5f3897f0a321b7c45388a5115e21445868a950f8a2e9c397872b179a34d41cd866b13461e8c3d38b710fa21eec4d0899d0336)) (q (ReplayFast.packedGroup 6 0xe162b18af8868713443b982bf070a16dc1a188838ee60cbc50188fd0ac61c9459385a88b6f0afc1a98bdb039e16dc5004385900e204454a88b10e5e1b8c2b88a150ac6167a1a1c1cf05c203041348a150dc6229454a8db50e5d04c600a8017007900ee03e88830e0a0d0c1c28773065e0d841c6813100762a1a098c8830e0a0d0c1c2807d165204c230bc1a702590d0e30b888306c20e4c1c6807d16520d0c66f89448687271c3b9834296530d841c983990d2a0afc3e78b8d139a201c4088b290ee62a5446184d1173e1c2c635853f0a86189c2cf89f70ae235224a2c9cd0ee62512543c99119be262a471c6770bc9185e44183610726185c4e68cdf138d185e03e877311060d841c9838d02620d0c66f8944826301f4441836107260e6434a861711c62ca44558a8702622802594c361057e2034403881115c2204c46188b1173e1c2c23c8bed120e25cc4ee8a01008a073c5d88645040e082c6dd880110061fcc51a81471a3e0d3a543c36114e2185a471c8e3150e14fc45e8b9e8c2f185c4f54a8790162bdc4558bed1401238e268877306c2167c2b888e3100e204454a88c30e561c2c3328627150717bc35c4a71857e335a4a2cc931321238e15f836119ad22762648b54910701f4537811c90bf0f8c27d477d8ae61caa1c5c6270c9a334a1a0c2b3185504761c9838d00fa0afc08e8341121225d450a89cd0ece0e2c1a98aad0ace133c32b859f0b5215c41e381a70d7e26443328a7117190e2e3b38c93132203444ba8909113a1ef44fb8a0909aa28040e78d1a86830e4c1c682bf06820d4c3e7877d12f2273c4c987730077069c19083d104b20e2c0b481650b5204b4268803a8efb0afc1a987cf19be0e4c3b3832f138e23f44c5837b0efa069c61587b9899e16a23becaad005600b4470855b834e0c84096434187260e3415f834119be1f3c47187670687271c649898a86830e4c1cc869506ba0d0c501869507320e4c1ae834106870afc0e786e1114e22b44528b07161a2b8454082e11b86032c664877d0f7220621a0c767065e0d0c1ae835f07260d042b889c711f624cc47e8967168e22745b98b0513e21c9426a85730a7e325c2238cb30a62262c42f851716990d06370876706860d741af82bf114e22945868815152a2a0439583410a7e155c4f8852f89aa14b21a0c71f0df61be44f889fd1266259c26a866f1b0a325a08ec393071a01f408e890912ea28544f589cd0ece158c56a86d509fe0d04556837d099e16a41e281a714760c3a1a0c7670e4a14bc582411d80fa04742ad83410c2f337c4f2434193da0d7c1ae834113ca1b84453887d0ece0e4c4e188f512c223cc495895f0e5222743de89e313ce15cc66d8c968ab70afc2ad8a828b6f2514501455b87260e3415f83530b6e185c2ad81cf0dc2229c4568b0d15c20b8468780c104d2238c06282bf161a0b840608b6513f215cc6b88d251969156e1a9857114061d9c2b18ac104d20cbc2d18b290e4904761c9807d057e047446d809712ee257c4ab87670ab6258c4a282bf0686259c0e78cbd166d047603e811d19be220c4f24a839b8e25162b184ff0182202640482de91c7273c4c987731925220e3708cdf057e229c58682df018209a4501487f85661afa08ec393071a0afc1a985b70c2e2bc408e461790122a022dbc8d51226250c49589230ece158c3928b0509fe14be0af83cf0d6616a208ec6e111961cac43f885f06820d0c1ae835f07320e6c34a88a7161a04742db8c970f06222c6c286cb0ce6111c30b84790a5d16de465872b0cca217c1a18353072619bc24e852f0a7e16dc06084ff13da279c3b386f90c9a16e465c45b786a60afc17081cf13ca280c3b38b93197504761c985b7023a0e4c2db88a7161a0afc17081cf14061d9c64489f0823b030408e45b793da270c4f187670af216da3dcc5b10fc2200c0f482a304050a4e3dc87d301ee066c08a411d89fe020e2b1855313f101f608e8005134a01f448d894f06c20afc04182930e5d020e1b088c9159e020a3e7c51701a21b9452482de852734d43968aef0cce0a4c45e88b71016204c1a4834b02ee02143fd8a65088b06bc11e822c85270d84041c70b0c72268203ec39313322c544d38083134a15c41b082bf00fa0a4c45e880b05be0344659897e852715c41c9839b11c6253c5cf8dc10a96153451a87d31966142c0cd897f01e6145c06886e51606045203ecd531236238c4a78361173e1c2c6e0863f00fa1112041c9a7010626920d8c1b103a909be4908be68107354c48d88e3129e0d845cf870b1b822d2431f866b192e01f65f68a49189d001608e849f04de0a4c5438c050f9e2a0c1b082bf00fa323c3e78a83000a20744038d95010500165cf854d1b82152c3cf87fb06c21c2c3158543057e204c54a8945069234d4002822c81071f3c45a8361057e2e3444189c680fb020403e80830ae634ca3e7ca83180a1f3a541c2bf15022c34541881f1b29301645a89668f9f0d8415f8c050f9e323e45e88b71186202c4098a950f1a29946548349069634d43968d95038a05dc333822d0ff632fc04247cf86c22e7c6ab87cf1aaa24aa602c57315de2acc6ab4ba181a2045a543c293116a2c54467c393138d2336238869c91071dc464744458a9e15cc64b429384de233c4b7890312760a4c1b082bf088a22f445b880b1026) (ReplayFast.packedGroup 6 0x351a6a4c6cb11b62354010854b0a9a13942e485cd0c8a351e0e38bae9a8b236c46a8011001e0084006832b066e217442d8b4d01a21e5c17081c9198a1eac2e284f299930af45518cd9039e13b627682e095770b9c60588f50022003c006889f110e1b6c09686d5057a2aec38d885d0c4e193447e8901063e138c42142e785ce2f06008800f001a227c4438031005a00ac28088f50a26145c43388e109a210e40d381250a0e169a173c53f0022003c006889f110e1b6c09682bd11b623540108bc1114e2c1c4288acf161a307c47a88fd05ce2254384870d0496190c69e8cc90b8e13dc0a782db0f2e23a4662832b038e210a664c2bd1992350e1708aa29a7b214440c85c109dd0b9e008800f001a227c443812d0db6307c47a86d5057a34f438e835305ce21741908d418f9e216a69ec011001e003444f88870db62f0447e88a5057a193448085ad0f5613542ab881a9a3f17bc4334bc18022003c006889f15b31b9c443412d8022003c0068d37025a2f04372c9110daa0e8456c44e3839e16b42e5886f10f229143d58811115a0b8427186e497832f042f8800f001a0044164885d113e221c36d8acb114e2c3415e88431a3e0d4c69e82dc9a3f003c00680110592217444f88870db62b2c4538843161a0af468f885b01a20b8469ec1cf11f9347e096800f001a0044164885d113e221c36d8acb114e22b45708bc11086347c69cc1a707a5347e5868acf10a22c1c008800f001a227c44386db0daa0af446d88d500420a4435888fd039e0b74170820b06a6034406580d319921c7444a8b4d10322d1c2d78d250eee1e4c3cb80490a96144c6864bc1801e003400882c910ba04b444f88870db62b2c4538b0d057a00b401588fd1782210c0e782e101a2185c4704bc1805600bc68f4acb8022003c006889f0dc2221a096c011001e0034164885d11da0d5409648dd839e1e965e086e0825b003c0068011059221743d28911025a227c44382bd1a46216c0688acb05bd04b6008800f001a227c44386d511ba00c4016802b0a26145c43388e109a204b462a85810872067c52987468f4b0044007800d113e221c15e86db0f9e348c47043e987260044007800d113e221c36d82bd11b6235401086e3114e22944588851161a1ffc54a878d05be0b746768349069629643978aef0762032c0d7824104e605dc3d2851f07d134de60f889a9a3f0ad41114add8ee22b7244fc89f15470b24474489f8022003c006889f112a1d8c5514cf58b5e16c43bb4c1b80d600ac017821f044609f415d4aa395461baa270c1cf09c12a8e47e85f311e2307c47a8aa319ea145406883f3001a003c008889f112a0af460d8d1f09c30fcc53182e10d961382551caa31a0f17b44824aa38bea2a8a60dc6d5057a21dc43c878b10220b7c68384f6867b0cf43774aa391da17cc4788c1f11ea0fcc006800f0022227c44a86d5057a210c0e7829d183621dc43c8b070f161fc4408888f04160b741a9871f0e3a14fc3138557103613545514c1b87e60b4c36a806b00d2336431383830e39227e008800f001a227c60d85f310cd306e44f88fd183634ce008800f001a1dc43b688ed003e18e451588bd0bea331e65d88429837307c47a88fd07e6227c15e8011001e00343778c1b06d6226467a833901a214544218d33039e1c1c66385d09837307c47a88fd07e6227c15e8011001e00342f6801f0c7217d442181cf18363362594c6d50b022ca2699c3f309ee216440882e11a3f073c68f4d23805a00ac6a14d1f8bea239244fc0310056227c688c4130879227e44f880d148a34444728d1b864e1bc2688c6d711fa307c47a88f107e60044007800d19b218e4317890510d619dc2f282fd0de1227e47e8c1f11ea0af4008800f001a344406888e10de20cec19e88ed10860dac44f4d11857a0044007800d05be0dac56388988c3b193430e4d058bfe1bc2680c0d319e30fd41f68a3099df18e447e4bbf83a22efa671c0e505e5336e1bf838100e5215e42b84f299a7134421f4ccd8a0227ba65fc69d15221b8265ec29d0d4932ee1b581cf180932e62d5885f0b91324e2d686670b92323e5e98b07111d20ae25f882b109532261b78197076d31ae385870906de0db42388d98980b1f044058be38b962e4e36682dc96df2e045f18bd2886b158c38d871f04c210d403984870b3e16a41e28185830a06a221ac16102ca10d2517c1c9145d2d562dc8ccc969b0dc4322870a968f16c41608818966f0c741864b2996de1422593c3610a862a8616f8a87954213c24a2c58d0d1e1d3a441c75f18a916de0be8a24871707cc193821e8687031416182de86830f9c51841118ee60cbc15f84d1022203441a181cf05c2201c4078811152a1e2c458872f0e5a15c4332859f0b4e06941c5851712120d0450a438b8a7e1b8c2788a1509aa155c4fb43438ee60cbc5008a0311fa145c37188a5152a1cbc39685710cca167c5b9834198562c1443f411189a21dcc197811113da27ac47a89e5039e1b8445388a5160e2a541c5872f0e5a15c4332859f06821afa088c4d10ee60d0c2db8111100e204454a88b10e5e15c42cf85631b1104460e78773075a1a5415f8a8119520b8406080c5022209a44a18a150dc2229c45688a5160e2b8454a820b0e5a0a4413682a30cca1afc40186271b5516de2688773065e280c47e8883155a)))) (q (q (q (ReplayFast.packedGroup 6 0x3459a88870dce229c03583ad025a00b40178d2310b6211c4888de111fa0fcc37388a710a20044007800d01a20a4c27980f309aa206a423c8fd07e62c1c1d08011001e00342c0888316be1bf4423889485271b6c47e83f30dce22bc3e288a5152a229c4288b0711b600840688da109ee13cc08a84790d9613646ec814d14c60a4c0e88a34966b2c540354a33839e13843668a6288770f9c2d785cc8447235401082c305821dda035c12d005a00bc03588f114663782035c8ed0022003c0068cc7110e01ac111801f1836210c37388ad1126104c14e88fd006200ac008800f001a10ec25c86a7197a18a43328b3510d5088e476800f001a00446f2885d06aa0afc663888711fa307c47a812d1466219c5a882230dce0c3c18688a7161a228416f88e501a207bc68f88e0844723b4007800d0022379442e835500d6331c44388fd005600bc1c68dd112221b6c3718cdf116223943c6822305220ec25a8c06b006200ac2638b50946701ac008800f001a331c4438c1f11ea23b4015802f0dce229c5838851161a28cc6ea88e4961f03cc5874ddb89921ae2035c12d005a00bc0358de09a3f03f404a4ca78b021d6c388406b8022003c0068cc7110e1b9c4538b0d10a22c1c60f88f511da01ac4828ca70be22392683cb0d10a2236c46a802109e613dc3678cc508f233ac3cb4ca78022003c0068d1f146723f40e788db11aa00841f98a631a1a336436586cd0b6216bc23c84f319d6329c519406b8022003c0068cc7110e1b9c4538b0d11fa23b403588a1108501ae34a812d00d600ac0178dda998f0044007800d198e2a9c44a4cc7801e00340088de510ba23b4683876d198e007a683c8ed001e00340088de510ba1bcc6838cc791fa0044007800d0c7228b445e8de3198d37a637b87510e95379e25a80948ddb1d943764de5825a24e26f1c02b005e0e2e2fa838a9bc30bd44744ddf83e60c426eec911074230da6edc1f3186e0aec10c4dd982e205cc39742bb84fe0aea6eac1f3043d374e0808b0a9ba30e9c1d480949b9b0a741b58c3a9b970a741d8870b159e207a034c06b00d20e9c1d48389149a02526e4c1a10b41371e1d087489b8b10ac6dfc427092a13026ddc8e9025a00b4017835305ed36ae096806b00d200b4017838905ed36a61f28a309b430fcc5cc86cb09e5367e2a1870c8ec31d84589481b9616206a6cec4d50a8613c2653c367194d36261b382dd1b0b09041d84d7f8be217926bdc7db03a935e628986e29acb1be45214d6186d60ec269dc1cb1a7533ae1b48cea9ab3199c3964d578e5e2bbc4344d55835a28c2412c7c51049354e08a81930b4533de28a8cf69a9f2e0c17045f98ede17e26a4cd9d0e15211e47e8011001e0034480862f108d351e33787a29a8b190c66c84750e1135061b88dbe9783108c2128519008d2ac640c8ab096af23d40068011001e206c26a853f17292d46208843a95771da45a8489f805a00ac30b46d18bea1bc22cdc3d708990fa6096802d005e0de417b412d8022003c006889f110e0b2442e812d0daa0af40358069183e23d45ab859b07d21c7c1a983831782350409682c900d601a436a8b570b360fa438f86d10705166e164812d0daa01ac034802d00562aec4708be70202142c1c181250b361c7a5abc02d00563514470810116ae142a1f4cc1f11ea003c00680110592217409687530ed624441f488ec9a8b307c47a8011001e003444f8887059221740968abb01a21b9c59d8d438022003c006853f0aae206c684c4d509e133be3a98c0699930d5c1d8412d8022003c00688950022003c006889f110e04b445e8af70dce2fb455d891111c22a8e2c08cb2825b04b438583611545302e608870897830044007800d113e221c36a86db12221d545af83a10b1e16343a4869101292b2e3b5871e95770044007800d113e221c44dc031005a145c44d46d180562f9a173c1ef073a0c4a096c011001e00340968cef003d04b6008800f001a04b4173876711290fa61aa83e88b8307441b382dc85cf0044007800d1a6e2b2c55d88b10f1a229454a88a70ffe2b3c096877311da170448882e7057a236c46a802107260d6c5fd8ae31ae62bbc1a58349076605342a58a350da12b2e55d88a5152a04b43b988ed0b8224441738bd8957717044888011001e003444f8bed110d226e280889a8b831d6c09642e7825a0044007800d113e221c36d875b122104b6008800f001a227c44386d5025a170417386db12220bec3a446e58b021d1a173c8fd025a0b9c4768acb114e2c34008800f001a227c44382bd0592217460f8355114223d447287cf064a23822e0c011001e003444f88870cfe244436d86e105ce23b4008800f001a227c443867f12221b6c33284e9914a2a545fd42e78dca2f040968011001e003444f8887057a236c46a80210db60b9c60588f51576225437188a7114a21445678b0d11fa13a4472832b066e217442d8b4d01a231441708d450392152c68444e991fa0044007800d113e221c36d86e3114a229c5868851160e0af427487ab1a7a33242a6854b0b6216bc15e88db11aa008438386450b8617043cb82dd09e61ddc47480c7065a238269ecacf1a7a1c22274c011001e003444f88870db61b8c4538b0d159e214458382bd1a921c2438686450c86351c2e384e91a85351e36588db11aa008427b85cd029e) (ReplayFast.packedGroup 6 0x1da41aa895896bf039427f4b578b9a1b341704b51856a1aea59dc1cf17062282034c6fd00d12cd631486108803059c2008b25803603aa582c2f505e20594130807295d709ac68e4ad98e121c3431f83650f2d2b56246816900e5137626d84dc896f1a042bf84b6959b13542898ab095831be432a83810e3d2ab63e0880b17261732536c4d10b3d28c62f88a2f83e2179249cc643176924463aa86f70d220e8c3a449098ed20ad436149058e5a2bbc6ec826d144924062898da091fb13443b985a891eb00a401385d091e30184442864691db170c5c948e98dc2292c5d448e5853628da006c00d19b51ea600687a882630034098427b801a09ea21ac00d086923860068c2e91b7003468948d5801a339a459c00d1a290236006808c807b003401e408f801a023a01fc00d007d01060068040913f0034615489b801a316a44ac00d1849220e0068b7c90d700345b64867801a2c1242dc00d15a9211e0068aac80e700340394655801a1952421c48b08051ef60068c688eb319942f546ed8ac61d9c38d45fb8e8a14422fcc00d116516de24b85b689c31d8c38f406b801a01aa107c753177504b61fa83ed145d04462688438812b064c2d2406b8ed61ef2018c1cd038e28c2016c1c905820b82015cb3b09e5007e06885f8802317ec379400f8742220a006c011001e003400f802b11d200b418e831b110e226c42d402d822200ae00f8031005a00ac008800f001a138403588870a26145c43388e102020494209850f0b3210e2035c06b11fa0044007800d0de21bbc3b18d33112901ae270801f0022003c006832910b614543ac404b8bf629b2017cb2514c9007e0068011001e23f4035801f11c20c6c42e83251086073c19088ed0652221c37388a700432c345d2401f80d623f4008800f001a012c474831d062e0c6444388ed10861b9c458878d108e083c0968021122202540178753003e0a7431483b110d60e34034c6890e910086096806b009623a418b88ed00d2065c0ca820f0dda0044007800d063a221c47e831910861b9c458878d114a2a5446d88d500420e4c36d8aef14b20ec4136829d144a1e0c51a888b0c6219ca096c06b009623a418b88ed00d2065c0ca820f0dda0044007800d063a221c47e831910861b9c458878d114a2a544538b0711b62354010889f12220e4c36d8aef14b20ec41368783053a28944458673146a2eb4096489f80d6012c474831711da211c1078011001e003418e88870632210c37388b10f1a22b444986f7005e1d4c00f829d17a62bac1d8412d9582211a034c06b009623a418b88ed041e0044007800d063a221c18c88430dce22c43c683b3076e0e4c14e8911120a00be42386f7009623a4096802d005e0bdc03583170cfe01a43a8c7510e9122664258859808a36fc670484780d6012c47483171b551bb6008800f001a01ac02588e9063a221c47e86e7114e2b3c18b88ed0dda225440dc64506da1c2a376c011001e0034035804b11d20c64421831711da0a5c18e888711fa1b9c458878d115a083c3d083b110d60e341c986f912221a243a9874889c30034008800f1a6d012e0068011001e012c69b42238be22c82025c8fd00d60044007800d01a2012c44c8323063e221c42181cf0dce229c5868acc8097034447e82d3021201ac018802b0022003c00683ad009613144068b0d148a224c57088a70446210c19f84e10bf2219c2f9844109721344376801e809723f4025881b10b22044450481b81a2012c1d6806b05a604240fe833f09c2206c27945f987e62a9451944e191fa073c36782e1101a17e452284e111e1206e47e804b075a01ac169810903fa0cfc008800f001a0fcc3acc5f910cd1bb647e81cf0022003c006829d0aee1a94101886b0cca079c69f45f98be600c40158d108097239411188a7115e1f1402542238022003c006806b064e2b62025c8e501a223f4018802b0022003c0068851161a012c17081c904460fcc43385f71a21088e4288b0711fa13cc6838c4a8097034447e88db00421b3c27983f507e60fb411187910f2e012c0cb811a898b0d9c0e882e4893f0a5c0e6820287d30fcc6c14293914e2c1c531420f86aa36ea08ec1070629025647e8011001e003437e86f7120218bc44a406b80d623f40968011001e00341498095023a2444107884307d2221c37388a7161a24e4455885c87d317cc3ac86f2841f04b40358ddd023b0a4c08e85f70989047604a88fd0022003c0068843023a007c6f288b510b90476008800f001a210c149806b023a17e4484411d812a23f436d86e3114e2c3445581119bca23a204ac29300d60044007800d112a0fa442e820f1222025437688870db6211c42d84c51086127c08e8110898b00ac0178dd4812b0a4c04a85f312110256035820f012a2442107c12d07422d7c40d818f061d0256035876b0dce229454a8847115e1f1445388fd001e003400883e910ba04b436d8095073e068418683cd07a20d4c1078cdf1085025642886db00d61dac008800d001e216c1f4885d052604b4016889f012a0c3c079826911ea03446a18d52812b1b6c3b5800f001a00441f4885d073a0254262859f0ac6155c5ab489f8ae22fbc096803100560c3c18685070afe10e404a859904fa0f42423c89f00d5206e09683a116be1d5437b830d0e920a2c6f3429391e2307c47a8011001e)) (q (ReplayFast.packedGroup 6 0x1634009488780c6163c2c6801518f2221a242c5a30b4e12142694aff8eda2bfa0b4c25d02d20e22492c26104be0be2070c0e1065a2492632c0630622179c63285e48cbb197434e4a8f8a7a2a3c29a815d82ba02f2560c0630ac21594039455f85a20064539831d016e228a2aec0630aba157c006827a8edf018c560871a80230ce43b7801088bb12ac1ef845c94ef17dc53b4d9b820a0c526c1c6910e9d02f60c380bc896f106426484b69ad3057c0d44d538a260fcc2114d5184fe1af2207c40f0a11350e3b98b5085370db414d83b09a7f12f41f884229a6f069c2d34d338fe61e5a691c5fd0d85347e2d68ab09a3b16541e74d1585660f4a689c0630d761ae415984cf113e211c392410382060232688c8930d3d341e12782b69a0707bc5ba4a9d808a2a7267ec6c512a92ace5fd8ab31815339e45e87c10b91336e0f6821e998f07ec2f24cbb903223243994cb988fe117a64ac53d0a6a057409f40bd817a04fa649c063002604c2636c1ef0619101e21e843f0906101a632c18d14a5309614588d49823041c28548d580c6235201dc2d3007500160fe800497d318a46494b2789aa2c9a5f2c6db1af12efe3198bbe91af0b4446b482b813e20aa01dc1fd00752f0e28a8d9a8f87145c3e14031804e00c2096c02702592c9e15f8b2680fb0b4c03e4b6b8db61caa59ac5ad16692d6e2d68ba294631a0c51845b7813e16da59bc5bd18d90b9e18f82e6962f08fc6d64af196b617e60318013002e00542fc4ab5831e0c52542c1f3134d25f60318b1691ab005446a4979862e0e8418649758592040418d831092e30064074496d8dee2a124b0cc11172d25761b08d4892b30d845c6433181ca0cc417a4203848e090c1014951848e090c638494d83ce2ad2489c1ff0855231654c8bda8043073c01041b98372077a438c0c105f11b8e4538acf1815198e1b58cbb0a5722f438544e983d60c32197cb07161a2f8a0dfc5ad0c522f0a0dbc4130bde2d52053c01b01d10296362878481470b2459b40a189d21b82045cd5114b102260db81de810f18f43cb40678cce31945e940658c9a1c6a031c08712ba018c438897480c70cbc03289710ee6256403180a3014e16846128be512f901963718961010e257403180a3014e1684612808b12fa231429589510ae20294050808900ca019c34a86e10cc622942098a95125a2f34395845d12da199431081bf0bd523660a683b2810f23644ba808700c6029c05185a10ae2254448988cb17b225324a8c6db129b30944be491391b22bc44ba48d9810e0cbc3ab897d0726028c03180a70b4215c43b689710a5625e41ad8b6b1a062544022829d0762208440f881d0fd61ffc54a820904161cbc39882770d92199c65283490fc21fd42224087865e02844ac877112ea021c28c8be71299025e2a485471469021e19789590ebe25f43b989710ee225d436d8b59114a2a540518063014e16842b8872b0e5e19b433580870112022c4628965114e2b3c1cd852b12f20cbc4ac875f12fa1dcc4b88913012e2364454c7a31b8233f456c46e3915225645f486e298d30dbc62dc54d0e19312e3c683b691cb152c1f784ee915330944be88a912ea1b6c05380a300c616842b888e517b122a645486e291cb232456788e4985f0ca437848e58146018c05385a10a5625e40448087011615e44b2854315c50a5614a88e49857190414d869e984b029c05180630b02168260fc66514b125a602282008dc725342958979014e028c04480870116018c37189750b4215e44b2854309aa25a42958979065e1db44b8887112ba145443946e3929a145c031852b12f2244c05380a3012e022404388d9011616842b885810af225f44b286db0a86135464a86e2983730443854c0b86b61c2a5f7c36d07611c6624b84a30d3914ae05380a30e320cbc3b1875312ea2fbc2954beb8cce2fea5ddc5b103a514ae3b5895912fa0e4c29548c5814e028c2bc85a08a5725f41e4cd510db61cba052c0a512ea14ac4bc8969118a25842dc896d17762fac4ae83f3065e1d9c3a98971079225f255fcabf17312fae03388c5183d2eee0318c1a97170bd405b88948f871f3c06887c294a309141d84a4b8ea61c7a108c31504220c3a462c067118a2e0c05380a117d6018c27f8067118a2e0c217850d016e2942462c06309f514ae03180a7014614ac2d046058c5e172a295c52b12ba16044be85ab0c0a229c5838a4b09f625844b48b990c5e2312525c067170518160528bed12e914ae2dc896d014a25d42c0897d0ae20224043808b0af2259429589690c5e2fb45258cb887931b6c1e4452b814a25d436d896d12c214ac5ef894d14a203ec534452b89aa150c45388a5159e205454a87090a5618143954b6d8c72302a4aac63917151eb62a18708814b018c05380a50142022404380650116019c4aa896109f613fc1ee80c1177625c44b484030b7216f452885f312da037c21f8d6903c6177c5b6821d12a215dc0e787ac97771db41974955865e25543b6897092ab0cbc4b48bbb184a25742dc896d0b560fcc2e48a45117e1d8c3b8875712f225644be8c93145625445618954984b019c26f8c1f983e029c05084410ba610e260fc3dd080d306e05380a317df15c42d04bbb92d218a44624b8387ba100a5bec3dd10852db603285b900c61b4c1a9806706c225e438f87230cbe) (ReplayFast.packedGroup 6 0xbb61f986c70202041c70f8995141a03445528b5a840328a4254892c828337d471040a984fe1afa01fc6db059200fc7008995040215c41768e3108121064283841708261ef458c89e1135638cc1c681911c4a27442bc86db13f6011428c80a9128e25ec4878c0d114e22b445788b10ffe2054570883b0f8a1e3421384291c5211bc0a080bf0182037c581811b13de065c1f287b6828311bc36486c7025e05041a8853302860f5c2498797070e1ddc115844e9c67141c71a4e318db638041768201059238c471b886d1c66366a71bc2011c6e063c36d8e010b7638c470489ab059215fc00b81fb061a17ac18b86651c3a387c4e88a13141a28143148bd31122223c3e0887d17522cd471cc3e308860f8271bc2ed1c62080471ac2c9062a38ce0fd87a89c6308040c88e310afe25f2718c6db1c0208041768e2b0bd638be2dd886d1c5b04142864e2b832212d41468ccd8026005c43642ed840207e42de82ed163238242838d550bd50bb636d8e010b7a07e4100803f132a0b2436e89ab1c56278428c80451c5a102420c8507062a0c440c88015050a07040e182ed140a38bc43b883d084e0f8c1f98ccc9c5f1b142e68a6307c63332716c5bd03f22f242f58d55186a063c70e86009c571b6c70085bd03f2080416486c508262f242f585ef0cca12d45028a131aaa30d4186818f1926387c18b8c6f141a27440e18629191e172a6aac4b503220a3400a42019c021b6c284841313c200fc4ca82010832355471689ab035638944e88409071a35ac7154e2d8b7a07e418c8b1903b20634649827f1b5938ae28c86e711621e3445787c5115a20ec570894712f6243c16980451606109c214811901820f8c23781971c521e5c3bf87b51c56031c6664e2b8eee0f9406c4e2995aa0a5c1054d558db63804284841710da04142854d2b832e34aa3dbc0450f6e0ec41048c71048e35523dbc29d052e1e5c03087b7109a03dc04084c0993312bc45383e1160e3262713c1050a2128e643e8b070d8a07e42de83110bd6199470f8a0d0c52296c2e58225147138961cf897d05920c5c1ce8c930621388e00a8e109c4307e44364e19820a0c2c70e88f99c0a17aa100c6db1c020b2410088f91c32144247cc2c9082e388418a8c350bbe23e44364e21859238660828e050db1080636d803f1c02265470489ab05921b4c6088e190a12106420b84130bc2278418a8d9b061a01146068e1d192621b418b88ad142631bc4e88ae10386080270fc68d0d16324a70ec6810d06324a70cc6db1c0200fc4ca86d31c1226ac1648e19062a17ac07984090826278402285190dce2c0c45680c11076109c1f1850113de0fcc5024e19982207ec46d85089c0338647004e1b8fb61e6a70cc1070b1e142a70bc58f020e17842884e138cfe1d743a64e0985920c6461b4e019c120e9c70085811c1e384a70ac29d1875384e2878e11882e106400980409c1f07e42de80150d1e319a706c161035136fe6df85f90ba61442705c7470da6144420c85f898af07ec46a868f18ad3446456862b1a2138261648e01062a38240fd858d11a938261648e01062a380e0fd88db0a2130fe37f8c3e98db0b2418c8c6c9c0304146fb8e011c0a17942f584190826141c6498de3074e0c64701874c9c0f01bc0af84d30b4138162de85bb0079380608281fb0262236c7004895912a03ac03681de9c071b743ad8600960701143738b03022d38062c6850894f7011453d86e695e317940fd8af09bff095c15c4dfd8bee17a201fc101007d37ee56084fe9bf307ec1d3830c9bef1a3c3488c92807f37e46fb831b05920c4418781fb03f20ea401f897d082b105463ccc790a2137e618d82c901f20c441878df7075225f41d388db0b1a14426fbc31b059232ac4ba810103f607cc0fc8df5007e036c68b80bf1242062409188b30756068e0d181409beb04046f9c4170a1937c613e82b89a8f19c46a34def8be224226f6c2c912ea04046558c23167225f26f5c5430a61379e1bb837500e535f607180729a370dac41088bd119635841d98a2b17220914482814d1af92c461d88b1105b9292e2b186f71495315637b875318a917fe2ff8d1a960b0c641648b04830b16a40c2859e9bcb15dc54c88aa9bc70e9c0fd8d830daa0c326f0c2250c3d22a638f871b0cae003204bc6db114e22945678a951a6a025c454866b0ae62daa454c39b1151025e4528a951a6a229c5678dc10e5e2bbc2ba87a3144a025c56c4439809e10e26eec23300291ad635a85a29b0b111c51b4bf38b5a2ec43178bf2970f1b6c52c8aef170d29461258a5095ab091c6c2406380c62b52582c063160901ae031806a801b018c00647a980c61ea2098c063026109ee031827a99a3018c6684b2980c62ca221ac0630869238603188e09863018c61848db80c6236a459c0631165005603180148027018c009401780c6005a63cc06318f1227e031889e9137018c44d4c0f80c6303a441c063110521ae031886a90cf018c433485b80c6216a423c063108d29760318a5c809f018c027405180c60142529c06314a501ce03180728cab018c32a4dd585ba0b842e6814f08ee1e6a6e8c5ef0d0210442f44dbf80c623540098017002a01042f44dbb8dee1bec4fd46058b5a18126d6c063043229dc0284dab864a32aa6d0c25f05ed353603180171a99221e03188870b1e))) (q (q (ReplayFast.packedGroup 6 0x1bdc6d581231382144c4c180d1164e273a1a0c01b06820b44234c1c5077f105c02041c58dae07cc2f581c5077b041c6fb434183e6006c184c0f102820e9c7088217040217ac6fb85fa842f389c2c68012840307cc0788141074e384470281c58b0214420a0c0f1062a366c6fb8e0519ba00f2091c1f300360b3c2de80f11c1e0e9c18a8dab0d2217ac2838d83023a1b9c37b88a7159e2c341aa86c91b3e0b7c0688992823b145c289898481e30ea408e401b8246041c00d81fb11b61c8446a401b82461b6c0828e050202265400d803f0dba05044f0841314ee14242f385eb038a0cfc2f780ed0a2e0c3407889ee8283048c36d81051c0a04044ca810701e600fc4df801b13a21b7436285190282071420c841719263464436830d067e28c450986e7114e22b44578b07161a20ec3e28a410402179470f8c6f141a070c5fa8a04840306ac2048519128e25ec48785d5042e0a3c50282331a7e28341aa8bbf17520d0c1a041c58db600fc4df801b13a2048c0a081051c0a04044ca81070d9217ac70e86e7114e2c1c586887d038a03c44f783551719071636d8123020e041470285eb1c3a284c28484b51926387c50686650bce040400d803f0dba0c3419f8215140a31bc5d48b351c7221b20a0c1051c0a041c18386e7114e2c340a0850901da17aa0a0c419082e07144364123807e1b6c4df801b13a2251c48786c90a1a142c20c8417082634644f0812306220c541c68191028220344038b0d148a204c40f88a70dce3034289899513de374c4fd820101ba21b40d585bd002a0a140e0835503860d2c1d9813502da04e40cc8a050fa210ec3bb4201840209a40c98a1905db0dac1d941418db6142c28684171a32048c18a8191071a0c4420989e1083200fc4df801b13a21b240e2886d0282205c3ff835515ee207c16f83b30182064c1008c0d132908061928125924204920e2c5bd002a0a1465781c082830e34364835505be288c1a541238a1607ec0fc87a881db3554715401b803603b409181fb03f207140a08b4b11aa041c0d141418db6048c0f989ab03ce006c07685ef13c2281410085190281080601f86db137e073c53d8140838b1b6c09181f9003603b471741a38f521442091c01b01da1b6c09186d7059e17ac3408683199a041c2c18510824703b436d812303460714666839d0d062bb447c8314838b1b6c0768123034638041908995063e26ac01f89bf0d8a1a046e885eb13c216ec6068a05011e229c0e78d9b1c4e2c1c1de83bf09522fc42e541a38b7a17ac34086830029048e083839f062903b636d894712f600fc4df890f0d921b1420c8417082634644f080ef173a26ac0768e01062a366c19080f3020e04c443689951c3a0ab40d58519181a0a3c58188a7046628140628b07161a28340e7843b177e172c0058dd481df10641cf839d1c4503b636d841313c200fc4df84171a32079c0fd88db1846265428c80ec803700fc36d89bf0036006408282d115da29a471089e1135638b47088c23073e265418a851903ce03b653d81cf1409006e00d86db01da03bc09180f18db6346420b86d7007e26fc083830905fe142436d84170bce17ac4ca86c90d8a12d4098828101e229dc6d689e1140a070c6068cb5114d03c602780f107f624b42c884fa82471b6c0778df31a3103be077850d01de00fc36d89bf003603b44ca8a13128e25ec48780f3020e048c43683d50346079c0fd81f311aa26ac02784910402278428c8b03181a011453d80cd018a22b40e281cb0eee1dec41d8797106612f46d941a39c0a041c07689951426179c2f58e1f0346013c0788a2907f6080449683e108f615e423041a3820e38142f58e1f141a2e7453b839d13c228140988c991819048e36d8e05020e03bc01f80ed132a284c0fc8bc902460c7c53b89e1140a303451c88a682471b6c70285eb1c3e2834332812318de04c425a850882471b6c4d589bf142625ec48786c9038603c420d8a0503ca15dc314823910de21e4583887b1022223c59a82e10d3a124c06684691b3103c636e860081df1b6c00d80ed132a102420c8417082621b44f081f90b7a146437388ad107603bc5ba8315135603cc0228b0317ae109a077c39f073a294c2fc40ed8202143419080ee80371b6c50989ef01da006c0788d19082e048c0a0ca1d1329048e36d86d513de00fc4df86c90d8e034428b86e7114e214458684f1171a14fc1a9836115962862078c03f0db626fc0918101020e38144ca851701e226ac0f98b9d14ee0e744f081310832281417685ea82471b6c71089ab01e226541908141062103c601f86db01e226fa00dc6db007e26fc08282d11c4226ac00d899501e3145c37388a7161a2dfc502401b820a0b447108aed017e006c00c8d170642308c4908aa5024622cc0d140ef882e34645a1886c81db1b6c01f86c901de1dac50c80f101da25660808d1717ce142c28689210afe160c1738e2281e327bc4df8e19132a145c37388a7161a2562077c0ef003204141688e191c4203c4036815f02ca2bb415c83cf073e004c708857f1c4d2bb616881fb073a366a077c0ed01de040468b81a700de059c576850a9c430c7c6ef4e1985a2041468b832117ce377c4904e0186220c34083839d1c3210646494df583e60c7c2f883d6954b3464188810510d91ede5348533820a38121ebcc651739) (ReplayFast.packedGroup 6 0x1e5a70ac35b1c2903e607c803c88df1e0c426846e9d1305ec7444e8b86c20afc1a44e8982e60462237c427085211bc26046858d0a1afa6a6c0131a993a1e2a984fa85471e8c40082a288ab115400b4e85939a0dac4dd4e838b3a0f3a287c9b717222722020c0410a1d39c64d28a1113fe39c44dc4e81850e0a0c2f54e7f896a1a4a73ecc8f119623243e08acf1cf6280c73e89fe9cf739ec49e89b69cfb27f44da842f138d39ee49e8cd9134538de4eb89e50a2a262a029c0530af238da35ac6b50b4139e623c870a9cef1b546814e759362073c4ce4e3b8d0e1d7471d4e3d9c7a26a26d9ca110cce2862217c36b189110164e3862f1391014e2178053080a17cc6d94e7383f60c32029c42f0be6014a738c1cf005d39be711870c9cdb15e429a4e6b8e721b6208fc30d023e0c52734c3931381399e0a683b6951b2a346704e658c561a7a731cd690b45398603e89b89cbf01f44db4187830e2c2a6f9ca1913a237cc6054e5d989e2e7a72dc2c906320bc272cc34902ea04ea625c29d189622c272bc34f069609c411646798cf21d320a8ce1b03a500ae015815117f932be65789a09cab075c0e04e538c722e5a721c69103e217aa217c42f1c8612242fb84029c87390c2fb8db29ca307741784e4f8af214226d9c40309060f6c6d94e438bee014a217ce43085d36ce2bc8db29693006c5a4442f8af210bc3004e4d834223f2725c361069d39262868e47816e1ef20c5c18b0171390e2bc8e429c8b1a0c1568bf4916707ec45942118daa08424a0ca05141a28644a08a1f1679390e2f7840507b6100c29b806f017a2c2a6d9c5370b4205fc6d94e418726273a71fc393139138f60e789bc9c770ab435f44058aa6101271cce210e1a2cf46104935831a324a046c6d9126a0b340464e3787b2142271ac9ef00fa26c2719cb9f13722fdc4db4e31863237525d1c2c9174538be18d8dd49c5706340c4808d05a202fa711c36106b626b2710cae3138d02a614680a89c3b0c5c1794ba985662ea2287c03d0a1d386657a8c9c9933282450a8a0f193226ea700ca19137e37cc5cb4d2d9a5a26fa6feca1700fa26ea6fcc2c917160c42001c00311bd37ce506862b1425378e15f83550695375616482f49173006c31788b89b7f0c9c3774db38a6e02e427f4d9985922d726bfc01700261ef25d4c7690d7d04fe5028a0d1752284a05cc0b9027d34de48e870a99e7276428989e69283250450c4cdb80de01c41c44ccd938e0dac4da4caf853a271a5f8c6d317e132663158b96991f24745018a0b0c522842645c01b140a28344748a12987f0a34142861e97eb1dcc35f4bf18daa07025ebc3a9074e00520acc2cf1746039c0ed8072827f056409f4bd194062f445084b31857e2cc25e8cba9141500ae01586de9747379c5bfc31705e110be217850896eb16b4549462388e2153a310c6230da61882593c7731a6d1ee63b987b895db120c24485a8954b0e741e84a3986fe196438e4a2383b2336a496c48309a5245616387aa90db1a2443648f9859a0b2c1df48d58a12142c20c80ff192521b637e874e90bb04d46454833882637f23a8c4190a1116365148a690b1e163464947438d8e2f423a0c581182d1cfe3628cf28e730b4416787bc82470ea42c3874e807f15dc3148c8e8037006c09886d30daa00fc0918737074e0ea43a08e0b1c1e0c2c10047378e9a0ef418a8e171c05048e369858f0b1a1d0c39f81410bf100fe00d803f024604c436a86dd0e721cdc419875103f6378c18a81010ebe0cfa419c01b02621cdc6084751803604c439b8e0f0dc7384428441418b1e163420a81fb02821b5c16783bf0bd505060fd83150282141c59b441585a2004c0fd8d9a8263160420a81310bf5105600c8e27082a0e9c1d48e10882b389c168874f0bc2366a098c1310e9e0ef461a83bf0a2104c61d383a90e76383c7088131011e16ec20a830b0bd504c60988dbe8bf71d2c3a383a9077a294c287446982020c8418943418dee1a1c3a842158a02243407441c583de0c4a091c123003600fc10a81c4861317dc2068a1a84671614677421790ea172210ac1f30bf6085c0788309003216f4707834101260e9c3488df9186a2e746d585eb0bca085428381c11b0608cc11786f708d2270c4f689d313ca261c4f38355122a2ec2234cac109fe381c074430983e60c2410bc2d1059e11a20e2c1f3003600fc0e286d705a20b3c42e84170bd61a441de8c78838b00fc00d85fb135e07cc0788bcf136e071436c83410dee26e44de862b0402383c1d38b9d1b5626b44c086e3181908060788141074e1d0441941c581e216f42dd814110ba0e9c70882168247006c0f981c5024616f410081408247006c01f8123038a07cc2fd89af0a261b141a089b90dce229c58389b5179e2e8c4db48339c2217aa0e2c03f0246006c16882cf10ba105c0e247d18552086210bce270b1e085a20ac415002d048e00d81230bf717dc0f984131792286c2f48141077a17ea36dc507062908061d483a71c1e384410b86d704010d0633f8d7e824707cc00d8341059e03c470783a7173a006c1a081f3059e03c470783a70d2230fc2de85eb062a141c6c186f70bca37e410a81c1046636ac51886c9024627c44f989c513ea27e44c4862906aa03446a4412380360d040f982cf01e2383c1d385bd0d2217ac18a85071b06)) (q (ReplayFast.packedGroup 6 0x3afe75f84f29e570e7c5294b3d8daa1b4c61b81f318c9031616180c505c10b56583860503922efc56785ad167a2ec462d82d506e620643cd84dd0a9d3ca6073806d1bf53c9e26a89fa9e4b1d8c38e871b1e47159c0064f2193c227bc2898515142e042c4ca40138a1603fc00946d1864e1b4278fc25f00e53c7636a85810eae17ea78dcb9713653b0e4ae89ba9d731d9c53648cb91963a3657b86e0981327bc7618a048af73c544f544599816385445e89a31342266c3e08b5a802f005c22c80170af617e237fc25b04c20f3a22cc4590af61bfc75c45f990da0e9c2fc4187914e1b820aec6350c6e1e6a00bc15d181215ec00b81870025385e6358b22981315ec37f84ab0a110576049857b0dfe30240ae8b0a951f1a1c75540f183f22f24374830c811f385c0784017812210640478451151d004e009801695b337047468ad88bf321b434485b9075217e268fc01b1a3d3c663ec89c89e2f0fcc5a94f1593ba0fcc50047d993822d6c4e341d38fb2074a664c4cd052a332451a4f1386ae28d2788c35519bd3c3e2d68e9e8fcb17dc3f24f0d93b62e644ff4da1948a3682255c4ab0a793c2e4a98c9f129d368645686e09973018c6d040bb81761ef2255c4ab07be32e252ac61114aa34da784c62b18353c1e508836113713c162de85e49c4f282c2d68a028b170e9c0e2408f8b161bfc04984191c4e023a754ca03137a23744d44a57991e2b3c43e8f051a6e308452b8ea89e0b28445058b3514051e1e3148786992b2824500862f14292c464508a990aed117e5888a1082bb057422f8cb900de02f23f2c1f10bd1115616787e4811f325422a84af011d2c464e789a9140626f414e81cf06aa0afc5884f03874e1d3a5bec3db0c420f6c5be8624945f1a34517489583e60c9c6328c36880f225445141218826101c28686f10242013a5bbcb7700293c0625884b50bc53bfe3338a5a9dfb1c3431c8ccc9df70a0413e85e49df327bc5098a0d140a2d6c4f0428785060a1c2f2443d887a280a77bc9ff131e269400f89da9ddf3bbc4f44ef18c0a3bc277ac9db0cce276267dccfb140912be25784ab17953bce612897d14a61792020c28d0d25005e00b801500813bc667f89d89ddf199c4f34c258bce30942f14eed895e12ac2f14eeb8bca12cc2f34ee984be078a773cdd907650b8e06882e2946f23fc49b896b146d3b9647d893312ce28da771c1e518dd3b8630689929dab04041948ed519553b7e15581ef04413b7636b83149db71b0c35c8281056d3b660838c9295cb29cc4be8ae4997314f465c8538887b282c4de89cf142200fc4d44407887a0f742034ed78c522f4a765cecb13712d3e0808b4e9dab25f418841c5864a0712769cb8d13293a8e5c6898a9d3b139c16f4deb86aa0afc5c688a112fd366e06582de9607034c2784ad99b822b62033c62900cd08063698200886b1d8c21a4141874e05021bbc519160503861bb80e0987f13546f54a8f8dfe2a3a3b7c6f90edd28e61688d9a8e8f1d1c2c78c3e91531d9c51c889f115130fe4be85eb0bf20a143128c3f09021172703c63d1d4520ae47a882a98d7027c6354ab180362ac2566c01b1599241604e890487ef23d41fb44e38036138a21cc59908710a8e04e82a29013006c4044b7580362dd2015c01b005505063488140997f006c65f4a7b8a3229ea3d2c01b0f49059e0b38e0681c301b40704a9380362a4a3e1c01b0f850016169800497ff006c5ff4bfd80362ff200fc515003d37b618d8dec9af3006c6bc4a8f8b162a3a689c7731a25257615f895c837f006c0df48e9803623a266fc01b19bd237600d88dc8f9f006c3e74a21803628825cac01b17292ea632c8ba89c970afc72540658df201925e5c5bd17952ca63af8b2891b707ec46d4bdf80362f7a36fc01b0dbd1b8600d86e09cef1da474e4d99873a39da0bfc46b02fd1d1618b8d98880313e420040ed8e8a03b2031c26100c53b4604d809d076d3b3e0568e568deb1dc437a4ecd830206a2765c9b50c5226da764c99717a626b20dac1b509dd3b1e14e8b109d8b391c4514ec387e62782760c25704b20bda32ec65d0e113afe0e180c11ba93af61f98b2b057a1eac437884f14c621c42794b2b87e60bcc17880c103862caa75dc1c30c093ae6585815d8a6a057429e412d81a604b26a6c3a3074a353275bc15b00e5299e1d883b304ce05b45334c5b88ea316a75ac1dd1cb53ace4e5835513713ac671087090e1a18e41ad89ca9d5f302c4e54ead87461d32755c3a70e913aa660589c69d4f06942d24ea59c461c2a751c63b0f2e00b41708cc50b8e13ca096c0cb0259218e5d38a348abb1bec2ae876e8aa3018443185509d43057c0b082f2981f303c38d40b18162035a48accc5122a1dda674c19119d13a7e15f87aa8873069c21c4e9d8cb20dec3924ccb960e2c3466588189d2b00640754b339666229a3c9c7931d293a6e1aa83b089d30b3c2744e9992721b2c4724baf89ee13bc0698bae9d2f0d844db4db98c8a36e2047c08f08bd21c60e188709d2b011c2154d39866e34e2266c09b013a0ed2247c4cd091d3a4e006872298b711e42e448d991621e344538acf06de23643864bef852e2fba128c37318b506e612881b88b370fd432185c882ff126c2cd415782fe055c0d44e91839e181208ec11d130e14644e94e8f97f6270a746c54d0a96) (q (ReplayFast.packedGroup 6 0x25cc49f88639e2628920e5c50d0c02275c55c81cb14061d8c50289ff1592218c13485631ad229ce27d8aed16e1218e4e38af3136a365415f8821101637aa0e5c98b13fe28144e38045053a259c47d850b1592143425885d9002a09940e586410c7e233c1ad83b110421fac4058ca514e61f8443189b48397271c022829d14e626d46e68a2b0cd622f445f88c30fd6224c3c6820b0d4e32246b081cb097a0e5c77248b3859225d40808c2311652a961d08aa503ae384a552c58116c1258e37b88a88fdb268c31789a08f87006c03e458f913e0dec68a4585855a2a92070c1a70ed20cb41bc8aaf07a603841598867113e10c2299c1a70b5114a64ed89d91cd23562292c563176512ae37c8f4c894b0b245bf443186f20bee3b58724859b1bec73642cb8df21dbc7ac80631e490ae616582cd0f7906ce0d9885c846f386437342138ece227c76d8725099e00320ebc5850b1d062614e835b07261fb44b440ed879a0f4c13f82b881b317c40f980d91a3203b418a85331a320c542f281070d0503b606c8d190f8619f418f89d1064e285c1928a05137e3dcc50685ad03e617c41c683030426179c2f28eeb14623bcc33280ed03120afc1aa82fb12c612945d282df1da6070c06089ef1c5602fc0e0823703ae01442188214894b102450685ad12f6251c487880d100e202c4408813117a0d2c1a48bb10456089c1148a19094a27ec6dd84aa894b328c26d85250a52129442e84730c21258e1aa82bf071a006c3d787ab102e201c1a48ba505be08940e180c1038238aa109c1f30426258c341883292c70644514421381b234643e1867d063e27441928995064e285c4df89e10a321b7c45382fb140a1f0c4df80d91a3219f41928327142e3dcc506831f12c6286402885bd03e617c43418213043a0aac1d542138be23ba410987670d7519f60f985f1186e19f46ef47c381b234640f985f106322c64704867d8a66319206cc5f103e616ec20b85e68157046408d80ab01b119ee33d867d0029031628b86df114e2c3442880d10c7a03145a987c30d9e381a062c0d1005a171c06282e502a633c2753c7630e3506060c181810629326e64d870887d71dec1f58a3498cf1a2c6334e5588323c042844e0d8122024c1d54a1b9436377a2c7c58f002936a626a85151b3a13bc47280cf018e36a261cc7731d4d10de61c845d0c4110361dd8e0c83af075c7a78e54851f10341fd843683ef00540fb8ddd0d1a0a3a6e4c5831b913e3e2dd841718eb31d42844c6f8a1a34c4284469383021682259cc6f1cfe1a4c25985089f1b2654333898c9f17263c28b89e89f0b227c2cf876f0e36121c32f4e2d823a3e1428685090ae2063c2bf85811c5a005470282c9184a3cdc6c085ef0cca1a340208e73062e3e2c5078a01142e269c4e68a090c522dba7c5c6e1114a2a547c5851716d627ba7c5cb49132938b67c28e2c9f13097c0ef4c259e0230927c3c1f10f513e16209811d823a26444f5851513b92b163b88ac49f0723d447d4f818d163dfe34680149beb3ddc6fa4f7b877e17ac60e897c9eef040458c4e2580e60abc69c4df58c360b240f98b191c121d140778e25020a381407585eb0d1637d46194c1d8322307230dc32b059239442458481091a3dec30d837905e207647bb4f798cce283a30dc2c91ca2122c2468f7b06563de40f681d90b7a07047be865b0c361b627bec5f1056a086a7bdc0df0a053de61648e51091612047bbcf770f7938967128e089eef16ec7bb4e51865631cc6f38e509eef0efc1f04f758a7e1c22703c1531c0d31366268c629ee707cc2f888e29ee327bc2a189fa9c8727ac2a189f68d071a0c34080148b1b104c721858c9edf1dac42383cc9edb11c459148e38b72238a7b5c31b19553a3674688bc9ed319fc7b3c75b0b021d32609cc1303093a8636a8ea103513d9616882cf077d3d8e2b1871e9ec31cac13c872e95d30cdc5744f5f864e268a7aec699076d3d6e1d480149eb31be438f856904f537ae169835505ba3d646f58e749eb33a8c4f24f57891613ea7aac31d05e53d4e1bf871c8c6b152c31a870888df0114237420f8ea6083c791871c9ea3072426e88189e9f093c10e4f4d8caa1c8a799c2b50bfa30f26bfc56300c913ae27582e09263292c2b18261041d132e2658930802b00546bf4f3190ce34f60738268807b03fc07d8b77007934c6283818f184931d67808c25031e143261fc0cf09e12b4e36782de85f70c0417d87ff161a0e345d28355057e070c1a482df044a030471585bd0381058e2cf85a702c606a24b1c9d10dc20dac63a481595a61b82304c963002e25ea16bcacf10a213546cf870909de092c0a784770f2e1dfc03087b5105e2214304881501aa0b5c6988f331031205600480af1a7a0fe2304c85109aa13bc23b881507e60f943238d3101aa02bc05688190c1230fa698c85109de11dc6988f310eed287e3848a1f19b114ae602852a97bb1bf45ee4f1386b23c4a649cdd119253d2e45180b7080d3d26030884d1b8925264a48a189e8f27c44fc862f13e53d166ce84f31e87277c1f98a029e83133c76d4f3f939e150c4e14f3d8b02167a79dc7631b7d39467288072810f18ec0434f3981a214542794f3783e629da79ac1cf0c723012799ccf50b66191a798cb470582191c2da88189e5f16e42fa88949e5b0fcc583885119fe) (ReplayFast.packedGroup 6 0x1e5c23c847309ee10ac06880469bff37640cd4df18dbe2b441284d438be2350a6f4c575072e1cba574c1a70ee62ba26d3c36b1b3d13b62e284ec94c31d8c58047578eae1604530873706062ae244ac5f5112a369c61782cf059201440f1455f8b72157a21ac763086908c67438ac10e06076c1188bf09b9b120c39040678be6019a6d3c3091e5d2cfe1048b3f084d134e0d280bc8953104c727409189a602442548e6298eb072463a8b469b1b069c19083d09b0b128c13687a29aab18f40e68cfe953725d47c38cb28f132a6c02785fd96021e2420985970a1112d615a84d10bfa3ccc361864d0cb2219c4358c39034a12d467483cf051a00521a0c6f70681346e2a680cf153d2f8e31e836703a22f8a680c66d072a1cb2665c6e115a228b23acc5710a0e1d6439542d790a20b5c6ce4cc38586032c1704c758d961b3c6654c5f9a4a172c2e481c907d5300e2dd85bd1c8d2f765cb8cc31d152d763698b4f882631d209ec18f1c3d02fe081813d017d1c8626984a70e4129563018a548f7f033c3df403f8cce00fa596c6dd00752bf615c8ec487df144c1f74a39859e2d3a46bc5631d711ef61648f6a8ecb1a245ee430986121ce206fc0df0f7904f609e87bc820b04143de40dd81ba1ef206dc0db0f791c7650889a9139e25a44ef45e79e7e27122eac51701a22d4a1f7c4d50a820fbc5fe415f8aca13fc0af8afc8b7f06cc4c7456d938a13544e1441587a610541e6455f8e0236342df87bc89cb27bc4ca89bf01a2257213ec8d709d21ef2075c8ad114a224c54a869d1a6a1cac2db872c816f01f44c04019857a0afc4dc8b5d06f20bc405b876b00d610c412f80191eae197a05bc2bd057e26e43b5827c80330af4178825f1866197c24380190a6603aa00cc2bd003202dc6ef8f8884fb0de41788563113e095c0ee81db07a6069c2ca8f4b0a1508361068375061a38246f8420d861a0f2c13e82f1041a37fa270c6cb0e1213942e444b386f237d438e441584fe37fa203c0e51c5d0efe68082e487171c7c2b6827a8653073c74888791022299207dc0fb1c090b7659682dc85ff346c1b58c5e85a3284c10ace610147006c50780a303670ca46598a1d083207940c881b30dae3b520f2c8d709c106ce50e84191966064476a8a53059e0b447bd40a3814606ca078c107159103a6077839f0bce309407840a381d2028a078c30b1c0503a600d8add141d028e4e5801b141e2b0c4d282c9063a028c1c680e913d235544ed898f0a2a1b1c3628af30ec627fc5088b2b06a6079469b85b901e107966aa89db07e6011428a86c512de240c45e88c30f8215bc3f588390f1a24e46958e291e9103c616480e913d2367c69b878113e9028e05180e90036283c0d98ac315e60c7416488d701e2101a051c01b141e06cc0b785d9014506ce00d8a0f1aaa26e407489e90d8e0e2c77b40e98036283c20a81b305fe32cc28485d903ca028c10a8b7100de122407484fe83cb0bfc28484190a16041c00a841503660efc22a85d919660a145f881e509f608540ed8ac083cb105400d8a0f05fe14242ec81b3077e115420c850b020e00541428bf101de0c0c2fa8cb3082e17546aa8b7107b6210c0f284830c42014c7508c030e050bfe2bf84150366006c50785f51aaa12cc270850d020e10540d9801b141e35542fa84b309c2287428689ff134a1b24362801503f6028c4dc81cf042a0f8c2e6887910220b742af82ff1e0e1bbc3b28eb28abf006c50786c9082a27fc2fa89a51aaa06cc259801503f6028c4dc81cf09c22874362821507c6173443c881105c2030416e8e730646272c134836b142113861df8507186912ce270819112fa005414682850bd63dec20b850708aa0b3c5728bf11daa079410a41b38036283c4ff85f5134a35544ed86c90d8a25bc49d8903020a0b44285850d0bb2157c51c831113720e340778329039e32d44e5898f0fd201141058da7052e3acc450880d100e15e4522881313ea173421d8de306920fc40d944158036283c362816f0de226e41938323134a272c20a85b913fe2cec6008c8e882b12cc082850d0a1612c451f8583082928fe0c88ef28967138472a8c6f077e07e42f284b3147e142a259c4e10036283c72a8c6f077e07e42f282cf082e1bc4194816f042a0c9c6aa81071c3e12cc0f2c40300e207926aac01b141e17cc209850d020a138403344818be6048403341e38bea0c9c0f1406780ce2c6a1c5c5f5064e2cf4682845500a2078e1c58b7904ae078a166c55709020b32270c5bb0b7a1ef2240c6fb1d4e1d8437d84810cbe09842704929882e24a2177c16504ba0bbc1c14a1f87e6287a697ca2d06d63cd445e4a1f8c72287a68ac99313da34544ef48b5916a26da68cc0910342160c2424a3f9aaa30d23dfcd2b0a8a28fc3df4d15937a26a400f8a02950f0d540688a8717192f5e5eb84191795308e0f68a76981f11246c244358ec210d43774a8f92fe0fcc79c4a4d8ace211a441c8830ac6303c1344341949a0d045478f5a97670afc4cb40bf817e1ef21a0c34103ae37a25b0cd2f136922363a48191180d218e15f89be8a4f3c9c4f740678be6104c51484b518dd00fe3148bd311221f042d680670b96070c447887d166a2fa423586c9111a2a54398849b14b62bdc37088f50ffe00fc2ba852704520d2c1a98b611772254c48f886296c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2fa8921135627ec4f08cfb026621dc3c5801d13de149c604854309de13d428a80c1132a0cec30b4133942615dc56e8d2c818717d42f987570a6236cc0618cf913a1030e3ab8cfb0be617d429885ad191e1e0449d890312de16fc4ed89a513ea284c05186710cde211445e88b711821f0454a8605127a24e46f480d7038e07341f387a70f2e002c1b78549032e04cc0618154908b1eb400e89e88f031d5c2f985f50a62199c3be45318eae33ec6478a071416268c4f989c9141a19ac3368af7140e1d5c50689d9117a22fc45b87c111262a543fe8b23097a1e042e485d1039a14c436285491bd228da298c5af0d9625ac47f893719fa37a451b8783144a2114692844f026614c23c0c9d907e600744f3477d99f617cc3acc9e1141a284c58a801d13de2d6c52288bf1be51ba61f9893c8bbb16e416487808ba7199c59a44858bee2de222fc10101e232cc173857f002910561bc841505e1035e6f487a31a8e1df2003c0d7000e3b3a21ec66b0ae62d22143c2871a0e1af2140cb0d14c9098e1648f548397199434d8c7f0bd502ee1bb8b0f14f500760d98231003a02ec2c985610aca142c2848a3b16d2140205dc6d109f6072c1ec84ff036608c4201806f12e2391c5648e11003a1d8c3ab80bb0906210c1ed877104c607844df42638ec6098c07589bc84c7142c56484ff018215fc3b8876311b60c4418a86e9071a294c1428a3f08be18842ee895c839706cc11884ff09f600743b187710eae1424390857f0b0601bc00a8b83039631ba0f0ca1913a228145098d2f1355072e2fa80c11b021994346843d191e174a00ec1cb0a12160c2bf80150a1a1bbc11881b30eae2c541938305090a14fc2b08ac10aca158c390850107c6100c5c1801d1b023a040f086650d1a0a0421e8c8f0cb639f44a082630eb20d4c0518cfd195e30ea390c0a712e23922242c1b309f613fc6b485a915da1c820e5c6ef0dd608c40d9875717f2030458a832701e235a420c84170bb2121439c8507062a0e34539853f0ac6117c0e58e710c72174a54dca111dfe282a2e9c95d01d626fa118caf304621424286857f0b06164c00a84ff063a0b240fd8e73180624d42f5423182de2a6c28084fb0ba61d8c3ab84170bb20ae406f82310db12a6e0d98b710ac2120c54d857f0b06141c57241cb8396268254dcf2915ba142c76685a0947328e454d4c2d8a921e6a60ec0731582167c24184fa926b0a3449a4af78c72302a446c6f70466223475580148eaf3c743ab48bb959e2c1c6058f19138512a62a18da886cb262406889e281d726e457b8c1d13722bdc4da86390e160d9445d8db912a6247c47389bb01d630b425489b3012e2fb2616c997135e2fb426f863912a6247c47388a7115a025c5838893107626cc2a78e4f08ea12f420485d10d4e07fc21240eb9376006c4dc89b50c721c2c1b288bb1b721c9c4a9891f11ce26c42a587ad146a26cc2bc84a90a1226bc20b8d7901d6157c6964af7917a2bdc6b788c30f1a26e44cb8b151c4630b44d64c1d936a18e458a8ea4842b1c9c10a4c118b760412536c9d71336270433189ae85af150c16b440f8afe103a4a4c3971dcd247618d8ce2891301bc26784890309014e0298e868fdb1dcc15a85e08d0b2b0453645e189a2348a2c3c54918a51016264868482f3161c709408b81162474382840502f23d9c4a4417981e2307420285e1082e1ce420c84091ba2247438288db002a0c5413280f31cda04042f685f11c3232543f68519008a006c5f68377115a2294457883b152a1f14214811902f211cc5738c10983b10142f084170e7210642048dd1123a1c1407888db002a0c5413280f31cda04042f685f11c3232543f68519008a006c5f68377115a2294457883b152a1f142148aef0e5e04642398e891823052473144058bc21064202801503223042202c5e101de0e3448e870504ca0e9c4a48c1d1aa2247438284050bda3252202c40500362fb445388a5116223645678a950f1a38e4577870708f23b9c7314d519cda142a60ec705074e25241c6891d0ae229bc1e48c948bc3022c2f0850d0d5f2f2c082830b0b7617aa2f0c08b0d5e14442f087a98afe160c00a46af81162f2c08381050b7617ac6c087a90dc517a62f881f30bd117860fd8edd1b01022e48e8683020e160c28884170e721c1448e867f12921abc64a8683020e19942f08315071a022a357ca6f1239177e0228ca48bbb247431386d70b7a16ec2ef86bd0d06176c2ee8103183a0c522efc91d0d5e16ec2de86d7123a189c0828e2f0bbe0c545648d509c5f17a40fd81a29ba337447174d518d06354400a4dd1923a1d762f78413179229a40838eb8886707cc6e883090bde30dc6ef818d002a1a0c13f8edf0fca10cc35e46858eba1a126edc7730d06376c7504e13874a384a75cc68312520412750c683002a0ab435d4e6d882e10640838b77020903ee286850901fe03ec612403d882e106401e4e699eca377a731ce5513fa191451b4e558c6e18bc7724e2f93b218bc4eb4e29873a0e7c00a4e19931a18bc4c543cd8ee6379c1e683cb034a0acc0394e078afe1d42702c5ef098e1ae2593cb271c76075a701c797010e07442e84395872a29626bfc48908051e4e3b38d7e8f233194186447180be11e42388c5f19b21e4a023c3f30a261b2c5498b99039e07440e48cc50f22) (ReplayFast.packedGroup 6 0x28ac1c986271d160894217808b0bda16e433b8b550c4210dc23d876d0d7110be5678b910ffe0e4c5988147145611e474582bf1ae61824586836105be0094056879f0f2e1f743fd87c70de21d645168bdb035e10bc0ea475993d21cfe5c685be885f2e440a3839305a607f410a842f1b26111440e807f0cda2a5409d851f17011bc65868acf06c20afc5c8853f19ad18265868361057e310c56786091aba257a304cacf173e2c3430489730de203440d9894a8de30d845f046eb8b722252304cb0d06c20afc74e8609057e0d842a18b0d1b36006c15f8819159e2e5c03b807500aa1ffc37587cb0fee04ec58b8e4a8dd7006c15f881900ae2c341b087db17b606c62e181b08c132b3c2a18609172e006c36e807700ea01543ff8b0d06c20afc01d82df1d162cc406584e7027620643e687f9162d198e3b58cd08c2f1b4403345ff87f6029c28045279d1a1c22287c35b102913b600682f701822ccc36f44e58d9a13b21ebc1f306120f5a250c6f9093f0b24521446b95221a9a162c5b1058a1eaa227c5b90ec61be437786d91cd60bf420b8c628857267c00289b2877f190c5c4859a867318e438488b7152a22f4429872b0e5e3d843358175144a20a419c846b07da113a19cc95509ea02b4692433393e6150c4f341e1839e0dac5c8866305ba22f432282c30582202c1df8aac804300843f44185856e01c421b4121917a1f0439f40c3899e0482033c06714de284a033ca050d2a030c03389e11356061450c876300d60b2c4e889bf039e22844068ae112d2143a0c2c639030a06cc0338c0913de1a5406189e11356265427280450a2a2b744e8829d1816385445e86650fd620e42dc8b3e830b019c34a801c824315840c2406795fe030c2dc80668187284c50680c3117a1f0409089bf03c23cec4d58577140907860908333003a12844df85ff03c10cce50c8121018622f44f789bf1016218c1b081b31da5048606188bf112628345098053024226ac502862915ba284c5e989d082430ccc06188bd0f8228345098a051a0a27845ad801d13dd030e09080c315ba37ca090c0c3143228345028a13137e10bc4e887710dde0ce46f289aa818728345098a050c52030c4f781cb137e1d8c2b186ef085609a427d80c107c624f443c881105be0b841aa81cf13a20ce44d540c389be04840618a1913f6149c6008a0d1426014c50286290b5a127c4df85f313c20cec287c1b313290cee28a833a893f283465b85ad0c521d8c26f897b121e251c20d8b5b07e63c8443788770ef221ec3c58a5b166a13bc113822b08da112c2a287970eee031c19a899488570c7443141218e0a37cc56e8e008187005c1668a1880a7014c378875700a6199406186eb003a2c6c5348a291806164c27f40c380a6199419381210216030c3ac8cfa8677034441341338fde2f52090c1211635042e08587270676028c3688e608217014c617805302de042c77786670e4e3e340618a0b0cd619b40298d2d1d2e04cc5638cf882670afc0688b8d12ba2c3440f81328217199c02986f11ebe199c0618a0b0e4e014c5638cf9067634b4085850f11861e346ca433b80a605ba085c0530de20c7408541b58b7616f406f410b80a6199c5638cf90e4e3e340618a0b0cd619b4696836b0216230c3c68133036a05542a382ed0a9228dc1c9829a85db0e5c0ca82ec836b2d94060895c82671a6431f86411eba32240ca8a368217199c0618a0b06d634da061c7630dd6014e02980c30215014e0998053059a055426a80c31ddd05564fa866713e5042e0998eef0e4e0cec0da81551a5a042c24f842b1319127e0998eef067606d4029872702aa34b416286cd19f617cc77a83f30bea0b343338671120625bc2df89f5134a1454022831d1d7a00341bc846719f21efc29887e9106e3714424884d00c21f7c0f4849e8a632c1c4288ebf0b9905560998eef06760552215c1330e4e33ec2f989d907e617d44d18a070d9a0cec0298515003e0114696831d1d7a0d4c1bc8cf91c7e0a741d88821103e20e4796869708550cee099872719f617cc2fa80530146199c4d189d903663e3400f8d2d03970c7455341b582663bbc3938cfb0be617d402982cd02aa34b408581b5140e24dc47f896b13e6268c4ec898d07e614540e58b0710a220646aa84f30b5e16c4063800b09de033c2a0879a839704cc2fa89a30be62764085898d008a14543938cfb07e6014c16689f3140e1fa441b842b084e1a5c2048a5f0b56072a0dac1331dde1c9c67d85f30bea014c16686670b5a240c4b785bf13ea26944ed881914be145402283f3106e18cc31881b51b8a15146c8410b8216014a0aac1331dde17cc2fa82d302aa04cc33385f51cbd05560d98ef682671d5c0298a13141a17d44d58cfb0c5216b43b18b1513a22bcc59d89be818717cc00e40538186005c3be80c3002e33ec0998c8f0be6199c4ed8155127a0fcc02989e882ab21dc41e80c30266199c2fa89a50be6276c2df8045002e33ec02985790a123bbc2048c808267030c00b8cfb191e17cc2fa8a07141628340298eef026606cc4c6413393b20fcc4d180450a2a15e42848409084e20dc58388bb15ba39ea061c5f5018604cc50589a3140e27f456e88b4826704cc3ab8db282671d5c0618c8f0bea17cc67d81330cce26944fa8155148a22fc42241559d222b744dc41338186)) (q (ReplayFast.packedGroup 6 0x27404f86e1115a224c25387d512dd129e04e860b12e6026409e84a68c17170c4bb8a6f12de255c305860986b63b42102c5c312ee027403c807700ea016402a809f00ae08144b78ee50c721a9c2e1897712a61824447420592ce254c2e189770c32079c10286090fd108160e7809d0132081230cc13d11c517b63708a8b1a1d170e4b385ed12e6170c30c460b827a16e404e80991042208c3f588930c151866035895703fa254c0108f0a8bdb17b44b7813d0b72027404c86e1115a224c570860b9b0e253410445ed8ec225cc09e809d0132129e37088ad15c208240f388e2827b015c02c807500ee01e402a8ee5013a027c09e89730bda25bc25385c312ee18e43538891111e1fac5678d0f0e16070c1a98bb88b871d8c16544a783fa04f44b985ed12de015c02c807500ee01e402a8ee50b72254c78587e90fd62c3444888ab12ee129c37c809d013e361c35386650c4e187c753825384a6227a2dac6651b0d129e3b18f58827b07f404e80990dba1b844568ae110763c2c10481e7094e18042dc8413027914860838e1e894f17bc253895b0a3225d44a544a78b72026404f86770bde35dc2f544458dc22bd4768413d8bd6142409e850c885b257c072894a871f16e42f58e1f06210c8e575829e85c70b2470e42818342167433d8bf48363186436c4175800e061a0a3c1470a92151c3cf41478e1a1c241b786430f3d02ce1578072802301cc5608af8800f2c3400380b3002226ac4558a048097146454686e68023001c00880b3142e07f40a3804a82bb0f8c27e40638fda018c47e4147961a2b3c72e40b380ce00440028a0f159e2e5c1408705195a269c7b98c9480ff236c2f24067961a2b3c1b0870d00fe313c025c01b057e18241408027159e0d843868b9708f2012c40c8249161a0b7c273854f00ce0c8c495407f85022b3c5cb824906c21c3423c801b004e001430487ff161a0afc4558b2d16620b7c62788f100fe139c059406785022b3c5cb824906c21c3423c80270c12019c61640b38a42153a03fcacf172e00443ff82bf103200ec3058e8a800b2b3c1b0870d0c6e2b3c1b080110e0a1a54386853f189218243ff8b0d057e0b4c0ae8005120e27dc64c89eb0e022b643f985791ba614e44c8812f071e0b8a002c15d159e001c34a8b970c7235041b08c490e1a1ffc00d828100fe27bc00280b3028e392c1c781af1af61fda059c027159e2e5c31c83610e1a11e46a08c490c121ffc15f877f0f3e012c3e687dd0ff620640ea838f016605d203fc281004e006c5678361189218243ff8b0d057e2b643e387f3071e01fc16f4175835e396203fcacf04a20d843868b970ffe0afc27380cb103204ec0ba8e8b166201fc58b415d959e0d8400880070d2a1c345cb84791a821824586851b1b3e152472189ef11e624ac3cd801b000a2f6c033cacf06c21c342a48b9708f218243ff82bf0b86129a003cacf06c2005c2da870d000e019c6248333021b1bf4098406793ea367c4f44007961a0afc56785b5085a1bd454083610e1a313c3048b9708f229941248061110a1e6c00d84df0a9e001c49d89cb02ba019c3234007959e0d84216870d161a1bd46278609057e2a045cb847914ca092426f854f0f3e1fec3ee877f0f6a0b7c00d87ff189218e4003838f0a42043440c810f0362271c62586e0871f0d8415f834b1c9609c4222410d959e2e5c58686f514ca09241b0870d189e0afc54084790c12137c2a7801b0a4220641b08b0d159e10b437a8b9714ca09243868c4f0ffe0afc54084790c121dfc3da879f0ff60b7c26f8c49000e1f740d886df11621e344568ae10c7228d43f089c7053a364c1db838f021a329237acacf06c200443868017161a0afc16f80c10de9129e0258818885b00442da847b159e0d84507875f002e16043798a090c561c3c29f8e430a123cf427d842d094e24b237ac53f09fe390a379c6fd0ebe1a246e3447b8ebe1bcc0eb8711161a0d8415f8acf08f60b7c06080170de91bce5868361057e2b3c23d82df0182005c37986f58e1a14fc27f83328de70e8c3af806888f7005c2da8361159e31244fa893b1206006c5868a6502bb18245678361172e1c342a4847b02b918de29f8b0d14e111ee23c86090ffe0d8415f847b0b8620622dacacf172e329c045447b8b6a18dc23d46f193ca150c4f843a9927e241c51342018daa1d6c2c08f67074e0ea45eb8e0b0616080223dc7ff1962182c23d45c38a4213740d78e4a88f721741a7406780362c341b082bf174a23b47a840118eae0042025c2491c3606c2008c011159e28140338b970c72012c509442f9e0228fa008c01106472c345678d5e80ff01fc09d401186462794191842f161a2b3c72989e90bda1bd400885c2864710bc3b88b0d159e0d8415f832308f6394c37985ed0e7d11ee23d8b0d06c20afc5c68dd3131510be2178b0d06c20afc4e182df01a206cc4c1447b885e2b3c382847b0bce2e7a23dc32308f5170e1b082bf05be299416988ab198239d223dcacf0de21dc41b0877d1ca632443938acf06c227a423d89031276028c2a185c30e1d1df65678d9f13c91bc65868acf0de21bd42f689f11ca627d2378c361057e0d9416f45c38c5e190c32286090ffe2c341b082bf190a2d1c2d785c310ba395c6908d3288f713544f484d5161a0d8416980111cea2f6a217c7ff159e) (ReplayFast.packedGroup 6 0x24fc2098a2914d2103c2b8801503f62d2433285eb166e30420b1c91b0266008449f803700661b844568ae11b86081c48f81c3080d045e010893f0462249c0b18a1d122e303408b88a5123e2a5458c8e09071a307c357416382c62c6448f8117122e0c947344117804224fc11889270dc222bc3e288ad1076229c5678033006a00e428c8427022e0f8c060813304d213f44a1853f1721058e010893f0462249c39383ad026600cc01a80390202245c28c86e7115a22bc41d87c50852045c25c80c1082e1064083850704d204140b180150b7a28c43ba42318bee07cc53484130ade29da099c021127e24ac118813312360cd448b85170dbe22b4457883b0f8a117c48f81f306320b2458c8e091266041c2668927082628a4419838f0afe1a0c02045e3882617dc18f8f37143615be5e48c10866b0cd4099891b125622b441d8211124e24cc266c021127e144c01980391a510cd64958021127e0cd40998211123512d63418af08267008449f86e1115a2b840998dc3123d117e010893f006600d428b8ba0826701540198037115a2b8410381c30412090445787c5114e2b3c495802100f600d4468813312460c5c2da894308be24bc4598e2d122e045c08c80cf01820be46f3846708d71dfc6eb445f859224ac5d58d9e826708c44a38033115a229454a883b1256008449f801b00720e4c39785711452249c2898133084d0cf62c08a28866b35e449342319256008449f80330072160451489270a2624cc1f98427107622b46bc408d8b02142c04680f90d2207c478242118bee104c07d413387e624ca010c037006600e449981331602249c01089170422248c118891b066a24ac28a83f3084e20fc3f88bd514de24ea19ac13316022c4c00e4231826636fa108c13314f905be28a80d114650086099833d0042320c491402182660cd448f8933123600846e14133926600dc01980390eda1d8c3b8893b1286248c368891b1a5e05bc48f85f3046206cc493892b122e14541f98133084d05be4998d2f02de247a102c57f1965044e25c8428813f030448b8519022d027616481f31c120c6458c8c6518060bca04dc9f50ec227da04cc0990bce28b437840999dfa1c22046c1d711a901e62a58c7a80ab02344a780550da225ca03bc4cf1bdd01d6264801480cf15843dc40598c5232fa02bc7ed096a195c42340558226254c02a820512ad015602a86d50e72015c36f800f082e25ec03383071c5215fc288405782261ce402b808d08be253a02bc94b0a2e14644af895b07f624342ff4055811a253c18f8c37074225ec714838d00ae016403a807700f20154772801b011a253c04e809f03e602644b78bed08d622b4452897711262a546c386a71ab21994313896b0df216e46264099863e19f2033c8af0f8a229c08989530132019c4bb40998226254c04c85ed12dd0266046894f063e026404d8ae91576252c423811b0232133c32b80d101e624244af821110b511ae04e809f0dc218e42354113811a253c18c85e3129603c47038113011a253c04c809b002a31b40f7838d1c522aa44ab80f3099a209408c4113859202344a783190132026c30c894b0a2e14644af895b01e2103c00a8c6d03de0e347148aa912ae03cc26688210ade044c06084ff04d20bd40b482f28c3302347bb894e8bdb29e4449883b0bda361a304c773056a229c4528acf152a1cb41c68ab7079606841a9867b01161c2a2f6c665011a253c04c809f0cce25ac0f985b90bd62c8420485f71ae9178e0468a39129d0cc6072833103ba37ea2e1c42d0e7116d6164837916fd129e1648978888b034428a8b62840b1b84458878d06aa3b42046c20512a6129c102895300ae01e402c807700aa01d40468a3714de1112102c2c9040910b61fd84fa840b08142168972840b023402b805900ea01dc03c80551dca08140e1805700f2016403b805500ea28dc04e809f1a1e1fa43f58b07112218144bb876112de014c31486a0885b170c102c20512a610b4253c4a712e51116222896e894f015c03c805900ee015403a8ee5039e17b2222c07900ee01d402c805500ae3b9464f8b1f0aed10b622289770ec225bc046820512a6015c03c805900ee015403a8a37094e10b2222c20512a6015c03c805900ee015403a808d146e111404e809f14de25bc02986a3094f22443e0857712cd111603c807700ea016402a8e54840b08144b9844515ba02344bb8a6f12de10b444b878d0c12255a222c20512e602343b0896f085a225c3c68445177110b634a80531b0d081602b805900ea01dc03c80551dca02342538977040a10b451b86df117222bc1a987c505e2030404c809b02360c6c4a544a7840a0304216809901361b7c45788b10f8a1e3408d894b088a0c6c178444586a60de47688956885b027404c809b040a0304216895b0dc222b44578ae10f8a0824222894b165e044a222c1e712e910b6289851908590816046820512ee0bdc1a98379088a255a102c05700f2016403b805500ea28dc37088a7159e0bdc1a98bb112cd04f60458526811b07f409e8205094e2b144b98099013e023436f88ad112620ec2da84090852104c4ad45b58b722d542f185b512dd02364b9808d12b62484289851912be252c305c32d034e1e3a046c5b91f1e104c5148b5d011a3092253c4a712cd170e0e185ec894f182c4b985c312ee))) (q (q (ReplayFast.packedGroup 6 0x6cc02785fd00391ed61ce86af1c521a2c73f479d80c22132258c4b106221e260c8897c8dbb145454e84f2898f032c069814687af0c7c1eb443f839e2aac37044118822131c21f4221843e095c11041898eae026e3ce809b13661b744fc8a7f0f6a0d544e2409b8c2e06cc4c4809b0da2267c56e8af317721e244e28763038627540c489f88f4f0d6c3d1409b8f4e2b7404d89f913661e7436ec6170da2267c4f886950c72394c090807c81371e9c1a986d1133e27c436e809b06f201ac4d989f3039e23142bb47a786a61e9c3dac61719422714368899f13e21b7404d87610ec60a741d888211046202c44988a113660b2c4f980531dad1e9e4e2861713f23284368899f13e229bc4fa87a38c72372a3cfc66b0829115622a81e28f3b29bc4fa47558dee1d544888b1d110e35343a5427b8ede3c8c13d42fb908e0bea3cdcd27145229a42f786811a611e6679885248deb08a411386f48f2f0c9c2fa8b3c8e3b1c744c9478380c220ba1c3c38702651e06164891c8eff037c27f477d86f22b2a247c56b0cae0ffc247477b905210523bbc7b303750e9e1d38f5a8ee32d2c3418cc7002905060a081d6846f08dc4d0473f80a61cfa3b6c2470e9b054c22f473f9ef228222c5c1010b16221a1d4c0f90a15051e213813280ab01540a3404780aa0ea2010c02100aa011a238c02100aa11c2311c0550c450b5e010805505ad1c4602a8e028e1f008402a8d5681af008402a80d683c3015401081e08deb01540108c0e8de301540108c5e8d4701540108d8485ff015401082fe8d43015478940c580420154062408780aa021a1f5c05500420faa33dc055004234ea254c02100aa12a2324c02100aa33c216ac05500420b52237c02100aa11ba0a8c05502a1191e0108cc88c6f015456c461980aa1e62305c0550c910a560108055052917fe0108914825b0154010812c8aa301542a842a380420a8a2fcc055004221a22f9c05500422eba2f6c05500422e1a2f3c02100aa21722dbc02119e915be01080551a8d025e02a8021012d137601084dc8acb0084482403180420154018454f804216da296c02116cd13360108cc4899701546cb44898042349223fc02100aa35c2235c0550042325a22fc0550a9d10de010877a8853008402a8ca280170084005442780421dda20ac02100aa2892203c02100aa1e9a1d1c05500421e8a19cc02100aa1e0a12dc02100aa1e72042c02100aa0212104c0550efd081e02a879e80c3015403041bb80aa1e6a0b1c055146904ce02a879681ff181407f4119960e2b3c07f811781161c2207fca0313da389c7a185cc81db188423f8436813f17bc5ae407b89f61224201407798ce3dfa031c665169100de1bc841501da00dc36a8f5280730154010854309aa18e464d8709116e2a543fe8bcd067214b201bc3d304b603b2019c1a711f9008601c891b02c622b457080370066082414880631266008403b8943022e248c0458639127617bc33b8c3c80c7058c4568ae10072246c6e1891f114e2b3c03b89430266018c48b8f7516bd018e01c891b02c622b45708033006e081c0e181331b86247c010811712460424027841309962e8a01cc231004100d615a877309a23ccc34181a100c633a42d34021804224fc01c893b023222bc3e288ad15c203fc08b8923026601ec48f861b123600dc0198207038604cc03d891f124e045c4918021127e00cc01a8317080e027c6ea411997da06ec4a340398072247c03dc021127e01dc0ba89428073249c07f8117124604cc30d891b124200e4305891680730154010893f022e00dc019807b006a234401c851906ee1b9c53d88ad115e2b8441d87c5041210a408c8241097a052423540ff924e03fc1d18947004224fc03b894308be247c5f688ad1076109c29f8a211265109e0998021127e00cc01c84fb16be0f8c48b8519084d0e8e7038695022e248c3af8ab90b0234646fb874d0746005222fc021127e01dc4a1833584022fb207fc0ff1275080600388a681ff045c4918773026608040d085830b46019c28585091582159407f818d082e0acc1e784030206379c4b885008403381c00a8927022e248c6ed85f112361a0c0998e450972133c100859109f62e0c5b88d80840304cc010893f126601dc4a18037006600e42848b710dc213ec45388ad0a7e2b3c570883b0e12081c2e384248377045c552892280ef04cc08b8923004224fc00d89330ed6198c2b189370402246c0dd896d0e36251c36a8077127618a4333845f11922e741c6872c80ef045c49181330ac61dac0dd8725108e080403b891a8377045c49181330ac60cd4100891b0cc60c7c2b7848b099a3ba412f81bb0cfa197a2b7c4fb02651336100891b022e248c09985630cc61dac18f81f31efa122c423865f15960abc3698d391b59117e0998b07071f217c49e43358402246c0998563022e248c30d84308403045c49181330ac624cc33189370b5a00dc0198201123e10c41bc8627071e0cd4103438f822e248c3f48b070b960cd60e184a4840324cc09982bf039e370c65a87e882c70084370893e822f045c4a38021127e160455c833d19661d441de8107124e245c2fc801519de146449b8f03128608041ad8f091275045e0998021127e00cc01a8039022e246c0b18917066a249c1bb8519181a0304456883b10ea109a19ac0f10042) (ReplayFast.packedGroup 6 0xad41e58aaf16a2060c34140018012000417e426384c6151c2a188f302c5098e47b89e30333152c0b141718a26189c32689f313e202062d68abe80471b8414e88b10f1a31dc14e86e111621e3410a88ad11260c7457080230102368c65e8bd302c61c1c3e983b702e20664131884b0a9e125c13a8c8c84c70a7437088b10f1a22b44498215010239941998b491ee20e3414d421586de399a040c279071a1b844568893063a0a74570802311621e344538acf04c602040b883b70e0e0db41b58e1702661f7c2028045042a10d42a187bd136510d63de89b0880b1b844568ae1053a329218ec63f1ed9008e01180270415098e13c838d0dc2229c567826313c60c741cbc3a30c6d0c7633586691ee20a6c19942638dc222b444988a7159e098c59186410c5604cc19983a3087a3dc414dc58110d9098e34b84990e160e8c1b68132842b261c2a189888367229c00280971365067e0428804814f13443b385630b52235c3c98e7709fe0694053807308ca123a0b3c4d11c76075c34285a7056606842028014821f0c5c26784c91c520f32085cba9113d03260d3856300ce39dc6be84fe80ef26dc068898c807301dc56e8a6f00ee113c26f87570c2e06cc01c8189161615e456185090ea2177420b810b0572032408788bd1a6e0d4c082826302ce3a52087c08b00ee113c26f87c11de2070c18e8b8a8193022c4e3845913fd00e603b844f14de06cc38284df0eae185c26a8543042a22f445f88c310a61fac449878d0072275c71b898b09de3d141f280c7158627fc4e389d70a86135421a89a1195e01144b48bd5035a12a421b8c2b0fc219b465240398a861354537844f007227044e5819f10e500e62278a6f00ee1d5c30b84d50a862b0c21a80c9130a276c4cd8639053a2f4c5918c890cda19ac01c83f5097e212442583a302c60e5c14d4039853a150c26a843509de13d44aa80c7021e1b1424483b50a9e00e2064c54309aa29bc1f980c909de14544c742158a8629bc75840c987e6150c26a8a6f00ee1d5c30b88730c7233f428a87ad12aa237c45e88bf116e2b0c3e0885311262a544bf84f5147a34046f48d5517a612f424c83a3082a04cc0648488833f260c28a89c0825701c47a040fd8c3e341c35f4099833e03f4095407794de06cc22787570c2e01dc04c8215162a15e40758509082e157c045810b12ba116406889828133113c03b809913b6275c31c8b1514d902660c4854300ee06cc22784df013238dc28a898112fe287c2df40998312150c26a80770366113c22a8b15013111562a184d5136a21cc4dc409989be1c1477b809910e622f44c58853173501de22781b300a201da227c4df0da2120221ac029004a13d21fcc493093a1972193c7fd0a5d0bf63c183f8859b10640f1c6af0a21072e09d87c9082903fe3658784813734d438740778f2e1152029c0a71085007607f8053003a01dc0f140919826120c048407783961d8c3ab80770136155c2bc88e080ef30043ab8617072617d43b186ef136a1d5c30b899701e200fc4db86f9148616e422782fd00ed078e00e80ff0ec61d8457989b8803b014c07f86dd0ec2078c00e87570c2e0d5415f81b3059a27947518b0d103e365479d89a0859b1d5c30b8355057e0b4c1c987630dde0b341938e751d8e2672166c1b318020afc16685f51bd50b363b186ef03661d5c30b83550726203c586878b103e36541d98193118e026c26a8327151e266a0f1c05306aa0afc07f86dd03661d8c3b089ff0b7e276c0f186f9086a27a43ac880d148a05bc6df89a483c71d5c3b080a313fe0b34503809b0b5a00744f4875909aa2b7a029c0ff0dba2c540d987631382260c02982cd18622f1c4e3855d13860d4c4d680d1057e1bac4cc82df153205ba029c1e300a6271a165c6110c2611242258447045208ac11382cb0f56213c23f81630a8a30fa23fc47f082a15d465d42cb858e0d1421b87330aea1052029c763059627243b080530eae026c0d9898311d6272c4e086170c5216b438e856d13861f6428a882710de031c067887b0ba6296c22584470456089c0a3471d8ec200720f1c757013606cc4c187611396270402889ad03c627244e386290b5a0cec00e89c28677135419d41e3935a260c37c84350ada270c4e3801f03c6266236eca6101fd0bd64088a4704d103fe36880ff0bfa120207fc1b301fe17f44f687570faa026c26a805105ea34540f1cf2f059e078a17ac9df0bfa27b44c9851501fe1d5c3ea809b09aa3d0c501890b05920c745378f2f142226a402282f503862c544e7871d0f7e1fa458388510a6233fc21d84f30b62021c063842685eb0b2407f8f2f13521d5c2fe89df0faa026c18e89ed132613547a18bb91baa37e45c580c102ca3a540fd86dd0812068a07fc0ff0da226a207fca0303fa03fc0e18e3d05920c7417a80c11c4e17f44f687570faa026c26a8f4313be280c53781b3191e264c28a877881ff280c2fe8a0b01fe21e43f881fd036629bc58a871c8fab17f44f68a030faa26f415f86d11c7a1f7450580ff10f220440d98ee08fbb280c3ab85fd0da226a43ea8e3d137a0afc4f68f43143216e458a89cf1c820d544508aad101a205c4108a450692365466c82251422189c6b347d58da217f45378a1113da3d0c5018757143226a456e85dd139e2fa450547c78b6e17322feca6f0da2)) (q (ReplayFast.packedGroup 6 0x16941e386be83971dcc0aa81b310ce1acc62241b3899e1dcc68982fb0d6e3a0a0aac77302161c9461c8866823706cc4f9818913ee027c4d9811b133e1b844538b070aee27c208dc31f013e26cc15f81b313e6046c4fc876b0d2a00140c489f711ee02cc2338567039605544f881e700b22d241a9835d06be125c235820883cf27cc0c489f713e216b431488e910121e941f1812d03cd072e08d89f9000a1dac4fd8dbb0e9106ce08d806b13f1046e0c489f7013e23dc08d81b313f5046e379811a835f06244fb801b11ee2dac52c88cd03962bac34f411b831227dc34a809f1366006c47b89f30c56046c0d68155114e22b44528acf10fa224c54a8d4118922fdc6ac8bcd06e606bc13888cd0397058c2a78cbe835f184c30a85b308da126c1c3844c823706244fb809f1366046c4fd40b38ed6211c7b783cb034a02ca0acc76b0ad2227c2b3837b1c490016002815913ea13247144159831227dc0d789fb02b227e404f816d91ee06ca002c1af02b227ec00289f502da06b20d9c1b3035b06245f689f682db06244fb89f9013e23dc0d94005831227dc0d789fb02b227e4002809f17ea189c0d68bec82b306bc4fd8005071a05b40e589f517ea042c4338c390ae205620e5c16d035e27ec1c681cb031227dc12788a517d9093e0c489f7013e1dac104869500362a546ac872f13e615c437c85b9049e227c12a842b08ba097e0f985ea849f1dac39285a5034a1952104c18913ee006c03785670e4a19544f988cb1ab1072e3b588470776159c2d4416d835e27ec1c68e290ed606244fb801b0992130c4fa884702d906be3af888d031227dc04f89b313f2046e23d88a7006100160c489f7013e26cc1e1827f023606bc1d281d7002a13244fa8c0713f200140c341af93f6046c25c83b9078606244fb809f136606bc35b86b31a260c720d7c9f1052206244fb89f517da22b444986a70d4a189c31c815513f21be439285b90c3e093c44f41ad914e2b3c78d416d97da229454a8d591eb227ca0acc189079227da08dc11b04fe1ea208dc3c10786169a070c2010dbd027e07089f5013e2a944fd41118b5a06244fb86e1114e2c1c4f88939159e23dc4f9808b022e2ec41048604813f03844fa8773013e06244fb801b021e2fb408882b502da06ba088c09f031227dc5f688ad1076229c4288b0701c227c408881ad13a9044608889e30396046c4c4899f031227dc47b83f302b23a64279802b10b2031c424884b0b6e058c5cc8249152505b6195816c841b190c0b1420997321db2070c18913ee027c07089fb17da22bc3e288a5152a1a5400d820914b21cbc3328155041a06b44ea825f1c121ef44cf8111131201147168e8884bf16e41ce8e2901de319c5e586af0345083607089fb013e06244fb820917da229454a801b0135082618b82c9031227dc00d88f7071a0e6c7048e73157a044437089e3114e22945678a950412124476c40e18d2a1d7c16483170742129c10683d10342315a04fc9f90b6a27e44f8806b13e61dac1bc818913ee070c07087250106278c0e581bf013e27d2070c0e1038627c403589f3031227dc38a825f013e27d432f81bf0916072c0f3c4fb13c503863b5806b14d61df412f886a813f070c03589f313e216b41bc818913ee22a40708799013e278c71689d505261b7a0d6c727062e0b243ae8413145214343d487b51ce505660e5818913ee06b40ac83a113f505661c68045031227dc36f88af0f8a229454a88ad15c2229c3ff8acf00360564744872e835b0c5c164830d157a079c0798a7b06ee070c06084e705f20d4c40a4159808a06244fb84d909ae1b3c1d6801b11ee0e345778a59041236f46b984070546002c63881ad19c9046e6f6826e82230c5c1648c73133e06244fb811b19c60b8c1788989009e03040e1826702b201cc06f8f8913e2095c18589d507f613ec29f8a2113ea043c5fa81111e560f32185c18913ee0c5c16480ba84cf15840e18989062e0b240c489f701762be44ea411b862e267c0c489f706a60dd46f38ac104ce26246fd80c109f60ffc4ea851908ce137c0c489f711ee1b9c02288a7115e2b3c3e2811b0326019c4fa8dc1102a053422f426786ea2b046f381a701ca1e3c27e83ff1241096e1fe877e80470fcc31c80230ba1082669a8396839706244fb85130a2e27546f68988835f17c4360416d8cca182209dc3ad0062229c00389f902760e346508c5513f504ee1aa818913ee00c4458878d07660afc4538b0d05be05240e58d93076236245d287ff11ee0d246f181af02da02b41338a6702761f2c3e687db0412096c0ea84bb0cd201620e5c355031227dc1d6801b061627ec65088cb17f62f64577814507660ec46ec826d0bf105161aa82bf1042207c40587ff05be0d246f1827302ee02b40a281ca8617160418589f4863b05d44fc430b831227dc37088a7000e305c4fc42db90020a82018c1890dc227da011c639031227dc5838acf09c221440e184df11ee144c472870b07e624045cc8353048e13bc01580c105b616c42d789b302a200c417c8023018e2714196898885fb005c0c489f7030e1c9c5678af705f908561ad818913ee23dc14e88150dc2008c45388ad1162137c56788930f1a370418e821508bd0bf64f8801714090a6e1ce83ce84f30c2c632415f80de057a13ac6770d79063e0c786928013) (q (ReplayFast.packedGroup 6 0x280211dc3391115085633f85f116421b4c37241478a2e13bc27880cf0c9104e600e8907141204e409a8146837b140417b83dd037a0412104c01d0eea02420f3c47d0c41048672986390241007658a801c83ab26dc45089a2835f005c00240398c261bd4308401d8da217f400e8039133a270c1ad87570c2e0e4c53789e90f4627920d6c48d1ead062630b8a16828f112c223814682f716ec082831481ef0da4520834301ed05c61c98565075e1f240b1823b1ad905660fc88a315ae036a09dc6cb0b8a2d4a04fc2c30015026e2dc81f318ce38a45ce8adb0e72041c70f8cdc812b2e9c0104023862e0b241864005800a2714011809e80c7144c37088b10f1a229c586805d06d233ac0698bbd0d9e0b041618b53153e0fcc1f2814d084e0edc3eb829d03a900c628983f3004217545a98bff019611c42a84023800a2714011899f0062018c10a89f880c7008c4cf809500c61c9c0d64095831227dc00289c500621b84458878d114a2a5414e801b13f6328404d80839bb20ed2011c0631452275404a89f913e200c40c489f7010635e44538b0700450256018818913ee020c0318a2913aa35e44538b070a2627c41f98b5b13e616e404a853f113e159c0ee84ed014f23e42844095810600c40c489f7000a27146bc88a7160e2d6c4f986f9114a2a543ff801b0ede1d4c4fd80950e4632841a98bd917f6026c0bb86651bc20d3204ac083006206244fb8d79114e2c1c5ad89f30c4e194c67f81c3160900c600289c5006227d405389fb06b61d6c0c489f70106018c551898917be229c4588acf0f1a2b8c29f813b071a0e9c1d984c9012904ee4fa80a71ed227ea053c18913ee2fb44538acf11621e344528a95006200144e28189010631a44fb84df003632841ad80a681fb2d4c16c85cc806327e44fa8767068227ec0028031114a2a5465089f50ece0d044fd818913ee006c52c866501fa1c3c6ec89f50ece0d044fd8005031227dc04189c50eba2754289817117ca229c45688b1160e214441d878d076a0ecc14883530d7e1aec39284b90be214fc4f8899f1a1a0fcc48940fd8cca27d43b3834113f6001403182650ce227cc37c864d0b723dcc30e80fd099e132422e8965020e1442053c3b30e160ec43868a5104c61592041c083014e26ca041c9e3010627ec031813b13ea05644fc89311b761d4c7c2413b810627ec4b1818913ee27e404189fb0eb6018c00289c511ee1b844538acf06b62b8c60581e71e8e0e3433c4083810627c208ac51916c5020e0d789d5031227dc00289c513c6006c47b813b13660b2437088a7115a229445788b1160e224c54a87c50f1a2f64104824f06a60d6c1ab891d13f2020c4c48519022a09543eb813307e205ec4fa8087097a17242e88b23177505ee29287930c4e24f44f94115831227dc00d8dd902f6335408a4255800a27140c489f700360e4c5778bfb074615bc69a89f30f2627d2127c01b07261b844528a9517b22fec458878d07660ec40b9826d0e1d082600289c5027626cc16489e3072606bc1ac83b30326065c4c4831b066224843c741e7914e22c40f38acf0f1a294438541e7914e23645678e7908bd06be0318a28835b36ec3a985fa833f037406f833e82db10b43bf4159800a0bf44e241118d76165c35e40a7800a04ec4e2409f827626ca031c5810ae227ec00289c5031227dc00d8b44800b06244fb80a713f6001404f857100c5029e2c0809f814e27ec0c489f7013e26cc0078dbb0639029e053809f022227e44fa818902da27da088c111014e27d40c489f7013e26cc3b58159034e26240cf872506a60afc3e789e319a2079a0cfc18913ee027c4d98159034e26240c9856313c60d945ef8517115e1f146b5811482b3029c0c489f7013e006c215876b031227dc00286650036067c2b1889f02b2278c1bd82af13120f3c5ef838d161222920cfc76b0b4504460d68627022227e405389f5031227dc0028665013e26cc1d6801b114e22b445281af160e224c54a81a50caa27cc4f88577179a35645df869f0e3205f4135819f064506be313811113f21dac05389f5000a199445688a511262a540d785a509721a720d7c76b014e27d40c489f7003615a444f86550dfe27cc1c68d588223029c4fa80050cca027c4d9818913ee149c37088a7115a22945678893152a35043858373035d029e0028773014e1aa40b389f9022214fc10485a503421a0a104c0050ae208244fd868703ad0826002866503122d244fb41678d521aac3b9865710ce211c2b481a5079e046c2d24111814e189c0c4852713ed029e05389f9013e26cc100818913ee04444ea84d10ee62fb436f89fb02ce2c9c4f185171311029e0c489f7013e26cc08889d509a21dcc10487250a660d4c4c480a713c60afc3e74209822227542688773113e0acc2f786c28223001433b89f30d06068408889f913e2027c4d982090f720bea104c18913ee006c47b853f0ac6227c4f182390a260fcc36f88a7160e214463a8bad0be506ce3b98c5d05f504464f880050cee04444f9411b851a1ea2002c1b313f2046c4fa8005013e26cc00388a7031227dc5f68f6713f506ce002811b13ea072c3b98209049e06cc2cc86b3079d093e104811b13ea1dcc085872510ce06942d44209823627d43b988470ace133c32b86bf078e16a20e5c7730396211c2b384cf0cae) (ReplayFast.packedGroup 6 0xda409281270622041c030c325065a04740688b8d1542201c407847910261e2c1a484f3047e0fcc030412786620db4180812703230cb400f831c824b0c5418781f3020f049419f40a98c4e095c3b3825f01521afc36186830bae06042d28191156902a631381b30ece095c392809301520aac00a87a9020e169458c819d070502a631381b30ece095c76d82b70d5a02a40fd859f02f60f746c087390db5024e04984c90d021afc35c82590be20ada12bc627079e13241bb87670ac6116c44f85670ad21a041e886bf063a0cdc158825904ae0dac19984d501261ea462c841908c60f741028511065a2c94182801f05f20cc21e7c3cf0b22164c31387a90b060ddc44f82a70d061afa1e7c3cf0c4e0ddc210c33308b6135444f87670a7e1d7419b8387196603c4196811d002a1a0c27782a710aa1afc35d883b097217c4670836a87c316ec20b83e0879f158c1bb41b38366189c3b983cf0e4a0dda1e7c1b308420ddc1e781a10b3a1a0c0aa43cf86ee227c15981b30ee60f3c22b8e288397116422e8072836706cc5268376836710843138377036606840d381830d06072a22bc4c90d02042c1bb44218c4e0ddc3b987a9073a0ab42108d1d0e49108642384cf1c890a2e156828b0d7d0f7e26484530b4902f6232847108da056c05e851107870f7c6c743bd88ca142a1dbc06f00190e9e1db8cb285fb0ad417e8f7c80c30184442864a8743110c2384327864e213a186c0d119d6183401681330b8e133427942cd9c122c642f881f31c1a041c49a8b7707ba04120acc2c906361ef414489750202309c0ac425f8daa1c6a0c5c47103160012119c5bd0b760372047c5430a1d01a602a82c900d2023c37b81d7060e1cd47b38c8e83af0e9c34781410599048e1ab83410c520c72047c0550592048c0478b1d074d048e091873b0e7a0b341d3412380aa0b24047c141128a1d3c6c1808f002901a602a82c9179d015602a85bb03ae08cc37e812300d2189c3b283df08ae360400a406984be0e8419886e1114e2b3c0344233874208cc198825f0dc2229c567848484bf0f0c0ebc25f074208cc4dc80550cca1a44344868f03ae26dc20b830d0dee1d4c3a5893518f10c364d68997053a0cc44de8d110dc1097e119825f0d1226e419883bd0dc1097e02a85bb04be105c02ac055137208ce65383a1135a0cc437088a7159e08cc3a089bc8467022c60542158eb6085202ac055136901a675289bc80ab0cc41d089ad00d2123437088a7115a2c1c567889315c208cc4cb8ec91646199424c848b039a01541e188e718d626f202ac499132e10742108e7b1b7a0152119c331091a1b844538acf00d20cc439c81f304660c3419289810a320cf44d74233874226b41d3868f0466302c4de448d86621b7c24683bd914e2b3c55c83bd0b020e8434a8cef090b12144de448d86620e844d686df114e2b3c00b8af7137901a634a8ecb0c7201a202ac3a1135a239c0d787270c06005c33a89bd00aa2222245c3a1135a22b44498b23053a2b844538acf160e239c2e585d104162d8420f80171c2e26f2034c9bd002f1a243a98233002e01a21d0c75f07422ca418344859c4634da219c6d5020228742588cb2813b17bc164848306220c3413c85bb18062bf41798433013a195c66d44838b7a07e43c8409d86323dcc219892500e619841c0809c8903111c454447f80362a5a144c97505121ef2191c7a919650a9619182a4801317c4004430389aa3d1213cc30304f10e2e37c838a88f7146c38144638a36118a230c51b08c1001629d800488e314d4002446d8a720012233c57d000911962bc800488bb1564002445b8aae001222cc555000911562a9800488a71624002445188a20012227c45b000911362298004888f1bec00244018e020012004c32b001102462008090818713543df406391ea1bc202dc05b00c501be03780c2886b145c68d442d8ece220a215cea906710c1e0a0873684c7144c1314279860e09e2208c025098d02fe39c80be87d700a41f5440d804e19ea202c76b0b1d0ffe014864887fb006c5964151804e0542167c39d1a050a8e16782a287cb17bc20843d78bee0f5a1eec5bb19b90f463408e0487930c6451140578ed6015a1e3c5b9145d046e192811a87871d4c44643138b7a308a15dcf8b06810a3667983568307060c20641ef809a02640f9804d03dd067e6d58789033d0a1629b800483df0c242fb8ddf03de3b7c649411b820207cc6ef83130dae1ce420b8cdd02361442110c53d000907be0f98309090a088415d8c36838b04046598a1d0f5207bc0e2819f050a0a3436b86d50e720f7c31243c18be22c8436b867c833f0404192831082f71b5c2de81fb02f5007600e819e877700743aa43b7803a162a023c01d008d0ebe00e8d8a874b0074716411d803a04721cbc01d1d850e1e00e857a86f7007478a4377803a32521bac01d1d090dbe00e8dfc86db0074542403b803a00ea19fc01d067d0dae00e89a686d300744834365803a27321abc01d14110d0600e8a0e8673007450a4337803a2772199c01d13d50cc600e89ba865b00744c8431d803a2802185c01d0c010bf610e833700a10a8e0838b428527037c3bf8d7f0a01099e00e8a1514063c444d4426387e62ff200bc6fd002e16e43a34255803a28545058a03142227b47a188e8849f007450a8a0917e6))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac0a88011009105262fc8bd88093101c3f187950746006c3708173115a22944778ae10e1e135416281e90292047428b81c500922f544cd414989aa1b84458878d114e21440bb86a10c8e0ecc2a28149153d05de26a83f51b5d05ce37088b10f1a229c4288b070a260fcc0b984d514ea0fbc0158163010e2b5467f417380361c3a0b5c01b13a6279437088a7115a22944588b070ffe224c41d8a950f1a05ac5ec86f902ee378c24f89b082d719b43358151080e1e5441a816b097a18ec03683f1164616bc2058bc082d723cc3508c9d012226740e2898682cb00440418603032a006c4ed89e90a261b7c4528a9515de2fec458878d08fe1be40b280a31bd205cc22d80e3076611342278eb31d261ce40d8416580362fec1368e9b094226e2051c23b0ce5020e00880a3141a2764503828d13ce38fc1ab801b13922d644528a9511621e34456883b114e2c1c47f89fd07e605ac4d1829d010605920b5c9fd07e60d5c00d872d0cca272447f81f302ca37641da869b0d32354c5a08b9882cb006c5778d010e1e105426a83ef0056191a06ec8cb1d1d028e00880a301ba0d94030833703120ccc1bd831d07261cfc5f4893d06d621bc43b8a9510f61e2c6ac8b81166a110c08d811d0e86147408fc44701c5037600d86e1114e2c1c77c88a5152a229c58385290cce35644678b5b1d1d028e00883410146284c4e5890313b627a40ca89ff1af2144c23f83f30b5a229c4528b75160e1ffc54a81c301ba2eb45fd86330c0e19c408f84d501ae00ac099411f97f615c4223845b0e1e11b40b581770172378c1a683511a5a0d4c15e82f681c7119422d847081bb3c344f440bd9812322a04fc2c1013d01ee7878a0680db18ec5da403f807e19540b2838a802306d4008875d002201b421686d30ac609a43b3820501c6219c05e852480db158c27d8011085a1b4c07882690ece01ec6b483d90b52132408340118022158c27d8a1d07b21ce40788205002a09a406e81f5023e32cc0cf8d17061608cc7794053935e14644c0401184d203c4008856309f6014c20785c307f600545348a3b020a01b420983130b7a3b8c5e54053802209a40788d690ac613ec1f180c11b9a16842b887a900a60d940c4834106620c7415f835507260b7c4068807161a291454a881f0e5e1cc41d886c50d321722029c01100a607ac5a486f90cca2df41418d6507ba1ce2029c9bf13a2218c02941b58dee1d4c2c085fa82b711f4238405386aa202201fcc3300a500160b2815b000a140a008c03f001a15ac5af8010832f0c6459e41958726284a048c3b1076606540cb406f836a1b62008c03f001a0044037809080230e041bf8010812300fc006856b04d20ba40da84fb0db21c4c04840739b42174201fc03f04d100160028ccf08d900fe073803f070a01cc2b184fb02da0fec0ed82b901e2103c00a81f5045e06f40e0403f8ac600fa0d4c3e1082e11842568508807f00fc69e84aa807f292c3c0803f0f3209a407380f109f606a41f18dcd0b4215c464581eb8036232c0c5cbd919f21caa01fc4a10ac62d7c1b2825d043200341c2836504ba08641ab8051063a00341a082c906ca09a427d82ef05d6096c0d6809107b6083c389818903d6062c1c9803f06d5086618e8341149606241ab826901ce13ec1f18be906d6086472d81d904c3096c039425d8ece0edc3cc41bd94d206d40de4259859207640f54257859230dc6ef81b50bee09e2037c76700dd08661bf8eb483d707ac27483110432063413f83aa832f065c14a420f8dee083a10fc07716a504a619984d50666180c1d7831d00c21d741c3812906d60db42f8811b065a014408e84ef10aa29142e781c305fa087c1b2831906620afc5434129870e0cdc1998603075e0c7403081fd0dd2248409441398c06018429f845b0ac60ccc26a831d075e04e42f885ef06d6248419b83870dd204a643b878b09ea13bc060811d17ce04041b2812916760c6c19841398ac6227c32c8139113e19642b187670d861ae434082a70f52108209cc59109921082023c4470e361c7c130847108da293c75b403986ae018430982290c220da401c844902720d646db8046839711640e58de70566194414083d2847f16f460a421b95da13ea0f6c5b9078e17940f687a91f1e0ea20a8c66d0f3d004e3d4801281f717242e885b1048e054201ec0fb007a142a0e9c66d053d05860d68846826b069c32d876b02c2197c24381348367090c30c82a512720fc440185b103a617420cec0070661058615782611a7104d63b5889f0b51048e6da8bcc80c3018409141278a8a04d419384ee824b14fc684845a812739cc76c830e80c30ddc12b81b30c4e1d9c392809300c20ccc37686d30179041e00a86831b0102f63cd84fb01e20054341877103f636041ee807b16e20a24614406184ae189c3b387250366018426a844708ca11b465981570b4a133c05e406184ae189c3b3872506a6018412e837f04b20cc418e83af01520dac1b685e10be2086c10e832500a102a615f87850eba0cda030c62704ae1d9c12f81b30e4a024c1ab874103120d4c382836501521344267833700e600340a1816102ca0cc41c982bf020e01841b58a8906390186198869500c230dc49a83c080c30afc19b84df06d20182083c331057e1d040c483650726133c039814309a20cdc26f87050d2a) (ReplayFast.packedGroup 6 0xe8207ec00b156216ac1eb87c281cf22944f38f0f1361037615f8d1e81b30b2400583170b6a37d418584831f1103561348563001610c42da80e7035a3c7a01fc0f104d2158c00586631c0e38a400a81fb004611a401f8091870a29a417d8c33147500fe0058e071c5203c400a81fb08d2008c2b184fb04d21dac0af803f1476097c18a402590a2024453a802481531b7c453885101222c1c00d8065168e2ac416183ff01f9028616c8b5280cb1b3436f88a7161a214400d81770b822d1c2d78049882204ec170400b836a002a023c27b0ad21dba014cb3b06d500965838025177e21442d6801b18ea133440c82c307fe13cc16c8b74804f16b431981cd0b9500965d680dc802300a4012802716ae239a005c04900ca011c005804906ae0044199875d023a036408d833106d602a418e4047801601241ab80110666011c26a80d5063a1d7419b836506aa0afc05483f306d6046c05040d5808e002c1ab806100220ccc1b2836900921a5419888a9063a03541b5875d02b204a419b837b065a15142a086e910ee21e441e88591096058c3508227039a0a5c1264047801601241ab81390ece011a054c36506aa16b4054400b8092019400540d982d622a2006cbad177e33b426681328017002c5068a050b5a00444f789d1121e006c024869501b226ac0ca86df114e22b44528b0710a22c3441d8bad0f4222844df82c90902135468f82c5058e050c00689e1181214c4277831b0a8a26540b18898801b1d9c26885ef0d8604ac109800d1d821c9406081248287189c43385c902860ffa0cac5130eba27820b9c1cf09aa16b436f8d1f114e0b041618b0710a22efc2e6809107fd05ae3de831b086503765df8132812313542a28b028017012400880af0eba05ac00589c31392271c4d689c10b5a0afc566400b8eba006c34a80dd09aa002c37088a7115a22943ff883b152a02444fe89b5119e2fec1aa82bf190a183c1a44091952a2c3426a801b17f607542d686711d3e0242005c11b023a1b7c4538b0d001626d44c58355171d002e00d86df114a2a546f488a710a229d426a817707261b7c4528a95114e006c52c8665044616ac642800b136d037600d88f313ce27944d885ad07261b8406e88a70cde19c458687ff190a2e946f181c9085105ae024875d015e1a5400888a90da603540ac83a50dbe229c45688af160e214441d87c5000605ac4e189c9138e27044cc898309aa05dc1f986e909e6216431980cf819e1e720b5c3a50dbe229454a801b1bd205ac1c986df114a2a5400d8de9115e1f1400188ad10762b8452c8aef02e619c42b78407109220d40c589a113ae262c1f784c11785062e26a86df114a2a5400d8de9114e21440bb800a82e7268c4c680a313b201146de400b80361b7c45282c5152a2bbc52c88b10f1a229c58385ad0ce215bc5588407082a0b1c00586a107da0ec4015893d048a04ca0b5c3a50dbe229454a88ad10760b2400d89e713a6267406e898717b21994337867108de15c420485110bd62f2c1828f4a81ab17c40cb40af8ece116c023c465008d024658384d5003626d44db8b61132e26bc5d680d710320fcc2898f170f62212401580af10b20352032c6f90c9a19dc2dc861f0ece01941298f5880930124052809082930524178416588ca1422052c0a502ca1a343d44165814a148457d40a58b72104c6c080a48293077444f41278b7217dc0f983090f210246024801101220d941ab8341063a049c1988b1104620daa093c011009202440c483650e7e0d04030812706d636d45b741279c120314020ce0d0081024604889ef024e27445028a13141a322c370805907c622b425c889318c23b5c2fb89aa824f284c50689d10836199433480c5135628145098a0d0b5a18a4487801b19161b843d283ed07ea22b44528893038e049c59140c588260312093c4bf0bfe2122062c7e5014b1ea451440919196006c6da818a810718ec31e8517018a0c343678b94809301240c483650726012418e801106660dec19b83650106024419882bf06aa0524093833106aa0afc1b780a506d505261aa82bf0df2116c232846d025e378c40b880b11422e341b581c50659049e09381c50239049e19884d5038a028619680d110ad02462508082810f12f423c86a6809301240088c09140a27bc50989e11af2229c4288b070a26243c041809102ee135478b802b094226fc4318711019616dc5664049810601244e080111386272c6bc88a5152a22b444988a710a22c1c28988eb0036271c1f980a11a6a0e6c093872b012205dc26a857300560e8c043846a824f0e6c00d89cb0022270c6bc88a5152a34d41c683f3114e2144583851311d619ac39483a3012205dc26a812708d61c446aa89ad1c122662043c0870d3e090467f40a18022270c4e583f31af2229454a88a70ffe2144583851311d6006c52c8aef0e5e19b4048817709aa15d4131802b0746147c09980870e2235545cc8cff01f61b3411e834680930e4c02440918df205ca024c04900360282024c1650036020c37c801102d601244eb8d79114e22943ff8a95012237a4232845b08da04bc6f1849f136902460b281510022020c0b5804913ae35e4458878d114a2a5428988fb0cda19ac00d814907de1a8411b8091038a262a024c01b0df21b844528a95009237a40b9c0e3089e1ce46b240498cda)) (q (ReplayFast.packedGroup 6 0x1d740058f730dbe229c000803f000e280a01fcb07000e00044c989df02de26a2005c0010eba002c501803781162582005c0370116002c4c680811309002e04586df1836229c457837106e62c1c4288acf0f8a01dc31a81170006002c09940378002006c485800d141500b6000875d023a1a544de89b5136226044d783f30dbe229c4568b0710a220ec74c80191ee616e433b899701b2012c42c8409092a21246318d81179620c40d1840b07aa041200cc001136a26f40458b611731002e36f88a7161a2144068802d099a13cc272800a802f0ad42f88b7a801702c421a82c105860ffa000c01901aa00640058017062e015c3b580e70002005c00c801b00160de418b8057063a1b1419982c90d8e0e94595833708261dac09480370b2a142200cc00100360064196805700162f9c68b89208033000400d80190666005c01f40198002006c198805706d60c74363801f170a0cdc0528060802f002c033800100360cc4005805706d61b1c00b875d0666248419b8be70321000600080d5000204ec00c833309aa01ac092800b0ed6011c0c4873f00ae0ebc1ab8061063a0da42da8317038600dc2e58bc5034e21bc196887b074a0b2a035c06b00010066000801900d7002c033c06700d6059c218406b80160de4044810f073a1ea40aa4067801602240878e290d02042a000c00b0002198c0338331063a0ebc0058563057e015c1b581cf0cc6018427f80c11a9d019e0008019002f002c42d85630ed6005c4338717034a2dcc2d487a90d660a6a00bc563001613fc73b80c90ed61c9417d837d00ce307439083c503060792000c001003201ac00b813480d7000400c831d06660cc41d780b300320d0402b836b06ae15dc437887b0ba6110c03584d5023d01ae02b836b0aee3a7c4374001801601ac000831d075e02bc199833106ae135402b836b001604e40e782bf1d3e21bc4038a630c1a0cdc019832c801b16b436f88a7160e2c3463a800d1909000600080ae8163145c5584027839e16b45838b0d004e17345ed82e107e20d7c3bb80b08003000400581a700ae0c84202803304dd000602b80011342268c4ce897f0b5a135428b8bb31561000600089fd13ce26dc4c68517039e0afc36f8a490c19000600089871302262c15f80fc8003002c1d680cf11f626d44f282bf01a2145c26a8b950dbe15142a088a7115e21445868cb10f8a13cc65482e1099610343e980b5000203d40cd8444819f1a543ae811d0dbe229c4568b0710a22c3441d8027002204fc4d889af09aa2eb41f980451b8a033c279413f8dbe229c5838027115a2b8458685ad00160eb40e781730b9a274c5d383f1027d03f626a81cf0b5a03f40b9408980160c5c2da83790ed2015c01183cb0566022209fc207008a201411a413580ae0dba092c0190776002a071c2b50be2178c06e40b3836a062202bc0b300160ad42f8805701bb0c7c08d805116f102ce059800b0ed60cac1bc8df5096610c436a81488167002c0358019016600fc19940b380320ebc1ab8061063a06d40c483310682002c2f1811b066e0cb45ad833b10de111c071887b0886174a00cc1b500310246714809280ef27f44ec80771201013624485c8803302cc50980190016281404889ef0a2e144c4ca89e11bda26fc5f38863009a01ac4d58a0d0c52138a048c0b3140a284c005876b075a321c04889ab01aa26fc4318577039e0bd443c4091801602cc2b18663003204944ca851909fe278406e8090816f27a428989da8167002c3b5803f016602dc0d3832117ce04044908b391c52363442084688253002c3b587450b6a0c5c01b84311f12069474a40b7803200fc05983a5003638d428b80b681670064059812919660472094c5e3001502ce005831f0ed61ea41ce82cf1b320b9c13e80b30dae141c63e41258ac6002c3b581a7026a086c17d40dd81ba1b542b1800b086206b472840fd8f5621bc40384eb0b99039e0d3803681bb158c005876b1ec6058438d409593d20aec289821113b5006604a801881b326044cb83e9135d0256035800a803300645028a13141a18a42d6803f13de006c04a89bf0dbe229c0958b0709aa04fc2328a2918110256502800b0ed60de409d8745062e0b2426a80c116561de44f083e30826178c5148439006d006600c8095136a27fc4fe800b0ed6006c36f88a5152a35641c687c3063e2e7413e80b30dae1b5420b8c7c812b00644fe89ff007e279400587450182006c36f88a7114a214454a8125179a10c42b88a2901b1006601f801901ba039c36f88a5152a22b441d88a710fa2c344288b07003603f426a844708b611940948cb3145223fc4db898d012a276207ec6df114a2a54453887d0016050c4db815913b20afc07e415987e63c5c10f80c10a09050e00d86671ab2296c1a28d1e81cf1b7c4528a95114e21f400d89e71dde039c3c385d31ab22f3424b852302fa0e642fc40dd8dbe229c428800b02761d142da80c1038606fc4f384d5024a3c5c21889d9186637d47c48ded1d29006601f8a070b5a27a4481801b0e0a00644dc80dd09aa11946598a29131e276c06886df114e2c1c4288b0d175a2efc67b814315a50066005813b0e8a16d418b84d50182070c00c87ab10de213c2e581250c4e10c20a1c1530aa104ee005844708b61df2095ce9f114903764dc80dd140d04a65e685d30ae2) (ReplayFast.packedGroup 6 0x2c3402582e5029604546e7404b80020304066855b1325010e3b985ef006613446a58ac0804300043b989a90c4e18c423b8473141619dc01089df1242012c6e7402780022844583801b09be182c10381bb0b5a20142e6823507c6010c02b89df0876011404f80270f55015e2f784d10881012653481030d0500d600d8519008a00d201bc001137e26d44de800b09be00dc31c8a210dc2229c45688a5160e2b3c4498a950e16012402d8e23000226f431c870b0036000469a89bd06c60eb40fe81530c72239c02b86230b561a9c1eb81b3135d016e00088e7012e26f2024c9bf006e000400584df137a239c4da899700b6288431c86e1114e2b3c3858153115a224c583869500ae16ac03289af061601ac02f8da30cd60122035ca2102a61b84456883b112618e43a6862308ea021c48c807303fe1994620842480cb00044de88e7005a016e04b86e080931b844568ae11126229c583824705321744353820b083e20aa01bc0010dc2229c5678037137a3a9400089bd137e26d401b89ad0dc2229c567881b114a239c00584df0c5e190c024805b08be39ba02dc001137a0e4c46c405389a217bc1434049952a26b44df801b1bd2381c078801504ca0e4c2f640379372038c4df8001132e1b84456883b15c2229c5678b07137226d447389bd0016137c01b85270e1614fc0a98033135e2484024805700ca2604029805b0ba231c41f8824308bd01963b98321034e16141ef80990029016e0a982470b8a188c670405782a6172c62d824708bd012600089af02a61b844568ae1075a239c4de801b0a8e2f9c4c08053008a254401a40338bde00cc726804f0d060f9461e82ad002900de00089b90ee6265c4de8627011616e433b8021124226bc7038be701e2041c4c08053002a102402281131c8900d645787c5114a2a540b181bb0fa61ecc6ff80aa80431344541400b8002008418e833900160d0431c8333006a06bc2a18709117a1f0419880370d8a25542e5812d072d00de000802106720c74198800b068218e41998035035e150c38488b709aa04341d78e9e806b00040108189063a0ce400583410c720ccc1988369006a207c44788c9006e0d941ba8a2d0a5622f40e481d10f82214c4058049007e1b1436485c9025a0b7a01fcd01129200fa024c52d00921534069807709ea0b0c1f68436809306640b1806307ea032c27a40378002008418e83310666002c1a080370671011e1b881d1180900fe20a815115ce246201bc639072e03040688505065900d60008021033a0ce2010c021000227b40ba89b0804300844da8031800200960ba8a0280430094005802100aa00c400081af09aa28444e786e1114e2c1c5868be3007e02a2010c00b004a00dc0108031800200d43708513114e2b3c0188ccb1442270479f802c8063272c05b8da70059008600080371432000400d800b004a28444e786e1008e282c4538b07161a2f8c456883b10a2242c02480a513be144c02d8b990042019401840498002002c01286e1114e273c5088b0d10a2242c00d80831326029408d89df0a26015a023c8a5152a2faa01bc001137a002c4dc8639004a1b844538acf1d4900960058025006e000450181af0a861bcc64780010a4e280a01bc0250de606bc26a80550036002c01b8543144238cc03d88b6806f00040238a0a804b00040248025006e280c4eb8a050a2608045ac4037804a012437088a7000e000400d800b0dc2229c63a8b0d10a22c1c12a89df1e86026c2898036804b0124012841b00d6145c6b1406b8002038450140258092002c0128517005a01e42a18a211206025403589a480f3000400d8a191326084403e40258092002c000802d0dbe229c56780a5191e1eb40128a0a8093000400589bd136a26fc4dc8639009226bc2898b5907e62db4453854b0a9a2c1c567870b01f607f40754049800226d44de800b137228842a1802c806b1b7c4538851161a2b3c5a68049160e004401a40498d9a012201ac6df114e006c63a803480931b2c2d885af00f20122044c773034e161419140818a960efa03bc3730a9a034c6d2406786e207442954047800206bc37088a7004a00fe28b8aa3132500d636f88a7159e2d345838df10b3604cc2668ab105860ffc0508a92801b006c01f86de801700341998331063a002c68b800106720da408d810106d624841de8be70a8607841b2400d80162a8c000800d136227bc19a89ec801b0004005800d006a019c2898d17008e277c4eb88ef133601ae00d81cf0dc2229c5838acf161a31d45a682511a8a330c09983ff0f8d019e01a800d0036002c68b80470dbe229c003805780022c344288b071406277c7a18c75006d011e33b85f103d900de00089a91c7a28cc66c8a631a1a10ec5c984790496104201ac00b006a00044de88e70036002c08486950dbe229c16b801988ca32ca006c0010016006400685131a2e277c4eb828d011616b446e811b1335003600c8037001900fe16b88a6801b000450580011406242c00d800c803f0c9400f40198016006401ac5131a2e26ba00cc6df114e2c1c5678018803f00d40f7400b80160ccc196803f000206dc19b8331063a0ce47b9836b003e0afc1b080fe807f0004005832d06660184198833901a20e5a00cc001137a022c00c87ad135e00b62328a28801700043ae811d005a002c07089ec8017))) (q (q (ReplayFast.packedGroup 6 0x228459d8bef05ba203440380610c8614fc0a68a451026238c63186b508be173421d8de30a0e0f8c2f3831109fa06ac00e409581e21a0c703801503f60f743ae85f1023608fc0288105043a142c7748110807f004418e8331005e329c1d78061007e00a61b28215005100fe008802f194e0d5c3ad831d0662004e02f801306520daa017c011031200bc04a8011063a0cc41b2805f06ea0d0431c852b039228b445b8a9511861e3445f8893007e019c3fa8d0107262f746ac822c812b00bc008805f06ea0d940c48331063a0da434a82bf000e0e4c40f88c90e5e358439682ff12921a8c13681cf03a20b6a01dce0700220cc418e805f01c60dac0e788ab101a291430283570b7203c47148107002a105c46d82ad0e720c540fb8104805f0eb4008818906620c7402f83690016137c017806106ae019c16a888f119200ec1a0873f179a356434f89190ae2125c0be826b0a9e28a41d18337100218b41528163039e0dcc295403b802201840088331063a017c1b0852b039e038c1b5402f80220624017809b06dd00be017801106620c7402f83610a56073c7b9836a805f002c0088331063a017c1b48639068202547b9836b039e001c017803b0fd223242a4872f0e5a2bbc01085751a16105204cc5750e5d02563b9845508ca10042d1846d09a6142a046c7c11272172c2e481bb03920f9c26e809f0f5d0006000847a810f000412740838002082203ec001023101ee000816880f3000479f407780020c0a03ac0011e8501ce0008a5680db00046f9406b80023902032c0011215018e0008a0a80bf000419c405d8002273a02ac0011325012e00089ec807b0004508403780022862019c00113bd00c60008388804f00045014025800226a2010c6450419004e2f8867f001e05e415a86d30d8228c403a401180020044010802500a9004601080550dc2229c00380270dc2229c5838b0d00221a540108055003600c4019810d0002229c3ff8b0d160e06bc7138a0b0b962efc0e181c902561b3c26d84dd0b02381c55c833d0a12277c03681bb0002105c2c081af0bce0d7c5d3834f0696264c112838d011a004c07c8d830bb22fc2019c001021a323a018c00100aa26a42bb8a0b0de600ca013c027004205d402a4027800200845088215000200845088ca71c4e01540058e3d085600044d486e1115a2b8445288a71422329c50586330c62242c1338cdf06be009a010c001006e0194018801b004200f437088a7160e21f44528a9500b6002c025841b08aa1004232815a80b70004501869514162f4454d85d3179a3564138849b02fe05f43bd404b800200f401689de807b00dc37088a7000e0004010803d0dc222bc3e288a5152a22b441d88a7161a2c1c21e80370036280c4ef804b00b2016c4e78be31a0237a420384150f7600042dc890b03e6046c07889931f0214642f580f7081234fc0b1405b8002008401e86e113be016404d804a80b3000450188a5152a229c43e8b070d2a006c5058bd10cce174c5e680590a4610740a1403d8016137c01b80210836017401e804b0bee016c2fb801b13fa28a42098f8f062615c47248d5b188d0176000804b0bee008400d86e1114a2a540918a0b00b716e45a7404b80421a543e18036807b1b844538acf1a82161c4568893160e10f46658639144223d42a3820702c606ec402884b105a12fc1fb89190d4e073c0e94021800200840188a18804300840008a11006305d401b4021804200c401e8e231ee6022c746870a809311542d0815708da0a1436984011dda306427d403d804207f4018803d006e00044e7890b0036390415f835511962fec5ec8aef028a3a6c4a483b304da1a8c40082a100ba017c6c4886102e100ce000804a806300dc0198175006100ce005803d08aa0b443b9803308ca1424285859f10ca168c20b84cf034a100c51d84fc807b008401e805b0002280c66689ff001601247b989d70116306c28c811b1315016e010803d01c627fa01ec021007a284c00080371ee628344878a190036002c26f86e105aa229a01ec6e1007a080401b403d804200dc005806b00ee1b8400089cf1422229c45288af152a1f14000801b1bd22c3458385f11c0e012403989df0ae215cc01e850b132603cc28c8a4100b601e420a806306aa0d0a03cc2651db1016e5868b0706ce016a03bc0011422038c010406b804200dc00580310002273c50885f10dc222b445288af10762a543e2806b0092277c03985710a1200f42858409132603cc28c8a41008611dc239842280e71b844528a950be2006c5a4872f0cca0e342f48223047e03c40bd8e10809317c4268828f06260124062406b800218cc7b98a0a806300040718a10804300dc018803700420004032c1751431008601b81750041016e11c81d1098a2b045c980c102ba173a010c001004200dc50889a91c7a10ac37080730d9a389c2d685b10b5e229c21f832f00ca000437088a5152a229c3ff89a906ba016a032c00107e206dc4ef405b8002053c485820702661fec21380ad07fa0d4452c82730459008601b81750002008401b804b84ce273a021c001003637a4485860b026615bc1ca80d6804300dc00586e1114e001c00086e1114e2c1c58680111c7a00044d48a110dc222b457088a7114a0eb431380210086277c490804b004e09146388dce8097000445787c5114e) (ReplayFast.packedGroup 6 0x174035875d00661b8445388ad114a22c458387ff15c22a543c68bfb17b21994006804b00ea144c00783ef005213540c582630056018c2f6851f0b7209dc136827304460ec41a8802504061b340218b98801f000c005805d006e01ac3ae8033001a012c289801b0dc2229454a8bd917f622bc3e288ad15c2001c332803300320154028800f004a17c418c85e91c122c6476f83c9031a3842007c0451d1236f4387400d800e000c005805d003600dc3ae86e1114a2a545ec8571001e142420b829300f60004469400b8006008c025875d001600cc03a851309aa00ac6bc88a710a201dc1f788ad10762c1c4ac80750066009c34a806500aa01440638017004a2164424884b0b6e01340b1824914c5002e02580331af2229c2898075000e1dcc42883170106072c29f845900fa13dc6f388708013002c034400380060024017808b0dc2149c453853f160e2b3c3858c2118160e3c4e34003801200bc001807080130024001803b154a0026017808b0006006c00480670dc2149c0a988a7115a22945838acf11262a547c1800d00da308401a8eaf0cce2f3426f8073003a1a7428e8622801b00bc04580090a4e1b840068053001200bc00680030dc2229400380bd152a1194164831712b20044046c30b090601e67a58047800e0c5c1648311157a14441cf88da8023001c704838d183e01e2006c02f0012000c37088a7160e022c293853f00ce0d4c0088046801300bc0018009001a01c60c3803581162c1c567870b18420d6c4e089c70dd2270a006c02f001e0004003802f0116149c29f84ff059201ba004c007005e0eb400180710dc2229c583808b1f06002409e869504de0e94046803500190236017813d0a7e020e00384650ee60b2418b810f0b4a0684341807901260f3422884b680f303bc0f14071856a17c400180dc809f001c46984fb052615840d44047800e1e0402340099d1a001c017808b0006045c385853f06a62d7c00486e1114e2c1c023c00705920c5c25282e303860304023860513ae268405d898a808f001c16489d9131a02ec4d14009800e186c3b98008805f04340018071005e00c437088a7159e3ac429f8543009e001c5af84ff010613ea017c071194e00c4046802f13a2023c4f7402f806201c400186e1114e2b3c046804711621e344528a9510a21a54301801b00f238845718db911d627044e1802f0a260b5a03cc0290a8601e43838e8f07262f641d884a304da028a046c00300f7001c33b85b91c0e3ca4078889b020e105c1498ddd01da079a038c00700e2000c00ac09b06160b2400385b9062e120c0748abd0126041434589288023001c79480111c0e0cac5af84fb00a237346e4801503e21f42038c00700e2193c6f3889b0b720c5c3b981a5079a2edc1cf86b10ee101c60038071004619dc16483170ee6043c044887f0d7e391403d82f117160ee455e407b8372077c31082a3095e005201ac00b114e2b3c00185430a92151c4e989ef13ca00d44ce40718cee350a01acdb90069015e00387bd12ea07e44be80db1c5501260038319024d00c60038401093d001600382c9063217dc12b8b3d1c62049c17981dd00f600140184003867a001c3ae8d17014a015c1d286df114e22bc56787c5000600b40248543022d015e052800f0002001c16487b70db1014e2a1804f91e601264f7809713d100fe26885ef0b7219dc13a8b5500a63bec0c2401f800e023416484d10bde007c038804f00ae334c1f28049000200fc56084f91d8232e436c85db0d7900fe00382c909a217bc01f85bd03f22ddc0c0818f0b4210bc61a404989a217bc22a8049007e119c5bb408d800e07cc18c809c80e3001c26885ef051e0b242dc88e3096a07e401f80df017e2b0444d8ec104e9007e00382c90bde007c072831b0906228a033c6e115a234da006c00d130d011e2938c0b00f100fe0b68006805f145c00d84d50a86367416280c7028d008e3b980071e5203c40118e29073a15fc44e86e3183a15840ed8ba28047001c08783171e52008c1e68071035a307414587a8801f115427f800f09f5004600381dd03b22b04130400f88ca03c40b280b908da0a142008c1908a20f0a005c2d3000f0044003834100be003c1ba836506620c7451688bd101600bc36286c905be0304007801106ca001c1a0833100be0c7451688bd0f8218e410b800a805f003c0088365000e0d04198805f063a28b445e8d2f06d618e40178189035e0da4098833d074e1bf40238397066e0cb41d780cd011900be393800700220d0402f800f06ea0d94198800b063a00bc70386391a5e28b429580670d8a1b1c36480f11a920dac45e88c303920054060811b0f82202c3c68265065a17241768c5106860f8c1f584fd082a14fc22a857307f2326a007c01100be0cc401f86f306ae001c1a0831d1bca0dac00786d30b1a00ea01fc02f000e004419889591c0e03c4714801502f607ec18e834100be0484729836b117a026c18f82a91b5a1f0475d835680771d7c2c08e070a12346400a8a5d1d5900a61cd8098803b190434f82430e15004e33f81d71ecd001e0088331063a00fc3628007194e01840148ca706ae1d6c0094007807e1b243628011063a0cc41b4805f0016137c0c48e070eba03c419b8683002a07ec1ee873900760d941ba80070726207c6b083b30522064c04a836b039e)) (q (ReplayFast.packedGroup 5 0x142457b8043000e105c45e83e30da600d43e084fb0c0a2b040e180f11c1e07e411781c080170cf40004005835e00060048013007a000400a8003001a00140c4873f063a0ebc008836507262bdc1ad8ab3117e22dc0438a550d922204409822b044e112c0258038800b0034009803d00020054004800303121cfc18e83af000a0ccc005836507262bdc1ad8ab3117a22fc45b8a550d921f044498a951026110c1a58b5b1dae2e04097833706d615c411086d31e6d002e00680030026000401e8009002a00fc01483ad06660ebc18e81890e7e002c2298047020200b419b838716b602044aa886f148a2c1c2a6887b117e223c309801d1b72399411481fd0c31001601e80150012000c000800d063a062439f801106ca2bdc45f88931dae0dac01580050082003a00ac00d00060d5a009c00d011600f2008c02900350036086803d0012000c0c4831d001a0dac0088001014a0052008c36507261e9a006c10d009200bc015818d1f02026c00740098002000c1a04001807a000c0008011001a00243ae83870666150c0098709117a214c6d880170065002601e8003001a0d94000806100123dcc1b58023066e0e1c00b8003007a00fc18e80010c860ccc00885430d2a0cb401980451b62030c42a80211076226200bc025002d0046001803d007e00040168387066e0064019832d035e00341b2831d06661a54018835700c20ebc008836b008a1ba40408877148a1f1441e88bf1a56216440d879c8003004c0004007809e00ec36c856117050006001831d001a007c013836500f601841d7804307c6140427d800700021152025c03d06b60e4409b834a808700f46738c0a807f000c1b4403d8006017a01dc00709fd0036014800c800f01bc0034037814e001a01ac293000d00ce1d28006805f2c64003402b9c12001a014c317000d009e1648006804b0c6c00340238c4e00fc0454017800e0b2400b401d800e002c2bf82c9005a023200dce070015005e65582891c1a309c0808ad700ad00461668006801b001c16480890046038c0058681083215fc5e580788017001c16480908007000c19e8007059205040eb81311c121b4c18387350eb60c2c28480f100fd000e00d8003006e002c01e800d00662fb44528a951a6a22b45708011087a00a404287e7002e01745fd8bd90cca15c40078cb3004a015414e85de802f000c01b800b007a00340198bed0022016400ac015000d0046001800b007a00dc5f688a5152a229c43e8b07003600c402d400f800e0c640f98b1902360f74028825902090036001800b007a1b844528a95006e006c09180a500c5002e34a8003006e019400d80270016) (q (ReplayFast.packedGroup 1 0x24001803d000a00540008333063a150c08b88bd0f822d6c00583368003000c0088365001600240068015000a004c01e800300020ebc18e8581006e) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475092 : (runProg 6 (evenMask 217) (s2475092,get4 s2475092 0) p2475092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h61 h64 h91 h105 h107 h108 h112 h114 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475092 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z972 u28 28),(R Z4150 u114 114),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1741,(R Z2699 u114 114)⟩,⟨⟨(R u7 Z296 7),Z3806,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),(R u70 Z1941 70),(R u115 Z2838 115)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3930,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u91 Z1353 91),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u121 Z3148 121)⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,(R u112 (R u107 Z2414 107) 112),Z3324⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,Z1002,Z1817,Z2749⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3840,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1186,(R u7 Z1977 7),(R Z2882 u52 52)⟩,⟨⟨Z561,Z3948,Z561,Z561⟩,(R u91 Z1407 91),Z2283,Z3208⟩,⟨⟨(R u112 Z775 112),(R Z4041 u114 114),(R u112 Z775 112),(R u112 Z775 112)⟩,(R u91 Z1567 91),(R u112 (R Z2483 u108 108) 112),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R Z1851 u108 108),Z2768⟩,⟨⟨Z421,Z3878,Z421,Z421⟩,(R u57 Z1225 57),(R Z2035 u48 48),Z2910⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3974,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R u29 Z1430 29),Z2334,Z3252⟩,⟨⟨Z840,Z4090,Z840,Z840⟩,Z1621,Z2547,Z3434⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3746,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R Z1902 u69 69),(R Z2804 u114 114)⟩,⟨⟨Z459,Z3904,Z459,Z459⟩,(R (R Z1293 u28 28) u58 58),Z2119,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3994,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u29 Z1488 29),(R u112 Z2366 112),Z3301⟩,⟨⟨(R Z895 u114 114),Z4112,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1687 u105 105),(R u115 Z2639 115),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z976 u28 28) u52 52),Z4159,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1746,Z2706⟩,⟨⟨(R u71 Z302 71),Z3824,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R u115 Z2843 115)⟩,⟨⟨Z527,Z3934,Z527,Z527⟩,(R u91 Z1362 91),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4023,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1531 u93 93),(R u107 Z2419 107),Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3620,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u29 Z1019 29),(R Z1824 u52 52),Z2754⟩,⟨⟨Z368,Z3860,Z368,Z368⟩,Z1194,(R u71 Z1993 71),Z2888⟩,⟨⟨(R Z577 u108 108),Z3956,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u91 Z1411 91),Z2294,Z3231⟩,⟨⟨Z786,Z4046,Z786,Z786⟩,(R u91 Z1579 91),(R u112 (R Z2487 u108 108) 112),Z3386⟩⟩,⟨⟨⟨Z163,Z3689,Z163,Z163⟩,(R u6 Z1076 6),Z1866,Z2777⟩,⟨⟨Z428,Z3882,Z428,Z428⟩,(R u121 (R u91 Z1246 91) 121),(R u112 Z2045 112),(R u57 Z2922 57)⟩,⟨⟨(R u6 Z644 6),Z3978,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u29 Z1450 29) u61 61),Z2339,(R Z3259 u123 123)⟩,⟨⟨Z854,Z4097,Z854,Z854⟩,Z1634,(R (R Z2562 u52 52) u58 58),Z3443⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3757,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),(R u6 Z1909 6),Z2809⟩,⟨⟨Z468,Z3908,Z468,Z468⟩,Z1301,Z2126,Z3096⟩,⟨⟨(R u70 Z679 70),(R Z4002 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,(R u112 Z2371 112),Z3305⟩,⟨⟨(R (R Z924 u27 27) u51 51),Z4119,(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,Z1698,(R (R u115 Z2645 115) u123 123),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z4163,Z986,Z986⟩,(R u115 Z1778 115),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3828,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z1958,(R u115 Z2850 115)⟩,⟨⟨Z542,Z3938,Z542,Z542⟩,(R (R u91 Z1372 91) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3187⟩,⟨⟨(R u71 Z732 71),Z4029,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u29 Z1537 29),(R u112 Z2463 112),Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,Z1829,Z2759⟩,⟨⟨(R u1 Z377 1),Z3864,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1202,(R u71 Z2002 71),Z2898⟩,⟨⟨(R u29 Z586 29),Z3962,(R u29 Z586 29),(R u29 Z586 29)⟩,Z1415,(R Z2301 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4052,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1609 u28 28) u64 64),(R u57 Z2497 57),Z3412⟩⟩,⟨⟨⟨Z189,Z3708,Z189,Z189⟩,(R u70 Z1089 70),Z1880,Z2783⟩,⟨⟨Z437,Z3895,Z437,Z437⟩,(R u121 (R u91 Z1258 91) 121),(R u112 Z2054 112),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u6 Z651 6),Z3982,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u29 Z1454 29) u61 61),(R Z2353 u48 48),Z3292⟩,⟨⟨Z863,Z4101,Z863,Z863⟩,Z1638,(R (R Z2567 u52 52) u58 58),Z3469⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3776,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R u6 Z1920 6),Z2821⟩,⟨⟨Z473,Z3916,Z473,Z473⟩,(R Z1317 u122 122),(R Z2140 u58 58),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4008,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1499,Z2382,(R u112 Z3309 112)⟩,⟨⟨(R u115 Z931 115),(R Z4133 u114 114),(R u115 Z931 115),(R u115 Z931 115)⟩,Z1705,(R u115 Z2680 115),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4167,Z998,Z998⟩,(R u115 (R u107 Z1789 107) 115),Z2732⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3833,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1176,(R u7 Z1968 7),Z2863⟩,⟨⟨(R Z552 u28 28),Z3944,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u91 Z1403 91),Z2243,Z3198⟩,⟨⟨(R Z761 u48 48),Z4035,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u29 Z1549 29),(R u112 Z2470 112),Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,(R Z1847 u108 108),Z2764⟩,⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1212,Z2011,Z2906⟩,⟨⟨(R u29 Z599 29),Z3970,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1419,(R Z2325 u105 105),Z3241⟩,⟨⟨(R u65 Z824 65),Z4059,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1615,(R u121 (R u115 Z2525 115) 121),Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3715,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z1892,Z2794⟩,⟨⟨Z446,Z3900,Z446,Z446⟩,Z1277,(R u57 Z2074 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3990,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u29 Z1484 29),(R u112 Z2359 112),Z3297⟩,⟨⟨Z873,Z4108,Z873,Z873⟩,(R u65 Z1670 65),(R u115 Z2630 115),Z3489⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3783,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),(R u6 Z1925 6),Z2834⟩,⟨⟨(R u91 Z503 91),Z3922,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1321 u122 122),Z2161,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z703 7),Z4012,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1520,(R u112 (R u107 Z2409 107) 112),Z3318⟩,⟨⟨(R u115 (R u91 Z939 91) 115),Z4138,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,Z1716,Z2690,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z4151 u114 114),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R Z1742 u114 114),Z2700⟩,⟨⟨(R u7 Z297 7),Z3816,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R u115 Z2839 115)⟩,⟨⟨(R u107 Z513 107),Z3931,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u91 Z1354 91),(R (R Z2168 u105 105) u122 122),(R Z3155 u93 93)⟩,⟨⟨(R u71 Z720 71),Z4019,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1528 u93 93),(R u112 (R u107 Z2415 107) 112),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3617,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1003,(R Z1820 u52 52),Z2750⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1187,(R u7 Z1978 7),(R Z2883 u64 64)⟩,⟨⟨Z574,Z3953,Z574,Z574⟩,(R u91 Z1408 91),Z2287,(R Z3209 u122 122)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1569,(R u112 (R Z2484 u108 108) 112),Z3382⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,(R u6 Z1071 6),Z1852,Z2770⟩,⟨⟨Z422,Z3879,Z422,Z422⟩,(R u57 Z1226 57),(R u112 Z2039 112),Z2911⟩,⟨⟨Z633,Z3975,Z633,Z633⟩,(R u29 Z1431 29),Z2335,Z3253⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1622,Z2548,Z3436⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3749,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R Z1903 u69 69),(R Z2805 u114 114)⟩,⟨⟨Z460,Z3905,Z460,Z460⟩,(R Z1294 u58 58),Z2121,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3997,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u29 Z1490 29),(R u112 Z2367 112),(R u112 Z3302 112)⟩,⟨⟨(R Z896 u114 114),Z4114,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1693,(R (R u115 Z2641 115) u123 123),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3566,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z977 u28 28) u52 52),Z4160,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1772 u43 43) u51 51),Z2707⟩,⟨⟨(R u71 Z303 71),Z3825,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R u115 Z2844 115)⟩,⟨⟨Z534,Z3935,Z534,Z534⟩,(R u91 Z1365 91),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4025 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1532 u93 93),(R u107 Z2420 107),Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u29 Z1022 29),(R Z1825 u52 52),Z2755⟩,⟨⟨(R u1 Z370 1),Z3861,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1196,(R u71 Z1997 71),Z2889⟩,⟨⟨(R Z578 u108 108),Z3957,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1412,(R Z2297 u61 61),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z792,Z4047,Z792,Z792⟩,(R Z1584 u93 93),Z2488,Z3388⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,(R u6 Z1077 6),Z1869,Z2779⟩,⟨⟨Z431,Z3883,Z431,Z431⟩,(R u121 Z1251 121),(R u112 Z2048 112),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z647 6),Z3979,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u29 Z1451 29) u61 61),Z2346,(R Z3260 u123 123)⟩,⟨⟨Z856,Z4098,Z856,Z856⟩,Z1635,(R (R Z2563 u52 52) u58 58),Z3445⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3763,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),(R u6 Z1912 6),Z2814⟩,⟨⟨Z469,Z3913,Z469,Z469⟩,Z1307,Z2132,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z686,Z4005,Z686,Z686⟩,Z1494,Z2372,(R u112 Z3306 112)⟩,⟨⟨(R u91 Z926 91),Z4120,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1699,(R (R u115 Z2646 115) u123 123),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z4164,Z988,Z988⟩,(R u115 (R u107 Z1780 107) 115),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3829,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1170,(R u7 Z1962 7),Z2856⟩,⟨⟨(R Z548 u28 28),Z3940,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R u91 Z1373 91) u123 123),Z2237,Z3188⟩,⟨⟨Z739,Z4030,Z739,Z739⟩,(R u29 Z1538 29),(R u112 Z2464 112),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1832,Z2760⟩,⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1204,(R u71 Z2003 71),Z2901⟩,⟨⟨Z587,(R Z3965 u114 114),Z587,Z587⟩,Z1416,(R Z2302 u61 61),(R Z3237 u61 61)⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1610 u28 28) u64 64),(R u57 Z2505 57),Z3415⟩⟩,⟨⟨⟨Z190,Z3710,Z190,Z190⟩,(R u70 Z1091 70),Z1886,Z2787⟩,⟨⟨Z440,Z3896,Z440,Z440⟩,Z1269,Z2060,(R u121 Z2939 121)⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,(R u112 Z2356 112),(R u112 Z3293 112)⟩,⟨⟨Z866,Z4102,Z866,Z866⟩,Z1639,(R u115 Z2623 115),Z3470⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3778,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R u6 Z1921 6),(R Z2829 u51 51)⟩,⟨⟨Z474,Z3917,Z474,Z474⟩,(R Z1318 u122 122),(R Z2141 u58 58),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1500,Z2396,(R u112 Z3310 112)⟩,⟨⟨(R u115 (R u91 Z933 91) 115),Z4135,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,Z1707,(R u115 Z2681 115),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1799,Z2735⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3835,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1178,(R u7 Z1973 7),Z2869⟩,⟨⟨(R Z553 u28 28),Z3945,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u91 Z1404 91),Z2276,(R Z3205 u122 122)⟩,⟨⟨(R Z763 u48 48),Z4036,(R Z763 u48 48),(R Z763 u48 48)⟩,(R u29 Z1550 29),(R u112 Z2471 112),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3656,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1060 6),Z1848,Z2765⟩,⟨⟨(R u65 Z402 65),Z3875,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1213,Z2014,Z2907⟩,⟨⟨(R Z602 u5 5),Z3971,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,(R Z2327 u105 105),Z3246⟩,⟨⟨(R u65 Z826 65),Z4060,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1616,(R u121 (R u115 Z2528 115) 121),Z3425⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3733,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),Z1895,(R Z2800 u114 114)⟩,⟨⟨Z450,Z3901,Z450,Z450⟩,Z1286,(R u57 Z2081 57),(R u57 Z3000 57)⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u29 Z1485 29),Z2361,(R u112 Z3298 112)⟩,⟨⟨Z876,Z4109,Z876,Z876⟩,(R u65 Z1673 65),(R u115 Z2632 115),Z3491⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3801,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1139 71),(R u70 Z1935 70),Z2835⟩,⟨⟨(R u107 Z504 107),(R Z3925 u114 114),(R u107 Z504 107),(R u107 Z504 107)⟩,(R u91 Z1349 91),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z704 7),Z4013,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,(R u112 Z2411 112),Z3319⟩,⟨⟨(R u115 (R u91 Z942 91) 115),Z4139,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,Z1721,Z2691,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z974 u52 52),(R Z4152 u114 114),(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1743 u114 114),Z2703⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2840⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3932,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u91 Z1356 91),(R (R Z2169 u108 108) u122 122),Z3158⟩,⟨⟨(R u71 Z721 71),Z4020,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1529 u93 93),(R u112 Z2416 112),Z3331⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3618,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1004,(R Z1822 u52 52),Z2752⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3858,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1189,Z1979,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z575 u108 108),Z3954,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u91 Z1409 91),Z2289,(R Z3210 u122 122)⟩,⟨⟨(R u112 Z781 112),Z4044,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1570,(R u112 Z2485 112),Z3384⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,(R u6 Z1073 6),Z1857,Z2771⟩,⟨⟨Z424,Z3880,Z424,Z424⟩,(R u57 (R u29 Z1234 29) 57),(R u112 Z2042 112),(R u57 Z2920 57)⟩,⟨⟨(R u6 Z638 6),Z3976,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u29 Z1439 29),Z2336,Z3257⟩,⟨⟨Z847,Z4093,Z847,Z847⟩,Z1625,Z2551,Z3437⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3754,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R Z1904 u69 69),Z2806⟩,⟨⟨Z463,Z3906,Z463,Z463⟩,(R (R Z1295 u28 28) u58 58),Z2122,(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u29 Z1491 29),(R u112 Z2368 112),Z3303⟩,⟨⟨(R Z897 u114 114),(R Z4116 u114 114),(R Z897 u114 114),(R Z897 u114 114)⟩,Z1695,(R (R u115 Z2642 115) u123 123),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z4161,Z978,Z978⟩,(R u115 Z1775 115),Z2712⟩,⟨⟨(R u71 Z308 71),Z3826,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u70 Z1951 70),(R u115 Z2845 115)⟩,⟨⟨Z538,Z3936,Z538,Z538⟩,(R (R u91 Z1370 91) u123 123),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R u107 Z2425 107),Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3635,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1027 u5 5),Z1826,Z2756⟩,⟨⟨(R u1 Z373 1),Z3862,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u71 Z1999 71),Z2892⟩,⟨⟨(R Z579 u108 108),Z3958,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1413,(R Z2299 u61 61),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4050,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,(R u57 Z2493 57),Z3390⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,Z1079,(R Z1874 u5 5),Z2781⟩,⟨⟨Z433,Z3884,Z433,Z433⟩,(R u121 Z1252 121),Z2049,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z648 6),Z3980,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u29 Z1452 29) u61 61),Z2348,(R Z3262 u123 123)⟩,⟨⟨Z858,Z4099,Z858,Z858⟩,Z1636,(R (R Z2565 u52 52) u58 58),Z3446⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3767,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u6 Z1914 6),Z2815⟩,⟨⟨Z471,Z3914,Z471,Z471⟩,Z1309,Z2135,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z688 7),Z4006,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1496,Z2374,(R u112 Z3307 112)⟩,⟨⟨(R u115 Z928 115),Z4121,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1701,(R u115 Z2678 115),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z4165,Z992,Z992⟩,(R u115 Z1784 115),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1172,(R u7 Z1965 7),Z2859⟩,⟨⟨(R Z550 u28 28),Z3942,(R Z550 u28 28),(R Z550 u28 28)⟩,(R (R u91 Z1374 91) u123 123),Z2238,Z3192⟩,⟨⟨Z745,Z4031,Z745,Z745⟩,Z1543,(R u112 Z2465 112),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1051 u69 69) u93 93),Z1837,Z2761⟩,⟨⟨Z391,Z3868,Z391,Z391⟩,Z1207,(R u71 Z2004 71),Z2902⟩,⟨⟨(R u29 Z590 29),(R Z3966 u114 114),(R u29 Z590 29),(R u29 Z590 29)⟩,Z1417,(R Z2323 u105 105),Z3239⟩,⟨⟨(R u1 Z811 1),(R Z4056 u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1612 u28 28) u64 64),(R u57 Z2506 57),Z3417⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3712,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),Z1889,Z2788⟩,⟨⟨Z442,Z3897,Z442,Z442⟩,Z1274,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨Z656,Z3984,Z656,Z656⟩,(R u29 Z1482 29),(R u112 Z2357 112),Z3294⟩,⟨⟨Z868,Z4104,Z868,Z868⟩,Z1640,(R u115 Z2626 115),Z3472⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3780,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R u6 Z1923 6),(R Z2832 u51 51)⟩,⟨⟨Z475,Z3918,Z475,Z475⟩,(R Z1319 u122 122),(R Z2142 u58 58),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2398,Z3312⟩,⟨⟨(R u91 Z935 91),Z4136,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1710,(R u115 Z2682 115),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1810,Z2747⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3837,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1181,(R u7 Z1974 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,(R u91 Z1405 91),Z2278,(R Z3206 u122 122)⟩,⟨⟨(R u112 Z769 112),Z4037,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u91 Z1565 91),(R u112 Z2476 112),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3658,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),(R Z1849 u108 108),Z2766⟩,⟨⟨(R u65 Z405 65),Z3876,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,Z2023,Z2908⟩,⟨⟨Z607,Z3972,Z607,Z607⟩,Z1421,(R Z2328 u105 105),Z3247⟩,⟨⟨(R u65 Z828 65),Z4061,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1618,(R u121 (R u115 Z2529 115) 121),Z3427⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3735,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),(R Z1900 u69 69),(R Z2801 u114 114)⟩,⟨⟨Z451,Z3902,Z451,Z451⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2083 57),Z3052⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u29 Z1486 29),Z2363,Z3299⟩,⟨⟨Z882,Z4110,Z882,Z882⟩,(R u65 Z1676 65),(R u115 Z2633 115),Z3495⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3803,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2836⟩,⟨⟨(R u91 Z506 91),(R Z3926 u114 114),(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1350 91),(R (R Z2165 u105 105) u108 108),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z706 7),Z4014,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,(R u112 Z2412 112),Z3320⟩,⟨⟨Z951,(R Z4148 u114 114),Z951,Z951⟩,Z1724,Z2692,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z975 u28 28) u52 52),Z4158,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1744 u114 114),Z2704⟩,⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2841⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3933,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u91 Z1360 91),(R u107 Z2214 107),Z3178⟩,⟨⟨(R u71 Z723 71),Z4021,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1530 u93 93),(R u112 Z2418 112),Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3619,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u29 Z1013 29),(R Z1823 u52 52),Z2753⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3859,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1193,(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z576 u108 108),Z3955,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u91 Z1410 91),Z2291,Z3211⟩,⟨⟨(R u112 Z784 112),Z4045,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u91 Z1578 91),(R u112 (R Z2486 u108 108) 112),Z3385⟩⟩,⟨⟨⟨Z162,Z3682,Z162,Z162⟩,(R u6 Z1074 6),Z1860,Z2776⟩,⟨⟨Z425,Z3881,Z425,Z425⟩,(R u57 (R u29 Z1235 29) 57),Z2043,(R u57 Z2921 57)⟩,⟨⟨(R u6 Z642 6),Z3977,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u29 Z1449 29),Z2337,(R Z3258 u123 123)⟩,⟨⟨Z849,(R Z4095 u114 114),Z849,Z849⟩,Z1627,Z2560,Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3756,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),Z1905,Z2808⟩,⟨⟨Z466,Z3907,Z466,Z466⟩,Z1296,Z2124,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z4001 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,(R u112 Z2369 112),(R u112 Z3304 112)⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,Z1696,(R (R u115 Z2644 115) u123 123),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z4162,Z984,Z984⟩,(R u107 Z1777 107),Z2713⟩,⟨⟨(R u71 Z310 71),Z3827,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,Z1952,(R u115 Z2849 115)⟩,⟨⟨Z540,Z3937,Z540,Z540⟩,(R (R u91 Z1371 91) u123 123),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z730 71),Z4028,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u29 Z1536 29),(R u107 Z2427 107),Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3641,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1031,Z1828,Z2758⟩,⟨⟨(R u1 Z376 1),Z3863,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1200,(R u71 Z2000 71),Z2894⟩,⟨⟨Z580,Z3961,Z580,Z580⟩,Z1414,(R Z2300 u61 61),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4051,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1601,(R u57 Z2496 57),Z3408⟩⟩,⟨⟨⟨Z188,Z3707,Z188,Z188⟩,(R u70 Z1086 70),(R Z1875 u5 5),Z2782⟩,⟨⟨Z434,Z3886,Z434,Z434⟩,(R u121 (R u91 Z1257 91) 121),(R u112 Z2051 112),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u29 Z1453 29) u61 61),(R Z2351 u48 48),(R Z3263 u123 123)⟩,⟨⟨Z860,Z4100,Z860,Z860⟩,Z1637,(R Z2566 u58 58),Z3456⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3775,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R u6 Z1918 6),Z2820⟩,⟨⟨Z472,Z3915,Z472,Z472⟩,Z1312,(R Z2138 u58 58),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4007,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1497,Z2380,Z3308⟩,⟨⟨(R u91 Z929 91),Z4122,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1704,(R u115 Z2679 115),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z4166,Z995,Z995⟩,(R u115 (R u107 Z1786 107) 115),(R Z2725 u61 61)⟩,⟨⟨Z315,Z3832,Z315,Z315⟩,Z1174,(R u7 Z1967 7),Z2862⟩,⟨⟨(R Z551 u28 28),Z3943,(R Z551 u28 28),(R Z551 u28 28)⟩,(R u91 Z1402 91),Z2239,Z3193⟩,⟨⟨Z751,Z4032,Z751,Z751⟩,Z1544,(R u112 Z2469 112),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1054 u69 69) u93 93),(R Z1846 u108 108),Z2762⟩,⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1210,Z2005,Z2904⟩,⟨⟨(R u29 Z596 29),Z3969,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1418,(R Z2324 u105 105),Z3240⟩,⟨⟨(R u65 Z821 65),Z4058,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1613 u28 28) u64 64),(R Z2511 u51 51),Z3422⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3713,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),Z1890,Z2793⟩,⟨⟨Z443,Z3898,Z443,Z443⟩,Z1275,(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z661 70),Z3989,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u29 Z1483 29),(R u112 Z2358 112),(R u112 Z3296 112)⟩,⟨⟨Z872,(R Z4106 u114 114),Z872,Z872⟩,(R u1 Z1647 1),(R u115 Z2627 115),Z3488⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3782,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),(R u6 Z1924 6),(R u115 Z2833 115)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3921,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R Z1320 u122 122),(R Z2143 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z701 7),Z4011,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,(R (R Z2404 u43 43) u48 48),Z3317⟩,⟨⟨(R u115 Z937 115),Z4137,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1715,(R u115 Z2683 115),Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z1812,Z2748⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3839,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1184,(R u7 Z1976 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z556,Z3947,Z556,Z556⟩,(R u91 Z1406 91),Z2280,(R Z3207 u122 122)⟩,⟨⟨(R u112 Z772 112),Z4039,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u91 Z1566 91),(R u112 (R Z2482 u108 108) 112),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3660,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R Z1850 u108 108),Z2767⟩,⟨⟨(R Z417 u105 105),Z3877,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 (R u29 Z1223 29) 57),(R Z2033 u48 48),Z2909⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3973,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1427,Z2329,Z3251⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1620,(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3737,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R Z1901 u69 69),(R Z2802 u114 114)⟩,⟨⟨Z457,Z3903,Z457,Z457⟩,(R (R Z1292 u28 28) u58 58),Z2117,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3993,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u29 Z1487 29),Z2365,(R u112 Z3300 112)⟩,⟨⟨(R Z894 u114 114),Z4111,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u65 Z1679 65),(R u115 Z2636 115),Z3498⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3805,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R u70 Z1940 70),(R u115 Z2837 115)⟩,⟨⟨(R u107 Z507 107),Z3929,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u91 Z1351 91),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R u112 (R u107 Z2413 107) 112),Z3321⟩,⟨⟨Z963,(R Z4149 u114 114),Z963,Z963⟩,Z1730,Z2693,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475092 ok2475092)
