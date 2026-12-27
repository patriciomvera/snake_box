import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2430203 : Store4 := (node (node (node (node (node (lf 1335443) (lf 103916399583387) (lf 62129722712165) (lf 1335443)) (node (lf 102814874558611) (lf 9445602264933595480224) (lf 8389492796) (lf 102814874558611)) (node (lf 3154452519) (lf 7449747535) (lf 98966247473176) (lf 3154452519)) (node (lf 16040583343) (lf 778319) (lf 16040583343) (lf 16040583343))) (node (node (lf 13825851550) (lf 103916399665325) (lf 132507057823917) (lf 13825851550)) (node (lf 4228128799) (lf 125908377247941) (lf 141304157569216) (lf 4228128799)) (node (lf 128105521225897) (lf 1513262256791076936) (lf 128654135607336) (lf 128105521225897)) (node (lf 1080961229026328744) (lf 1153045214564909264) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 954848893111279762) (lf 9298010295745849426076) (lf 909359) (lf 954848893111279762)) (node (lf 1318945) (lf 128107668906183) (lf 3277089) (lf 1318945)) (node (lf 129205167022243) (lf 696402) (lf 125356808634426) (lf 129205167022243)) (node (lf 846777897163456660) (lf 130307497435301) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 119307280507017) (lf 864796144299262110) (lf 141303419347177) (lf 119307280507017)) (node (lf 11476967587) (lf 13758980291) (lf 3252619) (lf 11476967587)) (node (lf 8707709976289488486564) (lf 123709622395033) (lf 138551887888456) (lf 8707709976289488486564)) (node (lf 12416622761) (lf 131957033566376) (lf 12416622761) (lf 12416622761)))) (node (node (node (lf 110512261243017) (lf 855787295844155546) (lf 1639371844329750628) (lf 110512261243017)) (node (lf 10671579283) (lf 13624713411) (lf 17181941948) (lf 10671579283)) (node (lf 11745435815) (lf 14027448519) (lf 123155503644696) (lf 11745435815)) (node (lf 1369129474381430824) (lf 123160269275294) (lf 1369129474381430824) (lf 1369129474381430824))) (node (node (lf 84672462880915) (lf 139100906021021) (lf 139104127590573) (lf 84672462880915)) (node (lf 6375858207) (lf 1026937276964839618) (lf 3252619) (lf 6375858207)) (node (lf 8560118009301034123400) (lf 132505178595529) (lf 105565196386356) (lf 8560118009301034123400)) (node (lf 1482805) (lf 1153045214162190496) (lf 1482805) (lf 1482805))) (node (node (lf 152834129723415) (lf 4362592303) (lf 131957436268718) (lf 152834129723415)) (node (lf 88521357631641) (lf 128107668906181) (lf 3178801) (lf 88521357631641)) (node (lf 1053944578930204834) (lf 14497259668) (lf 109964048269376) (lf 1053944578930204834)) (node (lf 1564839) (lf 129757741613220) (lf 1564839) (lf 1564839))) (node (node (lf 119307280490633) (lf 35738221944865) (lf 141303419314353) (lf 119307280490633)) (node (lf 125905424130211) (lf 129206509461699) (lf 1376296) (lf 125905424130211)) (node (lf 4228243499) (lf 123159866572952) (lf 131955623329876) (lf 4228243499)) (node (lf 12416524441) (lf 495455339820105802) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 1417373) (lf 35738222026805) (lf 132507057873069) (lf 1417373)) (node (lf 10805813403) (lf 117111478853827) (lf 901214) (lf 10805813403)) (node (lf 3758432294) (lf 14966972619) (lf 138548666662936) (lf 3758432294)) (node (lf 106114751783081) (lf 53332622934096) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 99516339626131) (lf 139101174472877) (lf 7584211051) (lf 99516339626131)) (node (lf 14966595743) (lf 647239) (lf 3244303) (lf 14966595743)) (node (lf 102816082665643) (lf 132506252353741) (lf 125356405981236) (lf 102816082665643)) (node (lf 4026966066) (lf 1876069) (lf 4026966066) (lf 4026966066))) (node (node (lf 86871620378770) (lf 11732417495893935505438) (lf 62129789829200) (lf 86871620378770)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 3162431) (lf 123708011454623)) (node (lf 12684992683) (lf 6375923735) (lf 128655746220096) (lf 12684992683)) (node (lf 4362543157) (lf 6577242150) (lf 4362543157) (lf 4362543157))) (node (node (lf 7969822186296669536392) (lf 106115557105825) (lf 9445818464107209818288) (lf 7969822186296669536392)) (node (lf 99517413531813) (lf 14027432139) (lf 1638472) (lf 99517413531813)) (node (lf 11879702699) (lf 14899822746) (lf 131956428636256) (lf 11879702699)) (node (lf 106115288604825) (lf 130307900137643) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 148439304618014) (lf 106115557187765) (lf 139104127639757) (lf 148439304618014)) (node (lf 12684894365) (lf 125908377182403) (lf 141304224686273) (lf 12684894365)) (node (lf 128104447402149) (lf 16040845519) (lf 109962437656616) (lf 128104447402149)) (node (lf 132503030833321) (lf 141302345490649) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 117108525703317) (lf 7084401006900703232156) (lf 7584210991) (lf 117108525703317)) (node (lf 12819095703) (lf 5369307206) (lf 3227927) (lf 12819095703)) (node (lf 129205167038635) (lf 1080987069898670284) (lf 105565599039546) (lf 129205167038635)) (node (lf 103366442524836) (lf 884837) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 88520954929301) (lf 12953575599) (lf 132507192107217) (lf 88520954929301)) (node (lf 864779649745649816) (lf 22146564171) (lf 3318163) (lf 864779649745649816)) (node (lf 15906250925) (lf 6308806678) (lf 123158724870216) (lf 15906250925)) (node (lf 4362543129) (lf 132506789388457) (lf 4362543129) (lf 4362543129))) (node (node (lf 18924945435) (lf 141300197630113) (lf 811059) (lf 18924945435)) (node (lf 810742502202319010) (lf 15906513101) (lf 1917034) (lf 810742502202319010)) (node (lf 12819226795) (lf 1826911) (lf 138553766936676) (lf 12819226795)) (node (lf 279256166205636650) (lf 1071986469458493610) (lf 279256166205636650) (lf 279256166205636650))))) (node (node (node (node (lf 1597587) (lf 105015911211163) (lf 68727060930667) (lf 1597587)) (node (lf 10537361555) (lf 9445602264933327044768) (lf 8389361724) (lf 10537361555)) (node (lf 161631296618535) (lf 6375989319) (lf 102264782405656) (lf 161631296618535)) (node (lf 8781505959783715651750) (lf 778271) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 10134659219) (lf 103916399665309) (lf 139104396091597) (lf 10134659219)) (node (lf 6375612447) (lf 954875284611965122) (lf 141304157438144) (lf 6375612447)) (node (lf 6789194545579406164104) (lf 1513271052884099144) (lf 131952670539816) (lf 6789194545579406164104)) (node (lf 1080969475564880044) (lf 1013431976446263456) (lf 1080969475564880044) (lf 1080969475564880044))) (node (node (lf 954862087519248530) (lf 9298023808193998979228) (lf 132507192090831) (lf 954862087519248530)) (node (lf 53330676293657) (lf 119310502125705) (lf 3293473) (lf 53330676293657)) (node (lf 837765199746654370) (lf 753749) (lf 128655343566906) (lf 837765199746654370)) (node (lf 1515687) (lf 129757943210180) (lf 1515687) (lf 1515687))) (node (node (lf 88520954912905) (lf 1581121) (lf 141303419347121) (lf 88520954912905)) (node (lf 11476983971) (lf 129206375243971) (lf 3187075) (lf 11476983971)) (node (lf 1433647) (lf 123159866671304) (lf 123159530176596) (lf 1433647)) (node (lf 12416622745) (lf 128108407095464) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 11275534473) (lf 103366643761306) (lf 132507057873125) (lf 11275534473)) (node (lf 12550660251) (lf 13624729795) (lf 16980476092) (lf 12550660251)) (node (lf 11745419427) (lf 14966989007) (lf 125354526933016) (lf 11745419427)) (node (lf 1369155863667154984) (lf 1843297) (lf 1369155863667154984) (lf 1369155863667154984))) (node (node (lf 86321931657363) (lf 106115557138605) (lf 8855504637150434525356) (lf 86321931657363)) (node (lf 10805829787) (lf 1026937276964864197) (lf 3350935) (lf 10805829787)) (node (lf 8560118009301034107016) (lf 132506252353743) (lf 109963242962996) (lf 8560118009301034107016)) (node (lf 32989107363890) (lf 827491) (lf 32989107363890) (lf 32989107363890))) (node (node (lf 10268893331) (lf 4362592287) (lf 131957436039342) (lf 10268893331)) (node (lf 106113677910173) (lf 128107668971721) (lf 3309873) (lf 106113677910173)) (node (lf 1053944579064422562) (lf 14295793812) (lf 116561118134336) (lf 1053944579064422562)) (node (lf 1368215) (lf 7449894983) (lf 1368215) (lf 1368215))) (node (node (lf 119309428007061) (lf 292766964886405152) (lf 9445818464107210014928) (lf 119309428007061)) (node (lf 99517413499043) (lf 15772278987) (lf 1474612) (lf 99517413499043)) (node (lf 4228243495) (lf 14966939803) (lf 138552693194836) (lf 4228243495)) (node (lf 106115288703145) (lf 495455339820105770) (lf 106115288703145) (lf 106115288703145)))) (node (node (node (lf 1679517) (lf 68723839311931) (lf 139104127639781) (lf 1679517)) (node (lf 10537361557) (lf 125907571876035) (lf 901182) (lf 10537361557)) (node (lf 3758489641) (lf 16040714443) (lf 98967321215016) (lf 3758489641)) (node (lf 132503030849705) (lf 53332622934048) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 117108525670547) (lf 139101174472861) (lf 7584211051) (lf 117108525670547)) (node (lf 10671579287) (lf 113812943986883) (lf 3260687) (lf 10671579287)) (node (lf 129204361732267) (lf 132506252353737) (lf 128654940913716) (lf 129204361732267)) (node (lf 4026990645) (lf 7248584802) (lf 4026990645) (lf 4026990645))) (node (node (lf 1253401) (lf 12953575611) (lf 62129789829168) (lf 1253401)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 3277119) (lf 106113677893785)) (node (lf 15906218155) (lf 6308905030) (lf 131954281152576) (lf 15906218155)) (node (lf 3825639465) (lf 7382548518) (lf 3825639465) (lf 3825639465))) (node (node (lf 7969822190145161576584) (lf 141300197728433) (lf 9445818464106941382832) (lf 7969822190145161576584)) (node (lf 125905692598437) (lf 13758980293) (lf 1736788) (lf 125905692598437)) (node (lf 12819243183) (lf 1654938) (lf 138553498501216) (lf 12819243183)) (node (lf 1531963) (lf 131407411765419) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1433759) (lf 106115557187757) (lf 139104127639725) (lf 1433759)) (node (lf 12684861589) (lf 117111747322053) (lf 141304224555201) (lf 12684861589)) (node (lf 128104984289447) (lf 8781650092566125297862) (lf 116559507521576) (lf 128104984289447)) (node (lf 132504104607917) (lf 123710025179297) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 117110136316053) (lf 9298023808194401697964) (lf 909419) (lf 117110136316053)) (node (lf 14966579351) (lf 598086) (lf 3277079) (lf 14966579351)) (node (lf 102816082649251) (lf 696403) (lf 109963645616186) (lf 102816082649251)) (node (lf 103366442524820) (lf 130307766132933) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 119307280507029) (lf 12953575583) (lf 141303419363561) (lf 119307280507029)) (node (lf 1008894837821505688) (lf 113813212455107) (lf 3195245) (lf 1008894837821505688)) (node (lf 12684992677) (lf 123709622493385) (lf 125357748158536) (lf 12684992677)) (node (lf 3825541145) (lf 128108474212521) (lf 3825541145) (lf 3825541145))) (node (node (lf 87421711769747) (lf 7121298999747529801888) (lf 6577340466) (lf 87421711769747)) (node (lf 1026915284316102818) (lf 15906480325) (lf 1966192) (lf 1026915284316102818)) (node (lf 16040452267) (lf 794719) (lf 131957099724906) (lf 16040452267)) (node (lf 279256166205636634) (lf 129758144315562) (lf 279256166205636634) (lf 279256166205636634))))) (node (node (node (node (lf 1597603) (lf 104466222637226) (lf 68726792478821) (lf 1597603)) (node (lf 12550643867) (lf 9445602263833815416992) (lf 141304224653501) (lf 12550643867)) (node (lf 96218610196643) (lf 7449862223) (lf 105563317338136) (lf 96218610196643)) (node (lf 1450033) (lf 15101321423) (lf 1450033) (lf 1450033))) (node (node (lf 10403094675) (lf 139100906021045) (lf 139104396091565) (lf 10403094675)) (node (lf 2080595991) (lf 1026932878649893058) (lf 141303352131776) (lf 2080595991)) (node (lf 8560118009301034123428) (lf 114912858317001) (lf 138549740404776) (lf 8560118009301034123428)) (node (lf 1080969475564863656) (lf 1153045214564909216) (lf 1080969475564863656) (lf 1080969475564863656))) (node (node (lf 1237015) (lf 1564735) (lf 132507192090799) (lf 1237015)) (node (lf 1297071879269629976) (lf 119311039013061) (lf 3227943) (lf 1297071879269629976)) (node (lf 1053937981860438178) (lf 119311307415701) (lf 131953878499386) (lf 1053937981860438178)) (node (lf 1515671) (lf 129757943210148) (lf 1515671) (lf 1515671))) (node (node (lf 101715631349909) (lf 35738356260897) (lf 132507057660081) (lf 101715631349909)) (node (lf 93469629776035) (lf 15772262603) (lf 3219847) (lf 93469629776035)) (node (lf 3288719399) (lf 123159866671256) (lf 125358553464916) (lf 3288719399)) (node (lf 12953526441) (lf 131957033337000) (lf 12953526441) (lf 12953526441)))) (node (node (node (lf 13423018121) (lf 104466155389082) (lf 139104396091627) (lf 13423018121)) (node (lf 12550627475) (lf 111063963566275) (lf 140754468831420) (lf 12550627475)) (node (lf 95668787273890) (lf 16040730831) (lf 128653061865496) (lf 95668787273890)) (node (lf 97318524526761) (lf 53332690051153) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 99516071190675) (lf 106115557138589) (lf 9298240007368015970476) (lf 99516071190675)) (node (lf 10805829783) (lf 1630279) (lf 3162383) (lf 10805829783)) (node (lf 1400875) (lf 123709085556937) (lf 116560312827956) (lf 1400875)) (node (lf 32989107363890) (lf 7181475939) (lf 32989107363890) (lf 32989107363890))) (node (node (lf 10671562903) (lf 4228341807) (lf 131407344681134) (lf 10671562903)) (node (lf 106113677910169) (lf 7969930299079227113608) (lf 3178809) (lf 106113677910169)) (node (lf 11879686315) (lf 118761551593620) (lf 123158187999296) (lf 11879686315)) (node (lf 104465954029718) (lf 7382777926) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 6789122479188201341064) (lf 141300197744829) (lf 9445818464107210014896) (lf 6789122479188201341064)) (node (lf 125905692565667) (lf 15772246211) (lf 1523770) (lf 125905692565667)) (node (lf 7449468967) (lf 1818826) (lf 125359358771296) (lf 7449468967)) (node (lf 106115288703129) (lf 495454789460115498) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 1679533) (lf 68723570860085) (lf 130307900350669) (lf 1679533)) (node (lf 12684861595) (lf 117111747289283) (lf 770110) (lf 12684861595)) (node (lf 97318121824421) (lf 14966972615) (lf 102265856147496) (lf 97318121824421)) (node (lf 132504104607919) (lf 53332622835744) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 117110136283283) (lf 139100905971885) (lf 925807) (lf 117110136283283)) (node (lf 12819095707) (lf 13826056386) (lf 3293455) (lf 12819095707)) (node (lf 102815948431523) (lf 1008921229322191048) (lf 131953475846196) (lf 102815948431523)) (node (lf 103916265447573) (lf 7248584802) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 3758301206) (lf 106115691405487) (lf 62129789599792) (lf 3758301206)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 3342667) (lf 123708011454621)) (node (lf 11879686309) (lf 6308904982) (lf 138551351017536) (lf 11879686309)) (node (lf 3825639449) (lf 60479716769830) (lf 3825639449) (lf 3825639449))) (node (node (lf 7969822190145161560200) (lf 141300197728417) (lf 9445818463007429755056) (lf 7969822190145161560200)) (node (lf 125906229469349) (lf 15906480331) (lf 1835104) (lf 125906229469349)) (node (lf 16040468655) (lf 14899822746) (lf 128658162139236) (lf 16040468655)) (node (lf 34638710399019) (lf 130857723322570) (lf 34638710399019) (lf 34638710399019)))) (node (node (node (lf 1695903) (lf 106115557187741) (lf 139104396091621) (lf 1695903)) (node (lf 846764701413228692) (lf 125907840344261) (lf 141303419248833) (lf 846764701413228692)) (node (lf 128105521160359) (lf 1712209) (lf 123156577386536) (lf 128105521160359)) (node (lf 132504104607913) (lf 141302345490641) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 117110136348821) (lf 9298023808194401697948) (lf 7449960495) (lf 117110136348821)) (node (lf 14966841503) (lf 119310502125765) (lf 3195163) (lf 14966841503)) (node (lf 129204361715875) (lf 1744981) (lf 116560715481146) (lf 129204361715875)) (node (lf 101167217803412) (lf 130307766132901) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 88520954929289) (lf 12819325103) (lf 132507192074449) (lf 88520954929289)) (node (lf 1008911880453079196) (lf 13893214411) (lf 3342701) (lf 1008911880453079196)) (node (lf 15906218149) (lf 123709622493337) (lf 128656283091016) (lf 15906218149)) (node (lf 11511056563710483300376) (lf 132506789159081) (lf 11511056563710483300376) (lf 11511056563710483300376))) (node (node (lf 102815008792731) (lf 9445602264933595545776) (lf 2072701) (lf 102815008792731)) (node (lf 1026919682631049378) (lf 1062963875027697860) (lf 2064508) (lf 1026919682631049378)) (node (lf 12819226791) (lf 6510338127) (lf 138554169589866) (lf 12819226791)) (node (lf 270248416591036442) (lf 130857655943338) (lf 270248416591036442) (lf 270248416591036442))))) (node (node (node (node (lf 13020446866) (lf 104466222637210) (lf 68727060930661) (lf 13020446866)) (node (lf 102815008776339) (lf 13356277955) (lf 17181941996) (lf 102815008776339)) (node (lf 11342766243) (lf 14027448523) (lf 109961363914776) (lf 11342766243)) (node (lf 62126769446953) (lf 15101321375) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 10403111059) (lf 139100906021037) (lf 139104127590605) (lf 10403111059)) (node (lf 4228112407) (lf 1026937276696404162) (lf 3187075) (lf 4228112407)) (node (lf 8560118005452542083208) (lf 123709085573321) (lf 102266661453876) (lf 8560118005452542083208)) (node (lf 3959857203) (lf 1153045214564843680) (lf 3959857203) (lf 3959857203))) (node (node (lf 2080579607) (lf 4362592315) (lf 131957436268750) (lf 2080579607)) (node (lf 1297089473536073758) (lf 128107132035269) (lf 3195179) (lf 1297089473536073758)) (node (lf 1053944579064430763) (lf 14497259716) (lf 138550948364346) (lf 1053944579064430763)) (node (lf 12819161239) (lf 127558718357668) (lf 12819161239) (lf 12819161239))) (node (node (lf 119307817394325) (lf 35738356162593) (lf 141303419314385) (lf 119307817394325)) (node (lf 99517145063587) (lf 13893198019) (lf 1245208) (lf 99517145063587)) (node (lf 4228259887) (lf 119311240331416) (lf 128657088397396) (lf 4228259887)) (node (lf 12953526425) (lf 1925227) (lf 12953526425) (lf 12953526425)))) (node (node (node (lf 13423149193) (lf 1548349) (lf 132507057873101) (lf 13423149193)) (node (lf 837756402579759250) (lf 112713432342723) (lf 7449862207) (lf 837756402579759250)) (node (lf 1384489) (lf 13893198023) (lf 131951596797976) (lf 1384489)) (node (lf 132503030849709) (lf 53332689952801) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 117108257235091) (lf 139101174472885) (lf 1957999) (lf 117108257235091)) (node (lf 12819112095) (lf 598087) (lf 3211535) (lf 12819112095)) (node (lf 163831125229611) (lf 132505178579145) (lf 123157382692916) (lf 163831125229611)) (node (lf 3758530610) (lf 876643) (lf 3758530610) (lf 3758530610))) (node (node (lf 10671546515) (lf 4228341791) (lf 1974385) (lf 10671546515)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 3309881) (lf 123705863954585)) (node (lf 11611234469) (lf 6376022087) (lf 125357211287616) (lf 11611234469)) (node (lf 1515577) (lf 7382777894) (lf 1515577) (lf 1515577))) (node (node (lf 7969714099905612644488) (lf 141300197744801) (lf 8892402629997261095088) (lf 7969714099905612644488)) (node (lf 125906229436579) (lf 1053955576194228418) (lf 1572928) (lf 125906229436579)) (node (lf 7449600047) (lf 1818778) (lf 128657893703776) (lf 7449600047)) (node (lf 101716973658265) (lf 131407546245323) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 13691617436) (lf 68723839311925) (lf 130307900350637) (lf 13691617436)) (node (lf 10805813397) (lf 125907840311491) (lf 141304224686305) (lf 10805813397)) (node (lf 92919941079177) (lf 16040714439) (lf 105564391079976) (lf 92919941079177)) (node (lf 106114751766697) (lf 123710025179345) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 99516339658901) (lf 139100905971869) (lf 7584211023) (lf 99516339658901)) (node (lf 14966579355) (lf 1646665) (lf 3326223) (lf 14966579355)) (node (lf 129204227498147) (lf 1080978823360118984) (lf 138550545711156) (lf 129204227498147)) (node (lf 103915996881045) (lf 827490) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 3758358553) (lf 106115691405471) (lf 141303419363565) (lf 3758358553)) (node (lf 123708011454617) (lf 1663051) (lf 3178833) (lf 123708011454617)) (node (lf 12685025453) (lf 5503500310) (lf 116561655005256) (lf 12685025453)) (node (lf 4362543145) (lf 132506789388489) (lf 4362543145) (lf 4362543145))) (node (node (lf 1269787) (lf 141300197695649) (lf 811091) (lf 1269787)) (node (lf 125906229502117) (lf 14027432133) (lf 1867876) (lf 125906229502117)) (node (lf 11745452199) (lf 68725987057749) (lf 131956697071716) (lf 11745452199)) (node (lf 34638576115755) (lf 130857723322538) (lf 34638576115755) (lf 34638576115755)))) (node (node (node (lf 1695919) (lf 139101174472891) (lf 132507057823949) (lf 1695919)) (node (lf 1302559) (lf 125908377215173) (lf 141304157569248) (lf 1302559)) (node (lf 128104984289445) (lf 62128917192777) (lf 125355600674856) (lf 128104984289445)) (node (lf 864788446912544936) (lf 123710025113761) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 810733705035423890) (lf 9298023808194401632412) (lf 909391) (lf 810733705035423890)) (node (lf 8191210140627843104918) (lf 128106595147973) (lf 3178785) (lf 8191210140627843104918)) (node (lf 129205167055019) (lf 6174711890) (lf 123157785346106) (lf 129205167055019)) (node (lf 103366241058964) (lf 128108474179749) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 119307817394327) (lf 12819325087) (lf 132507192074417) (lf 119307817394327)) (node (lf 11208532131) (lf 129206509478091) (lf 3285391) (lf 11208532131)) (node (lf 15906349229) (lf 119311307448473) (lf 131954818023496) (lf 15906349229)) (node (lf 12953526453) (lf 131957033566408) (lf 12953526453) (lf 12953526453))) (node (node (lf 10671595675) (lf 9445602264933595545760) (lf 8389492828) (lf 10671595675)) (node (lf 1368103) (lf 6376005711) (lf 92369177608216) (lf 1368103)) (node (lf 16040452263) (lf 6510338079) (lf 138554572243056) (lf 16040452263)) (node (lf 105016045559963) (lf 1941613) (lf 105016045559963) (lf 105016045559963))))))
set_option maxRecDepth 524288 in
private def p2430203 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1760f2805d039a03fc07e856501a2155c15783d107a611dc1d7842f086a0d4c2b3856906f6102c0ce83d90ac6127423640d181fa15940f2805d039a041c08483db01a210bc21a843b0ad2159c0ce861f0c42102c30b856308de04e418e861b01820e52068c1cd01fe0f3c24883d306f20dec156856306ae0084068808b017d0d5e1d785670c460bac2ef800681fb079402e81cd01fe0eac07e85a50aad03f61d581e500ba073407f85c7079e15a4217843b033a0f7431085670ac6185c1bd81390c3603041ca831d08e611bc13a840f040e024400b405d8396079424c80fd06ae15a40ce83d9050609f409480ad0132086c02e801708fa036a1abc045086a16442cf8557055e0d5a2c8c43509220de431640fd8932072c02281e50aca16442b4819d050609f405680990432086c00b80fd0aae18441bc837b0ac60cc41b3c0d706ce0e8207ec3dd0252049400480fd0bef00040284591875610d42c8859f0bda155a2c8c43509220de431580b30b2208342b3812d0b25167e24c81e500960024248837b0ac6035c1b0827f0c4a01d224cc1cb008a07942cf8569033a12742b1837b09221844217855707ba04a424c8009015a09d406d8091040d167e0e5804503ca10d42fb856509220de41bd856306ae0ab415785570b3e18b631580b306dd18ae0288629804e0dba2cfc36107b6012c004812705a203a42cf435786ae0f322fbc435075612441bd8563093617dc2b54627841e1202312c219043a010a311c3ab075e15942b3829305d20a321abc47706ad188624e833308e51266141827b0932083c10e821b0ad6120400b83ff065e11ba30fc37b0c3e158c06a849d0666175423a45918116013c106859106e9187e1bc837b0ac6127413f821d0436005c19883a68c3b0a741e1461b84f6087430cc017081e0b941fa4617841a081404a83fc8bab10842ea461580260044215461386de0db40af80950b1a005a308c2af06b1183e1c184948c1b004c00a82388c1702f41304609837a06e404d80408c0f03a41e244e382ae08e2256c4e30959181614482ee8c07026c2df44bb8032012425984df097506ae0d381aa8c030eac2fb45ff83e209ea2fec42f092517ee12384928bf30f5c23a44b1896200622fbc407076517d602283588be7112c1fa45f1807601d22f5c4350921099613283928bcf0ffc1d945db8676129a1aac33b06a9174621984908b970cec19f45ad867611ea2d4c43b0799169e1bd84908b4b0abc1e845a388760f3a26ec1df050913461bc836c898b125c24344bf83c606f225bc3ad095310041d94103803212c425484c5020512ae0e881a7042206aa253c2af06a508f614482f3055108ee11e801104750d4624c835088fb0cc42e544298466168a1eac427090d09a62438427085209a21a8c487084a108c134c017046612220d7c1f101ae01ca089c22f037504461a084f2818f10bc248405789f2101427b4047808e076c0ea81d909d213ac27781cf0ba2083c2d44047822213ac0238113035e166c02b847904d2031c25f84a7095a13442d2825102d605bc1ea8351092109a61bd85bb0922174c22082678032094425984df09a50446023811309de077c02280570b3a13dc13484fb0222126424e82668223030427781df08fa031c25f84a7095a1694122811105060674274447d83be16ec12281cd01fe16b2134c045086a1684248824506a2073407f83d284cf13d424f837b0b761244122843b022213e42f484e88227044c27581b300ae083c13282170186124c27e84f5086a122424b84fa8227015c06184f50b3a13dc23e81130b4e13f2089c2690182120408984fb086a1684248826706f2115418e83a688fb167427b8057018613d423e84fd092e179c27d84e90b42078407a824703720894276447d84d2098c23e848102261282134c26504d217ac2ed4113889e167427b83ff0be213a408982670926169421d84b7081212ac26e45f181ea0f641e245ef875e17b615783cc8bd7124c2ce8435087613dc27d84f90bd303d41ec840b078916a62ce85a88bcf07640898057030e030c27d849709e90c0617f83008bcb064413d45e3843206e22f0c019095612da2efc08d06e917762ce84f68bb7044c27445d9844a122a2ebc08d0419175620f80168ba710fc24845d1839e0d04279859d09ee03d40dc822b045a005c11782a109fa173e1e483ff090104460ef81cd01fe04422e6c29f0785172e20f84748b7f108c2df45c987560f422e3c3ab086a0f3a2e2c17d0041170e1be839506030c0424845c186f212422dfc425002d16f614d8346897b139425e45bb86f6125216dc2db051916b60ef828302220dec2748491033a16b221bc437092116e60ce82828b6f06dc1e445b5875e0f3a1a0c33b0681169e2448487046a08dc2d345b3843e081a2d8c295068d16be214801686870ddc1a145ad886a13ea2d5c3790929169624a8493060a16922d4c4f701ea06e22d3c427002d169622080188b4708c400b45a1886a124a2cfc293000d16761d583b68b37069c0d7459987560ed22cbc22b002d16561e383c505f6108400b4593875a10041f5459185da0504003458f85ea054c00b458d85ea121a2c5c08d06dd1626114841a87fb0fdc1fe815f05ea005a2c3c431079d106e20d8419002d161610b8480895f12bc00c458383d201ca2c0c0f5078d) (q (ReplayFast.packedGroup 6 0x1e9e00681228f4b04240e647a387320d1a3d0c253040d1e36243878d0d691e7e0cb81468f3b04a4093815503451e6e00b82a1068d1e6607781bc8f2f003c0394773870e1dca3cac037037509961bd8377090609942dd4597845a165a3c9c36f06da02143c8c2e5002d10e60f084388f1f14340ec85508d930ea436483a08f1b108c36c478b827a00823c4c10707c91e1e10e821b002d1e1624587838452089c00b47818912121c11485ae8e33125c38c477f88861df622280208d970fd41fd817b088600821e3c0f50d960f1c17d84388ef70ddc19f477988360fda22cc2e106d9115e22b84588bbf02f42ef477786920d2c1ad82a48eeb0fec1fa817b02851c5e38b848685d3001417481448ee70b9400b807f06dd1d8e05987628ee3025c06c476f880614ca3b6c0bd0ed11dae21d85328eb70f743ad4769816a0dba3b3c3ad08f5029618380a48ecb180429a44078a8a101c2a04763804e023a3b0c23d06d91d7e16882d305ee0aa23aec00902551d6e00481288eb305fc01044498126005a223c447003e11223abc10f0ced16a61d785a88dcb0794372466582ee1992384c0e10e110c26168830905a91c0e01387028eab199c2b54753894a12223a8c21f0911182600080ef0c111d3e302836c8e9b136c102474b86f6174201fc001007d1d26001808e8d0b0d2c34283488e8f041c091474583c206e23a1c0e101f51d0601d834a8e7f05041fb45e786fa174a246c5e709191cf60ef81c08e770eac1e74739881a121a2f8c35d0be11cde000808e8e6b0ffc313473386f217aa398c24509250926124844109250c16109848085ff0bfc18284508e5f0bb41b6472d88960fda1f5c3af07d51cae1bb847e8e5302341b9472780760d22143c2d3050e0b52392c1df03751c8e11282048e43000c020471f82820fea21cc1bd0372026c21c471d837208861108223002d1c6e0de81b9078a0f1c04d82fb0873057c00b416782ce10e238cc489090e08a42df4717883608dc244471586960f040df4713866612741d446df8dbe0dba388c2fb05491c3e1af803e80df0d7c037470d82ae068a385c095011d1c260a781428e0f073412285ba8c97126c325470583ca0732381c0b300a1116622c83a68deb04340bf86f48e0309fc13d8469093d1bfe21d8492856b0ad431c830f06d91bf61bb84828df70db4051c31907e9028605080a3092905ce0b981a28df307840de46f7827e083237ac17707ed1bce0a2820a8de30c0419046ef843e0812376c219040905d60ba81a08dd7093c2d24437870210da374c49b09111b9e10a84808dcb042412c81cc897b04fc1fb4055897a0152371c1870dc310d422946df86220dca36ec417082a005a36dc03b03751b6611a8237002d1b5e1138229002e1b5617d84868da702141b94287850e0ad2368c15304151b3e103815104191b3605583a28b8f081c10581790b8d1b2e07a83c48d9302c406c46c781ea1b1620b8415037206f404d80168d870c0c05484ae8d8319042cb4587875e161a35fc3bd077e0bf235ec19500411aee20e84c48d73031c23846b7833611c235ac497091106c60d3821503611ace18383368d63057c11c46af89ae0c82356c35d06911aae12684388b5f109c2d746a98866124a353c5eb0cae154a352c5eb0afd19ce1ad86728d4710d42a946a1855e0d4e1e6847706a510e621c84928d3f0f5c2e6469d868e1a6e14482f305491a662f585348d2f0dec32b469586de1a4e340834a8d230dec297468f8d0a0d2a346c07100e6025c06e468b86760d4a344c30f05dd1a0e341836c8d0f102c1e144e983a613a2342c29f06d11a0e05b83728983031425984c08d03024c012803e8cff106c245467d8bd6148a33dc413091519e6127824d095d19de33184ea8ceb0d7c33940a585e20cd203cc4350ad101560528078809301241ac4047808e0152339c29f068d19c614c83468cdf0e042e9439186fa0e42336c6570a5119ae21a85348cd312dc299466786f60d52332c0e30285198e274866183a6166a1c8c3010721197e09b83f68cbb10d42bf46138912184c243465b8622181232cc4350ae1195e12384948cab104c2434653830e1152328c57b063e15721e5c33b08f60d4c1e584908c9f0ebc23d464d834e11ea325c48709121926119841a8c8f191c0eb81d10a25191e28b81d30a511916185831505a5190e0a08616858b0b14164846e8c8300f411681ba8c7f175400b82a1079118f60bd817f01c918ee0a0840f07ed18e618a82b48b470ebc2d1443188620fa231bc0b7011d18d61d5840507651396272857b080a15da319c319089618c600d838888c3116c23083f4859b0a6c16645b3886215ba272c403080e15d2270c3c909b7038426d44df837a06ec0ad80fa89b7053c07c44d984a616ca00cc4d90031130e26c84c28967137c25944b989c212e2263c4e509b512d627284c6803312d400c44b389660062317c4310bdd03f60f580fc8c0b0bcc302462d801201ca315c2eb06d90d9e1b383a688db0c641858472861b11b4186847480bb094c02e462580120b4a311c00900e91886079812a8c3f0fc41b9461b812209fa2efc0b7040d103e2078411002d12b625680188b8f054c0a245a586fe12522cfc4030901164623682f908e5155e004806c893310ec24843578282081207ec0f50bc50346055809101b5) (ReplayFast.packedGroup 6 0x12a41c280210dca042425086c903d20732254c3790f6a1edc3bd880d06ee17ac2b843b3901a12a41d987bc88bf03ac1f043f3908620a20bec3130c0903ae0a380eb02fa208c1ee801305e620c41b9884109160d4431b8027107e18320bec83b07c60b24075873906a2122c22d87f905360d2436c809b047205443bc40eb81d620ec42b868305ca08f434d88230592214422f83f310b20d2401e80350b2e005c0be800690a320ec42b86830d360b241728823047a21441a448579076215c41183dd00260054179884d106121763c583f68ff308f41fa473b817600a2075c83b01d6208c1ee8013002a0bcc153883106e62104341863700021dfc1fc81430692007c0c988010ff1022603f8089108d03ae41d83e30592213c14d83491082214421783f308b6170414d836f106e1124012800701d619dc40c40eb81d6039407f885b0bf61cec2a0485b8b4e1532428c85110b319dc2ce854090af20ec1f182c9109e0d2442082eb05361df41fb878b10a62156099802090a7005c019c033000d214601e8035108f211c00b484186da21041b9484f855208f4009801506da21361b98637109700043ba484986de112401288478cbe001a422c56f105616ea421c7ad0692210605b81c8907f0f8c0f086f90232073235cc49d032a1ae241ec495093220aa41dc83310730de43ebc77b0fae124241bc2c9058e0e823edc371074602ac3ed48358a82091c2a7483390521d82418c69b06d920be2a382470aa920b621d85fa9057150c123855090530db43ef801d0c09209e2b386fd0add209621a843b0af51bce12e86f290470f641ee82a490430dec2b7481f8bfa0fda40ec3f707f60bac225481b86320e2240cc5a70a7d205e0728006902b14f4331852c816b02e405a88138052001a109c215042614a2408c5970375203e2cb8724901b139423f84a88ed31cbc0c0c58b000d051e3e2814703021da431580208407202410182a28fbf0db41b7869b03921f7a101c0150ee9051e0a382030f8a139a405c0071007008418887288ab71ca400344e78b16200c1b6420389ce156c10186c1848a09b624986ff086a15ea101c2450b56080a108c1df0d8206e2101c14709ce09640a5820304220a841df836d0f5a181418983071006020c00b86b7033609b40b047c78dfe09be3a7855c8423139c10182450b5608441df836d0f8e20241eb82450c0a0c1c40482c907b609ba404c2f305120a8a403c5a10afd201621a85448f8f1fa40ef82f3037a07241b844e78f8a139a3a7c2af0575139e108874f04c1011e02384e68b67152431785528423007430285b283f7069c10881fa8b37166c27642038406051c3d6808d0f8e200e14480068fb7200c1b842038fb609142d58202900707241a44801872e0e6423847ff83921eb23a7c01f0e9d1ff601380508ff710ec2be47f9866a1f523fac1ef03750cd616382f70669080e3d680b503920db4179828904051fce385848a8fb708f43e341c9804a0722254c5790afa12a42bf42ab858e0bdc15541798026005411f414782f2051c3b6c76d0fb505f6075816082f3051c3b6802102f217140be83bf01c9139627287f50af105f60c0801b02fa001400087ad011e072400982038fbe0a920bec147000a080c3f983bf02fa008404580bd06e21814172814105460fdc1eb844a82fb05f43fbc13b01c91fce1018147047a1fcc05e87da8feb15f4200857e8fe70dc404587db84ba0082101c1470fb60efc10186050302008405e81810ed200823f0c495092610d43e74181830205e41fb420384061fcc05e87e08fe70dc403f87e1804217140bc80e48fb70014154823d0026080e10185b3817a02d41b8420380021f6a0a3c2030b66051c164801d00021b7c1a481c98126023a0a3c01d0406007c00087e1077e0724188831907ea051a0e4c62b003a007c00081478dbe023c008814703911fc633b85468f3f0f943c481e501ca1e7c09147e1803a080c0028001054a004c04786de8fbf0b241a445b38406007c00e8005048a1f841df87df05ba0bac183831105460b241ed83d704c21fa43f5826f8b660e8413783a28fdf06e40df81e30ee11fb620184528fc70cec2b447df84061f8400e801f04c20efc12287df06da0e1418c83f50fc60f6c14e87e90b661fae214848a8b6716cc33b87e48fd3165c3f3c1df03711f9619d853c8fc70014151878901ca00540a347df803a080c3f0800500020f5c3ef82a28f7b1ef42b247e18406007411e8001000a0aa43efc0130fb7023c1b9455b891609b424342038dbe080c3ed83bf03910ede1db85750ab61f7615785a88fb709142d5836d05d609143ecc77b09261f5e1db843b0ae91f5625184708fa706e40df81e300811f2e2b087cb0afd1f461bd85728f9f0dec2b847cd8b460f4c157855c8f9718bc2be47c9855e157a3bdc3ab075e15d22d9c5b30afe15f43a585728b671dec24985bb0b651dee2b4877b0ae107260e480e48f8f0db43e2c3790f87091424a47c18916121c10f84a48f7f0dec2b647bd86ee15b23ddc1b9037e07bc02047b9875a0eda3dbc57f0afa12dc2bc47b58aca159c25b85688f6714d4299862f0a5510f6009801504810406080843d079d1ec60c887af84b20a0a3d6c6df0c0a0dca0cfc47108d605c40a683d9033d1eae14782cf05e20a323cac0170b2e1e523d4c0f10381))) (q (q (ReplayFast.packedGroup 6 0xa7c1ed829d0db220a204ec6630bf614a2044c53f105a153202fc0eb00be0224128809c887b19dc2a1853b0a7e0abc1bd843b06a50e7e1bd84a684a30f5c1ec83bf054210f41cf826309f21f1c21d83af0b52168c248816b060602a425984d304a217b428c86610a550e7e1eb839e887b1fa41cfc26f0b521bfc15782798a76091c2a442118b520abc278418d86ba1c9a04ec0eb00be0f5c0448809013a13440b0c4910876052e2be856f0686159a08dc8270af90276075805f07ae0a8c17b809d0112046c24e836706f20e1435c802082372024047c36d00c30de441e405f813a022407583bf011e09e41cf82a1031a079408d87ff0692052c24f836900be012c03087b10f3e001a0a5c35d0ffa1eb208dc0eb028e0efc044809d011e09e41cf82a1031a084441286e50e0a1eb407f811b0f12001c0e4814b01060d2400b8161041e124421e87cf0b461b342c3443d86ba1f2c3d98481008e075428784030a190636412839b09220de40c686b306d90e7e4048397904a0cd62e0836c863715143318534857f150c331853284f3023c1f242778ede14d2047c09d011203ac1df82c9058e0a7c1ed829d088e0cd43f488150fe2172c1bb882509220de404786770a7d023e16382bf0592051c1cb883706e20e8c18d808f012209dc13a82790042009c00b81cd02ee05821cbc2c70592181400f8311106e0e8c06a80d704ee09d413c801702c2052c00080e300a2073219ac4a10fbe0e84101c37908bd0276044801d0c0a1a0a044c0eb0406032c150809d077e051c04483970efa0fdc42e833507120dba1cbc0cb072e12743be83f710ba0cd41b7843d0d6e05440cd839f050110f60a18853032a20041a4439781961df41fb885d066a0dbc1cb83490cae00821cbc399072e117219ac2a710aa18fa044c0eb0406032c150809d07b20efc0448335087a1fa437dc67709d910f604484a3087a11760cf83f6887b10bc1cdc85b0bf62062044c38706de0224055845b08ba0e9a101c0eb013a0f5c404820307ea0fec22186830f1504863808121050108ee01c8348831b1284396835d0741032e17586fa813b08ec07583bf028e10f41f28407013a0794150818d093e1c0413e8191032e005c30d80cb0dbe00820c6c3e5104620ec3d380070f121e2c072409d831a10f411d80eb077e051c1f2840705420e6c1a287b5013a0e24051c2eb0145027600e801b016202ec05b844b0052027442347b586de0db417587f906d207a401087718212073401380070c7a2172319c37b0a7d0e6e1a4884105d60e6c1b7837909221f84351824710090e6e3fc81c8831b128421e823b01d60efc0a383e5080e0a84411883b066e18cc1a2835d0e5a0e6c010860d06d6027400b8133031a0582396c4a106de0e9c04887b48c670d241d4877100ca00bc02c81cd0f12001a21ec23b01d60efc16482c7053e0f6c21e83db053a0efc3f4829f105110f63ef84a107520e841c387ef105109060ab8240880f2024151820307ea0fec30680130002101c00e844a847708ec07583bf028e20c441f83e503ca20cc21e88430e5a0bac1fa863306d9210e00e801b0ff2112c1b783f70176054433281cc907f083c14f83db053a165c40a86770fe21bf429f4831847603ac1df883107ca20cc21e882310761cb639687a783ca008408486e50322012c3d3483b90460e1c3fc836e9067165c37c82f3108120c611d80eb053e0f6c14e859710530d0440a482385d6205e1c2836c8f7b17041b7472d8e5a1e2c003472d87ee1d6440b423b847605e407583bf0f7a208c15183e50df2210404d803505d608fc0a888290e59208e14f87df8fc21f7c12385470a7e099429e47df8a9615541a1854c8f7b08ec0bc84a101d60efc3de82a307ca1be41a28841013600ec17583370d911ef611d83bf028e0b24163883707520e1c1c28099047e1b240a884bf03c60fdc02c875903991b362ae8651055e0ae232fc2170a71186e04a861a811f023c009809105460b2416383a28b0f161c2b742a78106001a075c2a701d6197c00e86830c0a0b9434d848b08520b241638487094a0e1c366836e8cbf0a9c32f87bd1046122c24387df07320de41a4884101360b9400b8151018e1de2411c65f055208f4009801506e6212c04747bd8cbe0a9c07583df109e0a6c24387eb0949008e01180068ec307843d2465f90660de4075845f904a1242203c08f0f160c641b842a7880e0a9c1c3883106de0b2416386cc854f03ac153840708be0de41c283df05920084306823d00420d2406386578c1a0b9442e83f70266214a306c3f502f60fea22fc36d0fbe08f2203c2a701d6051c22f83df05921d843de883b003a006c05d80b10896183400386571046127c1bc83f702a205341408349006a101a32bc01b02860fda306c29b06f2197c1fb80170cca208c1a4803d0e0a101e24a860d0cae149c2038584907703ac15387610c660e2417583f4905304cc08280068f7b0aa411e8013002a2132082c10501c91d8607582a707be1d8414d82c90f79208e2bf8573101b10d42d3406f80de01c40f880dc8ff3006c22580888f7b0db417583490fbe21241f9c01b08950ece27283b2854f03ac0a3845f054e0fcc16483de8f6f03c40dc47b589420e9c05580d88c1b20d42aa82ab8c02154a153c2a9054e0aac11e801305920db41b986830ec6) (ReplayFast.packedGroup 6 0x111c1f284db014603b406f84870f82122c24d8229034a005c19682fd05ba1cc407c40bd87b2000c02883c90bb2136c38c80c701da037c243848b08ce116c2348229002e0bf416e80f903fe0dbc05e83888237125437f882081f308340c1808b0041031e1ec80510006028e1e485d901f2056c2454051818e01441b587c5014610f417682e50236190a1b5c00300a2031c1e4858b06d603b43c9436b8006001c0c7c2ed051a0fd418b843c818f014410180c700060f24077858b01ee063a063c0510406031a0a4c36f06da02141708016818f031c0a484bd01d2162c0c7c36f010a005c22c80068293031c00180f30791031e028816107ca000c06383c909b619841e484db02c20834102808506d605243c382fd06160cb41cf8020818f058400180c701160f2426d820c818f12f4001805107ca063c07c800109b6081410680950292005c27380c6829712d436140c7841e03e406f84db07ca111c1d28021030609cc13880c70295139e1a5870f068d052e412814b0fa212421d2c0030749063e26d815b031d13861298204897b000c1e443e3874209d41d143a5864a0b7417e40c7874e0b2c1d2405187c601441ec8003097a0f2407b83790b56091406380850446081a25ec4e107ee10bc2e043e380a20f8c13784a98042022c1b743e3888a12f2137c2eb08860fd2075c681041901460288379092210ec27c405180a20f5c0754147868e0d2c01d836881d703ac27c4051828e000c1b7858b06da0d1c1a5808b05ae0d74028868109f20ebc21d85a30dfe0fb407f8245025a07340da8204828f0f5c0a3826e858f05dc0e6426f81d615bc1bd826e81d710ec2d380ea83871bcc103414787ae0f6400181c306ce0cc43c381470d660dba144c6b7002d070e1ec80030b160f241b6836f010a070c07b80ef002e0b8400341c389b605240c7c20502c3091437f84f88293056c12141478792094c07b874c824300840458374823b0dec24c405f8b661542001c05f0512000c1b640618b4620aa001c05f0512000c0c7806106e61a0c3f9406180be0a241b9818f000618dc04880cb10821a0c0a3811d00c2048425083df05920b1c14883a9095104860018637012200443858379000a048407d873d02c104860a4849f024105261c2802103220522030c14700be063c144868301960dcc001870b0c6e024408e806107c61c040e183dd03be21621f1c49d070a1af414041c387c606740a4c1e504f50476002800305120dcc31b801102920244341870b05260a640e1811c82c30c6c2e882be823b111c1f28161004201840c8827b023a060a0e1c299000a000c14483730c6e00440a480910d061c2c0b0802100c20654140827b08b6070c0c1418f80be0a241b98085031e139c0658587051e086a2c3c05f05120dcc042865f031d139e14b865e831f063c02f82890196080a1e7c49904df15742ed8566829b0534102418f80be0a241b98683019620e4042814705260a6414b801702c20084098818f06f21244217826f0305032e34180cb0c1a0082063c0c70c31046e273836b0c62083409c813f002e026c003873b1005017e1e7811b00be051c2da83790c7a161a321c43d0c7b0dac10345b5879e046c02f814709ce0bcc1b5863109ce0dac10685b5027202ec0038017013600a22dac4e706d6083409f880a89cf0dcc10083fa879f046c02f879302720dbc045836d05d6051c102858b02b6001c321863d0041086e3bd83b68237046c41c805f09ce046c0a386b9026a08140ad87d7043603fc32b421b8ef61f6424783ce8237017c1df84e702360f5c10d848b044e08a431f880906e60804072826f81fe168c137421b877e139c08d805f028e16d432d83730d061b3409a820502ae086c09d830b06320e143ea46cd810a18fc366416186f20582366c37902c204ea2dac6b90cae03fc2da45cb855e129c23b83d08b6b168c27c411b80be139c1df814702361f0424582270d720e141c3813a82370efc08d83db0b6a1ae41bc865b06e61a0c042801705421e242e58161870a058235cc36d06de0bcc359c085002d16d63c4865682370efc1f2829f053a080c1f2836f010a005c09a8657040a03fc107821b094220dc41285b50235139e02f84e70cb6156a32fc65f002d1986045820c8cbf089c2454657826a03921b3c49d06cd04ce09985688c6305041064605837e01ac0dc445d8e5211722f9c5a70add0ece3bd83b28b971fdc0104587818e0fd209dc0210276042c072414b82c21f3c2cf814a88bb1c7c003443d87ea1834225439f803e18c2128c6010a8107263d68605003a0722109c60d019617ca099c57f06ee15c2075c5590bde15ba044c2130cbe149a02fc13301d6017c243848b04a2117404482a10db210a425283d908790e5e2a187dd0a7502261288809072e0d4442280890fca20b419d854a811302242c3882d073e14ea2c3c39f0a91117609980eb00be121c2458251092e126c203c82509260844415413381d6017c2458251077e051c22e83d9080e0a84243848b0852129441d80cb021e04cc269c53b0a8a008421a82af02c60d4c1c083830967040c1e94133890e122c21484a5107604ca0d5c12d103d04ce21486d90196083c353837906de02540108771002e04cc0e78779085e17ec0d5852888c31a8c248445d890e122c12883e508c20bcc36c86fa84a3)) (q (ReplayFast.packedGroup 6 0x44a174c01f05d1134e0f8875c898f104c1e244bd881609ba1f9c41307860fcc1e2447b85ea10aa233c0f50e891176077871a87e7202419ac60d0e120fea191c573066a15b2020c3230ac90096012809300810a1613f828504b2068219bc01d07e50c1e18382f1066d0946128854488b3037c003444785ba0db221cc5b7091510c607a86f8885b154c25b854e81730ebc21840af815e02e4039442183d62042204c19704f50fb606a83a681970bb406543cf90820d2a1dec58909110e96399836e871f20941c7439d8a4e075428140bb81760e220a1c567028612621c7c7cf09210dae1af8346869f056c0ab8122866b18042b84097812e02640dd43238ad218042b543058c06121a181c35f0e4d07ee0a8848a80ef01dc0fd42b78a7e069c29742b186f61562153c66d0a4d09ae2ce857884d303c43a24211812607fe34d834a83fb1b6424441f9887e0ac41e641f7898e10220e2c10d039904ee3c38253027506ae197829b05f9063e36c848a830f135c191414b892a029c25d413b840e0814042813a82870dec2b1413b8272005a08cc14f0e85036624b878c80c302ac04880d88007000c2ee4051887205e43a2402983ae076427f40278876150a001c003004e018420983c90052014408c810f07b603d407480f30eea0b9433d87eb002e02543ba82eb0f7a10bc33586a307ee050c00d84ab09a50466001802700c2104c1e4802900a20f9408c813b09b60fec17287ea827708bc33d41198826122c24384a50ce620a40ad841301de1b6404ec2e50ee90186013800300c2046404e80f50e8a08dc2d783c88233077c11781b9077a122a04ec061005220940288027107a09b41bc882b075e02741ff85af077a08dc0df809306e20b5c1f4409d80a200a4136882b107a0f940308825004e000c24586d9090e129419682fd05ae0ebc1f685a902d20d3c23d81f7029604ba030c02900a2009c030809d04d2126c1ed882504da117c122837902320ffc1b682d702760ebc1f4413b8af615bc32884508233000c2458233027604641e4413b8e0a1d8c1b7409d80c20144014826d10560ebc1ed8279104a17b2030c02900a2009c1f2806107fe04ec412831b08a6027428a81870a71018615b8061027709a424d82bf063619dc081c74b0a7d0186412864709160afc18d8491041e09b404e80a900c205ac28a8539075e0f340c38653060609ac256838f0d5d031e063845e80a3009c02885af045202140148413104a1cc410340c786f20dba014c02700061074028802902760f2407b80ef0eea19ec17286d8817b0dec2a64029804e1aec20e805107b2000c01486770a86047429f4029883a0f2405e8486804f040c0148003004e0784063816181ea1b1c1e440c781ea1d1410783db0006173c3e54027838a040c0638029004e0f92071c04b000d009e15b800303f206ac2bf84350926091441781df02c2063c07183c9039a03bc00380270f7906ae00181fd085e07fc0c783c907ea03dc07782e5002e06ac00386a70062203a0d5c42f06f206aa0ffc3ff077a105418287e90d4506ae0c783c907ea03dc07781aa83fb000c24985fb09220914126824f06f207fc0fe83ff031e0f2407b80ef0eea06ae17281ab002d07fe1bc80030aa6077c0b0818f01c60f240e680ef0c52001a0fcc26d09fa117c127824d104a0adc27d81f903fb11fc22882ff071a1bc425684d683f3100c27c41c5818e13b20b0c3bd0d89040e063810307b61bea071c6f501c6042c40e4103818e00a40e283e50206043c0b081f90ac215fc0d2c4350cde06920b0c49302c2069c33541f98006031c01481c507ca040c0fc8491036219aa0fcc10f06f2123c39781fd0dce0ffc1e4836d06de03a407982e503f2001a0fec1fd0a55040e087853b0a8a10d4249849101520abc1c083d302d6040a0fec381034907e6041801682c3124c335865d042a1b9c1ff8160838b031c01484470df60f6c02a83db104a124c12282470f661f2c22f805f034e0854373837907fe000c1b6836f00ee07f409683c901d2046408f8705030602cc013802105ce001a02ac53b0a8a18bc2a140298006015409d840b0792031c1eb80f7081603bc3ba82e5002e0bb4014849506f206ae153836e8053102c3ba82e5002e0bb40038083006200a40d581c5102209e20d5c40b0eea0b9400b82ed000e020c018802906de01141bc861082c306ac0fc4055818e04ec20583d707b213b43ab85250a32144c10a81a70cde069421783f7025a05840fe848f0cf2015430841a5855e124c1e9824d049e040a071c0e30de9058610a81a703f105260e981db0a0104ee1eb821109f1000e1dd8002818f01441ff80c70276105436e8417010a03e40b083db0292083c24085250aaa1b8c2bf416182c215842bf8435055e0d4c1bc879282c302141ff86270293187c105413b818e0144412813b085a0bd419a413b82c2054c0af8204818f01441de83bb08160f5c21080c70ba903e63c387a0818f031c1bc808501f2081c2ef86f30dbe04ea07cc09b06960f3a063c08506dd028e157856080a3000c02880a30792176424380bd031e031c33d8229002e0b9422e40c782b619ea05ec3d908b6136c1fb40a380a2000c1e480bd104a028c07480f3090e1f042458229002e031c00385c10b15031e0a482e1073a1afa051c05100060f242ec80bd104a) (ReplayFast.packedGroup 6 0x104c205811307fe042c07280ef0fe202241f7836d0e660c6a044c18504b2022424041858306061424086e104290416074810482770bb414c83ce825b097401041138dba02142c4808504ba008412f820d07e201fa063c0d706c20e8a049c12d0a6a08bc089847909160ffc1da85770cf616bc04980c6825b069c2a282530dde087c245812d083204ea096c3ff025a20942db4177807612fa0bac0130c2a063a0a6c09b02b606dc11c40cb85561552027c489060a0d22025c04f000d010e1eb85868003144c0ea84ff0c8e073c33b851504a6010c000804b0bae07340bb810c8087010c28e86470cee1454129837b029a05d43d080850402032c24c8520840316fc20785d50a4a148431a851e82eb010c28e86470cee14541078787043e14940ba848107fe080417282f30a42101428f8003078508061ff836d06e61a0c1c4830b0632080417e83f90542068629084050a3d05d637e851a82e30a641e440cb86ae032c003414d808614741bd867c8087144c0ea84ff0c8e073c06b804309361274292833f0cc614540a6820f043a1e1c29186010a3e167c29082e50dba084a0a6c27b029a05c40d0404389fe035c2898043067e0a0c13f818502ae06840ba833f0a46198c28a821f0a4a16d421a87ed0a410cfe12986630a29010e27f80d705e20cfc010825b009a09fc0e6839106c20d74007806d0136010c000810c8723035c3898796867f035c17bc32b070a0e9a178c1950f5d0b6e01b81e3037500c6018800685a301640dc42cd8ee61a0a12ec25d0ded098600e801f04c1036e04b80da85930504105424d8882093424942bd893a0fb207bc3c5078603dc1508016856b00f41a440fb82ba03ea12bc3b909ed07ae12b802080cf07ac320859700cd0a3e17d834a84e30bc41fa407f80fe0dca134c0d706c218b2120c27f0506186c120416f892205bc24a423d83e216e20e0c2fb068d06be1a3834905f611220cbc21f027610642454191872213041c9411f865a0b3208ac35d0ce1037601e871480df026405580dc80cf1edc00b405981ee005a016c0170b5e1872011c2f7035e0d7c011806f045e045416482c1005a09a400b402d83e2044c372802d00b2001c033822f03e21f4c08f827b04b60b6c010411580de08bc17b81af06be008c0f88009047a065c0c8801704e200b402c80070382181408a825b039909c60f88112847b01bc26d82f709a603c400b81f1001204a4037822f035e00b4033845904ea0b440e0c28f00420acc0e0406f835e0d7c1b081f100de0ab411e8431056a0674138875a856b0104191833b067e1a2c1bb87d0847b06bc03782bd05820ab41b081f10012019c11e8581076606dc15a82b300420b44094819d093e096c13f42d1822a0b421d9c35f06c207c4004812704e303fc2e485ec80df01bc0e3c3db0c6d01be0d7806f00ce00b417b835f06c207c4004800304e204a426980df036e071c24f84dc80df000c03742f7804607c401b80d30aad0b4612d85fe84e306741a08040847b008c00481f100da064413a81b709a5071e0f880090ca6005c004832f059e0a3c00341af804618b40d780cd047906be0d781c704e2065c223801684e3008c00481f100e2000c01681c70252134c06f800701e20acc3d58016835f00240d780030c8906be00480230c5a03340d78388847b1b9401041c783e200dc02dc0d30c45008e001802280b3039c11787ba8047013402d81f10012008c138805900420acc025823c80b307c400483b28047016c0f88009005a00dc02c82f70046071c16882b300420ece0c885aa85ef001411e41c780460a3c2cb8017032e071a0e0c325059d016e0f8805b08620d7c1b0804507660bdc0e0820f045e010419186fd0ea90ece0ce83dd09a60bde07a835f00b60d84022842107660bda210c05b09b50ece1ee806e85ef01043338322838f04a40e3827a84eb007c00d81910252171413d427183e2002431182d305a2034c17b85970f52005a11ec0070397039c083812680df07c400481bb037a1084073806f02520644138806d009a0084025800705661eaa037c1f1001201bc0e5806c80df07c40de811501ce06ec116822b0432108408983c70012035c0668275039601bc084866500420c9411e82cf062e0ff42c883b2847b08f417d877508ea0eca34ac0f70789145e28b81db0a09053e0a781448cf3165407980168c53122431484868cdb07a400481928cd70024143462d83e218b21b5c36b0d29198607783c8842b15fc29a82150a89197e20887928c43065c3104653833203c409546518b5e005c245815b0789190e100858f091518f60cc812b02ba11ba31bc1ef078d18a630a86b08c4b1b5c24445ff819a17fa30fc787040918661ff83c309c915b62b6820c882304e420883f68c1b04d410545ed8aca1efc345417182e208122efc58b0a2116de1f5857a8b6b04fc30b458b8a1e180428541218242022c2c58631000d048600d801d024116ce29b87650a61064e0c985ab821204a22d4c4050a650ce616982d105ee0ce21dec3bd090d162617583728b0f107c30e4579802203dc2ca457184421c740dd80f7006e005a2b6c6cf02890486176812085570aac2a7456987b60f1a28cc1e90f4913b60cb80f309a5139e1b083330c4901be004806e87ab126c37483d5085101be1af806e82030ebc08044db83be)))) (q (q (ReplayFast.packedGroup 6 0x24055c01d0d1a0d7c1a0854a813f007c3368045009a0084041c329017a0d54109835f0a95007e0048155025202f43ce8173003e1464022835506b2152c156835f067100ae29481d90a021a44041802b0a55020e041852f039e1a4430880450e0d020e34880ff0106172c29540838a52076428086910057020c34c401b83a20754282804d017a153404f801b0c8e073c024854901560d7c2a5833b0056153c1d5864d0a720474137855080930abc1a98049087e1104059402b867a0f642a6811d0aa2131c34380e900560a5c14e82f30ab60fca015c3d9098e03a4343841d009a19e4064802b0f0a0fca015c2930056155a055c3dd0cda0024090854d016202f4109831d06520e5401080c1009a02bc05580be842700241ee821305a6007415685f50d1904861ee866d001209da041c64707ba19b400481cf01060484132827780e60ccc273849700420c541d04265839e191c041812100120f74297837b01620244132811d0a66103413b852d050e084c16a801d08860a44346873f01c50a1e197878484ef0cf434582ad0e5e1d7a132c26504ed04861b08691024209de24c853282430d7c29683610d22191c1ee866d02420d54022826f881a09bc010825f01160c341b94265881a010c3c2412186c2024634882a6810714a4167808306c20d7c048852e8107020c090409184ca14b2041c0910c8e00241ee81cf010614bc05885a7085e197a041c0910c8e0f743368009039e01cc19984e70106008431e83150f250486048864707ba19b400481cf054e0de434880730666139c01082d505660c3c22384bd0fb60aa2041c42f0a52024424984910bf609141bc8527024200843bf82eb0b66020c38f8768812314cc16780910a6a09dc05c40918a6614a416781d90a02191c0e7876b05c602442f7852a8123000c00484e706660d8414382d5070a0c3c18b863d06e20e8c0488017053a015c2cc853085c7047429742cf8a6e07442aa42a586960c0c152421387ba19aa0a7c32d059d0386070814e825f084c09742db87b20f0a166c34b059a0a841e0818e833f102c1fb869f07ea02940cf42d183c61b6416d82d083d700ec3fa41ad8916083c0d64141841e0fd41fb814103d61e8216fc16b04cd09ee1fa80a508dd09d611082a1079206dc1a5425d886a10dc15784b2832309740c8427184ba0d3a135c19d04d507e619983d708d5040608083af03f21bfc24c80a904cd07ae09f813905c6008416f82e904e9037617c827081b709540f540cd804a1e82056c1df030a09ec06d80ad003604340e640718b620d3a02dc35f00b601c406680dc871b05ac1e941f183e200ac036436b86f20daa1a2c3fb07ee0cdc189875883230d1c1a4829b10a501ee03d8190864b0b341a283c886030d241a380390542194213fc2a10e8100a6014851680330064265425783be0cc419581850225033e13d846304fd01ce067804d00e5021e0438206830f0c042568186821b037c0864213896a12ba0f4c1e90cf6122c1ff825683d31924214835105ca084a02dc03903e2016a059c4b9096102ae05580b300e501c600481e900e20084084815504b5037602680dc80e300240f48325002e0c241488155020e038c0384155824e0554094432585360c9416a40b18c8a02ec1c480b100e50d5e07386f8869f001c1a4423b8476106a0f7c22f0dd106ae21181aa837b00ec0f780f503790d361ec81e1078d016602c87e8867f041c1a742d9829a0f220b2c35f069902e605c843505fe124205cc5d102ca168405485e109aa0b6405c4165886a114c0b285a2863310d40b384528487007c0f281850bc901fe045801b0d9e081c2b6807f04850c3604582070d9e0b94318807f002d06d60db81b5025509f63c3827c8617147c3008522832305bc0c8430581ea1d141ec80f5045a1652171c1410272021c03e82e3002d0b361a582a10db206fa13ac081002d09a61ae86ad00721e6a11ec153035d031e06b81e506c20f6c13480090c4613b4026823d002e026c13a8021064e191406342bb83c215a2155c0f5048109ae1ec847c84bb0a441a3418982ce062212dc5bd002d0966195830d08e611b422b424b87b206740f2812a848308bc3f3407f813601fc1768812847b0cb410ac29d05a908163b68204841b157c3e482ba83a7074c100c5af007a08dc38a41d38402074c21c42018696074e150818e8343092c2d2416d87a205b41e6419b83c61b6a038c02f00e104ee088813b03361dec18183b6833709ac0d081d30335061612c825b004104ee0c2813b03b606820cdc5a90a61061629281db0a2104ee28684050a15044e24e859704fe09f406a819b002d041606b849d0479029e05384948143092c307407b86fe02841c9404b809601ec409403586ba0d24338802e800f00d400340818102001a03dc07b000d021e0438006805700ac003402f805e001a046c08d000d037600485828113124435388048107104c205808302261b741ff849f01ba04143f885eb100e0de41228089105d0416082853f086a1144248838d08fd041637384ea81bb15fc0c2854481130dbc0f280910481020e088841308161b74089813b01ba022400380830749022636e8417104608041668021020a0222100c3f100fe1e2a06ec3ff0afe151437384810a6a083c06e41858dce14d209ec45d021700c40dd4089827a) (q (ReplayFast.packedGroup 6 0x1bc057835d022a1ab41808347005e00e41dd83bf0f121e6c0fd80e4815f01bc05b80af0caa049c175801d04ee19ec209808906f20dbc04a8651002e0f940a8810f07ee10bc225849302c609e405480d904ba154a06cc25d01f502de20380af80de02bc1ae81aa815f01bc00e8781015e19ec24580b7010a16ba037c06f06ba1ab41a3869b108201bc1ae83470c4a1a6c0da837306f20e1405c8783090a0a540d7845e8173122c11e820480df0364074801d0172054c11c841b02a2121c0db834b0f4601ba0a9c09b012a0d2c34d837281731224093869b042202e2093c84106da0e641a440d981d200741de80af01b219fa074c01d024e054c00e8629073203a405b4153803a054c057848a8373074427741538c2a00740578153002a0bec1a58681007e070a0a9c01702a6082c102868103721dda0ddc0b304761e120dbc69b07f506d634e836c835f0b94137871f005d06ae1a3830105420eec3c2409986661b241d480990d69068e3c1826b0da2122a0c8c6810346026c113803f0321068e33f82c900220642093c34706921a043d6411786f2184a074c36d0d0207fa06cc6d3010a1a6c05cc7a306dd02de1b787ad0f4502be3c182770b1a1b5c349837280df1a041b7405f81d2164a00ec01d0db2017c05b80af03c605dc02f801d0db2049c01d81b5046e08940fe80d90696108c05c87ad06da01bc3b1839f0c1601b40e68117001d02de38b84a508320b941b68373016e1b2a057c0af008d05562a8811d0a9904d6319883c81b304240d1834880bf00740d580d900be04d207dc2470a89017e00e822501f6017c1238054826b007413680fb8db20894172884101f504260aa834881f70d2c13786d4803b03ec08483030039042600e8135035e0424245817506960ffc3d680850ef60ed42ba88350dfd06be1ad8348826b00f409a81758ea616fc2454135803a0d6c09a8155908207241a34135803a0d6c138803d00fe04d4306820500c20c9c0aa401d803a03ee33d848b081a19fc01e80130e2e12940df81bb03c206dc07d401d891612240cd801d04ca0a5c252401d8916080406c817507fe12240d782350e220d2c3d18841000e0dbc17a8737003a0bba11ac23506da0dcc05b8748846b0b5c3bd882504da0fa441541af8916080406c8175091206bc38887a306da163c3608722835f122c10080d902ea122400285c703720814321815306da0e640d741b985ce205a084c48902121292093c03b024d06de0028776836b1b64112842705420b641a541ab846a08dc03f41a385ca21020c7c2e506e5042620e818f059a122c0098015036e18fa05ac50703b21522057c0af0552042400982250bb212242df84a4815f073c057802902120aa405a81b905360d1c00a8261048a09fc0e68761020e001c17081ab051a12940d182c1058606d4244427f80261d8c42082dd01760dba130c26103b202f424a42618b7614220dcc00d06d2051c03881c10542041c073804502460f7c2348486816b0a2413240af855204240e78177007602bc0cd81b901ce0d2c179829501c6204c037806d022e073405a826107120db20dcc2a9007604240bb827f015e07f4211834b05e605942a787b9066a15420b2c1d70a3a1a5c28a412785360592084c18d0372089406c82a9005204240a680f5055a0d2c0ec82f305f610b419a878e82130aa40098015039e00a403f81b901b2042421383250f35042600683df0516049c084870c855b00a407a859d0a1506e606c82a90026073c0cd81b90cfe1e3c01480f5085a076428784b70a150aa60e786d9033606ec0dc803d002e03c40144297807a16fa145c00d07be04aa144c1bb06960a6c36c428785c2001a0fec18d060612940a3848705f607f213bc26f0d020dcc1b782f30f4509be1a4834b07320bcc1b6426b8856005c1a4809b0915084633f867b042109961b48348824b048c09283dd0019097e17283fa84b7021410a863b0119085617683f484271e441fa418187ea10443c8416781920602067c5d501a60874067401986fe0df4247845502ce006404f41f1846600b20c4c29f07b616040c441d58cea011a0e5c5350d2217aa0c5c1d50a1e2034284418986d6117a0c0c607030105fe0f1857082fb0034310801682f712741958313057a0a220b9c49d04d505b60ca817f08e105a60ca817b08e105561c283a282970ccc2fc412f85161a22090c0430af21e5208fc293005a034c0f840e982d204ba064c299078503061978214817f1a0434240b98cb60bcc34d817d06de063c162809509c502ce1af85bc816315b41cf836e815f08940cd40ab835207541ce81b10a21013e1ae804e814f0e0c0538610813f06240c54083880602e2027c497009d01fe1ad825a809b0f6433c404583c2072a015c3db09d9007e1ad811e8037105c34a4003803600ac0e880030a921a8421f801b00560744001854903aa0abc30884a708ee05b40a5401b8056074405e40038006191c01581d103aa14140e7801f0212006c022804d004202f404184608037006c015864703a207542828009039e02aa00dc01f0c8e0424010802b03a202f42308647003e041c01581d100360b3c0d8807f04be14e203fc2cf036201fc29c401f8056074432381d50a0a073c00f866d013e073405780210036097c16781b10a7102be0e78647005607440ea8505013e) (ReplayFast.packedGroup 6 0x148201cc56f02021472013c633092212540b785d3004e102c34f853b014e099a019c03f016500be2ee802f015e00cc29785a7085e067c3b54033805e02bc2ee804d007200cc0404039809a00bc05785dd0362021405783d90066046c0aa82450b0a0ffc0b38607019201a2019c3d908161a1c1e280390c0e032415080f30efe005c019804a810b0e6c09a842f033d013601785dd07b20a7c343804d0103034c24c80b2809b0f6414f868702aa16141ff869e805f17741ec819d005e14bc2d3842f0ed6102c34f827a805f06742ee83d9005e034c24c8491016610bc205846f0d3e0c7404780a3057100be2ee83d9022a00bc2e680430baa021407c402f805e045c12981e5033a0f6400683690252064c12580df01c20d1c15082990f0e01340408208805f094c0f283d9019e181c06480e3005e204c1e180810542013208bc3d908161a1c30380c90542013404080f8822b067413183d9036214fc2f3803f0a86102c343860701920a842e6804d0066012c3bf827a807f1bfc24c803f0b4502ae027801d104604b2000c0010155042600086a4814700040514103800204ea07dc0010bbd03a600088068197000406540e58002186206dc0010cb90106000804081b30004191405180020142069c0010fa103460008132818700043fd40bf8002139205ec00102f102ee00087f0817300043aa40b780021282059c0010af902c6000849e815f000425140a580021552050c0010a210266000856a812b00042bf4093800215ca047c0010ac1021e000823e80fb000429240758002151a032c36d00ee0b9403240738b0a19bc050824903ee12ba037c37906e901ae00e818f01f1019609f861e807311ac05283f4806f021c010400381aa000a016c49d03ce035c1ae82f105ee01cc010402b80020d0c29b401d810a103c0374019800213f2001c21d0031000600083510005006606d8280801307b4069803700e9000600185dd0002002411782d1084e122a004c5dd003a002400c838e801300742ee80090122006600184130cf610a4118823305ca00e421e8337103618aa004c01d00321774004856f005a0252004c01d00021774209806b005614fc08780090d5619642ac8493049e097200cc0010bba19d410680010bba19d400e808f00ca006433b8103057d00662ee808f003a000c131810f03120062032c7c100ca16ba015c01d0cee01ac29f4009800600ac1ed80090c0e0f0c08f829301c500062ee8003000201f411781df0126074c33d87e30c9e15ea03ec0010bba007403e802d063501f6000801d0bba02641c740018bba007400180b100020aac26d824103be0094077837306de0c4405d839f030a0712016c00309b202142d787c0800300b40008046805b02cc00e80b10bba01f4016880d0ade02562b182b7075e16b203ec0b3021e00740018263003302bc13685eb00320c7c278402d87b6000c0f2821f04a6136404a80d1048610240a2802d020e01f42fb87048167177403586fb013301ac00181e501660f6c26380f3013102ce2098487001a19ec0018429046209cc12f82e50cca0cd409140b18bba074c04785dd003a02c408488250b820dbc340868e8163000c05f84d8815f15bc3178558813307c433d40958006094c377409186f6117a047c1e90005023618f801880ef18ac254406b832e000a000c1490001007600183d50006192c0358077011e00743348530803b1dec001849b003a159419d864d011a150200ec0030936007419d84b70acd0076001864d003a1d442a1408f8aee1f8c29a808f0af50076200801c811f000c24d83ad0ece069c2a2821f091902363a8800280ef07bc001406b8006126c3a8864b090e0f54244815f08f610a4420828e80c7176c0d08187072a030c25d405f85c20bf2027c08b070e0dba01fc0a905bd00e620d82128007000c088401d8ba21aa421982ff0152017a001c4ef00c600e401f841d003a013c001848b041e06ca031c063009e00740484063809e00e401f801d083a01ac3b585330bde1a7c295403f809e00e425286550f0200fc12387e0807f150c2a28433022e124201cc01d009e000c01c803f0b360a9a01fc3790d2202f4319836f048e01da01cc04f0072018c3e1806b003a02343c18229053602cc1a58681007e02c2046c175010a081a035c3bd012a1292034c08d073e15b2031c01d06f20dbc04281750f060a6c1b5403980720264031804f003a1ce4206848b041e054c11c84e302a2056c0db834b068e0da4034806b07fa116c09586770a4e000c0d94039809e0264084836900c600e41a5869b011d00e600e804f000600e42df883d0d2218cc0d381ac8133018c10d8095881a122c3c182e506e601be12d808b0efd019604287ad06960d1c01c836880c7018c02784a500ca122424381530835019600e862880c7013c25283bd0406184a027c063009e018c03786bb00c901be24b835b0131019603180650d361c6400e83730d6a131404a842504710196031834b0d6a180c2624063803a01bc031835b068e0a441a48065007200bc03f80af0cfe106c09b814d068a0392057c06f06b60074031810880cb0d2400e868106de0de4044406386b60d1c148829b069219cc3c1848b015e06ec01781a304d602e40ae8159064e0e141b683a3025e019403182d30e8e0f82057c3470536064434081a280df))) (q (q (ReplayFast.packedGroup 6 0xa840e0801a8057000400e80230012003408780d907be0114026836901b60d0c020807100cd008e00082bb0002002406c837b08be04241a1804100ce0a6c17283ce803b0004004802300a6043c00e8467037a083c015804d0cb21bf403c401d80020024011805301b20074015402180fa076c05040098012004c0108037005204440c68000806f044400480210002004c0e7818d006e1d3c05a4037800206341ad8271056a041c073807f03320492010c009002600dc01080a503ae01f2010c009006e001400981650a9a0d0c2a540058002004c01481cf0076066c0bb815b010e025c00286750f32003c010806c800b00040098029033602f401d81cf09be00141524037822200040048013069a005c27781d90a061a5c284401780020c0c0cd8177017a03c40a9801680630004009819b02ee083c2cb811909020ffc12f8102803b007408782630026014c0ee84cd099e130c018804b0dd603142e1824d095900c60008023033605dc107822b01ce12040a383ff00ae1a6c3ba402f8a3a076c284402186960a640714013822200042ee8013004202dc0448379005e19cc0c6836d06de0c1c03083a6805f1f3c21a839a8043044400080210bba004c057839b085e10ec0cf8844802b0a8400a841500fe006a009c01302220004010c18d008d006e00080f7079203d41f240138002002405885dd006a01640888001054207540a3401180020a841a583470b9a1984165805f000d002600085dd0012127412b80110026175400d836706f20e141c38491030a0084217819502da05a40c14013800212740ef801301aa044c17b81848037000418280390016006c1eb8257093a175402c814b03f20a740ca814f05fa0c3c22640118002095c0ef86410baa0164150866105fa0a1c1a540098002077c2ee8305006e00bc00783630086102c0048609007e004411687750e4a0bb4018403f800200cc02c40098002002401f40438682050a01fc00100b2077c01982e510821e62017c3d700720d9400580c1000200e400583d703be165c02c87e9027a0a4c16a8309005e0f0a00dc00103be0f5c22e801b0d0e010c00b82930b2e042a01cc00103be0f5c09040378002077c32085d500b20a8434f8146806b00040ef8011045a025c23382848067005436e809c805f1194056402780020d6c138401d8352000600c8001003a06e4275401d89d6007400084ee803b085c0d940038cea1772000c033000202ec00080270006025400e80db01d2124421b80a903e60254131802e804f0004001809500ea043c00e838b04c6036c2488493049a02a421b81a5095a132426b8321004d00ce0f980030002025400e826301b6124424980a9086e00be01f80350165000600084ea804f027c22a4001804e00042748033003a00bc2ee4001804e00cc00e8003086a00dc2f58383070213a413181b10002031c249853b0092099a01bc1b104a100d612281f304c600d4133831907fe208c21e802105ca022c07c40278066009c2d08083086a12441bc824500ca13e2017c5a10106043c0178435092202a41bc824500ca19cc2ae87cd02d6097201ac1f302c616d413385fc8067000c27d401d8006072c001801d0316011c00ec4f5003a014c1318033101a000c06887cf00f500ce40680030bba1f3c22f8491085e00e200ec003003a203418d401d8006072c001801d104a020422f87cf010617ca00ec5dd0006043c019801d006e01342178659007200d402e404d8fc2124405487cf05620974024c2af071900e61298617027200e420a82a105ca037417e40398d6603e201bc01d07b6016c01740358e560ddc1ff8141090500ce001802d81b6034c248401d821e000c131801d0362151429f853b0b4202342f5401d87b6016c016400389d6007400184e9037200cc24e819d039e17740b9800104a609f2019c49d033a041406b818504b20f642ee402d8362012c29f402b81a6023c05380488007000c08840278b3613aa001c003003a17743398027015600b4015852b0ed617bc299402d811e030c2f780b2805702ac02383b1089e00d413480ed0cae03fc2d180730aa1009e001801d0bba19cc1d8844f09d600b401583e7004d00b605284ab00e9009e0d880730a71000e00c801d0bba19cc0138003005a1d3c295402d8ce600cc01540038ce6003c24e8037009e00840ca8003005a094c24e85d500720cc4150816901d60d2a01cc787002e04c4102403786560e1415e836d0baa0b740bd40338ce601ac0d8874f0a75009e00e80270bb900ae0d88396804f06741ec81730ce6079401380d701aa05f2013c49d05ee0614141401d89ea009c01b8263005619dc2ee80330a7e007401c4033805619dc13185dd009a02ec2f3801d00650136013802b0cee0d0c13185dd0a7a146c080801d0acd00ae27a8027005600de2798343089e029412485e701a6018c05c402b804e00ac017c34100b90076129840b005e007421780f909220b94037402f803a18c41fb83f50302085409f82eb043a00da015c027005e012c026802b0a5901360d381b101a60f2c04c404b8a7a0d0c03a402f8a5e024c0d8853e804f009c057802f0cee177402584f5009a047427c404d815e067c217844509220de403b404b810a1772013c5dd005e19dc1318027009601ac01c404b8bba098c013806b0096040427c404b823a) (ReplayFast.packedGroup 4 0x560ef8000802700ec000401184460002007c2190001003607a80008017000431381ea8013000400285dd02fe107c088800104ea066a003c001007605dc0cd8119041e12041ff8057036e0d2a002c11100160014000800b0026073c0078007001203d42188467017a026c043872102ae004400682a30246058407f85a30f1d004600082bb0011001e00080130016003c0e7800901ea10c415d846700a205c401e800d000e0cfc04340098026002c00780090196076407d400f8002002c004800f0bba03d40e38051079220242688088801f000400581bd002d002e08880010036004c0e7800f00160084320801d00b2004400f800905420f9400a8055104a09b4072848103ea0fac27c401f80020d6c196801f004e19c431c80ef07c61f9a008c001003a004c0e7864100b20a840a38001003a004c004801b001e00bc0e7864100b2004436e8090803b006c009800f001200842c581db0615003e00d80090026073c001800f004600b400080090036004c0e78003001e008c00e80b107ca066c01a873501ed008e00080d70be10076004802d0062006e08880010bba119c2cb822d041e007408780090ce60a8400d83ff090201d404781a501290076000801d001202c40878013039e008c0158467006a165c1b480370c1201340198824806f)) (q (ReplayFast.packedGroup 3 0x4a003c00b0bba001c0e785dd00060014014800d0002007410782a10b9d001e00281cf0006003c00d801704a61e8427080070e060b1c07040158aa2020c2a940138f5a0b6a005c003008d0026002800f000603340164007800a001c00780030056005412987a1021a1c0c0e6400784aa04fc0174003803204440048005004e007c009800306960a840034009800a009c00f802300260024006800b006202fc1a582e5052a156a000c467000100ce2f4800080630d5c000402f8dda0002016c725000100ae3f38000804f066c000402382ee0002010c4310001007e1108000803b1c74000401b81fa000200bc5e30001) (ReplayFast.packedGroup 1 0x32001c00585dd000600240148021000a00940e7800d003a00040c7878f002a020c0ec850e8003000400885d50066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2430203 : (runProg 6 (evenMask 217) (s2430203,get4 s2430203 0) p2430203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h44 h45 h51 h52 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u43 := (R (R u2 Z3919 2) u107 107)
  have u109 := (R (R u2 Z3921 2) u45 45)
  have u60 := (R (R u2 Z3933 2) u124 124)
  have u63 := (R (R u2 Z3937 2) u127 127)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2430203 := ⟨⟨⟨⟨⟨(R u65 Z31 65),Z1462,Z2754,(R u65 Z31 65)⟩,⟨Z612,Z1637,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z612⟩,⟨(R u51 Z905 51),(R u7 Z1968 7),Z4016,(R u51 Z905 51)⟩,⟨(R u71 Z1156 71),(R u63 (R u43 Z2399 43) 63),(R u71 Z1156 71),(R u71 Z1156 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1512,Z2792,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z694 7),Z1736,(R (R Z3312 u124 124) u127 127),(R u7 Z694 7)⟩,⟨Z995,(R (R Z2033 u8 8) u38 38),Z4043,Z995⟩,⟨(R Z1212 u72 72),(R Z2482 u110 110),(R Z1212 u72 72),(R Z1212 u72 72)⟩⟩,⟨⟨(R Z469 u66 66),Z1532,(R u63 (R u51 Z2824 51) 63),(R Z469 u66 66)⟩,⟨Z739,Z1833,Z3472,Z739⟩,⟨Z1048,(R (R (R (R (R Z2141 u10 10) u34 34) u44 44) u58 58) u170 170),Z4083,Z1048⟩,⟨(R Z1321 u122 122),Z2586,(R Z1321 u122 122),(R Z1321 u122 122)⟩⟩,⟨⟨Z562,(R Z1584 u127 127),Z2896,Z562⟩,⟨(R u65 Z824 65),(R u109 Z1883 109),Z3854,(R u65 Z824 65)⟩,⟨Z1105,Z2267,Z4111,Z1105⟩,⟨(R u91 Z1403 91),(R (R Z2695 u115 115) u124 124),(R u91 Z1403 91),(R u91 Z1403 91)⟩⟩⟩,⟨⟨⟨Z187,(R Z1478 u125 125),(R (R Z2776 u22 22) u38 38),Z187⟩,⟨(R u109 Z619 109),(R u65 Z1673 65),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u109 Z619 109)⟩,⟨(R u91 Z929 91),(R u71 Z1991 71),Z4024,(R u91 Z929 91)⟩,⟨(R (R Z1184 u8 8) u22 22),(R (R Z2433 u107 107) u127 127),(R (R Z1184 u8 8) u22 22),(R (R Z1184 u8 8) u22 22)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1517,Z2797,(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z706 7),(R Z1744 u66 66),Z3322,(R u7 Z706 7)⟩,⟨Z1002,Z2043,Z4050,Z1002⟩,⟨Z1269,(R Z2487 u110 110),Z1269,Z1269⟩⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),(R u63 Z1543 63),(R (R Z2854 u115 115) u127 127),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,⟨Z766,Z1839,Z3545,Z766⟩,⟨(R Z1055 u69 69),(R (R (R Z2166 u105 105) u110 110) u122 122),Z4090,(R Z1055 u69 69)⟩,⟨(R u123 (R u91 Z1366 91) 123),(R (R Z2592 u113 113) u122 122),(R u123 (R u91 Z1366 91) 123),(R u123 (R u91 Z1366 91) 123)⟩⟩,⟨⟨Z568,Z1601,Z2903,Z568⟩,⟨Z875,Z1890,(R u2 Z3905 2),Z875⟩,⟨(R u7 Z1124 7),(R (R Z2274 u107 107) u124 124),Z4119,(R u7 Z1124 7)⟩,⟨(R u91 Z1409 91),(R (R Z2721 u61 61) u181 181),(R u91 Z1409 91),(R u91 Z1409 91)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1482,Z2783,(R u70 Z277 70)⟩,⟨(R u70 Z661 70),Z1721,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z661 70)⟩,⟨(R (R (R (R Z975 u4 4) u18 18) u52 52) u148 148),(R u71 Z1999 71),Z4030,(R (R (R (R Z975 u4 4) u18 18) u52 52) u148 148)⟩,⟨Z1194,(R (R (R Z2456 u44 44) u64 64) u176 176),Z1194,Z1194⟩⟩,⟨⟨Z453,Z1522,(R u51 Z2807 51),Z453⟩,⟨(R u71 Z721 71),(R u51 (R u43 Z1763 43) 51),Z3385,(R u71 Z721 71)⟩,⟨Z1032,Z2051,Z4056,Z1032⟩,⟨(R (R (R (R Z1294 u10 10) u18 18) u58 58) u154 154),Z2541,(R (R (R (R Z1294 u10 10) u18 18) u58 58) u154 154),(R (R (R (R Z1294 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R Z1555 u27 27),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z522 u67 67) u107 107)⟩,⟨Z775,Z1849,Z3606,Z775⟩,⟨(R u70 Z1091 70),(R u43 Z2188 43),Z4097,(R u70 Z1091 70)⟩,⟨(R u60 Z1388 60),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),(R u60 Z1388 60),(R u60 Z1388 60)⟩⟩,⟨⟨Z577,Z1627,Z2909,Z577⟩,⟨Z882,(R u70 Z1935 70),(R u2 Z3915 2),Z882⟩,⟨(R u71 Z1139 71),(R (R (R u109 Z2326 109) u110 110) u125 125),Z4143,(R u71 Z1139 71)⟩,⟨Z1418,Z2736,Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1508,Z2787,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z673 70),Z1727,Z3305,(R u70 Z673 70)⟩,⟨Z981,(R u71 Z2004 71),Z4036,Z981⟩,⟨Z1202,Z2467,Z1202,Z1202⟩⟩,⟨⟨Z460,Z1528,(R u63 Z2815 63),Z460⟩,⟨(R u71 Z729 71),(R (R (R (R Z1820 u34 34) u44 44) u52 52) u164 164),Z3425,(R u71 Z729 71)⟩,⟨Z1039,(R Z2061 u72 72),Z4077,Z1039⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R (R (R (R Z2567 u18 18) u34 34) u52 52) u58 58) u178 178),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z554,(R u91 Z1565 91),Z2888,Z554⟩,⟨(R Z786 u72 72),(R (R (R (R Z1874 u5 5) u33 33) u38 38) u45 45),Z3756,(R Z786 u72 72)⟩,⟨(R u70 Z1099 70),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z4105,(R u70 Z1099 70)⟩,⟨(R u60 Z1394 60),Z2686,(R u60 Z1394 60),(R u60 Z1394 60)⟩⟩,⟨⟨(R (R (R (R Z602 u5 5) u9 9) u14 14) u45 45),Z1633,(R u57 Z2927 57),(R (R (R (R Z602 u5 5) u9 9) u14 14) u45 45)⟩,⟨(R Z892 u66 66),(R u70 Z1947 70),(R u2 Z3929 2),(R Z892 u66 66)⟩,⟨(R u71 Z1150 71),Z2382,Z4151,(R u71 Z1150 71)⟩,⟨(R (R Z1450 u61 61) u157 157),(R Z2750 u125 125),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1468,Z2755,(R u65 Z32 65)⟩,⟨(R u109 Z613 109),Z1638,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u109 Z613 109)⟩,⟨(R (R (R Z919 u3 3) u17 17) u27 27),(R u7 Z1976 7),Z4018,(R (R (R Z919 u3 3) u17 17) u27 27)⟩,⟨Z1158,(R u63 (R u43 Z2401 43) 63),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z396 65),Z1513,Z2793,(R u65 Z396 65)⟩,⟨(R u7 Z695 7),(R Z1741 u66 66),(R (R Z3313 u124 124) u127 127),(R u7 Z695 7)⟩,⟨Z998,(R (R Z2034 u8 8) u38 38),Z4044,Z998⟩,⟨(R Z1213 u72 72),(R Z2483 u110 110),(R Z1213 u72 72),(R Z1213 u72 72)⟩⟩,⟨⟨(R Z472 u66 66),Z1533,Z2835,(R Z472 u66 66)⟩,⟨Z758,Z1834,Z3473,Z758⟩,⟨(R Z1051 u69 69),(R (R (R (R (R Z2143 u10 10) u34 34) u44 44) u58 58) u170 170),Z4085,(R Z1051 u69 69)⟩,⟨(R u123 (R u91 Z1357 91) 123),(R (R Z2588 u113 113) u122 122),(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩⟩,⟨⟨Z564,Z1587,Z2900,Z564⟩,⟨(R u65 Z830 65),Z1884,Z3866,(R u65 Z830 65)⟩,⟨Z1110,(R (R Z2270 u107 107) u124 124),Z4115,Z1110⟩,⟨(R u91 Z1404 91),(R (R Z2697 u115 115) u124 124),(R u91 Z1404 91),(R u91 Z1404 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1479 u89 89) u125 125),Z2780,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u109 Z622 109),(R u65 Z1679 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u109 Z622 109)⟩,⟨(R u91 Z935 91),(R u71 Z1993 71),Z4025,(R u91 Z935 91)⟩,⟨(R (R Z1189 u8 8) u22 22),Z2435,(R (R Z1189 u8 8) u22 22),(R (R Z1189 u8 8) u22 22)⟩⟩,⟨⟨Z448,Z1518,Z2802,Z448⟩,⟨(R u71 Z714 71),(R Z1745 u66 66),Z3328,(R u71 Z714 71)⟩,⟨Z1003,Z2045,Z4051,Z1003⟩,⟨(R (R (R Z1291 u18 18) u58 58) u154 154),(R u57 (R u51 Z2490 51) 57),(R (R (R Z1291 u18 18) u58 58) u154 154),(R (R (R Z1291 u18 18) u58 58) u154 154)⟩⟩,⟨⟨(R u91 Z503 91),(R u63 Z1544 63),(R (R Z2857 u115 115) u127 127),(R u91 Z503 91)⟩,⟨Z768,Z1842,Z3550,Z768⟩,⟨(R Z1056 u69 69),(R (R (R Z2168 u105 105) u110 110) u122 122),Z4091,(R Z1056 u69 69)⟩,⟨(R u123 (R u91 Z1368 91) 123),(R u51 Z2606 51),(R u123 (R u91 Z1368 91) 123),(R u123 (R u91 Z1368 91) 123)⟩⟩,⟨⟨Z569,(R (R Z1613 u64 64) u160 160),Z2906,Z569⟩,⟨Z876,(R u109 Z1892 109),(R u2 Z3907 2),Z876⟩,⟨(R u7 Z1127 7),(R u109 Z2317 109),Z4121,(R u7 Z1127 7)⟩,⟨Z1412,(R (R Z2722 u61 61) u181 181),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1485,Z2784,(R u70 Z278 70)⟩,⟨(R u70 Z664 70),Z1722,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z664 70)⟩,⟨(R (R (R (R Z977 u4 4) u18 18) u52 52) u148 148),(R u71 Z2000 71),Z4032,(R (R (R (R Z977 u4 4) u18 18) u52 52) u148 148)⟩,⟨Z1196,(R (R (R Z2458 u44 44) u64 64) u176 176),Z1196,Z1196⟩⟩,⟨⟨Z454,Z1523,(R u63 Z2808 63),Z454⟩,⟨(R u71 Z723 71),Z1773,Z3386,(R u71 Z723 71)⟩,⟨Z1034,Z2054,Z4058,Z1034⟩,⟨(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154),(R (R (R (R Z2562 u34 34) u52 52) u58 58) u178 178),(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154),(R (R (R (R Z1295 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨Z527,(R u91 Z1561 91),(R (R (R Z2881 u52 52) u64 64) u184 184),Z527⟩,⟨Z777,Z1850,Z3610,Z777⟩,⟨(R u70 Z1093 70),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z4098,(R u70 Z1093 70)⟩,⟨(R u60 Z1390 60),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R u60 Z1390 60),(R u60 Z1390 60)⟩⟩,⟨⟨Z578,Z1628,Z2910,Z578⟩,⟨Z884,(R u70 Z1938 70),(R u2 Z3917 2),Z884⟩,⟨(R u71 Z1144 71),(R (R (R u109 (R Z2327 u105 105) 109) u110 110) u125 125),Z4145,(R u71 Z1144 71)⟩,⟨Z1428,Z2742,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1509,Z2788,(R u71 Z311 71)⟩,⟨(R u70 Z676 70),Z1730,Z3306,(R u70 Z676 70)⟩,⟨Z984,Z2005,Z4037,Z984⟩,⟨Z1204,Z2468,Z1204,Z1204⟩⟩,⟨⟨Z463,Z1529,(R u63 (R u51 Z2817 51) 63),Z463⟩,⟨(R u71 Z730 71),(R (R (R (R (R Z1823 u4 4) u34 34) u44 44) u52 52) u164 164),Z3427,(R u71 Z730 71)⟩,⟨Z1041,(R u57 (R u43 Z2067 43) 57),Z4078,Z1041⟩,⟨(R (R Z1318 u89 89) u122 122),Z2579,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z557,(R u91 Z1566 91),Z2890,Z557⟩,⟨(R Z787 u72 72),Z1879,Z3811,(R Z787 u72 72)⟩,⟨(R u70 Z1100 70),Z2260,Z4106,(R u70 Z1100 70)⟩,⟨(R u60 Z1395 60),Z2689,(R u60 Z1395 60),(R u60 Z1395 60)⟩⟩,⟨⟨Z607,Z1634,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z607⟩,⟨(R Z894 u66 66),(R u70 Z1950 70),(R u2 Z3931 2),(R Z894 u66 66)⟩,⟨(R u71 Z1152 71),(R u63 (R u43 Z2388 43) 63),Z4158,(R u71 Z1152 71)⟩,⟨(R (R Z1451 u61 61) u157 157),(R (R Z2751 u113 113) u125 125),(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1476 u89 89) u125 125),Z2758,(R u65 Z33 65)⟩,⟨(R u109 Z616 109),Z1639,Z3199,(R u109 Z616 109)⟩,⟨Z925,(R u7 Z1978 7),Z4019,Z925⟩,⟨Z1163,(R u109 Z2410 109),Z1163,Z1163⟩⟩,⟨⟨(R u65 Z399 65),Z1514,Z2794,(R u65 Z399 65)⟩,⟨(R u7 Z697 7),(R Z1742 u66 66),(R (R Z3315 u124 124) u127 127),(R u7 Z697 7)⟩,⟨Z999,Z2038,Z4046,Z999⟩,⟨(R Z1215 u72 72),(R Z2484 u110 110),(R Z1215 u72 72),(R Z1215 u72 72)⟩⟩,⟨⟨Z474,Z1534,Z2836,Z474⟩,⟨(R (R Z760 u8 8) u14 14),Z1836,Z3501,(R (R Z760 u8 8) u14 14)⟩,⟨(R Z1053 u69 69),Z2158,Z4086,(R Z1053 u69 69)⟩,⟨(R u123 (R u91 Z1358 91) 123),(R (R Z2589 u113 113) u122 122),(R u123 (R u91 Z1358 91) 123),(R u123 (R u91 Z1358 91) 123)⟩⟩,⟨⟨Z565,Z1590,Z2901,Z565⟩,⟨(R (R Z840 u89 89) u113 113),(R u109 Z1886 109),Z3868,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1116 7),(R (R Z2272 u107 107) u124 124),Z4116,(R u7 Z1116 7)⟩,⟨(R u91 Z1406 91),(R (R Z2698 u115 115) u124 124),(R u91 Z1406 91),(R u91 Z1406 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1480 u89 89) u125 125),Z2781,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u109 Z625 109),(R (R Z1687 u105 105) u113 113),(R (R Z3210 u110 110) u122 122),(R u109 Z625 109)⟩,⟨(R (R Z947 u67 67) u115 115),(R u71 Z1994 71),Z4027,(R (R Z947 u67 67) u115 115)⟩,⟨Z1190,Z2437,Z1190,Z1190⟩⟩,⟨⟨Z450,Z1519,Z2803,Z450⟩,⟨(R u71 Z717 71),Z1746,Z3382,(R u71 Z717 71)⟩,⟨Z1004,Z2048,Z4052,Z1004⟩,⟨(R (R (R Z1292 u10 10) u58 58) u154 154),(R u57 Z2493 57),(R (R (R Z1292 u10 10) u58 58) u154 154),(R (R (R Z1292 u10 10) u58 58) u154 154)⟩⟩,⟨⟨(R u91 Z506 91),(R u63 Z1549 63),(R (R Z2858 u115 115) u127 127),(R u91 Z506 91)⟩,⟨Z771,Z1847,Z3581,Z771⟩,⟨(R u70 Z1086 70),(R (R Z2169 u110 110) u122 122),Z4094,(R u70 Z1086 70)⟩,⟨(R u91 (R Z1369 u89 89) 91),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩⟩,⟨⟨Z574,Z1617,Z2907,Z574⟩,⟨Z878,(R u109 Z1895 109),(R u2 Z3911 2),Z878⟩,⟨(R u7 Z1129 7),(R (R (R u109 (R Z2323 u105 105) 109) u110 110) u125 125),Z4140,(R u7 Z1129 7)⟩,⟨Z1413,(R (R Z2726 u61 61) u181 181),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1488,Z2785,(R u70 Z279 70)⟩,⟨(R u70 Z667 70),Z1724,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z667 70)⟩,⟨Z978,(R u71 Z2002 71),Z4034,Z978⟩,⟨Z1198,(R (R (R Z2460 u44 44) u64 64) u176 176),Z1198,Z1198⟩⟩,⟨⟨Z457,Z1525,(R u63 (R u51 Z2811 51) 63),Z457⟩,⟨(R u71 Z726 71),(R (R (R Z1798 u67 67) u107 107) u115 115),Z3388,(R u71 Z726 71)⟩,⟨Z1035,(R Z2059 u72 72),Z4059,Z1035⟩,⟨Z1307,(R (R (R (R Z2563 u18 18) u52 52) u58 58) u178 178),Z1307,Z1307⟩⟩,⟨⟨(R (R (R (R Z551 u4 4) u10 10) u44 44) u140 140),Z1562,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R (R Z551 u4 4) u10 10) u44 44) u140 140)⟩,⟨Z781,Z1851,Z3670,Z781⟩,⟨(R u70 Z1095 70),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z4100,(R u70 Z1095 70)⟩,⟨(R u60 Z1391 60),(R (R (R u51 Z2620 51) u59 59) u179 179),(R u60 Z1391 60),(R u60 Z1391 60)⟩⟩,⟨⟨Z579,Z1629,Z2911,Z579⟩,⟨Z886,(R u70 Z1941 70),(R u2 Z3923 2),Z886⟩,⟨(R u71 Z1146 71),(R (R u109 (R Z2328 u105 105) 109) u125 125),Z4148,(R u71 Z1146 71)⟩,⟨Z1430,(R (R Z2747 u113 113) u125 125),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1510,Z2790,(R u71 Z312 71)⟩,⟨(R Z682 u110 110),Z1731,Z3310,(R Z682 u110 110)⟩,⟨Z986,Z2011,Z4040,Z986⟩,⟨Z1207,Z2469,Z1207,Z1207⟩⟩,⟨⟨Z466,Z1530,(R u51 Z2819 51),Z466⟩,⟨(R u71 Z732 71),Z1827,Z3443,(R u71 Z732 71)⟩,⟨Z1043,Z2117,Z4079,Z1043⟩,⟨(R (R Z1319 u89 89) u122 122),Z2580,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z558,(R u91 Z1571 91),Z2891,Z558⟩,⟨(R Z789 u72 72),(R u109 Z1880 109),Z3817,(R Z789 u72 72)⟩,⟨(R u70 Z1102 70),Z2262,Z4108,(R u70 Z1102 70)⟩,⟨(R Z1396 u27 27),Z2692,(R Z1396 u27 27),(R Z1396 u27 27)⟩⟩,⟨⟨Z609,Z1635,Z3158,Z609⟩,⟨(R Z896 u66 66),(R Z1952 u110 110),(R u2 Z3935 2),(R Z896 u66 66)⟩,⟨(R u71 Z1153 71),(R u63 Z2390 63),Z4160,(R u71 Z1153 71)⟩,⟨(R (R Z1453 u61 61) u157 157),(R (R Z2752 u113 113) u125 125),(R (R Z1453 u61 61) u157 157),(R (R Z1453 u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1477 u89 89) u125 125),Z2764,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z618,(R u65 Z1670 65),(R (R (R Z3205 u110 110) u122 122) u125 125),Z618⟩,⟨(R u91 Z926 91),(R u71 Z1988 71),Z4020,(R u91 Z926 91)⟩,⟨Z1181,(R u109 Z2412 109),Z1181,Z1181⟩⟩,⟨⟨(R u65 Z405 65),Z1516,Z2796,(R u65 Z405 65)⟩,⟨(R u7 Z703 7),(R Z1743 u66 66),Z3318,(R u7 Z703 7)⟩,⟨Z1001,Z2042,Z4049,Z1001⟩,⟨(R u57 Z1223 57),(R Z2485 u110 110),(R u57 Z1223 57),(R u57 Z1223 57)⟩⟩,⟨⟨(R u43 Z481 43),(R u63 Z1538 63),(R (R Z2853 u115 115) u127 127),(R u43 Z481 43)⟩,⟨(R (R Z763 u8 8) u14 14),Z1837,Z3519,(R (R Z763 u8 8) u14 14)⟩,⟨(R Z1054 u69 69),(R (R (R Z2164 u105 105) u110 110) u122 122),Z4088,(R Z1054 u69 69)⟩,⟨(R u91 Z1365 91),(R (R Z2591 u113 113) u122 122),(R u91 Z1365 91),(R u91 Z1365 91)⟩⟩,⟨⟨Z566,Z1595,Z2902,Z566⟩,⟨Z873,(R u109 Z1889 109),(R u2 Z3903 2),Z873⟩,⟨(R u7 Z1118 7),(R (R Z2273 u107 107) u124 124),Z4118,(R u7 Z1118 7)⟩,⟨(R u91 Z1407 91),Z2700,(R u91 Z1407 91),(R u91 Z1407 91)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1481,Z2782,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z627 u69 69),Z1720,(R u63 Z3231 63),(R Z627 u69 69)⟩,⟨Z951,(R u71 Z1997 71),Z4028,Z951⟩,⟨Z1193,Z2444,Z1193,Z1193⟩⟩,⟨⟨Z451,Z1520,Z2806,Z451⟩,⟨(R u71 Z720 71),(R u51 (R u43 Z1754 43) 51),Z3384,(R u71 Z720 71)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z2049,Z4055,(R (R (R Z1025 u5 5) u17 17) u22 22)⟩,⟨(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154),(R u57 (R u51 Z2499 51) 57),(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154),(R (R (R (R Z1293 u10 10) u18 18) u58 58) u154 154)⟩⟩,⟨⟨(R u91 Z512 91),(R u63 Z1550 63),Z2859,(R u91 Z512 91)⟩,⟨Z772,Z1848,Z3586,Z772⟩,⟨(R u70 Z1089 70),(R u43 Z2181 43),Z4095,(R u70 Z1089 70)⟩,⟨Z1375,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),Z1375,Z1375⟩⟩,⟨⟨Z575,Z1623,Z2908,Z575⟩,⟨Z880,(R Z1901 u69 69),(R u2 Z3913 2),Z880⟩,⟨(R u7 Z1130 7),(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),Z4142,(R u7 Z1130 7)⟩,⟨Z1415,Z2729,Z1415,Z1415⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1494,Z2786,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z670 70),Z1725,Z3304,(R u70 Z670 70)⟩,⟨Z980,(R u71 Z2003 71),Z4035,Z980⟩,⟨Z1200,Z2466,Z1200,Z1200⟩⟩,⟨⟨Z459,Z1526,(R u63 Z2814 63),Z459⟩,⟨(R u71 Z727 71),Z1799,Z3390,(R u71 Z727 71)⟩,⟨Z1037,(R Z2060 u72 72),Z4061,Z1037⟩,⟨Z1312,(R (R (R (R (R Z2565 u18 18) u34 34) u52 52) u58 58) u178 178),Z1312,Z1312⟩⟩,⟨⟨(R (R (R (R Z553 u4 4) u10 10) u44 44) u140 140),Z1563,Z2887,(R (R (R (R Z553 u4 4) u10 10) u44 44) u140 140)⟩,⟨Z784,Z1852,Z3689,Z784⟩,⟨(R u70 Z1097 70),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z4102,(R u70 Z1097 70)⟩,⟨(R u60 Z1393 60),Z2685,(R u60 Z1393 60),(R u60 Z1393 60)⟩⟩,⟨⟨Z580,Z1632,(R u57 Z2926 57),Z580⟩,⟨Z889,(R u70 Z1944 70),(R u2 Z3925 2),Z889⟩,⟨(R u71 Z1148 71),Z2341,Z4149,(R u71 Z1148 71)⟩,⟨Z1439,(R (R Z2748 u113 113) u125 125),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1511,Z2791,(R u71 Z313 71)⟩,⟨Z686,Z1733,(R (R Z3311 u124 124) u127 127),Z686⟩,⟨Z990,Z2028,Z4041,Z990⟩,⟨(R Z1210 u72 72),Z2470,(R Z1210 u72 72),(R Z1210 u72 72)⟩⟩,⟨⟨(R Z468 u66 66),Z1531,(R u63 (R u51 Z2823 51) 63),(R Z468 u66 66)⟩,⟨Z735,Z1828,Z3469,Z735⟩,⟨Z1045,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z4082,Z1045⟩,⟨(R (R Z1320 u89 89) u122 122),Z2583,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z560,(R u91 Z1572 91),Z2892,Z560⟩,⟨(R u65 Z821 65),Z1881,Z3823,(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),Z2264,Z4109,(R u70 Z1103 70)⟩,⟨(R u91 Z1402 91),(R (R Z2694 u115 115) u124 124),(R u91 Z1402 91),(R u91 Z1402 91)⟩⟩,⟨⟨(R u109 Z610 109),Z1636,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u109 Z610 109)⟩,⟨Z898,(R u7 Z1967 7),Z4015,Z898⟩,⟨(R u71 Z1155 71),(R u63 Z2392 63),Z4163,(R u71 Z1155 71)⟩,⟨Z1457,Z2753,Z1457,Z1457⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2430203 ok2430203)
