import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2268583 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140753462165712) (lf 155653) (lf 155653)) (node (lf 3020202019) (lf 15302008932) (lf 3020202019) (lf 3020202019)) (lf 140200551833759) (lf 1117012018962432152)) (node (node (lf 385041) (lf 17249050873) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 138551887888456) (lf 58827026554915) (lf 58827026554915)) (lf 56630687948871) (lf 69825364418639)) (node (node (lf 47832447049751) (lf 3277117) (lf 47832447049751) (lf 47832447049751)) (lf 11879686313) (lf 1053962173398221003) (lf 6913024035)) (node (node (lf 6241624093) (lf 14630821978) (lf 6241624093) (lf 6241624093)) (lf 1116994424628641944) (lf 6107586579) (lf 9150634525732254580904))) (node (node (node (lf 1597587) (lf 17249018089) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 119856968712216) (lf 56627600613411) (lf 56627600613411)) (lf 12416589985) (lf 122060556427466)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 139652607492186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 140202699612367)) (node (node (lf 7896026205551422750854) (lf 3195211) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094107669) (lf 14027432133) (lf 57731273482279)) (node (node (lf 2080595991) (lf 1187847) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 423386749323591702) (lf 15772237994))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 128654135607336) (lf 100617059360931) (lf 100617059360931)) (lf 5570650179) (lf 8389402717)) (node (node (lf 5570207763) (lf 3162391) (lf 5570207763) (lf 5570207763)) (node (lf 12684992677) (lf 136355146301546) (lf 12684992677) (lf 12684992677)) (lf 114912455614601) (lf 3579091739248066953248)) (node (node (lf 7969822186296669536392) (lf 3178861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913847318) (lf 14966989007) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 14630838362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107357) (lf 5973401673) (lf 69826438324303))) (node (node (node (lf 630801) (lf 140203706269886) (lf 630801) (lf 630801)) (node (lf 3837174995301750308872) (lf 117660227125306) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 112713432342723) (lf 1135030266232406172)) (node (node (lf 1946361877) (lf 3211559) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 58829979607107) (lf 123709890961569)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 123709085573321) (lf 128108608659625)) (node (node (lf 2617548835) (lf 10201735192) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832476190) (lf 53332287234073) (lf 140203773485287)))) (node (node (node (node (lf 548871) (lf 1153052362061512880) (lf 548871) (lf 548871)) (node (lf 6778331173) (lf 15704662122) (lf 6778331173) (lf 6778331173)) (lf 12819341473) (lf 52233044189211)) (node (node (lf 647175) (lf 17249018081) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 125358687682646) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 123710025195735)) (node (node (lf 87421443301523) (lf 3244351) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 5436448843) (lf 1876069)) (node (node (lf 14832345243) (lf 15301910628) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 6241689621) (lf 7449960491))) (node (node (node (lf 73733) (lf 16712016057) (lf 73733) (lf 73733)) (node (lf 30239724199971) (lf 128653061865496) (lf 30239724199971) (lf 30239724199971)) (lf 1153025970829459616) (lf 120960977551514)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 368683) (lf 136354475212896) (lf 368683) (lf 368683)) (lf 57729796874311) (lf 9371954918371161194702)) (node (node (lf 3246879172297385738248) (lf 3178833) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 32989107339284) (lf 1695823) (lf 61029808136231)) (node (node (lf 6375596055) (lf 10201653272) (lf 6375596055) (lf 6375596055)) (lf 103366643761306) (lf 122610110881991) (lf 7181475885))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 102266795671606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624713411) (lf 8389369933)) (node (node (lf 3422773267) (lf 3162395) (lf 3422773267) (lf 3422773267)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 128107668906181) (lf 4722803382616941264928)) (node (node (lf 32437539397651) (lf 3162479) (lf 32437539397651) (lf 32437539397651)) (lf 105015642742935) (lf 16040714443) (lf 57731273498697)) (node (node (lf 10625473221738958618640) (lf 15301927012) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091053) (lf 66526963769431) (lf 13503516619794991923246))) (node (node (node (lf 9887797121271134814212) (lf 70927023808609) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 126456320278586) (lf 128104984289447) (lf 128104984289447)) (lf 918844288368394372) (lf 69825498701915)) (node (node (lf 86321931657363) (lf 3195179) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 113813212455107) (lf 9445746397716005191888)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 14027432137) (lf 136904835915977)) (node (node (lf 3422871587) (lf 12215001142) (lf 3422871587) (lf 3422871587)) (lf 17114325179) (lf 136904298930391) (lf 140203773485231)))) (node (node (node (node (lf 9518817198302440767492) (lf 679987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 16912621692) (lf 125905424130211) (lf 125905424130211)) (lf 12819243169) (lf 423388948615282714)) (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 138552827412566) (lf 102815948431523) (lf 102815948431523)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 6241787981) (lf 6778560549)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 50583038361620) (lf 61030076801099))) (node (node (node (lf 1122437) (lf 8658067549) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 100066832859176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 53332555817037)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 128658162139236) (lf 4094009381) (lf 4094009381)) (lf 3837283095438648967176) (lf 9371954918370892693662)) (node (node (lf 119307817394327) (lf 3342685) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 7449747535) (lf 495453140528185382)) (node (node (lf 12819112095) (lf 12214919222) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 122060287959238) (lf 8389435437))) (node (node (node (lf 79791760533807327459983364) (lf 69826371108926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 123157516910646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4899512387) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 7969930299079227113608) (lf 123710025212065)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 8781650092566125297862) (lf 57731273269289)) (node (node (lf 123705863954585) (lf 15704580202) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148527) (lf 66526426882073) (lf 17114718443))) (node (node (node (lf 1286277) (lf 141304359002337) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026932878649892996) (lf 53332690001951)) (node (node (lf 17044108140563) (lf 3178801) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 129206375243971) (lf 9445746397715736690848)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 16711622839) (lf 712787) (lf 15638241481)) (node (node (lf 11208532131) (lf 13422960712) (lf 11208532131) (lf 11208532131)) (lf 17114325167) (lf 136903762043033) (lf 17248936169)))) (node (node (node (node (lf 1204359) (lf 2072805) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 100065759117336) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12685090977) (lf 122610379350219)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 118209782145171) (lf 3211591) (lf 118209782145171) (lf 118209782145171)) (lf 3825623061) (lf 761933) (lf 128108474179749)) (node (node (lf 2214846491) (lf 16912523388) (lf 2214846491) (lf 2214846491)) (lf 279255615845777434) (lf 47834326425623) (lf 131407411765419))) (node (node (node (lf 1105927) (lf 17249050845) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 119858042454056) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 6241869853)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 53332690051153)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (lf 34638307581975) (lf 7449731143) (lf 130857454854342)) (node (node (lf 14966579355) (lf 13422878792) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 999917878962077846) (lf 1957999))) (node (node (node (lf 7379382255801213173892) (lf 140754603065534) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 136351656640566) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5167980613) (lf 139103322218701)) (node (node (lf 1677893651) (lf 3293473) (lf 1677893651) (lf 1677893651)) (lf 4058562945784431853606) (lf 8560262142083443753096) (lf 123710025113761)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 12396576851988690042896) (lf 66527500509225)) (node (node (lf 15100813469) (lf 16912539772) (lf 15100813469) (lf 15100813469)) (lf 69823216705567) (lf 8120901705) (lf 16040911055))) (node (node (node (lf 1679517) (lf 17249067257) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834058006599) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3227961) (lf 47830836387863) (lf 47830836387863)) (lf 11879702697) (lf 129207314800843) (lf 6778806339)) (node (node (lf 4093911069) (lf 13422862408) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 6107619411) (lf 16712016073)) (node (node (lf 1351717) (lf 14630920282) (lf 1351717) (lf 1351717)) (lf 140200551866551) (lf 136903761928345) (lf 16040730801))))) (node (node (node (node (node (lf 548869) (lf 140753462165680) (lf 548869) (lf 548869)) (node (lf 6778298403) (lf 15435874321) (lf 6778298403) (lf 6778298403)) (lf 9371806279240076607646) (lf 1117015867454455960)) (node (node (lf 647185) (lf 17249050849) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (lf 98530627489893313900199942) (lf 69825364418591)) (node (node (lf 84022336846697872777953286) (lf 3309885) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450157) (lf 1053962173263995074) (lf 7181459523)) (node (node (lf 10805813403) (lf 15033171973) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 6241804357) (lf 1925227))) (node (node (node (lf 1597603) (lf 17249018073) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (lf 17248493745) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 140202699612319)) (node (node (lf 1253401) (lf 3244363) (lf 1253401) (lf 1253401)) (lf 3825508373) (lf 14832771277) (lf 61029942616103)) (node (node (lf 4228112411) (lf 1105937) (lf 4228112411) (lf 4228112411)) (lf 104466222637226) (lf 396364601467912214) (lf 130857655943338))) (node (node (node (lf 1122439) (lf 70927023726687) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 136350717116456) (lf 127005338427555) (lf 127005338427555)) (lf 6644392003) (lf 6510321693)) (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123812) (lf 138554169589866) (lf 846773498580123812) (lf 846773498580123812)) (lf 128107668906183) (lf 4722803383716721393696)) (node (node (lf 7969822190145161576584) (lf 3244397) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253416822489110) (lf 16040730831) (lf 130857387475110)) (node (node (lf 1318945) (lf 15033171975) (lf 1318945) (lf 1318945)) (lf 16980091067) (lf 8120901719) (lf 69826438324271))) (node (node (node (lf 368669) (lf 2105473) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 119859250413626) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 1826911)) (node (node (lf 1946361877) (lf 3227943) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 12175256455500821782594) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 14027448521) (lf 16712016103)) (node (node (lf 2885984291) (lf 11274616849) (lf 2885984291) (lf 2885984291)) (lf 12819325111) (lf 66526963769369) (lf 131407411994831)))) (node (node (node (node (lf 286739) (lf 140753059315888) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 16643981329) (lf 6778363941) (lf 6778363941)) (lf 17248542909) (lf 51133398278171)) (node (node (lf 385055) (lf 2105593) (lf 385055) (lf 385055)) (node (lf 10994736881380318609451) (lf 126458199326806) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118210990497987) (lf 123710025195727)) (node (node (lf 100615582834835) (lf 3277119) (lf 100615582834835) (lf 100615582834835)) (lf 417827) (lf 5167996997) (lf 6778806341)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 50583441129540) (lf 7181459531))) (node (node (node (lf 172037) (lf 16711884985) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 136349643374616) (lf 56628540137507) (lf 56628540137507)) (lf 1153025970829394080) (lf 122060489179290)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 138553498501216) (lf 3288703013) (lf 3288703013)) (lf 44535120453641) (lf 8265145767599913156766)) (node (node (lf 3246879176145877778440) (lf 3293521) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 30789681315860) (lf 5436465227) (lf 495453140528414790)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 122610110881943) (lf 8389484621))) (node (node (node (lf 1122313) (lf 70377267904606) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 109963377180726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624729795) (lf 8389369885)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 128107668971721) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 14966972615) (lf 57731273498665)) (node (node (lf 10625756950164884652048) (lf 15435874311) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16980091037) (lf 53332287348761) (lf 13503584176538449985582))) (node (node (node (lf 1286289) (lf 70926889590881) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 128655343566906) (lf 128105521160359) (lf 128105521160359)) (lf 8412634141899923931268) (lf 53332690034719)) (node (node (lf 85771907383428) (lf 3244331) (lf 85771907383428) (lf 85771907383428)) (lf 16040452263) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 981871590655615122) (lf 11274616837) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289750265880) (lf 15101206733) (lf 136904835915945)) (node (node (lf 6644097059) (lf 12482723857) (lf 6644097059) (lf 6644097059)) (lf 12819292335) (lf 123709622509721) (lf 140203773452495)))) (node (node (node (node (lf 1204357) (lf 6577340466) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 17248542897) (lf 423388948615217178)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 139652339056726) (lf 129204227498147) (lf 129204227498147)) (lf 127008023060679) (lf 140202833862871)) (node (node (lf 118209782161559) (lf 3227973) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 663629) (lf 468429893160960036)) (node (node (lf 14832345237) (lf 16643981317) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 50583441014804) (lf 61030076801067))) (node (node (node (lf 1220741) (lf 8658067517) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 102265856147496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 368677) (lf 136354743648356) (lf 368677) (lf 368677)) (lf 3837319124235667931144) (lf 9371950412022486253726)) (node (node (lf 119307280507017) (lf 3244383) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680295) (lf 5302214727) (lf 495452590436827174)) (node (node (lf 14966595743) (lf 12482723847) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 999917878962077846) (lf 1639368545190641708))) (node (node (node (lf 79791760605864921497911300) (lf 141304358756543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 125356540198966) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 8560226109437932765320) (lf 123710025179345)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 1712209) (lf 66527500738633)) (node (node (lf 15100813471) (lf 16643981319) (lf 15100813471) (lf 15100813471)) (lf 34638576148511) (lf 6510288969) (lf 16040943823))) (node (node (node (lf 1417349) (lf 17249067261) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 117661166649416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 69825498701903)) (node (node (lf 30238247673875) (lf 3211569) (lf 30238247673875) (lf 30238247673875)) (lf 1369121227842879504) (lf 129207314784459) (lf 9445746396616225063072)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 745555) (lf 15638241449)) (node (node (lf 11476967587) (lf 14362001425) (lf 11476967587) (lf 11476967587)) (lf 17114325151) (lf 136904298930377) (lf 16040927441)))) (node (node (node (node (lf 1335431) (lf 16913465572) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102788) (lf 102264782405656) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 17248526521) (lf 122610379350171)) (node (node (lf 1433735) (lf 3260675) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 118209782210711) (lf 3227975) (lf 118209782210711) (lf 118209782210711)) (lf 4094058533) (lf 14027432139) (lf 15369543845)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 52232641372183) (lf 15973834954))) (node (node (node (lf 73735) (lf 17249050813) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 123156577386536) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 68725718605901)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 136354877866086) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 53332690051105)) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253966913945638) (lf 7449862223) (lf 130857454854310)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 122060220711062) (lf 69826438324327))) (node (node (node (lf 7379454313395251101828) (lf 140754602934462) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837138962656239321096) (lf 138550679928886) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 6778593349) (lf 139103322218653)) (node (node (lf 1677893651) (lf 3178789) (lf 1677893651) (lf 1677893651)) (lf 11879702699) (lf 1663051) (lf 141302345490593)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 8120639543) (lf 12396644407632502292496) (lf 13282196222757233557544)) (node (node (lf 15100813465) (lf 17046683655) (lf 15100813465) (lf 15100813465)) (lf 69823216672815) (lf 5973286937) (lf 16040911023))) (node (node (node (lf 1679533) (lf 17249067233) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 52232909938719)) (node (node (lf 47832447000599) (lf 3277113) (lf 47832447000599) (lf 47832447000599)) (lf 11879702697) (lf 129207314768067) (lf 6778806307)) (node (node (lf 6241394717) (lf 14362001413) (lf 6241394717) (lf 6241394717)) (lf 16711622825) (lf 5839151171) (lf 16712016041)) (node (node (lf 24741763391523) (lf 15033171985) (lf 24741763391523) (lf 24741763391523)) (lf 140200551866543) (lf 1117015867454570696) (lf 17248886993))))) (node (node (node (node (node (lf 155655) (lf 130857454665904) (lf 155655) (lf 155655)) (node (lf 3020234789) (lf 15436226662) (lf 3020234789) (lf 3020234789)) (lf 12819341497) (lf 1794139)) (node (node (lf 253959) (lf 2105597) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 119861129461846) (lf 58827831861283) (lf 58827831861283)) (lf 98531217785703672605851654) (lf 105784551419033653416149022)) (node (node (lf 84023517438318590189256710) (lf 3162431) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450153) (lf 1053962173398212802) (lf 7181459491)) (node (node (lf 10537361557) (lf 15033475168) (lf 10537361557) (lf 10537361557)) (lf 34638710399027) (lf 6241804309) (lf 7449960547))) (node (node (node (lf 873787397950718084) (lf 17249018041) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (lf 855787295642878112) (lf 122060556427418)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (lf 44535120453701) (lf 140202699579599)) (node (node (lf 48932092846103) (lf 3260747) (lf 48932092846103) (lf 48932092846103)) (lf 4093943829) (lf 14832738501) (lf 61029808365639)) (node (node (lf 6375596059) (lf 1187975) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 423386749323493398) (lf 8389484645))) (node (node (node (lf 1237127) (lf 70927023726655) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 138549740404776) (lf 127005875298467) (lf 127005875298467)) (lf 3615931174303144902723) (lf 68725987057741)) (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 139653681234026) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 4722803383716721328160)) (node (node (lf 7969822190145161560200) (lf 3309933) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 13893198023) (lf 1908841)) (node (node (lf 53328528793625) (lf 15033491552) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 5973401625) (lf 69826438291535))) (node (node (node (lf 630813) (lf 70927023841401) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 123157785346106) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 53332690034775)) (node (node (lf 204821) (lf 3309863) (lf 204821) (lf 204821)) (lf 12819226795) (lf 12175328513094859710530) (lf 141302345441489)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 15101206735) (lf 15638257865)) (node (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 12819325103) (lf 66526426767385) (lf 131407411994799)))) (node (node (node (node (lf 548883) (lf 811091) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16644186232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819308721) (lf 52232909905947)) (node (node (lf 647199) (lf 17249018081) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 128657222615126) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 140202833862875)) (node (node (lf 118207768879251) (lf 3309887) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 630859) (lf 6778806309)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 50583441129492) (lf 7181459499))) (node (node (node (lf 303109) (lf 1153058409375531192) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (lf 1153025970560958624) (lf 1810525)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 139653010145376) (lf 4094042157) (lf 4094042157)) (lf 44535120437257) (lf 9371954918371161194654)) (node (node (lf 3246879176145877762056) (lf 3342673) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 32988704571412) (lf 5436465223) (lf 495453140528414758)) (node (node (lf 10805829787) (lf 11275395112) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 119311441649815) (lf 8389484589))) (node (node (node (lf 40134926082057) (lf 70377267904574) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 117659958689846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 111063963566275) (lf 105181121531399715726917660)) (node (node (lf 3025491222364862709779) (lf 3244315) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3154468903) (lf 128107132035209) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168982) (lf 16040714439) (lf 66527500755017)) (node (node (lf 10805829789) (lf 15436144742) (lf 10805829789) (lf 10805829789)) (lf 1135011022429847708) (lf 66526426882121) (lf 13503584176538181550126))) (node (node (node (lf 1417361) (lf 141304359002361) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 136351925076026) (lf 128104447402121) (lf 128104447402121)) (lf 1026930679425286276) (lf 53332690001999)) (node (node (lf 85772108734596) (lf 3260715) (lf 85772108734596) (lf 85772108734596)) (lf 16040583343) (lf 129206509478091) (lf 9445746397716005191840)) (node (node (lf 1286173) (lf 11275378728) (lf 1286173) (lf 1286173)) (lf 12416639145) (lf 15101206729) (lf 128108608430249)) (node (node (lf 6644129827) (lf 12483436602) (lf 6644129827) (lf 6644129827)) (lf 12819292319) (lf 136903762043081) (lf 140203773452463)))) (node (node (node (node (lf 1335429) (lf 2072825) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 17046839422) (lf 774711505958748292) (lf 774711505958748292)) (lf 17248542881) (lf 414381199000682522)) (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 123159932829786) (lf 129205167038635) (lf 129205167038635)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 100615985488019) (lf 3342661) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 6241755205) (lf 15638241477)) (node (node (lf 14832607389) (lf 16644087928) (lf 14832607389) (lf 14832607389)) (lf 279256166205571098) (lf 1761367) (lf 58830516477995))) (node (node (node (lf 1351813) (lf 8389369917) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 109962437656616) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 6241869901)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 499757) (lf 138553766936676) (lf 499757) (lf 499757)) (lf 3837319128084159971336) (lf 1843297)) (node (node (lf 119309428007063) (lf 3277151) (lf 119309428007063) (lf 119309428007063)) (lf 34638307680279) (lf 7449731147) (lf 128108608413863)) (node (node (lf 10671579287) (lf 12483354682) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 122060287959190) (lf 1639378441197944876))) (node (node (node (lf 110512261243017) (lf 140203773386943) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (lf 5167947843) (lf 139103053766861)) (node (node (lf 84672462880915) (lf 3244321) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 8560262138234951729288) (lf 141302345490649)) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515577) (lf 53331750412361) (lf 66527500738601)) (node (node (lf 10805813401) (lf 16644104312) (lf 10805813401) (lf 10805813401)) (lf 69823216705591) (lf 8120967257) (lf 16040943791))) (node (node (node (lf 1679493) (lf 17249067257) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 119860189937736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47833655337027) (lf 69825498701855)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (lf 11879702701) (lf 120410416439491) (lf 6913040483)) (node (node (lf 6241361947) (lf 12483338298) (lf 6241361947) (lf 6241361947)) (lf 136901614297257) (lf 680003) (lf 136904835899561)) (node (node (lf 11476983971) (lf 14362484822) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 123709622395033) (lf 16040927409)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 109961363914776) (lf 1368103) (lf 1368103)) (lf 12685025441) (lf 121510733373595)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (lf 7896134315035445444742) (lf 140202699612375)) (node (node (lf 6715326495144419672198) (lf 3342663) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094058517) (lf 13758980293) (lf 127558718357668)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 423386749323591750) (lf 15973834922))) (node (node (node (lf 188423) (lf 16980353213) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 5570617411) (lf 68725718605853)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 138553901154406) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 70925010313297)) (node (node (lf 7969714099905612644488) (lf 3309923) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913945622) (lf 14027448523) (lf 1071984270166769830)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 1777753) (lf 61030076833871))) (node (node (node (lf 237585) (lf 1153061708313116862) (lf 237585) (lf 237585)) (node (lf 3837174991453258285064) (lf 139650191573046) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 6778626117) (lf 1008927827197264028)) (node (node (lf 1946329107) (lf 3227941) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 58829979623499) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 1106053) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 114912858317001) (lf 15638257893)) (node (node (lf 8264866511433774596240) (lf 17046757502) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672799) (lf 8120901657) (lf 17114718415))) (node (node (node (lf 918828892453732484) (lf 2105599) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827026571307) (lf 128656283091016) (lf 58827026571307) (lf 58827026571307)) (lf 56630687899719) (lf 69825364451407)) (node (node (lf 30238650327059) (lf 3178813) (lf 30238650327059) (lf 30238650327059)) (lf 1450159) (lf 981897982156300482) (lf 7181492323)) (node (node (lf 4093878293) (lf 14362386518) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 5839151123) (lf 15638012073)) (node (node (lf 2751766563) (lf 15033573472) (lf 2751766563) (lf 2751766563)) (lf 140200551866527) (lf 1008925627905540248) (lf 17248886961))))) (node (node (node (node (node (lf 286727) (lf 140753461969072) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 12819341489) (lf 52233044189259)) (node (node (lf 385031) (lf 17249050849) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 123159664394326) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217821735768159698950) (lf 105785658228184424664121374)) (node (node (lf 84023517546408279781031942) (lf 3211583) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 450611) (lf 1679437) (lf 106993846205060452603936802)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 34638710399019) (lf 5570600981) (lf 7449960523))) (node (node (node (lf 1089541) (lf 16712016089) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (lf 1153025970829459632) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3227913) (lf 1187857) (lf 1187857)) (node (lf 4094009387) (lf 128657893703776) (lf 4094009387) (lf 4094009387)) (lf 40136939708425) (lf 140202699579551)) (node (node (lf 3246879176145877778452) (lf 3342667) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 32989107339300) (lf 990906280989769924) (lf 61029808365607)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 423386199232135190) (lf 7181475917))) (node (node (node (lf 1368199) (lf 70927023595583) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 68725987057693)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 114912455598217) (lf 4722803383716452892704)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 14966972619) (lf 66527500755045)) (node (node (lf 53328528777241) (lf 15301640199) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 53332287348809) (lf 69826438291503))) (node (node (node (lf 630829) (lf 70927023841377) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 125356808634426) (lf 92919941079177) (lf 92919941079177)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 237589) (lf 3162411) (lf 237589) (lf 237589)) (lf 16040452267) (lf 12175328519692063703115) (lf 123709622460577)) (node (node (lf 120409073868947) (lf 10200743941) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 123709085556937) (lf 15638257833)) (node (node (lf 2886000675) (lf 12214255633) (lf 2886000675) (lf 2886000675)) (lf 12819325087) (lf 123709622509769) (lf 140203773485263)))) (node (node (node (node (lf 548899) (lf 811059) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 16912449553) (lf 95119098552483) (lf 95119098552483)) (lf 17248542905) (lf 423388948615282762)) (node (node (lf 647215) (lf 2105569) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 5436448837) (lf 55531981545509)) (node (node (lf 14832378013) (lf 15704342533) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 48384015106068) (lf 7181262891))) (node (node (node (lf 565253) (lf 2072701) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1153024871049330848) (lf 6510321755)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 401453) (lf 126459138850916) (lf 401453) (lf 401453)) (lf 3837319128084159971396) (lf 9371954918371161129118)) (node (node (lf 101715631349911) (lf 3277149) (lf 101715631349911) (lf 101715631349911)) (lf 32989107224596) (lf 6376005711) (lf 468430992672604198)) (node (node (lf 10805829783) (lf 12214255623) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 122609976533143) (lf 8389435469))) (node (node (node (lf 79790579942186610048679940) (lf 70377267773502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707362447494) (lf 119858981978166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 16040845519) (lf 66527500754985)) (node (node (lf 10805829785) (lf 15704342535) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 48934106505241) (lf 16040943847))) (node (node (node (lf 1679505) (lf 17249067261) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878448541828) (lf 69825498701911)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 120410282221763) (lf 9445746397716005126304)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 12416639129) (lf 8265082710607389065360) (lf 16712016101)) (node (node (lf 3615787041520735256611) (lf 13422362641) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 17114325175) (lf 119311441666201) (lf 9372022478413690945710)))) (node (node (node (node (lf 1597573) (lf 2040037) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 92369177608216) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 12685090993) (lf 423388398255423514)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 125358956118106) (lf 102816082649251) (lf 102816082649251)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 118208171532435) (lf 3162439) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 630853) (lf 15638241445)) (node (node (lf 1302559) (lf 16912449541) (lf 1302559) (lf 1302559)) (lf 270248416591036442) (lf 52232641470535) (lf 495454789460115498))) (node (node (node (lf 1613957) (lf 70377133539388) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 117659019165736) (lf 100616656707747) (lf 100616656707747)) (lf 5570601027) (lf 8389369947)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 139653278580836) (lf 11879686315) (lf 11879686315)) (lf 3837319128084159954952) (lf 53332690051161)) (node (node (lf 119307280490633) (lf 3293535) (lf 119307280490633) (lf 119307280490633)) (lf 30239992635415) (lf 6375989319) (lf 131407143297191)) (node (node (lf 12819095707) (lf 13422362631) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 118761685827734) (lf 1639378440795291692))) (node (node (node (lf 6198790635083801870468) (lf 140754603065566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2066251531580122365960) (lf 128655075131446) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 6778560579) (lf 139103053766813)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 8560262142083443769480) (lf 123710025179297)) (node (node (lf 102815008792731) (lf 57349) (lf 102815008792731) (lf 102815008792731)) (lf 3825655849) (lf 53331750395977) (lf 57731139051561)) (node (node (lf 123705863938201) (lf 16912449543) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 6510288921) (lf 17114718439))) (node (node (node (lf 1417373) (lf 141304358969569) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359235) (lf 52232909938767)) (node (node (lf 30238650343447) (lf 3178809) (lf 30238650343447) (lf 30238650343447)) (lf 11879702701) (lf 129206509461699) (lf 7181475939)) (node (node (lf 2214830101) (lf 13422362629) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 679955) (lf 128108474212521)) (node (node (lf 93469629776035) (lf 14630469649) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309471) (lf 136904298930329) (lf 17248936145)))) (node (node (node (node (lf 1335443) (lf 70926620893241) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 117657945423896) (lf 30239321546787) (lf 30239321546787)) (lf 17248526513) (lf 122610245001371)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 7895918115861830975622) (lf 3162443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3422855189) (lf 14832738507) (lf 1892455)) (node (node (lf 6375612447) (lf 139271) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 3468384250458863616022) (lf 130857655943338))) (node (node (node (lf 319495) (lf 140754468700348) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 126455112319016) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 6510321741)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 139653412798566) (lf 12685025453) (lf 12685025453)) (lf 119311039013063) (lf 4722803383716721393744)) (node (node (lf 7969822190145161576596) (lf 3260777) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252231819058266134) (lf 14027448519) (lf 127558852591782)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 12685107373) (lf 6510288983) (lf 61030076833839))) (node (node (node (lf 368657) (lf 1153061708313116862) (lf 368657) (lf 368657)) (node (lf 3837174995301750325256) (lf 109963645616186) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 97926681079912863791333380) (lf 1135028616763637916)) (node (node (lf 172051) (lf 3309861) (lf 172051) (lf 172051)) (lf 12819243183) (lf 58829979639883) (lf 141302345474265)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 14027448525) (lf 128108608659657)) (node (node (lf 1335331) (lf 10200743953) (lf 1335331) (lf 1335331)) (lf 11732412989545260630046) (lf 66526963769417) (lf 17114718383))) (node (node (node (lf 253969) (lf 17249067233) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 69825364451359)) (node (node (lf 47832446984211) (lf 3244349) (lf 47832446984211) (lf 47832446984211)) (lf 11879686313) (lf 1053955576194228418) (lf 6913024067)) (node (node (lf 6241361941) (lf 14630469637) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 6107586627) (lf 136904835670185)) (node (node (lf 55528088969251) (lf 15301640209) (lf 55528088969251) (lf 55528088969251)) (lf 140200551833775) (lf 1117015867454570648) (lf 15638077617))))))
set_option maxRecDepth 524288 in
private def p2268583 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x319450a8817141a21ac05b80b5012e0254037806d106e0eb41d989ed0ee220143dc8b3510960f3c3318669074627e41508621004613fa632ca1118aa27f43208c41102e28344358c6918ca31ae1d6883698d30fa44f68c67876620da632c0b5016621f42154c6393fa205c506886b12c202d405980a70946180c41b87ab0f5a0eb41dd83b300d227b44548893116a318c50a887d07d210aa631c0b7016a318c3dc87bb100a1d745024c6390d6268405a80b3014e2cd442583cf035619cc212809106de0f6c4f44c6184ee08fc4f44c3f987e2822620cc411411317e3b8871c98ab223c62a4c5d861a2bea62aca11141231545068817187d2bee4498afa98ab314405b80b30dde198c5048a11016a315431b89f90d1a28544328c5b909631663dc880698ab198c2de8c5513ea1a242f589f913c2315e2b98c4a98ab16f405b80b50ae231344f085f513e21e94500880b0eba2814629c47d0b393146508806f00d6198436586df188d313e4f08c4d8ae2312a624cc4913d1312e072858c988f02dc05a8be3188d31261f7842c988f02dc05a880b141202dc05a8097012a1e94500875d0ee6281440389e50dfa1ee43f7885b0e5a089c1f789e8988b0c24621c0e5065131065088c3f8f4a280261ec0910f9222f449c894c987709fc14286110c1e052c0a784e109ba2bd248fc953123d30e6224851d08dd30de37a86f715761f3c5604c358ad6202a619c36d186308fc13b4b7187962dc2617c7db04861cea616c36d069530ae0ec865b0dd92fd624d8bf4985314942344c278932309439c85bb0fb61f6408d80a4984b008c24c87390e7e1f6c1244c238a4a11ba610c7db1011307e3eb8a04983b0d8c60dc04d0259306660b8a7b0eae28fa60bc7490e9628d260ac62b0c4216ec069865702d1304e2da84bf0b7530460d781bb08552c1e32b8b06981f152429e8808981b0fc43ef885e98171f742b1880898130fbc42d4c0783b6050a602c5f50de1300e248873898031f5c4004bff860a109a5fecb5912e52e0e1ad8b8297f7202c170880097f3170c5cc4bf78d22123c2dc4bf58fb21ce25f9c7b910952fc63b3880497df087419d4bed87aa2f325eacbd5131d2fae3e88b3097d300b4015832e97bf02441ef88bb1296242a5c0c47d0e552dce328883e824b04945c0899306ce00b4015832b10222dca298c52f0a612f0e17c8424971700bc0158b8a917f24ec450c091114222fa5c6c3b307252e065c0812517312e064bd812501de2e045c6835517860d644b74b8192f604945c08b8d8bd22e344c14b8192f603bc016802b17be2e044b74be7888e127a5f2c66316d904962e28124976b059c1d54125824a2ed25f1c74510152f863e2884a824b25ec2de80ef17be04944b74bdf86e22f0a092c12517052f7624985b697b71bd44094bd98dea1caa5ebc6f50e5d2f563d2898697a70f8c1a64bd1847e1cea5e7c3f907492f36337884e97971fac42b4bc989261ce25e3c7c710992f1612e821d06a52f0e4b089590b6a16dc1a7834d037e152c5e0c2e901492efe33e87c110a12ef643486730d8e14c6298884a9777198c4254bb98d1216d25dbc56d0efa202a5dac5dd13252ece1b0812c97630b9c1d54baf875a0e925d6c7bb0e652eae187833a9193254c4644ba98bd216d25d3c84f0a7621325d2c69310b52e8e0488153116e232e4aa88ca974321944274b9f8b3a14e44254b9d8cf2213a5cdc30508592e66017802b17252e5e3ee8565100d2e5637e872c972715c42c74b918d3613e43154b8f87860e925c6c02f005620544cb8b8b8c82164a5c4c7d710b12e1e184832a970b08fc1a74b83805a00ac5c0c30706552dfe4348669109d2df61f7834c96f71a7c2dd4b7986ea0d3a5bbc37b060a09da5bac7d710ad2dce017802b0b1d2dc61e4807c96df261c5b5898a96db11cc2dd4b6b8dea00bc016871296d31a742dd4b678c6620da5b2c47b0e552d8e37e8b3a96c315943774b5f879e0d4a471c95111c52d763eb874096b70fbc1a94b5986122d5e016802b06552d56408858e96a712042ce853b0e552d46239859c969f1a543784b4d89261cfa5a5c95112352d2637e88128cef15e433b84810b392d1e017802b168b15cc2c74b43805e00a4259852d096d23b64a588ec96830c241d98326967f0c1c1ab832a967b116c3894b3b8ae6204a59cc4350a16138c22f891f12a62442599c54d16652cde3e787a2966b21944264b3385da0292598c87510ad2cbe37b8796965b089c3964b2b851a0e9a594c7dd164f21bc42b4b25820203fc56f4b2381ca288a590c15707492c7e40c8aa2963b0ff43538860963706241d24b1982ce189258bc3e707492c5607d833c9627116c588c5c10b152c3e113833a961b21541d24b0b8fa22162584c89500212bce008820b15e52c1e32a807c960b15243d04b0383f207da580c8b715ff01a444b88aa95fb224c06f8afb9122004257cc4fb0f412bde0738af580222bce034889112a622a2578c8b512a624a2577c6a10c412bb61ea884c95d7124c2d84ae988b629da573c48915cb13d42264ae39072216a570c3a10c492b7e115822d15bb0044048889512aa22da56dc8b701212b66224879a95af044c2db4ad5847e1cfa569cad3150e177c5394ad38b92173453b4ad1951217245514acd959a2b3e2ea85c3150d2b3654785bf1551) (ReplayFast.packedGroup 6 0x34d4623806b00de223c3304d2588e63492623cc47142a284443280b7016a02cc3168d3d906e0eb440387b9166a0f3c2154c3f816e02d4403880b0f9e1d7461f4d3b879e33d269cc6fd0f762cb2648ca15110a324450a8ccf0ca227f44348d19109934de183835b067934d669a88391a3134d666789f5188e285432889fd10d234cc05a80b3107220f42154d33879e2132623c6cb188e21bc6558be31a3a215c50287b919d21cac239883b0b6134c62398d2f81de16ea623ca111a5e1b2c43d88570fa2311a697c06b00de1982696c0e50b2534ae22d84ae9a53008424c811d0b75349e3f088569a4b328c3cd4d2388b6164a690c093134a047468fc0d3074934060728126999f1b2c05b80b300d601bc667865d1a02197a68ec86f16e9346e434884a9a3302dc05a8c58992302d40598c909a2f02dc05a87a5100a1f3c5044d15809a0972689c7b9109934462bc8c529a1f136c3cd4d0191061bc2667c9f900d601bc3168d01199e27d42f3865f13e215cc66c85bd194d343619c873098930d5462448b99172024260fc745183d342e23e85a29a0b03bc09d4ccf9a0227e42bc85bd0c5a3414650858b199e17d44f8845b19b134263828812983f20243a68c1e9a0f03ec6584d0580d601bc32f4d038fae217e1f7885e9a0301ac037865c99ff1dc44054cfd910a201a630c36918c2279267dc873181133e60108167193533de26889f099eb03bc19e4cf38af232b2678c371085933be4f28c33140933b65028227067d32a66548a0899d707d41504ce98fae1f4450286fd1411322637a8c8899cf0eb42124ce5879e213a665c3e313d932e637e872a996b0c1c1934c77825203bc2db48938f722162440c58110251b2e037806b196a1b2c349869d0cb91b2e665866300de01ac50a86cb13fa197430c8881112621a465c4893912631da671c2090e2531de05a80b718b5224e44988a98fe21e6a449c0b7016a338c3dc880b10c6212a440ca091102285405b80b510c621a4506880b016e02d404b809518ed220650a862d13422584053884b109e1ee416b87c10f7628144408a0d0baa1b0c0ce8091116a224c4548ce30e8a1d743b28a0113e21bdc3d3845b167a164c159817700d1338e05b80b51009220605b80b511021d8c4044ce197e61e6a66fc1f919b7039419546cb99961b2c65c4cd784120c9a365ccb50d1227e42b986cf0d96332c331862d016e02d466b89e9060e183c40984db19b6281466e8a090dee28043ae880a99bb1f3c3cd4cdb8dea336640c8a0099af18b466a8cd113c1335605980b119a7044c1b7814299a317746254ccb996a01bc03586610d12197a65ac0970126332c65a86b0999701bc0358ccb0cc21a3432f4ccb999620ec41c8caa998715c46294cb593ea18b405980b10d9632d46618a0d0b86328406b813d199f03944f04ccd8b863132665c9f5198628342e18cb50c5a313c2e180b3016204f406b8ca0998727d40588cb50166330c0a18cc993c2331e2e28cc58c5a3132661c9f50c5a32fc1be89e0998308241954cbf8b8a313265ec209065d32ee23984d0997320545064cb781de32c265ac0ef13ea15c43318cb7196a283265bc66301de27d42b88cb713c217142d04cb7816602c40358965196e042c1bb80eb028932de05980b10126269409080cf06fa051265ac5c30b4132ce2e18cb18ae21682657c0ef0b4132b607d85a0995702dc05a8ca98fa2201a653c45b0b1532962b8858a99471ee43954c778ec631da650c5710b19318605a80b106aa0d846304c9f848a1d0a64ec2450e7d326e27f862a993302d405887450eaa09e44f24c978f761caa64ac66f1095324e23e872e99230f3c1ea842b078627b2647c7bb0e5932362bd8afa99170c5c4094c89844e1cba643c643190b15d42bb8af499070c3c4094c818f72201263fc35516130c1c19f489592aa225244bc89708ae2c22580cb01012131f63cb850d09c5312605a80b306b6312263dc0e106512e4e0728b9281e726844b080a701e603dc56f4c7390de2162634c76d0e71318e11f8352988328143eb88069077310440c8a01141226844b080b50166029c63183ad107a20ec1e189ed061231a463d8355085a0f3c50a83091412206450086f707262cec639814713f2213c331862498f71bdc4098329064e15dc2ba80e70406082c00888910f4e224c636c8a900d131a637b8c6918da2162634c309016a02cc63483cf18f52f8e05b80b517c531a618486f7016a02cc1c9814718d231ee216835506520c9c072820913c231e61bc89e498d321543128c65967627e2631ca091882206450086f7016a02cc63183cf18d2218c217835518e60fa41f78c6d13da27a43dc885506120cf440980ef18ca15c423985bb13e931ce4318a091032280437b80b7016a025c04a8c6f18e631de3f7880698eb198c3774c738e8a1d943b389f113ca31c61048b3c98df02dc05a880a98d3318c40c8a01102a02d40598c6918de22142174c6f8f7202dc05a840f100d31b61f4885713da0c2459d881313f215c434e89f498d30f3c37b8a0d109a28541f483ef13da27a418488130ae227d44398b3b13f21a7442b835b067a03bc2dd847318cb1bdc05b80b510161f5c3a2872b1409318e05a80b318ab22142154c51816a02cc1aa835b084a0f8c4f44c4198aa27f46288a09142219046208c6313e2)) (q (ReplayFast.packedGroup 6 0x13e01d804e80a700ec02940a592ba029200ec01d0149006e00d80a4803300640524025937a00924d8c9b1004926b64ec80249353271401249a393aa00924acc9dd004925564e8802492a726e40124951935200924a5c9cd004924fe4e48024927b26b40124939936a009249bc9c1004924ae4d180248137026c012409981320092024c0490049011e02380248087010c012403980720092487c9590049027604e8024808b01140124069921e01a2008c90f0021024649c8090913b24e444e4925927224aa46cc93911b1248649c8936915f252c457489f9296227a44dc94b113524164a5893e91f3252c492489992a22262474c95111f123764a888dc918b254446248a792a2229a473c955124123064aa88e8917b254c48248bb92a6239a459c95311811c1e49e8706812322f404848af91760242034c8b300d122b64568068913f22bc0344011913e004244ec89d0021226e44d8010913322640084d6f8b9a35ba613c01d184d309600e8c24964b00f45924adf807e2b7a694c01d1a51224601688909ac31bd46b04bad8dfa2eb26d4c37f1b5138561b78d5e9c2721f46064c2b910e30aa082c03d02090bce05682f2839302ac0e441cb8156072a106c02d0419041e01e8106820700f40814231807e08c2117c03f045d08ce01f82328907010424144878082121a242c0410909117e017845e967300bc59c405180520142027c029009d156e057855a8ab302bc2ac40538052014a6d2c2b91b492f9e0248be6995721bc6554c29806e30a2611c0371845128602484a0893b012424e449f8092127a236c03708d9016e021805a8adf02dc2b740eb806603aa02bc04300ad0166021805883bb02cc0ee4b3380922cca08ec0450239047e022811e849f011c1274249808e0922090c045024111a601b846881db00cc076421b806a086a126c0470499094602382508497011c125446f806e11ba235c03708d511c601b8470843300d410c4217806a085a10ac035042936160598d849b4f00cc6d34c4f8a3a313a61cc037187138462f485b091231bd437f870100220834448895311b5383e2e88cac9c1b01540a14e0b89f21882704c49b0e85381e37786e903b61802702c47d1b79380e27c879a9c0307542174dff8a9e15044044dfd9006150c4054dfb860a1ee44014df989f21f8c3cd4df789f215426fac359162937ce24985e7099d37c624985ba9bdf0b9c1d14ded80aa05126f5c21304f137a648f84e29bcf05941d248b7830610a2455cdcf0f82024445b895511561eb43d580689bcb118c2264de3835a0e926f0c1b90749377e2b586ee9bbb0a541d14ddb82fe20da45ac8b501213766276879a9baf1a3442d4dd588fa35f265cc47d1971374e3dc866310b9374615983269b9f191c6e6c3bb106d372e16b82d5067537261ee8dc78cea213a6e2c0e107760ca26e1c30706b60eec41b8dc182fe0ca26dfc811067d22c60348939116136f633c85790b3936ee30185b48dcf1b9c4054db9836610b26dbc0ef067d36d6697833e9b670c143be8802912b2254008491392a2244a163c2c9058e0cea6d8c29b074536be1d683a29b5b0eb46d5c0d7065136a63bf85f91059369e068818501d536960f982189b47015409d4da183ea0e8a6cfc62d0d85367602a84d89b371ee439c4d99843a0cfa6cbc22b0e021cb26cac5691015364e3dd884a95e3156457880909b2319a468d4d8f853a0e8a6c6c48b0b6d362e0fc83269b1306d41d24d878d3a21826c2c1ad030607726c1c1d302ca07026becd7d0e55360618288029aff1dfc4164d7d901a168a6bdc88f0ada20226bcc56d101535de171879c922f254c48b4d75847e0d2a6b9c30f07aa0e4a6b8c24506a535be23e85a49adb191c41b81790d8535ae1ee8683109d35a607d85cf0b45359e29f854d1009359617382a08837196432d807c8817106c205834a9ac716fc6524d618e8e1cba6afc3ed021e0d326aec45b14e92f060238bc09ab71f7c1fd88589ab3297c5328a631aaf174c6aac573194d354e200885a9aa30b7c4014d4f85be201a6a6c309060e29226a5c9d5014935260dd85ba99231bd437b8ab8916b254c45a4c4f889213fa4d2c6650b3925264f887651a2d246e4a989488bff28044d286cb189e2834667865113fa28146488c470ae2165456680b7016218b42c5891b089e116c2ff89f10eca1362648c8691a3a285248dca05188e333c2b88595189e194456689fd0c5a162c22d84570b1a246c3378c911429246e09189a1014e16742d086bf0d8614b40cd8177090a246c4a888d5039132463658d1c934b333c6278c470b2a194431686cb141a27f456689a50bfe15c405980b11a92285433785a101de163406b813b06de32444f44d4990e632ac41d4d4586120c9a4d2ca011a8a285437a87470e3e15c42ca89a1016e02c4053809300d626944b080970b16113c22d845719ee27c42688b530e5e168c250821d01de2c94010844b13d218ac0b48d4787f20d4a6a2c5710cde162c2278cf70b3921b6436885699ef02dc058847308fa33da627cc470d9601ac037862d102a198444480b701661bc42de85f7189d350e14e87a09a7f1f3c4024c47988e283440a8d3e9a83082459f4d3f9a7e311c50689f500d601bc2f486609a7f1b2c6238a0d016e02cc035806f0cc222343784d358dea1d2c6714c4793ea) (ReplayFast.packedGroup 6 0x88456e46318c623a6e2ab86be9d330dbc74bc11306993a561d78205064d3a4e130825f03c208ca1c4ce570712206454f8aab13ae283c5488acb0ae218bc2df884f07b20f5c748c58d01ca39aa747c5530d7d3a3661d83909d171e2c3074e898b7e170453b4e8587aa0cf273fc54d093939de2a987b9100139ce29f856e87131aa41c183889ce32b6c3d38afe9cdb0f641eb8b00968f1bdc409491181de0d32436c14f15e9142628c8c6c894b02bc05586c687130e241e78911094a29944b989b314ce298c530862f0ae616fc332858b08b6115c2c680e701be184473b860e894b12947318b47159a142454a8a850ae23562284c5730a1219945478a3712f627cc4dd886c9cc72a8c5448665152d2d1e7398e7d0cca39c24fcc9f9003a006400d8936894b12945668b47130e271c5518a89152e0c242b8862f1026167424286be968f2b345a38a8f146e25ec4f989bb150a2a1c1b282090ae639ba5a3c5710a1215c45a38d5992fe26fc4fb8a39153a21b610483651cdd142618488130a12215a252ce851ab22ad45518a89152e21b431783090ae2204c30784a50b3914ce22f801112291296317858b0a16163406f8443138e261c29984a5155e1f843c58ab0894b1c0437e8e62890b10fc296858d0b16037c252850f090935667398e7f1ce1142637a86f70a11244672b8d591222213c7364e838612204a6acce57109e29c2488ce571ce639c4488884f156d2446741884f168e2ab21c4c38910b6395c4888a6512e626cc5338a6314c218bc2b985bf1ab2162c65086110c1e128c22b80e701be39da733ce6702a139de2ce85a11cee0684409815106163a0644c88cc82df066c061816f02a139de37a86fb1ced244674088151569121622f8911122e2bec38084849d0f231445c4e819ce23a04742ce731d0716fc73e4e819cae39cc73fcb471cfb20545554e758df61be437a80410b16328422d80df1ce939ee0e48e79913e235a5a3c62f0ae60c244098b470b16328430786f50df21bec22d80df1cee167247cc1c909ca23e446b4e77808214cc73ac48500222472739c815152139c640a8a9e9cdf0c24409832b1a8a1be437d80e701be0ebc57d8c6d1cd318fc22e858a9cc71394295c89912450e2642d83888a132a943f08aa687132b3472b8e6d07122aa45218ab3153a29b418482091416274c71e8e6906aa0dbc66d8a2a871339b472b8acd0a5639b472b8acd071214241aa836f109e0f641eb830916b239bc51d8a3d13c626ac51b8a390af2398a737ce6f01ca0cac1048aa315122a5c3178ca09cdf269c4ef8a231cd62882736ce57159a2b2455b8aad1336276c5098a4714e22a4c55082090af218bc1b283090b16204c22e84570b1a0c9c30886fb017a05c41d78af48a132b342848aa91486274c5058ab3153a29b4734c62f0412213c1ec83d71cd20d8c735c5730c5e1afc3618531115e235c0e4816f0c2139a636181c308520eb46a245098a1214ae53289b313d6298c530862f0ae636442c686110c1e168442786bf0d8605dc05e81a102a214ac16b8e6791962b6a284c50906ca28ec51e8a3714720c242bc8e65935625ac4f1884f07b20f5c731c62f10261634308860f0df21bec35f80bd0a562b72284c84f10960f641eb830916b2142451d8a3d13c626ac51b8a390af21674317860f0b42204c29c858b0b1a10d405d8e618df62b72284c84f07ae0f6442583091cc2271c4ff8aa315122a5c2bc859d0c5e204c30785390d7e110c3c8850915b6239c2724e6196b20c2442783d707b21d541048327075a0ec41d78429084e070c178825904c2087401f80a906a203bc72e8a95150e397e2b985a09cbb1b0c5de863f1601396e1b2835b14610e26712884f149a29445188a53149e15c41b28309041218bc19383890c21395e72b8e59152a19e45434e598cd219bc5424e57955a2a4c3328aa09cab0a3c3cf4e53955218cc54e4e518d4a1a9c00e4e4f8a82152c26b4e4d927e1e944aa4e4b81f61692724ca570f4a294a723c369009a0982722cab70eaa291a721c1b303b9390617382eb03ed38fe12187429c7b29645368e25159138ee5598e398f4a2b0271bc29d0f3938d62a3879a9c671d9439c4e31809201142db4e2f8a961282647c6fd191d38b65538633153538ae0dc81689c532b143d28ab69c4f027c3574e2587aa213a711ca6914aa0c3c1ea839099132adc5238abf19122972356c09f0d611aa635680a10d51388604e80990d6136960de811e93b336944ec4e1f837a048270ec0b100b5386e55185e3144936966d28a870ba2288a70cc1190699385e15b879c9b4b17242f18a1e971f268c2e4802493bb24dc31989a293b32aa454785cb1455275603c816893a301240238742939b1bd411389c990261cbc2ccc599067d27160fa834a937307cc4dc49c184122d024dec6190f3526e615c8214936b170466149b190ce32524d6c74716d500964be8024935325c44d84999933226b24d1c985135126064ca89a292b326744ac4955932225524a9c97912a525464b48950929726344a5493f931224fa49ec96d127924e64ba8938926f260449b496587c62e3a052c965014924ae4b1892a808700c4021403992b600e2487c027121d257601a8da480b700c402d40578062015a02cc03100b101460548050809f02a402740538152014a028c03b00a1))) (q (q (ReplayFast.packedGroup 6 0x3b1c6a28997141e175474a89d702463b1c77483d707b23b9c77a867315b63b4445a8c6d11463bfc1ea8a5b06de0f3c18483ad0b0e204c21381eb05e2095c2c5845900a13b1e74a8ee703fa3c3478083d907ae212477a45878ae22a444068e951dce048c4cb8a0f13ae0c2477483cf07b20f541eb83871dea296c339836f02263bfc1a8821d03dd0c8e00483230b0d39be2b88a928b0f291c2c388151591161e1b28a1313b6266c77e8ec6864720542c38e6f1486396c40c8f1d0646213a78fc11317b90c8e51e8367142e1754331866f146e044c2dd85b508e617bc51a875308b612bc35c858b0b2620341918b3c9e3b0d9c50b85d506aa0f3c1a680ef022628dc787c66f196139be2c38355102a0d5c1b283631e1e29645158e6f109d3c4e78882450b761a6c7704bdd8bde2f72737ca0d132a198c3378e6f151e0fac1f681130b762ccc426834f1e222aec12587bb003607d456084f90f453c46122849b1dc13c3e5158a59079e39bc77c834d01de044c6588a8e9df33a5c5664ec588b6163a737c66f1d2e2a3a2c3c815061218147378f130b0e17545ab8ee71d2a0cac06f80e51d8a3c3c7888ee907b20f5c77a86730cde3bfc45a8adb001e228c46888f118da3b440e486c90aae0144179825704c2087474e874510322a245578b4d14f13bd62ea8ef503923972774c3090baa0cac07280df1d2a3b9c5ab884d109e19d43398ee91dfe22d456d88a311a223c463688cb1da207240a986c90732155c0f3805105e6095a774c2cb05a20b5412b839904b2054c3ac88cd114e0142762c30916ae1d5473e8efd007600fc12e4e7d815202b413045878b0e0f3c1ec83d507ae296450689951e263be442587b91d8a2f843e08abb15821e6c2798b71107e195c5838e7d060603b41b784269d8b3c4c50589d3116a29647748a0b13263b9c74a8f171d8a31b4547845d1ac53be652c866f151e3b16184832b01ca3b122c3cf130612161c2de8acd0b7e174c2eb8a7f1456213c42686630cea19cc2da811314b23be459f45879e2621345e685869df32a3c50589d301be03945158e870bde3be278dc45b0eae162c4068b3c8b0f2a3c3dc83090b0e0caa78cc2cb05aa09622c3cee91416274c4c98e65101a161c38987450eae1d2c53f8bc915753c5e3168d451e2b0eb441f4f1386121814016820903fa081477485d51dce3c3c7888f011e1a21241ec83d71cba3bd40e480e51dfe14c45f087c10d7e18fc76588b10e0f204c2c784390e0d3bfe2ea8efe9e2320644e34f0d8baa213c3398675109a3b9c0fe802d06123c3410281fd041200b4184863f1da23b2c4588adb10261f0c3e382d10e0e10e41c883250b1d3c3e40c89fe9e1b3bec78185751e17162c784c43910253c0e44d8899119e22e40a98f089dd320645594e6f8612278c4f2896b12da26ac52188190baa28f4774832b1cde039440685710b0e285c51b87130e8a1d1c3a98a3f146a17bc2498e330e7e16c45fa87db0d3e006c7704ee98baa206451e89ab12d6278c18486051dd2080c7808f030cc619d433988491dee18b4768862515b6051c784c2d107313bde1018ee706123bec78483251ded3c262c685931d8211746364f07907e18941d6814707253c0e4f1896b135617547748ee70612213c1e783d907ae397477a81c30392039419483ad08563c0c41f4f05916a2b6c6368ed108ba164a781c96d13ca0c0c5834f018baa3b9c425884d0cea19cc1eb8eff916a22e456d8c6d1da2115477d88989dfb175418482090eaa23e47374efb8aee037c2c644558aea11542c54e87867a372c74381049df33a9452c4ef787262c7c1c84ef591a2234c45a8ed11de714c435f4ef18ede200a777c6f715193bb60d0833c9dd70a4c3ce4ee984163aea773c30907623b9607383289dc706cc2154ee1803a00640234edf8a1a1e5a76ec04d096d3ac610486f50f8e3ac2738c7c31ce139f6583879b0f3a187427c84fb056e0a3c14989d10032304406a4ba38412351258fc2d117450e262a38c4e80130e240048aab1cfa2c7c5544edb8f722eea58fca3b152a2c7c1b2857313f6260c4e183090412204c767832b0df21bec37a86f701ce037c5528aa715f631b431a845d0b16176453b8ed989261d9476bc7cf0e7139f60048e7c9dab113c2c740098012266c4ed8a13148e2b2c5508573102a2b241b285d51cca3b1e40c8ab69ccb08247374d59888e16ea004c3891cca3b1c00486691ab13b4e40c8a969da3190c31f8afe9d9f0d9474ac3091d29002673285d5001235666ac8a971cd7206454f4d5986ca175440e830904121d546ac88f986561e4640685870e25002642783d707b2129442583090ae618bc7618e6b1026183c2c5858d0d86002404487910a16039c47c4ec79d8e2a7c5638669109e38941e78ec314b628b41b88e969d9b205c55a4ec79d8e19a47644ecb83fa08146424ec79d8e3b2640a8a9c9d8f213c1e78383102a38f47618ec59d3228aa761c62f0ae63ada760c5750aee2bea75fc63f1d353af63ab8b3c9ccb0c245228a39102a290c7328ebb903228f2732c6690baa15cc7324eb9822604fa75bc5d718953ad60728a169d67160444c4eb18e262b6c757c51715fd3ab63da8069128d3aae50189cb16013aa62a58e150d5d3a9e3ac8a789d4b044c2da4ea38e063a862bf88129d3f07243644e9d844a) (ReplayFast.packedGroup 6 0x3bd44d78f551d5d1ade31683090cc619d433986b713c625ac4d58a430c4a051c7638a1706ce039419483af1da23e247864ec7935625ac4f186730cea3b1c786c84d1df30e641c982a705a23b4456d4ec787aa3e3451846b79d8e0d8c35b86bb01ca3be4054812c9df318147864ec78c0a3be47638885141d3b1e7c8867306120d947678b591da23b1c1ea89af1f113be635b86b90cde198c3168f951df202a44ef89f3022616d42dd85ef08e627bc3ac84b49f2b28ac54781130c4a16d46d385ef1c3a044c1b7813b082a3a5a77cc66f0ce618141b28ecf16b23b447ca83cf1f123abe4d38e99137538f600483831d5e3be47128e3d1462279c75d8ee89df30c2433a86730cde3be44f1896b1356290c51885d51cb60f545768efb1d0e2eac6e580e51d6e2b6c19581e11cb93be67cd8ef89f3b0a241cc4ef99df202bc0558a0b0baa1b2277cc6051f220c2477c8ec79d8e00f401f8343135d3b1e1b28b591d8d3be61ea888514b53abe0048ef91d5e3e5c75dc84f07ae0f6475d8f909def07f41954ebb8bae3e647798f029d5f181418486750ce63e6c52289e312d626ac52183670baa03942c98ee706520cac1d78eaf109a3bdc75d4eaf8ce63abc7c44c7b86120ec463d4f9b8c0a175c7cc8f0d9f363e4407283630ce619d41848f03010e3c341954f9b87ae19cc33a8f911e0703942eb836306123b3c5ac832b03fa3c0c01e803b02513be60048ef91f2f22145224f8d8cde28dc1e78e989df300247c6884f079e3be42528ee91f213e3e13d879c9dd3213c1eb83d906ca3b3c7c98b591dd23bd27c6c66300123e3c7c68f971f3302bc05586c89f1f16f42ea8f8f15993e5e3028f911f2b0d945ac8ec71dd322144eb4ec786ca3b1c7744ef98baa3be45154f9386ca3b9a7c8c885158d3e363378f8d110a2a427c7c5b5022628aa7c6cf8f06de3e327c7c3cf1d2e3e364428a2c9f170ed415483909f130f641eb8ada9cf31b0c35f81c90a2639e27c3c5310a7212d27c2c1b30d613e0e3d88afe9d0b0c3c7424f7f81de16d2794c51b0add3a7e77988b51eb623442898e9e80133ca40048f7f1f0118261c98609109d3e0654a863718cd3dfe79280089efb13944938069133e00427bdc817138d3de640b8a969eef18cc6334f758342030c0a94f73809a04aa7b8c1a7033a04aa7b7c6f50e961c4a7b6c1a31e953dae00d893c9ed3006c4c04f67970625ba74dc6451d353d962d2859d018e040a7b1c0bb0afa16827adcaff1eb62b6a7b0c30310153d7e3dd8aba9ebb15543634f5b8ce63bcc29886451cf61b1a7acc78d051100a60158029024a04a27abc11302813d56020803d13a617242d24f539a8a3a547a8c1fd15e93d3e2be80c30b413d364e087b29e970c2474a8329113e02f446781529e933a5457f4f2980123ca47a3cf2515593d160ce86c29e5300247948f251e870c241d98391109a1e2413d87b90f3a2a9a3c9c79305113d06073832c9e7317c47524f2980120f3c1ec83d507ae3ca479289fd1476294479c836314461cd452888171546319c31686490c96288c1b889fd130a27ec4c189c30f4a1ec45538c6d116a14a41a6834b1c2a042c358862109f60114120801a9e7f17e43b4882c9e7b205c5514f3b8ef220b279cca3b102e3cde4e08aa2973f1a045cf4f358a721672799c68117c13cc63d88f2f8f5e2bd2796c81714493ca67948f2514753cae74b8a369e530f5c1ec86051e4a270c4c189fb15523c9e1b283090766319c7678d451dce0ca428c81fd01be161463688ad1132204c46488bb0e06054c14483969e4b19046334ef986de3be2779c6731de53c0645a8f0115b53c8e2ea88b515b63b4472e858d0b16117422b8c6d01bb037444a4f2188b612ca78ec76517913c0e2ea88b515b63b447818e5d0b193c0e07180db1e0331b422a88949d9b239c56d48978b0e204c3898315112d161e37d86f911290c8e316883e801300241918587155539863dd8aa68b0f2ab42c38a3a970f1dc44014587902a2064551820913f6260c4e183090c0a2aa41b28ba3075a0ec419580df01ca288c2c3884f109a198c29d8e61150e2e1c5288e8703520cf2730c53b0ae21a0c40986fb0df23c0a5c3ce1506de27f44c281130b760d341a7847307d608747898d611549161e554875513f6260c4e183cf07b20f541eb8a5106de109c1788259043a0d440778113159a2a1c2b885a10b46204c340843f1cc10c8e0048323148a2b2c2c38b87145939762ba857711292e1e72e8ac71d9a03941b18b869cbb03941b185d7132e283c4eb83090c0a0e0c77e8ee71d2a0ca41958ab5075a07f47868f01079e0f641eb87b910923bfc72e8be10f82070c55e8ac308560c0c17e875d0f3a1cec732c1f5053d161e522858706ca2b1c1ab8a5b06aa284439a8a91179a15c42df866f079e32bc1a645878c0a29142c38ac71cca3b361048ecc9ccb35143028a450b0e2b1c1be8997141e275c1848817156a3c8478e8bcd152217c44168e651026174c37a8a810ed22af239ac37d0be21cd44164f1d932e283c4eb8f1d152216fc7324f218c0a29142c38ac707620df45088997141e275c18485710aea15dc54885f1105a3c7439a8a5b0676213c4268dc9043e19cc78147359c2a044c2da85b7069a0d3c34d873507d6006c1254f1d879e0f5474b8a5a8b0f048c4cb8a0f13ae)) (q (ReplayFast.packedGroup 6 0x1c72815ca2b144a408e1b28ba2a0431f3c39d501f911e1b2c2b6877109b2119c405830300fa07647fc86f2a02b29647f18a2a9f93292c7f18a1c9f4317942e78a8e91c30f541848efd0466205452d88e1075a3e842fb8f8d14593e864448371105a205c3b18779156a2af45408f438412116c7b748e1902a22241ea8a5b06e20f3c80a8429038603947a185bd0be623827a1c0e506e220b43bc8a81196f176c60e4897882e30d2119c3d506123bf444b85bd04660eb465b89d7141e265c52d8ac706ca0c9c19481fd01ae310c06f8a2d0bea17ac0ed836f1c3a2a04548813b0ae203bc65885a30d0211d47a14cb7875a16f41ea83cf0612220c7d08995141a29645b886590ad63e3451585f50bd60dbc5478e07069a198c65b4fa191060eb42de83d507b20c241b28ecf17462d5c193832903fa3e4c07280df1032271c4c489ff140228941e48b710bea17ac0ed841b0a0e15ac53c8a890dde31b43318fa0864702bc05484b713dd08ce2de83d707aa0f641e783090d6a0c8c4eb8a0f132e2b1c80a888f06ca3b3c63d80e504660cac55a81f903fa407c81190210d022a442f38a810eb23f22813c2f31d250c8e1e788830646265450690268647220c1eb83d507b20f3c18486b506ca3b3c5ab8f93046620644e3901d01ca0cac0fe8323203d409e41f86e108560c0c20d4fd18cf22a2244bc3d5079e0c2477e8897132a283456388831fa20eb45b886590ad61bcc0ed8ffc9fa3220c52c8fe314560d8c7e8489787aa0f3c184838306ca225c1d68c43204e284452d8a2d111e016e0ed836f085a0afc1e6819503221bcc0a2856d00b5409e1848365075a310c5d183d51032220c3658989144a0f2481381db083640a62b586f2a04f2dc4018803312e225a4812c1db06de051244bc36507aa0f3c18488971746310c80a8883103240765298fe31449225e1b283d707aa0f641e783090d6a0ec41d78233112e275c5078997156a405444785dd01ca0cac0fc81fd203e18b4811901d2043212c5f087b920422af2811ce6d1f12145472e858ea0431d7439c88010e3a15b42b5844708d1407e07285dd1df631342c68e5d2019407633186e90dda15b40e188e1983a2a0244bc3d507ae0ebc11983cf11061b2c40c898914a6225c316865108362a5c1818573084e0dbc6688a24912f220c41f423386ca0c2438482090eaa2d5c1958fe901be1e4444b881311c223cc37d86f50465406e21586e310154066181842aa02f15cc308501594b628b4809c88f1fc54046181880698571a2461542338466403e1798258a01b230c46981070396049a805c88316e540260f182a50511401e2ee8d00a00b0794106500381ca04a2800c0df11313d361d98c670c92192c74a88b1128a3d341848ffa9fff205c4ff4ffd9f1a28aa7fdc3910f12213275cc1db1d713fe63168c669fef170c7c34eb986de3ae27fac4bd088e11aa7eecfdd15b53fce0728ec4917f22fc3424ff18e0a22627f7c8d303953fb606f85869fd71a543488ee09fd300ec01f89c7041209727e4c04d1f913f9e05980b7188e1bba7f2ce7d041227fa7f1c1db06de10a27f0c459095d3f762c388128d973f7405980b70d961bca7ecc1db0bd6334a615cc2b0ca23f6431281d302d2034c5dc4fdf8ae60c2406f814f01993f7605980b70de13f6e45180509fb3194434486ec9faf01a44964fd58c2e183c0a7814b0c6a2bd27a0c30907623d027e9c3091d2a3b9c1958afd18d93f4640c80e519822aca7e7c3091f8d3f3631a858a9f9717ac7524f658b9a3d927cec8ef01863e727e4c5310a6e12d27e3c0e519813f16072858e9f87179c5754fc188fa3efe395880d0b393ef63238fbb876e20da7dccd6d1d3631b27dbc2cb05aa097a7dac25f04ba0aac1794ef98baa0c3c19e8e870aee02ec0618ef90b193ece2f78ea49f631c04110872c9f5f112428e846a9dfb00247a38efc9f5b205c5644fab8e061eca362c1c30d893bf60048acb102a3bf27d4c47d095d3bf60048a471426276c4cd8aad15920d947d48efd156d3ea60048fa790322b2a7d2c5730b153e8e23a8f909f4322cc57d84751ec93e7e05d81049f370b2412f4f9787663e561848f8c9eb307b47ac4f6d916223bc1d983091ed92d462b88b509f1b0d8c6214f6d96823db47c64f918af616727c7c02b005a0cb27c6c39703fa0a22322cc671b9e19143d88c6c8d6f15e440940098d6e222c0044f878ae216727c0c91909053d5677387069e930d8c63d8f489e1b151427f4ee99dd2188235bc6b71e1a3c945544f43912a3e22786c6b71e1a270c4c189fb14763e043028f4307b20f5c7934f0d9e4a1ada781cac10dee2aca77ac04d09653ba60dc86289d8f072445788d69d771d640268f869d5f091c3a1424184820d2a748c227175537061848dc08d6f1adc5558885001138f63af8bc8963f1bec37c851915e91c1e184832907260e4406f81a5163d1ade00486b71c7a213c1ec83d70e0e278c4d58a39148615cc31785d51d211c1e7578ec31d762a74321863f0e0d3abe7c885d5094a3ba271ec669110a2a7a35bc0091c7a1adc7cb8eaf0c8618fc3838f9096b31ee47c7470781ca175c1b1884f07ae0f6442583091d9e2d6419584a5041207f478188b101122f843e08ecb0e0d37061d88dc09d5f190c7c8884f07ae0f641e78e2506ca17547678b59094a) (ReplayFast.packedGroup 6 0x25a477c898503b642cc4b6837919ea04ea859c013002a005c4cc8819131214244b4899d13020d6c77c898503b6221c1ea830f12c6256c01387550412423c195833d06761e44077821f102642cc37c89791fa6146478d508f806e00cc0188017002a004c2de85c30bb204f401289530ada423c26850d786f2420277cc3d512c6256c0138869179a371c4268ba71df1142600b8015002626044cc899d06c20f54187881913121774072833b065608744b1895b0062009c01a81e1041608244b6830504e61df44bc845b0b1e164c7738ec10a1143560098015002e416c869c815133143361be9034a0c3116c826505b92ea27744b8905b133a005c00a8013219a41844c0886507660f54187896312b6319c59a8e25174e1824868cdc10e0d4186866899d07aa0c3c00b8015002641842f485f712fa2c544a85061911a43341879061002e0054009837b127a433440b89c1131141861d99061105940d6019803120694336019803106aa0d641ad8969132a42962fb9034a0b727744ce8975130a2e3e4338f2493bb25c400b801500262e3c82d90a5133243341e783e907e20fcc05286a50d421a5c49b89dd12fa15e40098015002e26644ba830f0cc6258c4ad80271c6a26441d98e8ca19f21ac79250cd971e432e43e8858a19310d427150a592e22e3c82d8873103221644c483f107e60c1c85280a51c6a2d1c4c850c7806600c42048405027541c64399070a0b72e3c82d50c58ce23d1285cc1010b41416e00a8013002e218442b83e910c621fc4398975130a3c944cc4b8f802e0054009907d07e62e3c01286a7218139e60b28e790c552e3e4b8907d21722e3a73cc79907552e3e2ca8017002a004c82d898106b60c1c1f9819700e200cc0188075218a25a40e7887d10b6198c34c86a3037a2e3c09d8379127a39e44cc8819131219741048f15064d39e60098017002a26144b1802710d627746b68837056a39e2862c017002a004c82d898107e643043318e0ea0b70fcc00b8015002621e442d86630d321a9c0de81b3130a25f482d803300620df409d50c381ca40da85cd07d21720fcc860c87d10b542e600b801500261a8c35390b8a17f0c1c5a450a5802e005400985730ae2429285ec3c3074542ee40c8998a17324dc2bc897ca0ff03bc089907e9b8f0f646e350b7802e0054009862d0ca224dc85ac5730b1942ce019803103b617d409e50b18b863282857c87110ad14462878511194942b60c0817d194142ae2b98cd0a153080c72e50a786f2390a852c0250d3a24da851c3dd15b542863f680a4a13f08ec1f58350a13b2bfc56d909b87b6372c426509992c6005c00a802700261ee43e7884d1096252c1ed903b0e8e2f6284bc29b0f3942562cd85bb0049424e4c487a5132142462c4832aa11f16bc378470b90261c2c2c5508d86561c442c9508b8ab2071c364508987de2e22840c031006a4202843c6971651421642c885b0fbe1f7434c80a4a1073d5c0125081860a09e283fccb312f941f63ef87dd014941ee37c86fb15f541e62bb857515e541de3318cfb133941d600b801500261d8c3bd894b1a6a24f2839c22704b141c642c86a70d4a0fc40524f57806600c47ab506f8f6241b637c86fb15e941863b79061131141ae2b885c5195941a62a4862aa0cf0fa443c885aa0cb0b5c58050638e5e03e474e5061802e0054009877b19ae24f282fc0e720bb117422b8af4a0b72544683c5bf1a0d41660198031039e043c09d5057844e1bfc19f80ff1131415623e90538ea21cba828c77909b1413e23f848115b941362b885c51f89412e2b684d6a093111c25050478ada1bca166c3a505760eaa143c2cd03ce0a1a822c80f064d410e1fc83a2a08327f400d8019134540fe312862b032a147c03e4af384062bca81ec6fb0616204a81dc04115fe40aa81cc0f715bd40de1d98328a06721fc5d2502f836a0472815c53703562b6a80fc33d05a60cfa80ac57b08ea168a7b6c23f06ea09d2793c0d9061a0ca2470c77700aa135202dc8e11dfa3db4793805a9e970d8c4e04f278b7a0e0c417888f07aa0f3c7938a591f2e28ac2fa85eb03b60dbc70e842d057e0f340ca8191027603bc7a54f8f803600740224f4b951e15c453f888f0b42168c331847308fa381c55d87ff0ff21ce2793c3b307ae0f641848c671f1e407c80a86370bea3d2c4f789b71e4d407e1d9830906ca310a02dcefd070623844178f6d111e0ecc1ea83cf0d96407c815902300b62962815d01f1dfa0e0c470882f1eda223c36583b307aa0f3c529805ba05e016c815501f9dfa0e0c470882f1eda223c36583d5079e40bc80f8a5900b628aa80fd02f1dfa0e0c470882f1eda223c1ea83cf203e38747a58a4b2066287281ac1db028940ce1b781db085a051415f903183220f327e4c19507993e4e33e8be09edb23841d983091dfa3e4c7c683d5079e3f241eb83d507b20f3c80a85f51ed94056633863706120ecc7c789a713be3c9a7c9c8e107660f541e78efd1f263e5c80a90231f914056447901c9f270f541e78efd205e3e4c7e4c88f20293e4e47083d5079e3bf48188f6d9e96223c7e44f4b86ca0ecc1eb83d906121d642ec8ecf1f26319c7c783290c6e19242c2858910260c8c7a58f6d0f1a0e5a818c8e1203f3bf444786cb0ada319c31686f303b625a402b901ea05f3e5c470502d88d2)))) (q (q (q (ReplayFast.packedGroup 6 0x44962b885a2a23f40d41b38950a06b12c40188fd9206a17d488f50f18bea40d2870c6210a9e1e6a86cc19d033e213a7a6c3f918bf21843f8885a978b005c00a8013102e2604878897d21c215c440c89990962436462f8bc5130a190475b896906de0d341a5907f0496198c3378e131339317e00b80150026436449e9125226620644cc84b112c6009c1e783ef07c626747a68974978b223c00b8013002a43844a588171302436449e874f21e225f42e191250ae212c462f897908fa168c077834d06a60dbc10e824b05ba25443978bc5101e3e3262fc037006a317a899c017002a004c40b898110322664258886310d621944c2899d07de4212878d125002e00540098817130220644cc84b121e2218c4358865130a26741f78ba4a24b005c00a8013102e26041b290d912d943c68928017002a004c40c8999096200c487889851fb244cc4a889372273039488650f1802e005400990d9127a449440c8999096200dc01a8f251b9e190449c8efb0e3a1dc44bc90f112d244de1b7913582262f4a878c013002a005c40c89990c82039475b8593102215d422c90f1065544ce01b80350d121c7400a8013002e00c42588fd912a2039444790d9127a4494870877112f2013409480ef0b76127c2a680a30aca092c4038353081a0d3a898c1130bd62ee2897c3f910c1449600b80150026205c8928980a1c300dc01a90e0a25b21f4844512b85d2092a894c2eb0495449e1b781db08493f8e0778bd2978b0eb42588017002a004c7f1842b12a2070c026812d02560c940778bc4a24b17642ea8953130a1dc484c5123861a204a890c24b06a5447643e911ca23f25e4019803112fa18042fd857108fa076c68285a2a23b0fbc42c511b81ca254288cc3130aee204a88bc52d0ab54456364852f0ab1444e2288af498eb070c63a51118c6e20da887cbb9126d44362b986370b19442e394859ca21308f43a040cd81be0332883c7670e7544165d38e86a2070a6c1d5510191ba083287fc86f10b543f629b872aa1431fac85050fb8bd616d287cc773100143de14d87a2a1eb15342d850f3902a2652878c96312b6009c7a8c2051ea143be34084790b3943b637c8898a1d7116c4bc4b1f92c6256c0138ca5163e1c4a874c70d1025439e4278ba7117d4396072812ca1c719947074f31824e070c3764d418ef242624b8c5db1a4512c600b8015002612c44ca90d312e226242588817132925c6258899512e235044b4837d212a25e47988cf512d943362fb90cc9e630c1c4b1895b004e0d5c1048757167a330437d86f901ce037c798509586fa17e479dc88b1e7535064b884b1132a27744b6837b19eb1dec84049dd81ca3502481ce5d15b51426124873a896314244b88037002e00540098035096224f4481898913ba1d1438e49dd92e227744ce8509002e005400984b1127a240c4c48cf5133221941ad830712c6256c01b8027006a387c38e90e31296089c19f833b191e0f6c4aa90950f721f143ce8adb04f61dc44bc85d921ca1c0437f889501be3bec19586490c96081457f50e592b6009c4098e5d03fa07ba84ac0ef002e0054009884b0e62198c2399094a1c700d44b88509002e005400984b1127a240c4c4803721c31d7438e50dd875a428e31688369df31f0445a4cf5802e0054009893d1df2240e1c18cf5120623f4104835b060e0cac193817d213b0ad41de490384121d541ad830706560c9c0be896312b6009c15a83bd120622c428b87130df61be457e4cf584120d6c183832b01ca33d270fc3dd067a06a44274cf584121d5467a8e1ea11f02f40a84e1f86b60c1c1958e1f130a17543c8870a9c3f25a40ed888f0f22423c3854cf586b608241838835064d12c667a84b1213a25c467a84b121460d6c3168307002e00540098637126e387c86e89509c3f1424019803100260de40ed85eb0276048470f81650c49437e80f8adaa147005c00a801321462544183835b21bb20d462150d787ba03dc19e50a386f240d284ec6411309426601b80310ada179c26c44b199ea14241c189dd133a25c401b8031002e00540098035060a42644c2888f0962254c3be856d04e635ec26982eb0e6e094284cc017002a004c84c85df0bc6254c4b4877d21ad4266432835b060e258c4ad8027106e373c6e48ef3077243644c487af213912c625890d9131112c6432825306b60c1c4b18017002a009c0098753106e1ec41dd87af0f4a31b44568aff12aa229c84c88071006154c3b3894b0dea204c86e832b04061c4485184af0962179402750a392c6256c013847b08ee2bec063833d203e428a86ec6f511760c1c4ad802701820c94389845315f608ac0f7833b059e0a2a86cc037006a1dcc38e4cf592e20d6c1838509070627744ce8017002a004c4cc83c319ea254444285dd01ca437441f862d0ca226144348c430b1a164c1958dc91de60ac486c88fd12520ef403281790d9204b42568558a1bb20fc03ac0e50bba01c403a90b70cb9436e334884f0c220f3c0a383a4a1b3258c4ad80271d8222d40f081e307b60b1c6e582d8a1ab03942ee8963004e33442c781810a2a42ce1de889f1201416e38788129df320644c44cf586f214241e18031002a00d4182908117fe09bc3b383e504a12ffe4428bfe8a1325c44ee899d006600c400b8015002625d418783d520b643544c0850906b6) (ReplayFast.packedGroup 6 0x428632086c8a13306d408f50938ece2f4283fcbc5131201c488f84b1002e005400980e506e20db44c0893d04120cac19788110612163415a883521a941e63ab915a934b11f42bc89a4a0ef127c2dd505b81de0d4a81ac037006240d282cc74b08fa116c77a50358ada1342819c2e3075540361d691109e6312c400a809f023644826bbc67f109d339e08d8352931b0ad486a407381ca0cba038c4b100e226741f7834d069601cc43e82cb90b2216c0de90a080e701d4039407180e601c403ac77d210101c600b8015002624f40388073223e2f144c484b100ea1de43b28981138224e41f1834b043a092c16582eb05ba2614447856d100d25f66bb824a80eb01c4039911f0962005c00a801312fa42544c0807512720f8c1a5821d059643c44c2497d80e201cc88f8bc5131212c400b8015002601d449c83e317a60d2c077821d12fa26043aa8209059609644c282f12132223c08f81d308590b2e5e289890eaa258c01382090f5e1ec46e78259116223d417982cb05922cd24becf3b0be617b48a8898484d3190465f407580e22f144c4911f138101c688f8bc51312005c00a8013133201c44c6895100ea25d418490811f8e24f203ac017002a004c40a8981163e26744c684b107c62f4c4b283c3036a01d46c28ce680e343cc58f899d00e6447c258898d12fa2614798807107c625d43be8efc80e301c40ee8b1f002e004c00a895109620d2c806826912e940361e18ce7910a10a2134c3091dfa310c1348ce69e632c7c4ce84b107da0d34077811b22a12c7e25883ef19f62c7c0de834c92fb221c88f898d178a262400a8013002e12c403a83ed03a60d2c214842d075a0f0c1348975174624f203ac017002600544a88bc5131201cc88f84b100ea179c4be811f0ae203945e9858f12ea0c2482d832a80eb221c00b8013002a2544039911f0962403403a834d01de039485b8f3080eb221c25883eb014a1584374865100e940363318ce5096200dc0188013069a0d2c08f85af0d22134405286d905ba10b24c6c0730962416458f90f113192c7e25883ef19f621cc1a5885905d6450a4c6c98509622674894834d01de044c8a84073978a262425880330062005c00a801312f243ac3a291611302116c806897d194a01cc4c285fb20f219044b48999028203bc83f8f0f20ed01ce5e2898912f2116c00b8015002645844c0911f21d640344be8ca50c5a12c40198031206640d40ed898d027603bc83f866300e6266467d899d22aa24dc58f83ad078625d41848ba3218e25b258fc4b120b201c40098b1f202705a43124073978a26244bc911f0e8a15c40398b1f12ea0c248748b40963f12c41f1901280e720bc5e2898908b615c42c780150026005c06f8ca502fe12c40398071079a0f8c6ba87b1127a082458f5033978a26244bc845b002e0054009915f201b25e48758745002e005400984b121263d5c4a89033133a41e44c28595178a262422d8017002a004c072900d0b1e03bc2b9910ea0f32f144c4845b12c6256c01380e50b26163c28c8643101a41e459e5033802e004c00a8951096201c41f7834d0696046c819898503ba45a44cc887310b210b413490a0a2d32f144c4864122cf03944b8503389620fbc819509392f243ac3a28017002a004c8b084b121260d34077811312a2180c35a9167206626728b3c595201935de1758d76a01b2f144c4845b223e12c41988963004e03942c9858f024e1464406857721b205ec59e900d04162bfa849cbc5131225e422d8017002a004c2588071079e0f8c1f583ed07de05a4052899d109e198c849899922ce24dc31286512252180a8b3c5730cd2163c4c280e50bd625a2849cbc5002e00540099093172224dc2b991658c6e162a8b1c4290ffa10928aac57922a94586875907592f22f144c4845b20e9456e1048cc1101e2cf2875c979178a262400b8015002643ac4ca888b105a116c8ad8985219a17a48afc951172625f28adcbc51312116c0098015002e20544cc8cf5127a447c320858b178a262400a8013002e20442b88fc7004a45044b450eba1d642044b650eb92f2447c5e289890ea643ac8ad515d8f762132875cbc521d626228adcbc51312082400b801500261c4c7b786f7131a25543e78ed70e7611cc10e84af04b2154c178880488a7114c37c8712a2b3256c013830d22af0c2c57d51558cf216828a9c56510014546787897ca29f3f144a8514d8c82358a8a5c0ef024d45264088eb6a28f0fe442c51458af219942d05141896217c47ab512989620f8c4ba898522823bf2850c015214244a28a1c54f014944fe3208ca4a23f00540098017223e26545e28989227e24f41b1820912d2434c8668985178a262484a86411e3625e289fd11f132a1dec1aa9080a27713e43e9879a9edb1dac7b6511fa23e26141b3896922760d5400a8013002e0d944b69141227e204418c858d0c822ffc4cc5141896241640388017002a004c1e783ef07c60fac4ce8169014a213c5e6884d0cd2009449b811317220d3c4c8823f0f76252a89dc36712d20d5400b801500260d944b6913b13320f0c4ba8309218f44fc2588031006a101c863834904dd44fe5e289890962005c00a80131aea0d344a581130dea25f489ec571102544ee1d691338c8220da88fc81d06aa005c00a80132266447c4a5513386aa0d944b687672101)) (q (ReplayFast.packedGroup 6 0x17a43654fe793ea1a4c7f351418c6e3342665c3070612332c4f450f38b92165405980b1012a024c04b85710c82163406b813d01de04842d0914501a6198c879512b8c5a1632894c5c32249447e2398ed69def0c2c77b511b828a050c067812099830d94660510f911e1b2a879c62513f1412626b904909b143c604888e5045d43ae232879b0a9a11322ccc8110b3143a65248a711a7229aa866c34f22560d3285bc2d70cde3c3c2b881a70b3a14e461e508587f61fa443050639f7e16742d287c5101a15ec2be90629d67173c6294df38afe3aca680c18302d51d062b687650926179c6f990851a0230e43a09089206a1a5437581af0b7142263ec86910aa11d063ed874105ba2012680d08513d21d9424985e70ada37cc6808c22a10b27a43b284930bce15b468084d71c7a2fd439f87db206a1a542dc8111022e015c11c80429a03008c39c85b10e7e1f6c6804af18cd217546c8858b08ba116c80b884f1de61afc0d182d715e1399e30b860f034605d473350838ece08f439d508187660ee41ef88bd18d941fe74d86bf0d8615540bc8b00a0fb1a9c83cc3f310b541d643990718fda40fe1f88858a06b27a400d8019003a26a27f5c8851f230c144054f8f8ada223c3794f31a2320c4444c4f138a2e3c4603489470f653b8638690449c63278400d801d00322542710c30717b535062198f908027004c81f4d0180263faa67ac0131f1d32d60098f1098eb004c7704bc580263c4a04dc01301352dc60098e208133004c04c40458026011204ec0130139011e0098046963f004c7184049802601224e8c01313a1106e009841a960f004c5b84af380262c1a03ec01300f926762b88991860e204a4c4c8191421261633c884a92f3061c0b4497585720a7a4b6c18b085525a60c781dc92c70d6c65a42318732079c118495b88ba115c579492f8f9e1cf2165cb5308fe139c22240378dea00dc05282ca8df715b43b284d28963168c29b85a085973a7456d8259055e2bfa052c2251e321cb203ac0f90b42067c09340718b4231d40934037840e07fc57a40358ae2163c104802708ae0cac197830d215a226415a88ac80670db41f18d748063004c0238045060e0c244d48d471271009e101830b0655005e1f7801586da0d42009c4b10066004c1b68074802700540098017059600d44ce80711a0226040198869130a15b45e289890062252c3a386f512da16544b48863127a009c81a84731c5e1cac37488430ca216742b98936804f00540098017006a26740388d0113022f144c48031129625a41b282091ede145c4348985006625b44b180270bea2544072845706560cbc8ac90ad056a31b2018c2cb21e612c44b68035133a00cc1658071178a262401b8031002e00540098869130a15b43b284d3092215c437d87db0f9e1cdc052899107da1bdc1a98813036a0c244b289388df700d44ce807110d22614019856d10c6200201ac07110c612c48448975059612c44b6859500e2218c00b801500262614680898119ea0dbc1b68cfb07de369442c83530fbe092a019c979178a262400b8015002625b422d857112d212c4019858f06de446a019c017002a004c680898119ea2f144c4896d08b615c41658969163e26748a780150026005c4c280330062076c09d80ef006a1bec49e403580e2218c2588031006a0c14137834908591bee5e28989002e00540098d0113021d4c4b68571059620bc4b4895b004e08241b28453167a41e440786fb01be039c44d870b125e14648aa864c99eb0b2c038886919e9340640a82ca99eb2c7c4ce499581ca41e2165c013002a005c4cc8071178a262425882cb133a21944338995130a0dc467a90cd127a25441b180e520f2254c4c6c5f31e750b2e165898512eb12c41f7807110c64212165c4b107de004c00a8017133201c4431886b132a0dc467a834b05960d324b6c07110c612c400b8015002600944b6898512ea26644358867132a26741b883ef1a8241f442c49758026005c00a802512da261403884b1102a2604434899d19f61a9c83e907092db25a40388863178a26242588031002e005400980351fb225444c6896d06da0c1467a908104de26043b3823b12961bd46a080a50d2234041e783e307de25d44ce886513320c2407288130ae642dc78389369a03005400b8013096226344b6836d060a01c4431842d03860d34077803119ea26047ec895112d20d9c6804d4189620fb4681c11b0699263600b8013002a094c6a089811a0626344ce4d0380e2218c258869307de340c798907d10b9263600b8013002a00c42588fd912a20da45e2898900e2219410480e506560cbc40883091319340e038886309621a4c6814d41896201c443185e91a820dc483a882c9eaf1dec41649698962005c00a80130b7a41fc4b49083004a0dbc7ab5083802e005400990830b862602841d07f12d216f403888630962005c00a801306ee420a83fc017002a004c2e285db0bba175c0128953132a35044c24071802e0054009907f130201c42ee89690962170c01280310baa3f644c2507f80e243a483f8984a1d312c400b80150026175c2df8969004a0ddc8a0507f80e216f400b8015002641fc4449083905a420c3bc8952a10716f42588017002a004c2ed85c1210625a283fc371096101c6258807120fe0dbc4b450d58fca425a863c7e110b1) (ReplayFast.packedGroup 6 0x34f450686cb13fa21a44d080a712c231545088dcf0f621ebc81e88ad198a0c3444c8453129133164b080a71a7a283436589fd0b0e27841b3886918aa28443d88dcf01e627943d788ad207a08244d0832b102603648764c559a7a283407989e50412161c4f0836719b634f450686cb13fa21a442080f31dfa27b41e180b50166332c62a440f9a7a283436589fd10d221040798efd13da1c242078a110bfe19161e184ad910a20fa207c40f01e627941048d3d141a3dbc28b86f50b0e278436589fd0bc621a44d080a712c2373c3d8903d102631b4034830d15f624b421984530e561f147588559038a19d4363440f81e627941048d3d141a161c4f083670463204466d40f39a7a283436589fd10d21c244d080a712c2103c1c18dc7198a08c407989e9095a28443228cd5116912b61b6871f016a02cc256884f079e221421644ad8bfe1b2c4fe80b501620254049806d00d6025c331866f0cd227d44fc86250c4205a400f8119043216d42dd827909863b6a079cd3d141a103c18482310dea204c36589fd10d233142c389e106ce31ec6e389a1014e0f547128aed067a2eac3348dcb0f7603cc56d8437119623043898f7520120e62118c6cb13fa34f45068869081e33142c389e106ce31ec6e3830904a626840538a05095a27a41ea8e2515da0cf45d586691b962b6c45c88cb11c63dd411844ad816a02c42564cc58d9627f405a80b10ce62f847128a0513d212b63b38c32881f34f450686cb13fa21a44f6840f142212b43398be1140a1d9c68b44ad9a7a283436589fd0b0e27842f1836710d2103c50887b11b9e094c4d080a712c21ebc03488b115fe24b44728cc513d20db41f18bbd1aea0eb45028ee119aa2b6c0e286750d8e213c2ac8f71095a12ac389872f040608ba66ac7c7166a0b4c8c54cc586ce2684053830721ae2b6c6e59178881f34f4506858713c20d9c05a80b30786331462a87090bfe103a662c3c3177a27a418380b5016602c421283cf0676087466f826e977b02d4059836d07c610922c3d18d198a27d485b81231a7a283436589fd10d22684053896119aa27a41ad8dc91a320de44f282090656039c06f87911026161c46188d3020a072480f8bbd15b5346669e8a0d06b6463466289f5216e02d405980b11a7607e410489e504de087419d833f079e03bc2128dad0275335666289f51a7a283436589fd10d202cc058836f19aa044c09d85ef01ae27c422d834d0b260f3c320884d1422221468c50b799960c1c74c89e8998b34f450686cb13fa21a4337857119662f344258b9f216e0cd40d382d706123312207c40f107d42de2b886cb13fa19bc69e8a0d10d226840538bcd1096204c37a86f7216d34ee18380b5016602c44b1832b075a035c2128d3b0275463669e918d1419461669e8a0d0e1201b43a2875513ca0de48c28c9899df34f450680b501621d143aa874719dd37d61838df49a7b34f48c8888b23260d541b8837b06fa27a44f289e1060e3f1a8c9c6cb13fa219c05a80b31a6610b28c8c0b7016a1ee44458806a31f146428986c8a31b1b2c2ea89fc9ebb19cc7ae5185a30a08628c5c6f50e59462610d81f69e1f16fc78751878dea1d2c5965185816a02c413c81f104ed460613c8277221f07c410c4edb8896127a69ec815142133164d080a717bd319600f8168983f02dc05a8c1e8d9731945088cc51db628548878d3d10c6219436585f71419443e66280b70166025404980970ae215cc4fa8c4713f217ac34486ea9a7b34f4316910ea2fb213c0d385a0a21f31945089181198a443c2fb85f513e217ac4fa80b7111e381c331917c9a7b3b6c50a8cc5221e17dc5068c651422223c05b80b5016634f28c1c3cf166946062de910ea2ff192c41b51598c9211642c55065816602c403581450286033c0754edb90f63b6a67bc0b30162170c67b8ca10b46035c077813ca0b3198c42b4fe79a1e183a76dc0b7016a310405b80b5100e331436585f513e23f9c23e8c6f0e8a1ee4674872a998b33146328a111db628344328a1510c6419436585950c0241643b88ca914014166662886318dd3b6e66288630d9602dc05a905910153326385845e998b223c83289e10b8a02dc0598cc9198a1bba664ccc9142a278483285c518ca28448ac8c4c9993223c05b80b50166332476d5059a0ca27842e285f30ede1dec3b189f11402279482c8a04a2fb314c61f8a0499933324832517b83ea0eaa8bcc3db16691a1e450893b0d0d45de1598072a2eb03e434185a0a2e70db46ba4f358a763cd28a1c7c7166941964fa9065141a22248a14edb8dde3b6c403506593c2223c83251718ae64502832c5dd188e27d46328a11134202dc05980a7012a024c4b080970d961bbc7f385e70cc61a2450a89f113f2219431b85730b1a038c2c59111202e183c425884f08b20ad40d1853520c931964418c64a2df13ec3104ccf853e1e8a56ac76115a9319666c8ccf107e0f0c4f68309016a02dc40380b70166333c37786cb10761f3c50286f518ca1a2489e89f49fe715cc7f94ccf8ca2333a8b6c753167945ae1b38b55988603945aa5169838a1b0a8b0c181065109ae1a9826b0699457e0b383a8827304e40764ddb8776376c197515b82ee3f5e7eb8558a2b3025404980970c8218dc4fe868d13f145462e68c52a29f059c3144ca9816e02d43d28ca8a287))) (q (q (ReplayFast.packedGroup 6 0xeb41d28eb19d0629ba059c815102e2ad440e83ef01660fcc1f88cf70fba3ac442b4ecba27a2a42763c3f319ed3afe37a913c9d631a9454885711c413aae172879c9d3f08748c54e9d87fe36da73ac35719ad39963528e478fce215a6ddc81510b6208c3538cf69b6f1fa442c4dad8b7e330a69ec6a51a43123c2d84d17902a2af443b8d171a42215c17683f30fba33da69dc47d0e921caa690c81519da2a442b88817156a1bd434b81bf19ee0ffc1fd8d199a9a204a68bc81510ee216442d86970d321f7c67bc06b0036007400c8998894301ac3318815152215c455e881706960d4c1ba882b10520ddc02b8a2d1b4a3acc0108a810942135626a84d70a4211ba676c87719da2e92677c7dd10ad33b603585e90d2616d442b85b119d306ec59948238d4a216c430882321e9336602a82789997015413b4cc585d6025a655c11b0b69025e0358096995301ac3538e510036006481a8047008a0d4a64cc8671eb527363a589cc890b20342424c978ae239d263fc3631f8d310e1b38c4298f3219c7bb4c758ae63f52119c841046531464078f30989b0eec840405b84a6016a624c5dd22d5256e016895a988f1d3c5964c3f8082413a60fc309206d300e0168eca801321040044bc1807e3a72274c4e921d52ef618490c2942b02ac7634a1193163aaa500c5d31d7d27f62a78e3493eb1d6472349f18dfa325a4f6c7db210527a6020902a93cb1f843a149e186da427a4d0c2a91eb126261718e6492eb151476d496183e625d24a4c0d3205d20ee035801b003200744a5471b980602d2365c0d3213102d60358019003a006c4e840b394b6205452c40b1948608fc55d40a780d62f0204bc01b18e901ce5658f0f152101ae0398a0100d632a2036c6411d6d01ae0398a0100da27944c486cb13fa17540398a0100d627c43bb80b5016602c43208097014e27a4183871b13c20de413c827703f2087419580d71b6e368a38dc0731402039466d8593016f07e4227871c814f1b2c4fe886b18ce27b46358bbc812f1b2c4fe864110d6319c4f68c6b18a101b636589fd06ca258463f8a110baa1b2c4fe864104a601ac4f88073140202dc05980b100da1c7422780a71ac6162c06b80e513ea20444f085ef09ae334c09e849313d203bc676406d8d9627f4320806b13e201cc50080b7016201b404b81f90e3608544dc84d909a6008c41d879d0f7226844f08c7913ea12844d8894893431b2c4fe914919b5258603589f100e61dc450040a78d9627f44d080a712c2163c2c988110c7e190c765832a941b0c3c19f4a099a660d2a502c3d5175501ae0398a01102e01aa2c3c8370d860ad486c907e812b19a4049c6330d7d01ae0358c7f142101ae50686cb13fa01cc50089a1016e02d405980a712c221ac035887d183e3124403880b187e1ee467487d10ee6281450489e50f5a1eac7d8872b1956373c23b847d044e31b457d89f513d20fbc74c842b0b0e2782037c0d9065501ae5068a1500de01ac0398a01016e02d438a880480df1b2c4fe886b00d6128c04a8093012e01bc3dc89b110963644623866313f218842fdc44908d101ae626807314022064508871d0d9627f43208817141a21ac03589f5094602dc05a8c6713da202c402887d0f72285459a83cf106e212c1d68663074632644dc406b8d96165425180731402205c2fd80731402206450886cb13fa19042b88817141a01bc035866119a22784832836f21e531360398a01195201cc500875d189931de1fc834a989b31dc4fa8a050d9627f42e384a3103a27d40398a010d9627f440c8a110bf619042b88c4d19ee278263bc07314021dbc3b98a0d13ca0d940398a010ede28343ae8a050d9627f42ef877313ca1d144d080a712c233144f48819142221ac3208f251df627b41f18e9913c231dc072804d1d6e11cc096880d0aea1cbc25a81c50aaa3a7263bc6cb13fa28342ef84a313c2180c072804d18ed33160398a010ede1d7450287450ee627941138307067e0cec0d383cf0d9627f463f8a110c82331443e8cab10b1331636589fd141a284443583cf0662268405980a712c228541ed8dcf106e0eb415a91631d3e048c1c04cab8f7233a43964ca9902e283264cc6cb016a02cc5de842506f234846dd4c7f80e6336263cc0b7016217bc26c4c6f81ca0d641944be38ce62f82257c4af0d72314a156c2b1055a09624a4c7e1142903ce451805104bd01ce0798a1510fa2f8c039894898c33b044094c55846e0d2a620c01f01d52d56768858a80e703cc50a80b7016a310403989f101e628546558a090dee02dc05a883b16aa11cc62c872a96ab02dc05884d709a21df42278ce313c901ce0798a151956282437b807313c220ec8328b3d041231e24a4ca1101e632a450a45ff8c3e0e922c3c3ad1e4d114e3e8887d081f0fa442c40738e12103c2ff840f102a28341b3845313e203cc50a886f18de20fc3be83ad13ca082403944538d9627f42eb80f3142a103c4378815141a0d9c22d883f075a2d52207ca1101e6285443e8ca88463008c24e40f39a7a283407987450e8e33bc8c28a0513d22784630830719b603cc8c289e119de27a469e8a0d0ea627c43a38a050eaa27943a280b7016a02c40fc8c9904e6087463f80fb13ea2f2424987cf1076135a079cd3d141a161c4f0836701e627941048231081e281407989e50412) (ReplayFast.packedGroup 6 0x4b0e54385d7143d4b06183833aa57f0c1c58752bd8e2a11ba95dc3c700f94ae62908468a56f2b7c19d52b58a4a1132959c07d256313cc3cd52af837606d41d552ad957a18dc54c52ab80f201ec1e652a98f563d4a8dac88f23694a9e3a3918aa54b17542e18aad0d122a4a1e9c3d107a62b6a951c1c50d864a860d4812aa53f08943df872ca01f0884807524d80364932814c88f20514a7629085250de54a6e17c929987d610b294bc3050ece09da94ac83f00f620545648a8310322adc3a98aad0ba60a8c31689db1336284c2b785430a7a1e6c56286f72527116c3d38f59967a3bec2c98f590b154a4657983c90cae19444b283e302ca109c215836f03b94a3e3e987d519e94a36652858b0ae62a12945c2930f4130162b68c04a51315e433285c90b394a1e3f08860a50b08e493052838e721d0c3b08248a5031d8439d486d829621b293fc7a514b549ee353927aa4fb392452d527b8d4a025a93cd213151949de0dc83ab1bc20aec1504ce7848e0d4c67385af1c7d49d60b2883aa4e723240a85271822649be1b7835098e71f7c639526d80b209ba935c23b06a549a611f8b4ca4cf043c1a851078fae441a912c4990091339e6738353238e489492d8044a4cb17742ec8a1c99cf1004673524fa496493a931ccc50e7d49863b0873ea4bf046c1f68352a48b126c1f683eb248949760e186c6a4b712643a1525986da2e1292bc3e30749495611f836d0ece4942929cb07107d49466749172a49f06fc2a782ed249b006400e8958a497153c0df82ed0035492608c85baa48f33d41a75245803648da921c7e50fc633d2920c7d90fb633d291fc8dd115948f63d28aaea4771f5c43e885ca47313ec8ea52378932126c00c8048a46b007400c801b004948ce1238cb50b7548c64518052a22f12cc88b84b6a45f1e9453e522d86d248ae02681289a2b0da468a52298e76091c38d52278a7e1272912c7eb0fda33d2911ce1d0285472634791c8a4430de40ed813e9df31f0c77c4fe18a223f8290fc36f17a548763b38feaa4370fcc42c521990d2002290bcd5b10b21f7467a47fd8ffa0b0a90ac6250c42057c279807c9bbb0f146ee504f8c5e413a1cac399072a0c5418b83b7076a2bd273fc73b1cfe1cfa304c3b30612182463352138f4a2a22908c63d1601483e02b84d085330a6400d520d88122154377520b8fda2162904c6fd1d051fee3fd86eca40f0f041df807ca40b1d7c38d5203878e0f1403e52018f4a2a428ffc7a5151947f61f1834aa3f721345d38c3ca3f31f4c3ea801880d701ac51e874f155d01ae3a38755147d004e03580128e6b01ac39a4cb580d632d25e2c06b1789006e035801a803301ac00c401d80d6007220dc06b0835309e0358c26960f01ac5834af380d62bca02bc06b00ad01660358058966701ac599407d80d601f28fbd1f5156a205455951f59032205c56351f38aea15dc56f51f180d60e8c1d2829502be01f28f7c20b056a0c9a8f6c7650fb2124439e51eb80d6025c00c801d0036012439e4d0b8b9a342a8f4c2c10431479e1b98e969ed301ac00e8f689a9701ac35086a31a9539460358e510d4e1a9400c4e5180d61a9c352801b1ca226028f2c859198a0d4a8f1d053101e0cfa8f0ca51044e2a928efc8690cde15c42e486411362373c3618cd11de6213c86c82d714293dae035801d1ed533a6035834f0e7e33a439d51dd8a9218ac5b4862123b706247ea4de1837e37828ecc021003e11bc03d8218a3af171c62951d58f421e6c173829ea3a701ac00d8019003a24e28e8c2e5053d414e11390529eaf0dec4458f56a39f151422584fca39b194c31251cb804613dc15051c980d613cc03e865302b218925a6c76d1699471e08c8352a38b08447204af18c5e15cc5784fd5836a3f52844c49b0aca42228e1c75d0e7534ae2ec87531a5547060358af3237f0a543ce51bd8d223482665c77d199546ee4478d80a3731d1440151b78c5e15cc38551b583b61bc28d9c8bb18d9423e30a860f034a423a8d8c69719dd32be6578352a35f09ec16151ad85ee201a8d5c6d1085546a6181842ea34f15c464151a580d6404420d51a380d6200c40083030ad6106c583883e822f045c04c51a1837603528cfc3e7082e2c828cec3d7178d3ca629e8f2886870f541878342a3370dc48ccc1bd037e0d328cbc6d9100d465611d8c2c819303240a851938bda25d28c8c23904e94636123873aa30b06fc39d873922d7152c053514985820e8a87ac683109e069c2d350f38f76461a876c5c118a543ae427884b0c1e0b5c29a8c3ca16f13e484fc4fb0939301e1be8c06a133116c2e08571210720c42c54d3b8dea34ea840c06b0ef215b42f98f3b0dd20df41bd805720a2135c2238c22a0cb147c27f504f8b7e199435f503794ce0824519502f8c5618840c48168a05701dc3304fd581a605a27e3c06b10b633a442b4cf580d6006467a4f5b8c8218dc54a40b390ea02ca7acc57504062bda76dcc390c5618840c48dbb8a4a198268bc1110b69128611d834a8167205468b8aab157a205c55a86f5141e275c059885910b6153c3ef86631b7633dc54881bd03661a8c0dc85710b7e2a7c31789b515023b6c2508eb71942358c77d8a2d01ae039c4ad85f9064e0d5409f44a1902a33dc0dc81bd060e0c2452d8a6f09420d34798c375075607d41254edb8ae2)) (q (ReplayFast.packedGroup 6 0xa543d046cf873a20e43138af3078a1494238877d16064e3c22384490046214c1f29327003a153c10b862b07421ff21cec6270a4a11c43b28839271e11242238b032732132431683cf089e1d143678edb0c56194c0b283a1073a01f457c8c910b621ff40fc91b525d64e6c3898ab2a7374e74432939b15214e76549939ba6e232923fec7fd0586353c3fa92fb8aa20072367c839271e11242238b032732189c0df86cf1d562b643e9801c8d9f06fc1e792fb0d9e00729ccc3fb07fa007435087dd0aa14e5e3b9877d08d5214e0df88529ddf3bbc54453939cb64d54426884f174e20dc1dd939522ba4e4c33a8aa4a72b2ae452092bf14ad4e4e8ae87ab0f86284298cca5d060e4c6299dc01b26754e4634e85b0a71f189c9c6c71518454e2e0dd8cf4a7130e0421748398e2a20e29b2c57126c94e1e77e91d2a70b319c536538386be2c3a9b1c02109f64d8a9c0ca471f1a28ba9bfc65300f94df62b88a90a5f32a3c53f85c125f14dee6528a92a6f321945388a2f26ef0c24621536d81424db29baca6101f6286a9b9cefd2606162a9b8c5dd0b86287a9b2c5c30b1527f65478a591bea28aa41cc8390c4e4d9430c935d037e308c4fe801ca6df29bc52d8abd1d2229126a7c2ed1a9d4c3e980930ea6db028c201536b99ee4da600e801b003239329b3c74319214c4655585c91521214e05081b7189e18aa41cc62718722c0c61180212622214c31581bf15e620e400e854f264f0c0c67e483985da0b7c41c8806a5f3329454748538c4e14942388c23160630e41e7885326ca06fc97c932700394be63bc86cf85be0bb405181bf25f21ac43678806a5f3198c1e7868925f14d963138c23187200849b1d3110c55214e01093110c5606fc42988550d42353c00e5311831206dc0b446278e2a4c443138c390f420e8431453118e2a4c429adc01926b5382e7058018a6234c44313536194e24d7e1848328a62330e4988935d21c230e4994535d85da1e6a313c7150c4d4d6e4ac8663265a213a9a0cb19268218829acc0190a8e453a9a7c02512a64d3c4a55357a2ba29a418483b31ff54d565618a5b157a34e452253538b7616c42f88948a6a321945488abd15024d3e2b89150a1d329a48748a32a65b4c04345924d003a00649968cf6a69b170c91a45fb8a3a17ea9a5ca6d06120e4a9a4ca831526330c55f53478052259a9a2cefd14e14d0e3dd8850a683313c224809ca67f0d6c194533d86b6297299dc69b003a4ce600c8b1ea66f40dc963533599ea046424a8048a66748f455c533181a6047a71dc8651c754c4e56187bb15791c6626285210add189e3138c390e322214989532f94fa2904558899514514c9655b8ac50dee4b7a5b8cb1f16e14c4e989883ea613174c54347198e324c24997932518724c441e7844f0ef21dec3b1846d003a188434d868b0cc64b5c972931f109d4cbe9928c3926220f3c995866325f6493400c8cf71ed2219498a532d90ca2602995cc390c414c9661c931115de4c92984c3e50c4d4bf656489d59582457455d462798724c4458187192612189c97e89d50c42153c4428cfd080e20fa994c9d50c51189e61c9311079e189c97e92e313aa1884993c77925f5189e61c8aef13aa189c992c01d0032393467b49d5803a00644ea846ea63f219c53b8aa5136a2a1a984c09f187218a498483f125c60b7c1768b03089e1d1440387650efa218c4418c911dfa299c81b8712a61330e498f862081a303449845323861e4c862b88b48a63f0b7c1768b03263e201a987d30f25c94c7e1e7885310c6198c98a52ff8bb229f2971c46d08e200844ea4b03898a14842384719a5c6008c97f8b030e324c7c00d8165037e188c62784f30ee211a298fc2e9263b0a5c0fb524b87f60ff400d4b03a5fe4b8c011844f08de30e42368521097a18840df924b003638fc0df801b05be0fec14b80a716054c4e1ce862896070f3c6a1924b16064c4a975cc9125d54bfe38a92fea63729b46218a1a9d570bb47555319948e2b241b28a47157e2c3c52e52ff804611bc61c807925fd4c5e4478806a62b213c972531399221d14403886325d71c4c9758ab6a5ff4bfc988c1bf036e188a97fc01f25fd4c3e004930d94de4c2e53387a514d54c260c28168a60f2b4c53f8a8f0b8e2aa2980d2dd15924c0456553059dfa29ba649ca93157e324c5414b8d86122e32971c71525c5062e0a08143031603aa8f0d1e114754c0e2b88a60a60321ac55652e3a5c6028461c801f004611bc03c92ff82d218a2313c6a10c4d4bf661c8628a5f7198c34592f9a5ca4b7442752f799224bc297acab115122abc53c92f388fa27c2978c7130f4a4bbe1048a40a5bb4bbc96e8ac6a5df21944348aaaa5db2b0455987a5158d4bae648884d0e264ba27afcf5f15814ba655887bb155d4b9e3bc876f08d94b8e38a92e2a59f2b2c9678aaca5c7008c2378c3908da01ec3b2877d25c54b6696c8abca5cb38a456552e3814618a41d0918907c6093a970ca3f19c62aba96fca4719c62ada96ec86715514b6e3d28ab2a5b3272c5528abb23be2a2a96bcab5157a34d452252d595962a443378aaaa5974b2c54452d3954a19bc5454c9199222ac437e8aaea5a32a4c8a68aaca59f19042c552cd951e19bc5544ad195a22aca965c66f15454b263208aa2a58f1bdc38952c3a5864b162df85c51445) (ReplayFast.packedGroup 6 0x21ac996868d1345189e313839d08d60e2495e84c50a3a131430f83ab052a0f0403e4627871211ac1ce8d8f257a0e24235839d0c4e1f442ff879a8c4f198c313851d23e1189e8a794230f351316314839f0f4111b63e88860871311ac2368863285a11ac95e83890c52057c774846d10c6189c26293410e2a0e743a293010d161a2400d829705fa0e8c1df807d0a42201c3dc8cc523121df497292ed264b219455e8a911f5f2a0465c8ac288db1c542368faf0cc6189c2628715089e1d14970d2e126494cde99b8a3ea5c33244425940f0e264b8410493378f7629027d7c46b26820e74a148291077e0e8a627cc91281e4bc4a0b8712898b4d0438a846b073a313c0b284c50efa3ebc577801b0fbe0a5c11a82fb05dd13162358c4f02ca4d0438a8627073a1e0426293370d424e64639801aa7334e64a17c7df10fa4e6a99bc39d266d4d06313846b2682198c1c4914f1dd2026c4a58955285e25643dd884b10c650b4996542f88d61c549a08389229e026c9cc886f285b0f0c41f542b989228a2a14c6210c4a14740af807ca84f0114023835506b60d444d4542582ca0eaa95ec6210a3a4af2a11cbf312b1189e38a8626a8432b045588a4114ae08244b1541f8a96153c3a1541d852207daa0dd06b135150664328bbaa82f08245225415911e381aa09c29d075550465658abd15222b0c9798a80a81f4ba4425540d80364c7472082dd100d4c7698e801aa81729ec2e68a8aa8131f4495946ad81461ab2a03d2e927454c26123834a88d74b9c2354e899d124c245395405a7822a429dbd3b71579375e43b8dd688d71c54235540395522b245e68a8ea80311cc4f853ff94fe4c1c7d48a8ea7fb29dc5438aa519722a9a9fdc10f19e94fe69b28a90895f17545498e6f26ca11f425753f78d1218829facac5157e291c5418a5d15261bf49e453e794d6290471d8a56a76b2b1455f8a4714ba089c9f349358ffe10b2485c7bb0dfa27c4647884b00820b4c29b81ab115e24d4485868507be2e0402d8a349f434ed47d085d114e544fe5618a8d227e2a9a9a7c01b00324d3a9f9ca71158a2afc7379208a7e3025c67a8350a7df07647ea8624a7db29ac6478a68a7d7034c02253e9958a2afc9f3c6fd19254f96537864114c94f8e9668ac8a1c313e487053e1851e4f7e17a82c29c770c3c1af8e3aa7bb01140238014a7b70afc1e653d989f21a2c3104c4f8c4a18a43508c4ea7af068c0a953d5954a4f4e5c08a76a7a32a2c6568a26a79f32b45144f538dfe3d4a9b8d371151e171451553cd872e0e4c1678288a79729849e08c66916f061c45b53c988fa414a9e3ca4b18a629529e2c86b19ed25b60c8896ca78712944fd53c18c822a1a9dfc42708560de46c253bd8b1e05fc2c54e3f861e29624e8c0b51c7e27429ddc0ff187d383e5498a5d145e15c470740cf819e01129dcc0e500694ede3208aa4a7671e6c17387a0a75b0d6c1b38a18a747299c5768a52a7432a445c98a2ca73f0a3c3ce539782c6026299bc8610c421524627446d8efa11b2995c1d31f1d338e6719329a6023bf28c3c3b3072d38ee1ea8b0e98b70a643ce446b984611ac62d93970efa01e403d851d273e18a4715801f23a9316e235839d26521d9471d8c391dd105660ac816318b601f271dce3b0f721f548fc87d3198a4a3c00d8f6b107624fc1a9918720694ca67d78cdd0f01418e1d990229c7730e43cd4ce394ce28cc81b8f6f14d1316e7758098897b2a4455e8c53150111ae994839d089e1d142358c23265611b426484c50eca1df4648846f187201e43148e2b1faa051c05c84bd11061a24379883f03b60eb420c834d1c76316c5368a5907aa27f262dce5b266e35146b98a53041228c225ecc23265611b4264846f187218a403c8e2b0eca02e49948c910efa12f41ce844f0e8a316c71d906319c62a3c935cd4d2279338e99b8efd10d22a8c6718a3aa0c73f542db4e3b9426266c4ed8ab714e22b2455f8a4714ba0c3c113835f10261c4c2ba8c8923160cec0ff88950a720f4a62dcc23187218a423780791c56007c0dc8fd50b6e1ac4051912088d74ca43a293a1275a11ac26484c50eca1df43448c230cc6113c9728c5b10c61bcc0e181db20c638ec5635063992221945378ab5132e275c5078abd158629145488a2d0f760da42e890630e26462c428847f090209541ec8bc11ec604b262dcc230d1e1a2c9728c4f08de18a403c8663271e223c17e8c5a88d74ca49d093ad0d12308c331839d0e8a11ac03c852124d64ecc3b38c9125ca4e8c4318305100e1ee471d8a81157a2e0454853b5943e173450e53b38d161a3c331878125ca4c549d8801b26594ec63ed82fd262d49ae3458c4f0d1e4ec43c086291faa49ac9c753b18c523f549c793af848e0d4a9d6d32908da1df498753ab951247fc54853a79552175c51553a3a7464e9c4275315a62a4e9c9d4ca6f07aa296a9d3ce4907aa4c2a9d2c4c9098a1ba29d1ca6f157a2b0c52d87bb15d94e86611932aa66f299c99b8a6aa73f3ebc23585250c414ca61ce939f1846317c6398c390d461a84994539f88da13141ce887d18be4e643ef939b85fa201a9ccc6a10d464daa9c7c01902d14bae61186e88c4f1d94236439d8e2a0e74313852510731de423845518d1615421cec71507391b3e1ad8a52873b4e3c22488390c4e0e7457986cf0ffb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a941dd8dc91de62842a31c837056a27c450389cf131e29f45208a57154e414c6e48ef307763bec3808f00a8c329fc54793e319854bf63dd93409feb26c49fe4d299576290c5608d1f9a722962008cb8b1a3e18141d283a30c3a09ec2268797008a138c0ef89271142004488c89e692431dc43b987451a52248497e94150ad618940af8ff500f94bf64908d290ee21dcc9fb945b12ea16ec2d880ef0b7a4bf4a308edb90ca29145408edb145936be4329354924334a43b88773124250542b5862502be36bc03e49219a521dc43b9874528b64fdc4ba84db0c4a165435a83830c0a16ec2d880ef129216f449092fda5fa2b22490c92128c3290c53f8a2b06c60134801490b92164572490c33125f6449c8ae87bb1216212c03f8921141d517e1ab945d860e336aa2dc5eb03b61feaa28d01100f9248637e8c8f13e21e5c3d68537050e1a1449088eea72b1eb450853898f5a2c02992c1f719ea13d402252fd948e2a0c76d8a2ea5f729f45208edb1451449e51f8a7b144e3b6e072922c9a531dc43b987450c9e194c03e8edb1a523fd622483e327ea4c544219325157629fc5608cb9151d3b6e327865300fa1dcc6948daf911e11241e783e507ce0f8c97e93191cb621343dc9011272a15948ae883a88930c0c447920728a210ac89381d3059a0e8c9988291057211241a94d298c9e194c03e87710ee634a42d8897511521c5c7c24d298c9e194c03e8303111e481c36f86e10bd60f8c9c44c399352252c4c0893d16070d7c95f4ae39b5e20da454c62b02ce0a441468049092a132241cc2c1074d1c5655d89f11581132600e81650c550e2638a83890a4a0bdc3b28470873b16c42f58d2885ef20e440a838905ee20e41ce8ae30e2a30e41c4852508de0bdc41c862b0042195c2648169035a027c0508af3073a2c0c4548ad915f21fd415d842a96072c0c3f7932689931c5461c83890a4a11bc17b88390c56059457987fd078a194423884c916063fd4316839d089e1d143be8edb0b620e8c56682b7100e1ee49488ca528ad3b6e3f892fb074520e61c4852510720e24292871508de0bdc76d8653187218ac010847109922c0ca2d8169035a223c378545ba8b60e24292871518720bdc76d865300fa1ff423884c9160618b422787450efa46d49b8862725ee3294544545b8712149438a82f708e213247fa85b08893112412546df8ca61b8436f9459a03201f2a2bca3715162a3452682271729513ea278a8ca8ab1b8c2155453994a2a42a28c88f0606481c215842703b60e02a27d365158151365ca873108fa29f2a14c6f517014fe6a248aa2a73b1bf4397537394fa177c55352fb851a4bea95ec049008a16e28d6c30315f222a415d93bea14f481c14a8d8f042f085c7c2c303240e0b0a721d207074d0bde17b83890a4a20e63b788388e332c1c21590a7084d1126171942885ef0e741c492bd15e6112438c944705ee194432b84470a4a1c5423884c9110a2c1c21584271c8604bc2db4b2b878a2caa38cc71907124af43288af30c361494316839d26e6218c58383030856453c7c2471987124af43288af308921a84351886f0e3200743ef91aca6e72b34227871508e21df41669372a71b4e745644627a7f22b1a224d38d07130e2422486270c41512e96594498f4a2a9aa23c69b0d3e0072a22c68b0d1e0072a21ca45156a31fc516543f8ed23872a1ad22f14f14f7e3208a50a6a31904553531f87460b6c2134e2ba40e4f7c03e4ce385fa10aa313c3890892189c67187790ede008423880791c5618a2627c7a514cd189e671881519c61dbc1c4844921c23ba4a1a92e519c61dec3b783890ef2313c4318b0308923ba487093510ec60e742278745263e1a6c00e82fd1052201c662834b0c4d4c7e331931f25ad313e67187630ede0e2422490e11dd250d43bd844f0e8a313c97254358d4211ac00e535199c620541c484490d1e1a2c00e93b30d12338c3b1877b0ef21dbc227874526a2198c0ed8c9125ae50d440892f1287d51062e085c5143950fe53c8a89155e3acc512543d94f2176c512543599224bc489e8a88a867212c972535191121dbc58188270de5338e1c4844919c61882971c86514de2ad4a0b8d44a5c30c141b684248ff71fec3754ce387121124010844f286a338c3148ee921c225e441f871525c6218c331874510de1d949705315a6a250ea671cce3286a0e242248021073a18a47748e2b12f250cc0c1943d26014c3e2b88a8e93ab29b44ea805b1485338e671868d0d421c641c484491dd250bc00e4ce3889e0e741c4943508923ba48708629004225e471581830e2a198ca1e930f0eca1df4671530fa62a1d9c987543d911e1a2c21582fd00394c563c08305084a0db498a92e4a8772aec53f9439936a2a3aa1ad2bd078650d2800d001065150de5418abf152639bc8a85435895a4af2970c77d25c150ce350868d003a1c64a175431952215c425e542985ba0b0a9efc28d27bd508e3e4891b1f714e662ec8a76a68329f455c8a8d25fe330a973c20914854af638a881a989f198c62751898f4a4b228a7c5410a9e201a870cee921c24ecc00e4627a5ae219c55391e1191e2a922ffd2f5156d11ae43a8d5a87134b9c1ce846b0712189c2ff8715187213122ffc8631b1e20fc2ff8b1913022664432846d12b117fe6c785ff229e3ba44c089990136) (ReplayFast.packedGroup 6 0x4a7c8ae884b0cea3132577c62d1a9a2bbc7b48a131336276c55f8ac914e22b2c5628a4714ba4cf437e83b316924464773857525513da66d78d2895df2bbc581ca7118ce2b2a577d355106e0ecc8744ae1a40e495a38bd2fb150100963b887730022518c38b8025079e0fec1fc83fd049e3da45818aef0d422b840fb402598be1a843518025003621f46ad40258d421a74351887d1ab64d6400e8024a5f7190453b4025804a25544a5803126413da69ac8b1895df2bbc00e903510763dac67a895512a6012437e8b6927920092577d2fb15dd2c0e81a883b1ed22c0c7b554638ee6004438b946310fa356ca3483e918be186c35183ab00360a82a34c6a119dd519e1d2861b18bd518e03d902b0d1a21ec62f88571ab60f3c1fc83fd0fe61f74a068cf9003a30e2a30ca8108fa2a42a0ec7dd100d004640c8010a8073aac0df943aa6b74bf498e532d8c4a18840af84ef00f94c661aa834aa59f059c58c82cd074a18ac97e81950a3e1982937c16515cf0b3457351d7a5fa132a83bc3bf1b425072573c0130749132e37784cb0dd91126573809c80231dcc3b8801122763d14224924d157e2a0c83b86630d1e1a7c5568a931cde475a83bd13b1e8a49340b290771cf218941d282cd032a4aca83bc3cf07ee4c6241cc9b910720852224c4490022198c7a2913b24de0a5483b868f1bc24c0442587b907824aca83bd13b1e8a49bc14e8295003a41dc3dc935b0f364acc1e7861f07820e92937c79d0f421ee430f9077037e0eaa83bc66300364cb4425444980221dc43b992cf22763d14a1d816520ee49bc312862b09e6500c98092fd07ce1122a01d13b1e8a50ec0b2862b09e6518400991c923e20f3ca015461852a3e12937c16513721e84a3084f328c6485283bd13b1e8a50ec0b2862b12ea49bc6a49076a8c726e4a30807d032a0ea2a30c2c1075150ee00c8f68a86f45bc4cc52cf80223d1489d87710ee64b3c9808865157a2a0467b816507ce074c0e080ef0bb23b6c0888a9127fb15c468552cf80223d1489d87710ee61d1496793fd15a650440b2862525fa0a54166879d079e344aa08c01b003a006491a85cd12a54ff69fe819702ca1894315862d09e613eca088997141e2af45228a811522189c23e8ca10ae244a477d845101ae12f487780ef1782035496a8731133247243dc8eeaa82318b441b83ad07ce47c29fec83b012e006c00e8cf5003248d449e895308fa15c4629866f20824ff43dc940b8f3a0a5497e9214a7fb213439883cf044e4fa61a989a8a72b127c2d8537f9d5636c297ec64f26fd4b662f591b4a59f1dc48e6926fa2763d142c381650c5625d42d885bb0222180a8a4d1490429473689d9077079e3aac42685870f7206ec3cd916392ea16ea83bcf450b0e059473c91cd059a4aca7a2c7d5212d161e00e8cf520ed00463b880110cc6161c5648f4526021a24a1b4f458b0e1dc45418773158a3d140084ff587c649ba7a2cac9157e198c9528f45152639bc6294f45957e1d1452386fd15924a9494f8acb13b6266c50986630d121a6c34f8aad249a190441b86c3075a1eb40e1907f033a071451783e522c60dbc98c4ce387ca338a2c3c5870022198c3b8931528762484425884f26822af453d940b15160b5c3e08571196245640d38f450c964e527a2cca1106e039c1dc8a1092434bf442545878ee2004433186892602161a483c3b9106d161e2c38abb1b262b022c3d31d1096213c9e182d70b0e1eec4e5898b157a2a9445593b71e89161e427884b05ae4f0c4e7898f158629f455386410b0d1c5645a88f105e500463b887730e8a24840088acd28221c5455f8ac927ea2ab49f48a83152639bc32083e3043a11f42d18cd101de49bc5174715a6022b34a0892d928c21c545468aa70cde4d0238ac7bb13e2323c9fe8ff5109614dca0289f312f628dc53986751df611dc5e0401192424c043b8877307061d140088a131336276c55f8ac515922ab45238a8315961bf498e86411df6373c41b929f075a0ad43d58aff115a31b4483871507c60e8c13d939911323b0422892cea73307f49c9c30b044207ba38acac9148e0d9455f931914ba0f841838227034e0cfa008c9210ee21dcc3a280111576290c5608d3914b20f8c5608abb0e2a323c992c473043a16c493886028023248498087710ee60e243a280110c4225d499285b10b76044c30153258e8a248498087710ee64d541c480110c4a18844ba8b190b6216ec30181310e2e04d49929163075a20dc9db864128c94c960b283e50742093c99252fb89ea0272893c4f500390046316902b00224bec41b83ad224d4bee98e8997141e2aac55e8ac3148a2a0477987bb13e2323c77d884b08ee19d45e0512787c64c741d283a302ce187497d8da11d320d4c30180ef224e16c297dc2a105c6026c1a99271089a03bc893c47325f627c4893502b80f640aa008c62d263a4d5441b82b527260f3c1d683a50312198403d850700214c762ea939880230f3c3168837075a0e8c4dc83a502ca18740b382b528c6077c6d0931d0a52004452a8aa5077637241ed8a10802318b441b82b528ca004450389cf131e295c6e483db07763bfa008c3cf0c5a20dc1d683a304f61eec37e89f1191e212c3cb804108e60b4c33a843b002216eaa32ca3b154e34e45285463906e0ad415082c501361134239946314aa)) (q (ReplayFast.packedGroup 6 0x1e943dd8987147a2a8c964884b0cea4a7c7ce915ca493179c34494010b6143c691e8c910f761e94874ca3d165a294a868c9e90e261e9c46088e708660a1c2718b2e9f8316241974f9d906e1e943d589ff18993e6e33194149eab046424580489ea7223c2de935b0dda1ba40ec8dd58ad601f2686c5d914bd324e35a860297cb29a43dd8a6a802320640084aef9122204a2d9c6890bce16ca422c10b0089210e37f872a898716ec26185b48467173423e8d0d1ba903061ad8a4a802300440608acb14e21dc45418773148e2b2455f89db1336284c3a2932906120ecc1b282330bb20ca4773938101be44c4737881322b23d4a25ed1b5145d08ce523836514e20ecc1848a83157e276c4cd8a131c3a297411385d91d9e2d041948ee727022c240fe80d701de076c09e85eb152639bc649905722b222b206cd30110ca4bf4344899902ba1892060c01101821dc43b9874501b22aec5638a7f14da0ecc994823310c6210c42284bd14da0c2489d934b0722051c13d879d0f721fcc3ea88512876198c1f681d303821bc40878600897b12f4536484594da2b1c1d98847108a12f454785c11f8112f618484bd1485156e450892d0ab5210e5368a431576296411383d506ae2eaa119ca6d06120ecc521805b046512f68988ffc84670e445ac884c81b30044060913b0f061dc43b9874504664c044348865132e275c5078abd14de2914540830906ca176474a8b0301b22a4423e8aef0f72211442187c50f3a12f42d28fa304f620342be83990e5e06845e04aef88fa3efc7d88b811baa1cc442386830d021bfc11280911f3a2f0206cc3651d2a2a0455e8a0f13ae265c3449131145a31ec06c87b90f8a1f1c3cd8aef09f625d40cb85bb24924aa206cc04d0b2a0d9450789d7132e181406c885117ca3b6c45f847b0a5f14bc25a4edb83523b6a5f2c2c5044a33dc398811b08e62dea06cc3651f6231ec0268e9507ae0f64577847b096612d4395850f0dfe3d24456889911a603640e5812c95df01341b288a1012222d449688f511a22bbc17981cb08ee097c60e80d917812c0e52d93a9161d08ce302823317ca2c0c7aa8a0313962af451f83b318ce016c1b2884d109e2e9c8684f55866218147aa89ab13c6291451a8a370766319c1848f331f361ee43ce827b1c460e5c4248f8902ea35bc4658f749f3711f44268b810e620f5c1ec870121e13d567cd87b90f8a1f1c3ce827b00b6213c18483651d2a388c5ab83910732275c5078a8115220ec40d2847d0b9a3f845804e2387660c241c84b038c0a2c0c3dc879d04f63d5455e83b31c453d565818e5b0f8a43a44d589e3148a28c41d983d51eaa3892874ce5b1a9a016c1c883b326dd2f964d989eb14de297c5348a3314c211f42e68f3317ca0cc487487b90f8e1e6c27d9303225243d445088af125a231c95091df15dd4a861988103143602e470a8c5b127143a679985cd08fa375459a884b0e6206a41128bde97cb3ccc23e836513d626cc4b98d4d14922c3c70f905307b622e414cc70120ad08ce30285950532275c5078abd14de2914540930504660d9435a936f226228b42f2804d109a213c5d387c7117e4364950429997ca0a6453483b306124ca48988c43144d0a665f2829926521a2489890e91f361ee43cd84fb12ea49242dd811b2553316c02250e9942e3fe61d993769f37016c4264299866225cc4f58a5f1f361ee43e3879d0f3613ec4ba85d90532198c344884f14ca4f943618e9b106e06746264299a49216ec49c811b05313e6e519836514be27ac4d98331109621341e78f9b14ca3fe474c8a1a9ff319cc0d58365009a3da45ef4f9b835627ac4d985950c0a1ad48988a1b0bca01347b488bf0a6211ec25a4f69844a3e6a5f2cf6917ca29a27b4d3290d122c0c3dc879b12ea16c42dd85eb12923fe43124b03960621325f2cd4d1cb616544d989eb146629241138b0f1c3e0cfc1ed80ef17ca1ee43e2879b115e13ec4ba88c70b6e2dec2dd8c5b0d1224e430180b9024604125f2c0ef10962f943984edb833e04aa577c04d0ab712cc25a850f0ab5242e519835f149103063a280110ee61dc4060930112162bbc5658a7107660c249f9913127012bbe5658a7107662b243a280c126022bbc9fa868928b64de2485cf6925522b1c5618abd0f762a044f88cb908e62a4434491310b7616c407785bd1db503060608abf159229c45658ac5148e0c241d9836506522d242c28c66818318140608a0f157a2b0c98293550d6a0cc448540c193aa43a4198860501824ca463386b525f64d5c4f1890b14814d5e1d9805b06ca457459a884f174e370450389cf0e0d03064b989eb14be29a45198a6b27da1eec9ab89f1109632e4239853708ee198c0d58a610b622f042de830d0b762d240778113018248b450d50e9a1d24d6497dca3f25f62ae29acd3e70f764d5c581caed00b628c2577c62d15de2c0c9809359159229c456593f3076644c49bc5359a552265c4eb8a0f157a2b1c5378ac3148a2a0418487bb0dfa17644098efb0aea15c44f8929f1f622254548847b1f122b6c898885103523b6a954c86515762b045218a6d07660c245a48f8d0ae228ac8988a8e960718b458192a9157a29bc5618a4504664572954caef066218b43028837255228fc55c8a6925f7016c9ab52a9876625cc4f58a3314d61eec48586fd0f56) (ReplayFast.packedGroup 6 0x22d449485130ab13dbe58391f11ce33bf45324db1a3e2377495d419d8ca2220c2b6883f25e22c1a033c037002211243c084a300ce261c4ff89c7156a067455192c90baa35b441b884b17c21afc15a87c70a264d620cec88f0ada4bc44e389ff130e212c5f0884f0f721f1ca28946f0ca607643448f8f151216f42b893570e4a1672033c037002211243c084a30e8a019c4b589ab13c629140ce8a3b0baa35b43d78cd517c21ec49ac419d8dea15b497889e3135625ac42587b90f8a1f1ca37884f0d124d5c51b4067806e019c0ff819c9b3f3ef473642079ede115c62e419d80ce1bd401b801108921e043a2884b0f721f143e38b6b2802213c9ab819d2562213c1e784a30e8a081c548869b0d3e33dc9828a09a40e36c20cec03710961ee422492b10e8a00443c084a3006e019c37a8b6b2802212c3e387c5109e4d5c1e784490f06081c55585d5260a505c7b7851708ae429c7389215033a367a103c6f52802448a0ffd3c30baa27ea033c36500221e0401b84a30e8a019c34481ff28e21bd4a008b6b17c2213c9ab9123152107fe05480ad13e6097c2e185712216212a033c01108921e0401b856d25e2212c3dc946e806f004422487810cc64fb40ff9377006e018c77e8a6880c74de414a83c522764dfc93a83a8806f198c9bb803700c63bf45194063a6f20a541e2915f22764dfc1d481651ed500de1b2874527ea1d14a3886f528022dac33193770946282403180670546081c1578f6f04c2115c7d986730cea175401b88b50aee228c02880db0b1a1aec40980c5024d3ece77e937914c928263a286f528022dac331937709464bec77e8a6514124de43dc91be83ff4fb4331801108921e0425187452142280c4e5898b147e2af49f98aa5276e4b4c33986750baa20dc3d787b126b607fc78c835f06d229547d98a269e333c6459a82c905a609620ffc1ff0e22164c2c5817d19094d6e4e58a03116a4d6c50853f38cc643762b692f1111e51bc3dc87f50fa61f5459a883b079e074c21590dd0ddd4bc61c4946aa1434fb400884490f02128c3a290a112d626ac4f18a4525e228ec33986750baa19043d78cd50f622b6c45a947315fe422e494908aa5e315b435a89e30cc61d1430282f728d6223ca3791d70f720a8c9f98b34a1434bc49f68011089242843c054738ce619d42ea8641116a326441b935b925205e4856c5590d9142863a294710dea50045b58783094642845078aab0ce619d497d8067040e1c4c22b8e70a14342843d887af0e8a51c437a940116d6128c30292fb27e62e9c85652fba8e21bd4a008b6b0cde19cc33a92fb26b622e2850c0af015627ec2ea90a0a5e300443c093ed25e21122a38c2250f8e462aa37c56d111e40448ebc07d03b2475aa36c29500f951ae27994638c9e149a978c7450dea50045b5878327ea4bc4a0b83651412029438987b90f8a145c22b92491ce21a0c54852f18e8a1bd49789401808200fc39752f18c0a1ad43d893f3174e1ebc66a8b6b094642b685691238dea1ebc3d88b6b041245fc3898aff18da22b422b891925e23b048918898a7e71bd43d78cd516d621240d5918b0e5600fc29b93f2a7eb0d947f253f3a15a22fa9f6c6630022112440d937715f24f9e77e8a6695f34de414a83c515f2457c49f93c99b1e4e4e89d8f45075206dc00d537995e648529bbc65111064dbe41f862109e62c1a8bfc3bb22fd4d6e5a592f0a6b301a457f892d15b6156486c86c6a6af32cc2e1913d0ae2069c062859d066a024461f890d062a0f7a856c6830b862b6c57f864b21594bee33a8f22a15b42b441b52f1801e0884241872e8b2f3b7c21d848309c6239c48c443d8a6e165c21e8482a1a3223c6edc1db180911260088c910e8a376c4178449140e273c4c78ab114820824389851708ae221462e82a31d9e2bcca168a6a98bb0d943da8941128a22c40738ef718ba0caa738c365116a25043da806323de0c3401b4a0984120d943898457014a3ec4395872d1096213429b81ab13d22f0472e9122889300446ed8781141228fc55787a9071222148688e71109e0f3c02d8a69078620fc22483a49ce31ee4442898b1396280c3318e71154a19442b69317107e10743774e718f821f0c1b286751ce23c8c0738ef6a1a3212c4268663079e016c53483c315ce20fc224c3a302ca059c579828d0522112441d4f9d8ada179c3744a09802232443a28f9d0c0a43444f189ab12d61eec647821d14124bc44254a0986aa282472d52f193e214dc64787a90f4e45740d582d32076024456d8ee701ce243401383df1cba2642868c7bb06ca212c95389f121a245727cec7bb13fe271c51e884b13e24a7c69c8f9ca1e31ea414350d18f520b4c29b8fe500b608248684ddb80221d146ed89d7141e2af455a8ac3148a4c4c42592a7044a089c7ce89f09bb700443c087451bb53e768ae85370356016c5ef4ddb99223e7450389cf131e2ac455c8a4106ca08243d887af25e22704052845725522a9c8788a8d227a0c2c1868ddb15e943c6302859524921ee487852a98baa19046e78efb116222b4477889905164e4a924c88f0ada179c344901125fa1ba2878c84b0e563ec459a853703563c8c45f4f9da47a43c46488f9d0f4a4922950c3e3074549263dd898713fe28f4544913d0ae2170c425830d173e1a0c64789f108fe2f027cec3312492))) (q (q (ReplayFast.packedGroup 6 0x26040698aaf25d22ac497a9407109a2e5439583cf2649034e98e82530c0a240ca0085572786364c4278be114fa034c535498199220e0c4c089ff155e4ba453c8ab1154621345ca872b1b2619cc169847713d2338646088e7050e31f24c0d31d12062daca0085572786364c53e8aa714023d62481ca031396262c53d92931571155e5b594010fe24c74a008b6b08b60c8c2c588110aae1eec878455788b6164c5538f5901ca0b442ab88a527cd1fc698e89ef14fa29dc8ae89f1191e19bc33986750f4e0b4c45088b518da2474241843d08ae4ef206ec0dd26f1018e03192bb006e1fc44c0890295f30c1467e49818c3233823f8c063257600dc3be884b0f72221418281d7107e33f43f886209207212c3dc8885060a20fc67e879b0fe3146c583415988b60b42069d4871f11018e95d806301a6240c96640d38022018c5598abb2576198c01b877d15f245bc312862109e625d49b787f102b24fb44c080d30b7546be279925295f3198c32a8af301ba29b457c884d21530f3c1ea948114b12be63318af30ca22aa433a86730dea282c4e987c715b60374536877d14fe116c4e989930e8a0c2416841d78ca22bcc32a81d685a3204c854871281bb0c049ab83c528e5018e00892bb071200dc3be874500c6037448192ca81bb29e42ec8aaf138e27fc4c3866315f2299c8e68aa30ce64e543168af3235e0a8c40686ff0e0216342c5845905a221347c480dd1cd94e563318af914ce45bca4183cf10923fb49d151af8cc62be469282d1109a4e8c1e78fed86da315470c93dc85a32bcc32a87b903af4c9c89d856e80c7198c3be874500c6075c3a2877d00c60b4496989038ca2220c243d2f124a50b4633186f505a21d143be84871205347e1848a6096ab0c24532490396d61bd48d7947f109a1cac8c5947b28520b4c543916d291a27a2243c6630dea0b443be87450c5a240ca3f845b26c90b463be865111064bc441f913b1a3e18940c3807d05761e743f987d50dde06b49c741d78b7a3e84983865111064bc43fd86e903ae07443f9856500fa4e7ca0840638cc64e542ca8b551396262c53d845b239a2a943398063101a1be42c7858b0d7234ac2438fed1231018e33a867308b6198c0318a691316272c501916d05660b444268f891da25212168c9cb1406198c3c187b9109247ec16282d1291245bc312862109e613e40ac883aa91318b42c5859310220c941c84b558cc61bd49ca940116d6165430291cd28fe240c8d7884d0e56462c0d582d30a6e522422d916d064607841598adb1cba2d528d7c6630c4213cc27c856f0c4a45bca3f86f528022dac3dc853b0f8e05648d7867508b645b419182b329162b6aa46c2b329173b44a4351afa0820bec67e4903a8fe198c37a8d1f28022dac31691af109a1cac8c581ab05a614dc22d916d0646162c0f08902a91327ec45f51af95e60c0431686f528021814424853b0f8e46bc33a8f990c5a1bd4a008adb290f1bd4a008b6b08b645b4a42d0a90b1546be53289fb117e116c8b681a50b1607e4408839307320eb48d7547f8cc61bd468f94010f0627bc53b8a5f0ce619d4a3f83091026520c42483d70e56228448e843ca9070c244428f06a8ff297c32a8af328fe213457683cf14965206583836d17fd51fe15186750ce627bc37a940116d620bc3e388a115b624744a38309102610f472e8bd703c21c4c28b87b49a3f4d5c9bc83c506020a5468f51cd8ca2220c9ec883f22de189424f81870b7647347ea53958b7a4c7432893d922de4e52a3ec56f1a9d51ee05780a913e611f425a54798476025a273c45b0dea2cf43d787b122fe080c63688ad123e3b042738813061a226423b84449b3f1ec46cf52f18ad64bc2a3bc2d310993d6622d8f58a8eb164c2c580e7190951ce14a915f041e2602878cc8f13e24574169853713d211dc0d588b91182239c4718c7d03ce08bc1ea90f0a8d70ecc53553f3a5fa1bbc0c18624a7db44ec9f6801aa473008c91c53ed8faa316a692c4fb1a4a1132149cc6714c9083e107829305854f9e02784b6a7370de40ed842ea6bb319c49c535b89e6350a9acc6411345468696791a100314d5e27d913b1e8a1322850cf450035347e161915f03f2083c8b6895293ab057c3124037806e428468f89d4a5f72bcc18192909a3f00dc8508ac12576290c55d8745110a0f0c41f8af306064a4468f50a180221e0495d8389214200dc4428b07107e44ec579865100124374536524982ce4b3c5c883ab0d3e0a6c00c4db1911e15b434485e7249236c437887d503a650ea95dc01110354ac61868af6a1bb37dc8534fc18f8a12043954f6fa6ba06dca1d4df787ca0f9ca1d4db18fa6158c2478df68893481c8f84333887a019e1998812806f11240088781006e019c51f8aaf1ede0e248508fc1109e0f3c77e8db114d13f06328888326ee20fc347868b075a408c41d8f4514d13dbe55e898b1396280c2518f6f154a4edc2ea8d6d1096213c77987af0f620b5c9ac4f6f911e15b486e868f0d16212c41d87b92735067677082091f821c4a033c037002211243c08067071242847b7819d109e0f3c58391f127cd49d64419252a24700647b5510ba3de3ab27b7c19d07121d1485084a303fe1bd442587c728023dba850c4f30ad219542934f6f909e0f3c5f08f6f0baa3ecc316888524a53ece36186bf21b2) (ReplayFast.packedGroup 6 0x4fb44cc91f90f39058e18186f52736083c51683670c4a058c2ab8e0b03f24f8210bc4cb28de074c3e987d519ed075e01b88652602018c4318b1903ae1df418282170dbe15aca0a86ef27ee074c99684eb13324c5c67b829705da33141d1945b075a106402c8a2d04de03941b381f9065d1b7e4ea807c842f00dc432930103ae1df454085d9060a018c58c8011156a2af44318745077e4e6c107931316320c141df820f158601ec22d86f5167a4e840fc93f71f0a136c13d8796841f083ca1b41d7806e21940088ab52602018c4318781148a15b426586e903b6074c2de85e7145a2a441b4821725e2075c8eb4217941e275c4cb8ac30f4e4ee20ebc07b052a4fb410b4063802200dc43488630e8a018c30d81d70caa2bcc32b865115462a941818b07229e240c5aa86df0efa1c642b781bf1a9e23e236fc6f50dbe28ea481c3a51bc20f9447cc01d2081075e03186190cc6004401b886510c61d149808abd0d121a2c347864f25fa1b441818a9119ee26d4540877d02b2075c6d783eb085610b41d6835525c5075e3ea8e5482b3481c1f2842a80c718b4008803710d2218c3a2806302b21e0447c865515e619441518301263a2a8c5528a77130627ec4e18b070dea116c6968a2306f2109c21781b103ae4a4c55341d78caa2c1c57983010ca2075c107936323f2268a47cc01102b21e04316803710ca218c3a29301132e275c5078abd156a2a0497e85d90dea116c15188f925262b0a47cca810bb20c1497e862d1a5a28b49cd82bb28a61fc62f591b50f6b1fcc3ce415980c6004401b88690e8a1df40ac865114762a8c5528b550dea1b7e10483650aaf23e440941598c5a00dc432930102b22b0c06985e70bea2a446668a2c82b3193c2b6862d10ca218ca3787d30faa33dc0e98c050de228b42f38ccd1521018e3168011006e21a4432874500c632440ac855715e61944151931d15462a9c53b898313f6270c949455780221e04316886326022ad4540864f060a1764903845b273634b45164159806e2194434806310c61d143be815915e619445528303252251920acc77d006e219443480630e8a4c04561864f240e034c36f83e31b5d034e2b68abd0efa1d148da805705ee32ec4f840638022018c3c080d30caa2bcc328920306020a549ab820f22be268a069d30125e24bf41829207052a083c9ab915f1331018e3be80630caa2bcc3289203052a4d5c853915f2726268a031c863260215b4978865325fa514414a87d30faa33dc0b283e703a64abc0e0403780c6034c5608abb006e198c6c94037806e1df495d806301a605645608abb0aae29b43dd915d15da0f3c8548a5900f20db43128fd50699155e01b877d2576018c06981590aae05645608abb0c4a45741e7888507860c149df455792064aea0accac114fe2aec32a8af30ca245741e783c5215229b40ac861b0d361a7c595943a878b4b34a1c41598caa480c57983010ca20f3c44293bf15cd034e0088063257600dc069866302b2503a168cd93156105663be8745078a198c6488557109e212c5f282d707b20c240ac8a031396262c55c87c108b60b4456d41598612213c6c98b6b28022f8450381591f110f163be87451922094c1e286630aae1ed450189cb13162ae42ec87a710961ea43dc87c30f823d643f88af915491fc6441868b0d1e20fc41d920305f615ac40347b58cc6155c4178d9316d6500450392ff268245b434482b30f69155e8e68a7a878b18143168af30ca20a8c4c040d380c600dc3be80110e8a034c1e28ab114f24ba455789c713fe32443028c8f13e24bd45c08d9322ba4e8c10e82d308e614dc1e781ab0b6249c464988be878b1d141c18ab114f24ba455789ff1922181464789f11b264574169853708ee27a446088e718fa0aa414340d38e8a004401b877d2576018c06983c50aae29a455c8a7b1316272c5018c910bb2116c8b687a70f521fc455289218612080c7ac8c8710251fc65348883107e0eb41848c491ff6289c1e7837903b62e6a2abc0630e8a004401b877d1922094c3f885570c0a1eeca008d9321e2176419145578fe2018c1e28745002200dc3be92bb01a629ac648825308b645b415985571c4a24844278a57079e2214182836d085a3864312883f035a25e22abca6b131e281c41786051402155c5534a01931e273c503888306123c1c168884907ae27a439547f180c60f143a280370efa29f43dd8a5f191e4574576821d079e30b452543c58e8a004401b877d2576018c0698c9104a61fc453d8ab91402262c4e58a030bb245b40fc87a710961ea43dc87c30f820f145528f5915f3190c50890d90d8e154c57c4a0194f61d144c589cb1406176422d916d03f21e9c3d482031eb20f1455286430d723b4463684b7114a3b047e2804e878b2c64441883f078a004c9018621265a05942b584eb281a252a3f8d2bb0e8a004401b877d00c6034c3f891cd1b2632444178a07139e263c97f845b22da4d04159862112ea4c943dacaa714021ed47ac89450c8622c2992c883107e16c41d685eb285547366c98a7c8fe34aec3a28011006e1df403180d319221df412987450c0a1fc4481931d280247343dd90f10647116c19151cd96d620bc5038aa722da0acc2abc5570c8618fc75647f192ee26dc53e89030f521fc2481c8832859034e64882530c0a18b457986510546)) (q (ReplayFast.packedGroup 6 0xdc2a385410a4d00de03180371576004409c834501ba20f41e18a6d10c6085c56087bb0cc60f143c08851079e0f5452c836d185a4664a3c43c5806e018c55d801115661bd409c834501ba2c1c41e83c314da0c244318217078a0e241e487450efa15a410d8d290a4e13bc26886ad0d621fbc8cc841719f9134634f943b05fa353c4038cc51c82471c04d43c58d1213421a2c0dd027200440318ab3157600dc431874507862c1c1e483cb107a29b40098621042e3f54275851b068a2aa41e28a7f12ea116c2dd92f90d7a4ffa1e2c30912050d163a286ef03b6074c20c8409083a25e4a1d834d262e007c69482eb23d21df493640dd8272018c01b886301ba20fc3a2865515e6195c32886190606453c1a287b528760f14694877d28fa1c623dac1bf1dc50f16a1d83eb0856109c1b78968868b4ecca018ee32875037609c803710c620fc06e8063006e218c09c8abb00222acc37a8b731552282c4e989930e8a18b457982a306060f1456087b5157629b418486f50e8a1df469484d1098630440898969085e0d1421543c582722bcc01b806315760044559886301ba29b41848b7322761fd4481878114fe0f142dd8975093e18ac7b791ac92071bd426184d08feb0c0c608928f273e33d206ec139006e218c41f80631576004401b886302722acc37a80dd15822dcc5548a0b13a6264c3a2862d15e60a8c181929114b234e4521877d0f6b29fc2e9929281bb085c89d937901ba195486e46d785ca0e9209cc01100c62acc55d803726022b1c09c86630d122a3c36b89b514fd1b5e71c856d0d1e1a2ca1d82fd0faa4c5a09cc063158e004455981391c71187e1df920725fa377a09cc06300222acc01b93010272187c53f8ac721322a3c97892070f6a4fdc3128975030e1b5a3dac06300222acc01b93010272187c53f8ac721322a3c31692fd05761fc48b38a2a8c3f2b1c55d86f51c724bc49038a6d061236c4268d13d151d131617e87d5232d04e60318ac700222acc71c8063006e4c0455d886325e204e433186890d161a3c547943b136a0bf43ea8a7f232e1df4217842b02b2290c1aa83cf07d629b47488a58827300dc9808063158e00445598abb0dea218c09c878114fe0c149cd845b213228ac54785db098a29b426893f70c4a25d4072861f03b21b5e7ea85ba8c3f0c241d9842f06aa0ca2268c305273628ac3168d2c898b13148b794732429131697e935728e504e6978946f0fea1f4c3ea8db128762a3c0e98571085637dc1f680d994da320c52c40d3a62632e2031c03710d2218c008806301a6198c06c813915462a944c189fb1386085c55387bb107e0eb41e18b5514ca121c51d8305229e083c511837910a20f3c1ea842d14a206cc74b86b0890f08241b28326842f44ec8d7883f0c523ba426293b307964e3a09cc0d901a6198c0318011006e218c344868b0d1e075c24387b5075a0f0c58383cb0ad60e2429384ef02721e049a783051a9e201c6628c2d1a9a085c0ed841900b24eb46c5826e842f0c14814842d06f2180209cc6890ad60e2429384ef1c5e187c347868b0cc600443be821b0dae40a42fa877d120615ac1c4852709de0eb40088981100e085c2168139198a13445448571195d260617e8407082e006400d8e31246a4fc4a0d41398ad60e2429384ef100e085c3f78e410272026a36bc6d703b6483a09cd029085a0d5409c80d501de32c451b8ba314c1240e2de937103b640a23dac03710c6018c41f80d889a31df42fa838081b3034c3318011006e2194431874526022af455a86890d161a3c37a8a9119ee170c2b882fd01b22b0c98a859d0efa15b4239847f148a1ed426883ad12060d9497149038ae2170c50789d7132e481c2838365102640f43d492b100691ed61f58dae89a310ac36b81db00ae0bdc26840d9806e034c980868b10ca1a3c67b82fd0d122a442b88011156a2af437a886325e21f548cb81591d61034e0318011006e21a4431874501a603645518aa50dea189431091af154e1eec3da8975107e0f0c1e58fd50b764f5454347b58e8a1df451d820906ca20fc1e18b550aad03660698063002200dc43186250c42075c06c8c910f6a25d441f83c3160e0f2c7ea856b0b7650523dac1d701b218943a2877d0ada132c37481db03a6179c41f93310786107420c8409100e0d343dc8d4d102615c4a2b41d7879220fa0b1c3070aad0366978807d0f6a20fa069c063002200dc432886326022af455a81d714de058c06c8ac301a61df45408f5312064aac22d8a0f13ae265c3a2807d03b21bbc10785531f5228b4a2d8a9092070c145618a6f00222ad455e8a0f13ae265c9cd8a2d041f1ea410742178ad60e2429393171a9e13ac3f740d982c600dc43280112602018c43192f122de085c03e878103b24fcc3fd87f301b21ed60c3862481b30c149808863273618043cd80d923924fb20b1c03710ca075c5378011156a2af450789d7132e4c0403188630e8a0a8c0b18ac301a61df454085d908b6083c516945b1522381c36fc5531f51083e37a830901ca0d9c40987a71dce009c64240d3806e21940eb8a6f00222ad455e86f5141e265c980806310c61d143c08a450996034c0ed85bd0bce28b4548857110260c5418b947113e245d461f416380f629bc0088ab5157a1d1410b87810612058c15d820f03a61ed4377420fa2de) (ReplayFast.packedGroup 6 0x27341888f22964b21f43a287a5157a36c452246b9a4020fa443e87450efa189c9db87171986374c65c420f8e8a21f46488ab9140e263c5468ac3154e1fc489f86b90f5e15c42c6845b0efa2d4c52087b1040e198c361915b0d7d081e604885d1b5e295a09cc745002221f45b984c30fea324409c882f28d2081c107877d164a32343518d290996474a694c3f118e5323667d8e1318be396c1f991d3107640d400c8d291ed52c965308a3704120d941848556841f21f4a3484c30e8a32ec1078af90d46323488e926a95f321f43a28c5f10ae0fcc646420f950e25ec4dd8a6114e61e9c10742079572281c4e7898f151a2a9c35c8a6b0ae21df47348a4104123b3c1034139802221f45b984c30fea324409c92010f4a132c5374139940e273c4c78a8d15862a9c3f8913f14d61ebc2b884571f7a1c2c3d883150271166654489ff130e21f43a28aa315a22be453383e9164a29e43be8a3d1b16198c35086a30b3233345294599a53e0d7c11385989b17302442e87b921d12c964ff898710fa32e423e87b90f7a1cbc42e911d0cc6362c5294af98e8a271c4ff898710fa3ef45928a790efa28f4705866315f127261af8227061e272257cc36507660c247678b410f562be2705ca3d1812294c874835f044e1ee45d583cf10b92c964ff8987197211f43dc87bd0e5e2c9488e8a52964b0c3c409857b0afa2c9456f86711add36c6604885d14b636be3dc8b2c9b1735bc7d18b249a530c3c4e64d258b862a4265dca0328f627ba2ccc72f0b322d242d08311062632ea666c3f9242e479265dc101187d280600d801d127d1ae65588ab9154e29f4546934108fa116c69586b9289d130e34e84c31401326e64d8a78995f2abc53c8a8914a611f42b893fd066f1cbc19b88128fe34d4456146278f4a2a0422d862689871fc4261946918be1f7c9c54c9b955e330c5444c93899629ca646c7b90fbe20ec00d8019003a48d44a99429127d322e9c7801d1935321e89384fe94031a743f8946918be1f7c500858696d751a45b54c85828e51a442b8c5f0fbe0f3c0db8b8d23a530e63ef8c1587fe21625b9c5bd159a4e4434e8fc70b692dae42b8c5f16571f7c2008cf694031a740dd81b7140218aa57cc32903fa31b44098f6319192806261916293ab0764377498186f210b241ec7d113791fd600887d10fea1df443e8305100e24c441e897992421a842b7493180f201eca04483d8fa221f441e49218fa2215a481c4fb21c120f634688568feb00443c0883d0fa221f438c93ed120648e488e946910b20f3c1f887f485271afc14949038fa221f438c93ed2022158c88e8859079e0fc400e87f4907b114c00847f5803230e23f8c69d10ad1c661f986a310b91c1e08680448dbf2bec91846bd875a0f0c9b0464d861229c2268ca8f099715c474140638d12018a25eceb7143512be1b38a1a890f0b8c0fa8250878b3a0c536434582ce027217bc8110b190b2e4278ba70e0d037603489310c99018e2f385b0806f193c2b386e8802300443a28037157e2b2455b86f500c6198c95d80dd0efa0c1444292a526921a2434d869f249a058c5388aad1506276c4cd8a13041e141c3d3856f158a1f5467e420f967a082c490416387860f949df83a481bb4aec4178011006e2adc55f86f51592276c4cd8a130e8a291c442816280c7004401b8ab7157e2b243a28063041e2ab42ea82cb0efa2a0c22d80dd05ee18843128975095a0f2c7ea85bb095d0bde1828aad0baa22143168af3107a34b494a8a2f264e0de45ff842f1a9e073c9268b330a9230549bd40dd910a1d141e180dd158a20fc37a89db1336284c3168af305464a4a165c0371592018c442882f00222adc55f86f513b6266c5098745148e058e10483650e26117422b8163059629c474a8fd318ba0a149cc42cb87860f8c41f83a315e60adc9484163956e291c1048abf0dea058c52e420f806e018c4428011156e2afc56489db1336284c3288b7326ee0f0c5838ac514e215ac37781db041e28ba031c03700c629c456582cb26023d1a165c2f7006e018c5388acb00222adc55f8ac90e8a1814165877d1506176422d834528b62a4c36f9414868b29c418483b3188628ba165c88f156e2afc37a8ac913b6266c50987450f02132c2b681db0dd212f451785e7152639bc40987af0f620c54165938d2162115c0718139827231b2165c6f510260c5418b87af0c9631b448f83c515f61e9416542f7806e018c5388acb00222adc564862d07660c242438a470efa2a0c2ec845b1a5a28bc9bd82f72602319a17bc305111e4bf49cd82bb0fe24b9209ccec119162bea031c0371596004409c8063260200dc565801105ee4bf2031c0371596004403181399c522c6409c916f240e4d6c4ac42f79c520efc14a93570689018e3168037159631ac316803707062b2c0088ab7157e1bd4564874500c62ab417b87a5158a134499e83e324ae363c0b38d25284d134655b874515921e9437a87af0baa276c4cd8a130f623d64541877d148e4b7c1048457014a4aa21a2c3450751018e56580631c5112f62de85dd09790f1622b858310260c5c18a8afa81bb04e49ab8af301ba0d1630e81672516256209ccb1922de256414e93c881bb0a541d44063a5fa018c14a87d30faa49340b283a880c70a549ab8eeb22be256201bc13901ba0d14583883d0712)))) (q (q (q (ReplayFast.packedGroup 6 0x3a445514f0783fe1dec57c80d31e0e1e945358aa71d23219c77e435d87aa0d747484f0783fe1dbc57c8e289c9b3a247268ab715124b2c6614e4d9c521e945468aa7190b19bc4da491188b64bda2ffc0210239034e57c81ff0ef61dbc3bc87451e8e17fc9d58b6b1c9a034ca1a837108fa15c42e089110b4517fe0ff87791e8e1dbc9d581ff0ede2dac3a281ff0ef21dbc3bd8af91e8e3c1c64287b91f5e07fc3bc876f0e8a17fa783cf0727553d1e2f48bb91e4716c44ba8e0a9e0f3c1c7268b6a9e0f0fac1f6936a9c9b165464893b51c9a2e04763ca3514fa34e45254e4d981a1eec23e8a4120a6295a642c1ff0ede32149d585e9177216c42a28e0a9c932a4c3dd8a8c990b07fc3b78b6b15f207fc3bc8745190a034e5658ac301a62a02642c1ff0ede1de43a28c850bff17fc9178c91170117fe2ca85fe990b07fc2b2876f0ef215c45cb8c0d0b82329c31686ef08224c5a606ca7d0f762a0a5cbd2e9156d2be60ff887510ae1f7ca34885b0ede2be25b5cab9247a2af257cc3f326d225e24d1c019003a393215ec2bd058210aa0ffc1ff004a218c49080108987218c42e8c0d0e3225e400d8019003a268c435943a83ff009443181ff15f21dc4648801109863b1c6068b2921fe0fcc81a91d3234e48d257cc1ff15f220643c04af98efa004401281ff0ee6218c2618b2915f12726a248aaa92172a444358a868527296c4358a5083ff004401282931d8e2dac43184c30e8a2e5c3b88c9103fe29a454591a714a907fe6488c8510d6218c0ff8a3b1d6229444e48a8683ff32440ff9213192239244b989eb14664c0c4858a49044e170c6ed8a1b01f6204c88c8cb30b460c4494f8341035630fa724cc91234e39225cbc293004a1d14008886309863b1c5b58c8510d62e5c775caa71dc729945528a8726462942642ca6f15222af45618a5b190a29125cbc011004a218c2618ee3181a2e5c3ee8c8710753b8e01280111d8e2dac43184c30e8a3b8c5468a571482089c5cb87b928993b8e00880251d8e2dac43184c30e8a2e5c3dc8d4d2642515a5cbcc0d0e322e5a763c86318113ac6537886b14c93956552886b15792dae14987730022009472a8b6b261939563b9877d10c6130c5618a8d25fe29f4558857108b6420a5b5c773192200440128863098639545b582069cab1dcc008802510c6302491e87731c920094431801109861dcc1879321242538e62b5864f1c0d0a4e5608e3914862aec37e8ac725b60044012886309862a3c55d877114fe11f4a34829320a6296271ccac70ee64b6a705c62123b618aa6e9c213058514ae77d852a9b6315c43854daf81fe0cf26d6c3f107e650ea6c5c54909fd05a6050802109ea05a43154caf94a23adc50c4c8d8dea132a645c87f1811321e43f907898bf15348ee4b2b9656216a3f3c7e71c0506c60d881bb02852c766a68b4892f30fc4763471785fe10922ccc1af0699081e5378a91234e296a09cccbf1521009609c80251576004410387710d3a1a349838a8f0cc6330c53f4207804a04e43b8877314862aec0088745040e130c5479469052629641138c0d28761c643dc87d128990a4e1498c5f080250ea149c3ff18bd009609c8011052620642cc86630d421a8c34e868d004a1dc47a290a1003a48d48208019107636b44a945998e8a004409c87730ee20a4c7a680250fa242149ab879d22760a742cc8717282248d400c883b206a24ac01c8953127a243c23e822706be15c48948c530352414c398880f0e02415c6e5853b11711c5e1fe92cf0131166658e8586852704e440c80110b321a3409c87710d3a2b4c35186a10cc650c456982930e2e321ca0249318fa224c44bc879d18b64044a17829e852720dc149820f0aa650ba643ccc3276d166609c88190022166462f4183835a060c9c7459982721dcc0088745040e130c4908599157a29bc5618a4515222dac37e89c914b5321637e89c8972f2e5c70386210ad615946434b97a5fa194c3278303172e322a2ccc011040e1662592c51f0c551666a3488570fbe1f4464286250c56147c27f83f3224d083e1d991d2840f21f40084139802204e41078599040e352c4e6c3fb18e5081e437885b07f60ff4103420f827200442cc820f18be31cc6a5420f82721664559801110de083c52c84c315761bd45478571190629b23fac86f1241189e1f983f1040d166609c801115662b1c43e86270b32352c008887d0d731f7c42c4627827200441f983f1287621f4a34459990ba1f4471c420f88020ffc103d469287504e600887450fea324443e84c302722abc5448ab10ae2081c55a859916921a346048a53195e0c3c3be8a6707d2362a103c87d1d06299c1f4820e8273004443e84c30fea324409c868d139a1ae41f482070c4e1df4592420790fa21743dc874515722a341038b8114821df453e49cd8d1a21f48058651160e42bc62f856b24191ae6008887d02721a3460484c30fea32440ff86270efa21f43468c0909861d143d28abd14de2a4452d89c91489189e346887d0c4e18b4a0a87f30ad6159438c885d0c420fc464341ff951a29ac8d38a568273004443e813907d207fc107c3c328ce20fa0ffc01102720fa43a2887d16e6130c3fa8c91041e480435c8b250cc61a8435181ff0f4a265c4eb8abd1556291467b857119621ea494f87df16a6447452d835f0202) (ReplayFast.packedGroup 6 0x89c8f146db8e8e3352262c6db098947363a59470a3971bf494f409590ce02528d1c88f234503362bb80cc9857221c6154bc5848e2f1210bc885042d321e34c8c86a35f1c049cc51878612461a8d6c36d25353ae62f58eb8934b171c4d24ef786ca3bda65ac2471969075e44281d69f4320747d050c98146472a285c50b2191215642a924e9a0306b46804cd986f233628d3c0e70c8642c28cbc6fd0e8e39a48f78b5318da22d48c9c7bf045a2e528b1c66f1b25456e20091d28273205409c513f9922204a878c5b5232616ea861c0fb1e1d42be9e88a549eab17b42da8f550b61415e8578aa4a083202c6fe856e8273205c09c502f998a09da809d3b718cd3f4e2fb8db09f5f11fc5d64db186fe20b2646d3b312c21e8209cc0d30272323455a8db10bd222347a3882d145a0dc41bd80e5167f296c5229417167d36c66468ab5157a04e40698a91111a36c44468ab50dea17cc4168371040d36c654085c11b613d1e44685f71d7f0df44164c8d82722224646835506e242041bd837d1e8e353475f8a672186289275fcd4d1cee3afc5198a1b132a297a75fcebf20ae28da7d4c7df23a5323609c80d3191a299c444882d0be6297c22d85e914c217dc50d85bd172539de5138a7b147e26561b18994991b04e40698889105a17a42fb85f300b21b9c73b83b3061232345128f8d147932361d983090b7a1bd464684cb1ed73dac51b46e7860a09dc13c81f123d21b9c2174e77955e289c545906114f5323650e8db1143d04e609c8b310fbe2fac43a946910b60fcc63fc019003a40bc6c580790a3e404a09ccc7f02720d541bd837106fa0d746468aab154629944e08a3a991b35346468e770b6a25243124e778b7a17b4a218641208132367d786411fa504e663f90f102722a8c5328aa5191a2a1a6d8c45b0e9250a473b8fa8827331fc87880d3111620b42de813914d22abc9db8a8b061236c2878c0d3111620b42f686250c4235a44ba85bb02363f5445b83eb19ea15247acc53d100104e60698c7f103a189409c93e506123d6286ec3cf17993d66a0286411d7e47da09cc88b105a3d6409c8d851926222c4338c6714c219bc4278d9310960f3c53587b9085a22dc18192b29eb316f42fc8f5921ba3d4c84cc86718cd31fe4458c7e9eb32a4496a89b5150131fe0698c7f06aa0dec1b8837d06ba42647ac8efd206e28cc50d945f149142665518a3b144627745284f599a9a3d644338b0314893d6655b8a47145e277452e4c7f905a429c182835d0b7a18b484c85ed0be23d645388a6f14ce31fc5324f598b7a0c24a2183b321e22a8c7ac8a3aa1e30c24a218efd2082219c5238363145d4266316909914c229c47a985f921c332fc50d509986123bf48708aab15462a1c51d83b3213229dc2fc8f8d1445438677e83090b7a43845658ab7076607fc2fc9380a1c3219c54892d5136a2a042fc8138a1bb07fc55b4c8594ba292c6428a4ca15f2a8c5568a3b154e43cc52850a7a14e06540c7842ea14f1984842c5231015415e1d98cd6a083510c8058a7114ce31fe4338c7ea0173bf443383b3156e335c5234fd39f5e3f4c25ed30309793f4e7e98efc9f5f3ebc5484fd390ce324a1aeca6906ba2af27d7cd4d1d7e2ad27b1cda702753d2e3a88a3c9e7304648664c7f9dfa28cc52f8a1b08b631fc408858a83ff2a0c7378ca681a707fc40a80d29e470d5c1b18a189ad31894310897526a5358e1748250827304e45164c93952632fc5174a01a7462ada410c45b1505139e00c8a00868721e460440d386862af40ff80d317d629a43bd877909ce3d1c1ae44e794d207fc3b78aaf0ef229ec22d877b15160d748268f85144d0d7655f8e9115490d0e0ff876f01a62fac1a18ab70dea29c43bc835d1e8e39bc741435d83fe1dbc0698beb06862adc3bc8a8308b62b2c538877b148e2ab43208309076631fc66b8d63145e0d5c5498f3914b90d0e0ff876f06862ad437a81ff0ede1de4537877b1d060c242b89443152217c479143439042139c0ff87791e8e1dec3b7834314ce28f4544857106ba3d8c7cb8a2486bb1de43b78a79151211f452989351ad228921a1c1ff0ef23d1c1a18a612132297a1a1c6f50ef61de41a18f63192642647a543438ef61de449a834321320d72273c1ff0ef220847a3876f0ef6139c5338a3d06120ecc7c68a251f0b3d8c49a44e781a6139c4104f6f8dea3a0a273c1ff0ef23d1c3c187450c0a3dbc4b989eb14c226cc52f8f3309cd3dbe0ff87791e8e1dec7b78d4d126a3afc1aeca37149a0d7450f493591121de43bd8e1d06fa076c2fb81430de2446c0dd89349edf1dec7b18c8d1e9728dc7a58a1e9ed70d8c66b4f6386e21de43bd8e1d03b617dc0a181450ff6042c32980ea8687287451a8a73149603ec11383429e0f07c4023482183fe1dec3bc88211e0e219c51d8a7714ca42645438f2316aa17c41d98f5999ae0d8c5114f079e0e20827a9ca6114be32145324f4d8ae228da791cf230b693c1e0ff80d317d61dec3bc87451dfa25cc4f589b314ca4f9452f8af98f621bd43d785d31eb120860ff876f01a62fac3bd8f4c81a7034c41081fe81a707fc3b78b6b01a62be40ff876f0ef61de43a28f0714de2b0c5408aab0ba63d4c96a8cc315213d4e5228acb1ea634e452d4f538e6a0c24a214f0783fe1dbc0698af90ef63c1c55b8f4d94ce)) (q (ReplayFast.packedGroup 6 0x2dae089837716d63a5a11dc2fb047609da36bc6d7075143de27d94470faa43da927c7511a7148e65168ab5148a26545405219956a2a0422d92d6a313046c67a4d8d963e04746c647f1906e46243f84e79a6a618aa5bcc375094239e41ba84a116f147fe51487a5144941962d885b51c9a123c8324ceb8b6216d44ba8ceaa0cb25247d9c62b20ca18925bcc69b0d3e16ac04b8b789cf31a6c34f933a89430fd42504e4d8b6216d42258ceb929218aa661c2c1043532162d889750c412dae053834e93930114023834e83ff207426181ff247227220c6c42d084e06340ee49c983fe20545488817151247fc0ff8a8b102e2a2437a881d098639e45268307251e28dc104874b06ae155a356c43d175907fe445881d098607fc1f4922d28d2216c8b7883b0cc6351c47c89b51a0e2bdc84a921883ff205c40a81ff16d607fc40a88170d5a27246618e290cde219c4da8c85212a26c43dd924e8d5b207426181ff0d5a205440b8fb31556393453b46ad87c60dc41a6834b212a1b2c57383ab059a1ab46754fb3903a130c1f18371069a03bc0ff88171f663c3c7144fb3903a130c1f18371069a03bc40a807283ff205c40a8e791f6615c40ff90dd9546388452841ff8ae220742618817102a39e47d985bf1986190494581ff111619bc43389b5190a1de44d887b910060c0c9598079078243748f8528f902a222c182877b06f649b4853913b242a189403d8077077e05947a2880b085e025c2b78ccb03b93ece5528aaf276e29542b885bf060e1c2a0ffc1ff1d6e42545174c858c8232144db8a8313de3eca945c5bf14a62adc3378d07144a425464d4cc38b7e4b5493b909519862a0273cc81d09860f8c1b8834b069a112403c807b26b64acc4be928f0ef649b473c527794b641ac516524f9452341c52b49c993922a8a91cc46b10ea51a48b792349a8f025c67a8d47206948c616682a0908711fc4214261914631b4028820504c14866235887528d238c48b7c6a307fa216a88dc4fb09913cc61a68f3106a53ece5e6866f136a16fc79983db1f65426627d829d0131412608093ba8d7317dc88d462790fa189ca348d4b1b5a1ae2313c87d0c4e216a656c88b100124c65128cad14a513461ff916e8987130c3b78abb14da24c4347868b0d1a50ec00884d10dfa2b04823c88f1de30bf45c3c7d5100524c63b78a6d1576130c77886f50dfa2acc5608931159220645548ac725ba3c92498cab30d46352c3f4887d05fa2e1c4984ef1a4321dbe2618ef10ede1a2c3478663208e20ec545888d0cc625b417e8a2720d629541b8881707d63244262842ca08f1bd47a98817151226d453c4d7f86f635fa3b7c76f2461404e3bd8db08edf130c778868b0d1e198c3b78a6123a62fec4da8a5e8edf20543b74ecb8be6411a3b7c30909863bc43b78eca9ea725b43bc90128edf1a3c345866312da3d4c92789b520921dbc3bc8a78a093404ca2088171935404e2f9856d1eae3dae02b904892db22347a381db06fa17dc84a877b1c3a446c0a28143021633d407582fd07d625b27a9c3b306123d4c3bd84cb1ed6287a7a9c70907660c242659235143e2fec02c8f6b0dcf0dec3738f5697f722243bc856d17f53bc62618f53102a42645528a69157a3bc455f886720253bc635086a310f23bc441d50998dea205426392390dea205c84c526d91160dec1828dff0d6206fc6dc5099956a2adc9649099154549ae40a93e4a49f205c54452398d461a8443a86f524723bc63ef916f05be3bc47558c90a473006400e801b102e24fa7a9cf5324632a2c2658a689ea73d4c2614db787e236da7a9c81524624c0c53293e5247229c475b8a1b212a3d4a91cc6a10d4648b48e95231902a0c2491886a10d4648b489e9234a463132c5498a871522219c9e5522f944641ac528522d87e245be43a86b89c7316141944af78032007400d8952898f205c53344c381a604e455d84c3245a1bd437e8ac10e021bfc9178ac915ee2acc4478a6d10322b1c1d98309151e131c6ed8a7f08fa38e43128147171a211c4da4e398b822b04559913b111e181440c8ac707660c242b889d313264bf4151830310061f54a1d8e1514b235cc2d180c31132250c91880650f65131e51580e51f1a0ca41968a4306aa07e4182871d04f2202c263805895ef1bd455986fd158248bc564888f14da206456383b30e021bfc1848a8f0ae2274c5058993247228ac6ed8a7f1c7217048ac8f3315ee45bc3128469028e1c740fc832d01be22547c48b8c95ef18b497e858d1df60a8c57b523d85fe084c66c523981ca413405b832ca46323344758f75279948be43d8920898704e45368abb245a1bd455988190dfa2b0489d8aa9158e3c9498087d1098548b609c921989a229b2909c0e70c861632907c0e70b1922ae3e188aa84671d341194af190d22bc2906c5d91a593ce600f8f3899cf0ffc67352018bca48b268ac7591a2947e635a9218a3af06fc8eb40cd861a03328f1c33d020203fc95b4035973200d283fc4a520fd367e4338d9e9157219c4554ebb8bca3aea373c88f0dcd24c689d8930a343059c8d04485808212120b1c2f902c53f862e08fe0a3bb21ac899405b9082016a49ac9351e8d187e447861e8e2b02b438a439d89320e728edc3e5263d339e3f68ce6a3af027c93b51a5911e4692840c88b210132a63528ca899ab) (ReplayFast.packedGroup 6 0x30bc60c80a10fb22fd42c3871b0e7208e412281f5244e3874090888b101210442068407105a0ea47b185fc99d71cdc402434582721d8c60c87d90ede1ce431584970689306626481390ec63062592cb2519f130661f3896d9152029c599873a899304e43b184c90fb21ce429f8cac899304e43b18c191116205496781390ec625b40238c172056132400e8c8985fa1f6c4014c19985e49bc00d4047808e012439f4c178c4218940b288a9089601225c8c49715c92dc696a927715212c0e00e801b16f12b9e05180a1224e18824d1c30714a525b696781ff21aa007400d804912b3498c4e842438e76090c0fa942523d524d65448ab725963e1a454c73f198a1ce23b7c5490a8a1ce22c3c73b0a9a1cfa224c5fb0f4104e608e844910ee1a346eb813907f60ff440b80b328d22fac92589a28893047440e84490ede1a2409c4449902e047422486890bd2384444690810d1216d449a8c8512ea193c97e920711520e8c1f183e519d6161c0ed853f0de124d60b281bb15cd24465418ab7148e26545174449823a3224224868b0d1e3d4c40b88150dce25b490c89591e8a2442224c11d102e42046448817102a04746908e1d243224d4488913b08923d141f38b7092232c0c5c88911182e2904791932e889330642244d21902e1b9c08e4c89823a22341f1837117a60d2c6908c890d161a3c9f84d2185c60b741d5842d03b61b2a644c37107c604746448f851e8d30366068a7a99132b9c365834c98df22243bd8fd2983301ec3279214970f22342f98d7f1e8e3daa5b8ce31246a2bdc81a912301f61714072835924552c0e60c8b0314f124466488b7112222e1a60bd2e90f7639da5c8cabf15262a0c23e8c88970f2a245c08aae96e33b1c53d4935926a1a3c35c46e791121dec3738fd300b12c0e7a58aae95f30b7440149599c62448c273899515ed254e97e932c927b2a4c52e906b145d0bd617a81588d730df40ed86b8905315c452643a1860e31ba0ffc1ff02ca4b3ca09809883ff027c050911a823b07fc08e869d20ce04e2120c3e910b504760ff811d02721a6c34f8815102e0e842f6888b0ef209047ab893d10522b2c92682fd170e38a2414c35d1052219c82b8ef111f1252e17e8802927b0d749c393451dfa0bf45198a6714921d2c69c8b8714d50e8640b881503fe047409c869f0d360904126835d127a0d7477e83a1182e299a49ecd4d127a29c45568a47159629741ab900a927b3534414886714ca294451d8aa3076639d2414cd4d14b629141ab8b0287430d749828efd1ce225cc4d989eb27ca297c57c8a66849b222c1bd8f57060a1dec2f8880300b240ba120c88b06e22dac0a08097248d086e1048556831b0394196414185fa0fac0c6411d83fe09046a1811d0bda050434d869f102e222c84a877900ae086c6c6801b052e0f9417e83a3077e3904401421b8d3e1a6c01081670032135436b85af251505060ff811d0bda2dc4120909520c904765b888151a8609040ff8e1d023a198c34d869f1116205c90c90571296093410d8021288e0f9417e83a105de200c413882923b610b490383c1073e077427780eb028218a42d792b487431ee449e94328437127c1d0821a9297415c90c801b07ca0a5c1d183ad0fe224f64338e288743222c0b380190dae0f9417e83c107560b9c4018827105216dc216810d03b9086e4ac8953127a25544a5924f1351047640a8d43048207fc6b4902b102e086c690801f17220f9c1f2824f03ee0e8431590f112ea04742f885b0972334840118b71102e350c12088152432222c0ff8d690c5a2b9c9a98473093e153429f88010e8a4ccc5c89056a1431e9473cc98f139e281c5804e4d930e271c4ff8b009a4320540ff82411ad240ac5b88d2107ce0f942c382a11c9a2de489384951cf139360b3801322bd34865b888171a86090440a9219111607fc6b4902b259e13245738b7902be4d4c3308495003a0bf4842882923b60eb494787f097234b944f8898f139e281c5588af914f92de602480450b752dc640a824103fe2dc42f6909516f21a6c34f90f71722428458f4b798b6a3484726894916f22b9c00f83e70239390610d8e4096f34af4067924907ca46825b8c8151a8609040ff881716f21a6c34f90f7172242844a8cb710be225425c8c69f0d3649241f2801892a324f449f89a913ba25425bcc1ff1ad240ac5c88b7900460a7489d821b093e07dc9a9824f00261b5a5bcc1ff16f213cc73c935700912de60ff8b791ad1350e0ff837b102e350c34d869f1e760dec7ab83050ef617c402c827704f2029c04b82e3046a47a41d14d4383fe20541bd82411a8607fc1bd8f3b8bda3cea6a1cd431ad14a2e06a83c101d93d561ac8cda9a87222c182877b214d1326050809f02ca026426482a10a3e390a5c8d24902ce0f9c1f28b910b0d2de6330815f0c5643c427d804484830f8c0ff837117a6046c1a58e9704821a6c9f882dd05c64a2a120c3e316f2205440b8371069607fc5e9811b1d2e350c12092391eaa4a3e714886727f13d565bc83e3102a205c1b881ff1d2e2f4c08d824124720d2c6a18ae71b0a222c21483ad0fe109062f68f551a42090400d4d43889213cc6a1897ca5170eac6c2888b08592de60ff837117a6046c1f18e1906962de42508c55012e4f7427a862b0c42057c40a86610a46222c182877b1015))) (q (q (ReplayFast.packedGroup 6 0x189c3f049558c4e0094346824092171eac3d688ac907b0fe442d47f5803a006400d89548fdb170c54647e1804a1a345ba469d804a1a34313869d0d46034c3ef8d5110b91a8e3f688568d3b189c012868d07f6216a313c87b004b0094431869d0c4e04e486387e110ae427c6c646279aa61a7401288630d46189c49046a38d3a1fd441e82168d4315c41ad91ef234e39a4336867116011a7601288630d421a7442b885b05da1f9ca3482c28d43009443186a102722dc4485824d0d4630ba485c86324161fb492846a1939a009443186a1165230e4a34911a8d4300944e68bb51aa61a842618e551d62242c775886b0ae248245614dd7839e2602350c627004a218c1204627804a1a843134d53804a218c7a9490b92162a3a5dac02510c6375c5b892bd0c4f189c3518f4a96531a8c6a949cd939a00944318bb51c262ca25dac819139a1a843518d2925292dce648913c939b0094431850910322dcc77892b707861a8435189cd1d8e2ed4273943b1a8e006447c9235107624ac487803912aa15c41ad8031234e19c48cb4ef1804a218c6c3c3e91711317e124846d83ea1e72012c02525ae04e2103c44b093900966c38025040e11b462f90f09b0f11b410383e90fba361a581c75d0e7111b6012820716063bc423682c29ceb113c2c94b698bba1754511446d87e611b2581c207004a3bc416190c10fcf06ec0db905716d10b0e00c8b02840f081c93b87e7098637e41039277004a1f9c2618ef1058525e641791f68fcf081c3f3897898ff02dc66d49799de2081c93b8c7f12f239d41f991d3219e23e24bcc02512f211b2161d2870fc20b0a96fc1f504914b6e113825ea4ef0fa473ac02508da081a63fc207004a1fd2103c627004a081c43e8c08840f31fc96d927725ae4b6c63f82071cea2a9c8678a6a9dc733640f882509ceb15c47718641106e2c7473a4207840e2af296dc3e9004a430296bc02525794b3e2258e0aa03f0d6c5264ff1915a1c0c7f844b1915a31b444c84b101fe407a13fcafb113231b4466827f075e4b360a98396a57b1f5c87852bb8206168a63fcef1004a21cc95b8b2990ae216c1f98b2918fd4ade4398240a56b0ae4150466d890219b2740ce8102a54ac611f9280a553010401e9125137512c645a8afb01fe12c2336c66d1f0d4a961878b46a53f010401e929ba25226ea94ad2350032007400d91d309ce15c49188954a5271bdc4ce529194fe116c5594ae995d22a8a85cc5d514c93bc60128e12840f2b0c37e820699071bd46414d4b842601f2338c67121712d6e3ce8ac0804b1a8c3508ef1004a093409c40258d461a84778801b176a006447c869d246a198c9488b5b19ee4d6441d801b0032012402180250b7e15c44da858b15ee113c74784d296b73bc435086a3252220ec6a588f919ea025c5ad882f0d421a8c34e92350b7e006c5da80191256243c01c85710cc640d41ad8307242632cc080881909ce39a48cb910aa5233bc43eb8d8ca51f1f5c05a528b9032139a84fc1390fd21a8c350869d05d20b944b689e50f461da484f50498ae2204c3808f87209232ca93bca8714c2433c5484ef19de204e443c90709de3390477852518ec63542927caa50e9a29da925cf6314f649263a98aaea48f1bdc89e44c189822012918c6f71d0544263b69108a45f319c524522b8606200a90ccaa310d62ad28afc12b13bd446e7a5862692d325a421550f78ac62002878c87d10ad415e82b862aa0cf0dcc02a823a9fcb3f944f15065842609c282bc54508963eca706c3791c1939d673a8a689c5f112c717450f8a2a143c35f503f95861bdc55a502f80ae134a805c3f10fd221727e9ca871a762a8a778c0251de13e169eb83969bd70bfc6f54c818aa632027b5c30320813d8e3a3874d14f13d4e3ef903e9e974f1447c4ef18fbe21f44a54ec780360a5c92583a29ceb0ecc55e4e7188524f6c21642c387e602d2132c2ff084a09941614e4190fa41c26ebc86320e1363635086a301692e465c8801c9ad30c044024d438ea61d5451a4cf9847a4a02644ce0b09fe3ecc03c8fd4985f1f5c59843ff87fe482a5dac6a10d4600725b8c6a1179509363b1824c927b08fc1ba925082d318ac310818902d1142609085090d460ff493745a987fa2542284c12102721d8c43a846b28d209363eb91ea8487091c39e41218242093434781390ec61a7c93681bf02ca027c8cd82430f9e504c28442438272093404f81210d1e1a7c0b281bf0ec649b48cd85a91a422054331895104860eac3dc81f50e7e127484a893d16e2212c433922f150d254604f8c188b531d8c01182490e761f3c60c424d827204843b18d21049a0b86617801a849b04e43b1888b0242348445482e10d6216a44168371102e124c126849912da33e45da895085c33484644801b05c111c62928470856f0adc1504bb5868a2ed2690c54b0a9e1ce267cc6b1246e22a260cd23107550b8634794450032011a16ec2e105ba1cea1a2c2e305ce1cea090c12102720d143b18889182f1f648a94b259512294c6fa8a2489933d1c44685f309ae35fc02b4345824204e43b184c9068a008c617801b12a705947d943458272048426488890ec60d140238c1712a6193c9038303164a00741f38c111b052c963b1809f051a25b41d144c98f9e502a1a2c167164a2c62090c1390ec613241a2801f0046) (ReplayFast.packedGroup 6 0x279457683d517da0ca405e9104857338c41bc801d0036006402180970746255415082ff057209ba4aac01b003a00649ee903516ba23e426a943b002e493458f8185126e47c428384f312a9279600e801b003224e41078d7292ab0c1c4348e1f1b9e24ac487803926b220dc1dc879b19321ee48bc418596ba23e426a943b002e49344348b1f003a006c00c8043007233d4302866916fe1abc42583cf05ae4f7481a83071c3e389449c89551c620de44f2899907860e94680816b030a04ea4f2c6690c6627266e78ef3142a1b0a4aac4d52876006c00e801912aa4cea00bc02513f2006c00e8019002e20ec4f280311675005e5ae8ff31c62272457b877d002d3fce01289f91d8623e200bc71f19ea025c00b83050d61272601289f916ba23e458f862f0ae6162c22d84e7060a27225bcc1c520fd2d7600e8ff316ba2de491a4ff3860a3fcc27389c98ee627227f9cb5d246a1a244fc90d315ee2c7c8b285eb1fe638c28b2cb5d267248d25bcc01b00322de2869c01b003a006402480430bce35f62b6877d09ad279600d801d0032012404b89e50e7e1fd43b086f7127d35e620d883e96bb2d743b3883b003a006c00c8773127e1bd469b924d004a27e42bc803110252d761828d37249a00944fc857919ea025c00b903510fe1354a1d801b003a0064024804304ee0de471880fb1af22bdc6858b5d107534de26a943b163e007400d80190086025c7d58af721a620ec3a6847d060a459413b836d06f240d471880fb1a6e35f442485a4a2cb3eac57b84d521a620ec58f8d531c0a27e2869c01b003a0064024809721871d9c39f4d7b860a1df46bd4fab860a223c5db492f8ece24ba4e4c01d00360064021809704ee09cc1aa836d06f207e481a945d1c610d461f7835089ab430c4e49035246a006c00e80190092010c8698af7209623e426a85f91f5638c226ac01b003a0064024804321a62bdc3bc84d4a187434c57b87790036007400c804900864d6a7d5d0c3249a00947d589f8a1a7006c00e801926c21d8c09c89f9102e24fc869857308b62c7c8b253618036007400c8817127e116c58f936113f215cc40a916519ed4d8600d801d0032012404b873f02714d6e2f684d4a6af15cc31b8ca696ef1dec5bb534d8ec63b5a4e4c01d003600641b889c8a09717cc8254b1f8036006400e8043009216f458f934d246a16fc47c85c120962bda839c20920e5412e3bc904aa69b16f499cc01d00364ce258fc01b003200742de8b1f269a50ea26ac81709a94d3e2bd870310254d2600e801b0032213c5e6866326772de491a53319d3635b47dc8c991d7622d2996c1950cbd4c9629085250ddd4c8e3208acaa63f427c7d28a9e821b044408682e100894c562d781bd11514be62f684930ed24bde2d88d21115206f42db524181c616328e3cbdd1e3a044492051c590220d9c194404795aa126411f87610b0e4ac48e380471ae247148c450398a9a135a2c0c307102634dc19d85810afe40e2978c88d0be635fa971c54115cd4b5e0128a4f15361f4488e52b793ee00945094cc98ae644442c582b502fa145c6368069122a251c96b8cc9063a4adc6d188129993003405f8cc8a5af15cc2c58451256f162c28b8efb252b367457d52778cde199452e8025149d49469728025218d482e1418390a3b32b2c3348a9ea34f473c3cd5197950e2a443198a84a2df4f7c52d4c5f8f9e435462f873aa23715c45434e6f9cde00946a850e397564dd41a050c7952e2a7c3d28a9aa18344342c7909f9502116c55a4c2185ba30825d4c69517513eae07d85cb22893c1e07285db0b1d3bc652e8abf044e2c22775c47708f62b72771cf5b153e18bc5554ec79d4a0d3c1a686950d22029a70bc3071675368e83d8faa9b3b40f41858d090f6533ae6f988b8986715e4710493d8ed624f25e8c76f09fd15760de86aa897f2adc7378b47158909d613b827505fe086217ccbd115aa0fb45994265891a118c269410980aa0de417c8305252e336404b81cf021201dc15c82c10426099421781b1037604ec07591d90aba1cdc25f8d688abb134c3fb8e32821301541828379252e336411c855d039e30cc17c807d04320424783848d08c6134c6758dd7085e06ec0c8813a99d71fdc941410986f203a4084455d80f615a410c846719d6134a244c461003a12242ae4d8d8c823282358c37900aa3b8c13b46ab8d5600943584d53804a00426a8c5730ae22a1217cc23d05f209da2aec55d09a5322e051809f05f209dc0538424988f06ec20141098212073c6d1406f86ce0c340374bb58a86153c3784b758ae62a82594c5b502220b0a4e6c8151595256e4ad858e930318dc65f49558af2438a490c3cf03b62602410c6f713211a3673786711525189e4108ab6804b0094313868d185e04e234ece171005189e012868d0d3a189c49047e78ac236723f0c15327991c663ce827b1c451a7631394690e321a74012868d2876189c3f087e717491f8638c869d2876189c8b78a6d165229641878a8f0ae22b043f08b4915751c6631394690c4e1a74012868d0e322e943f382c28e331a740128719190e1fd238cc6270d3a27343f08955246a2a2c52686fd0e321ee45ba8c47146d2dd691a802503a60fcc1828dd70856287c5b8c3ad074125564aa80250fc21a744e68c8723a620ec9919034939b00943468c8a8fc3)) (q (ReplayFast.packedGroup 6 0x38d469349e5892238ca221c3930722183c0f684430a1a0aa443649d1943e28dc5398995151126a64258ac8933310a421688b727b5256643f907092ab1744679493f901a010401e85a692771f5c78e493990f61a4c42e49378bea01546be492ba562011c11f8ad5166606ec1a7490f8d4e1a94018483b807a00fc58489ae8feb212c16b884e8c130de45cd45b38b921b0a287c8c1112a053c9e644e780361a5c72344338ae619e487643378cf21672165c88d1059025e4ef89e3141636a44f740498802006a021ce6f1025007622d8a1c803700649268031251e20ea00cc0311076004489184d52876006c00e80190092010c04b886911f20b0c3fa82cb127e1d5410486f70e26113c37d8b3d15ed025e04b8cf705861fd43d284e7059700c441d801b003a0064024875d12b1025e04b87f5058700c441d801b003a006402487cf13a10616195832702fa0ad48594097858621341e7928b0022448c26a943b0032007400d836519ea025c3aa86f7041206142ab42c38036007400c8031107601243dc89d083f7143c2c540b58e4a44f201cc04d0ab500c600d801d003202d449c84d528760044891836519ea025c01892bf059500c626a943b0022448c3a78019003a006c018899906ca33d404b83cf0072061618393e8816b1354a1d801122461d3c00c801d003600c44cc8365061200e640c893f0dea086a018c031249a083c05a801b003a006458f84d528760044891874f00624934432892b121e00e40fd8185109e2e9c3e3895506be089c9c183410586203c189831118a20cdc0d48433187e22842c5893b0c6e26a20fdc01b003a006467a8097059600c492684d528762c7c432860910961f1c00d801d003224ac48781fb19660cd482441fb89aa50ec018924d10ca2c7c00891230e9e18245f0884b0f8e007400d8019125600e41ee8adb044e0d7c6c987f50f720e0c05a8b4b118a243c91a89e50e5e44642d988111cba15d419f8483020a013468a825f03f61c522d9cb1f09aa50ec00891230e9e00c492688650036007400c9119044e1cbc42587c717c20124495890f007233d44098c5108ee10cc21d8af70b16399c9ac85b3126d27964878039101a203c38086ff237e0cfc44c80bb221a163449b862d26b21a2490a4609816a006c00e8019163e1354a1d801122461d3c018924d10ca24ac4878039109206ac7d8860912aa0d7c11382c3165a08cc497880f0dfe228419f8899127602ec886858d135319043424955803a006c00c8cf5012e0b2a304cb1f09aa50ec00891230e9e00c49268fb1016a244c00d801d0032243c01c8cf5012e473411283db0e5a26a440686ff1fea2264718836501be3bec7b4858f0c92013422f40b58036007400c84d528760044891874f00624934432892b121e00e467a809706ca45fc1078383016a182442581ab12aa08941ed82c90e5a26a412c880d1fea081471888ad0c9233424aac90911720f7c113892e8c1300c4926801b003a006410780b5125600e467a80970f8a1f1c45c83dd05971c9c4d4420f89aa50ec432917f0022448c1b2801d0036006449580391272083c02d86090596061205ac031249a1354a1d8865003a006c00c892b007206144278ba70f8e198c45c8683016924be5f087c50a6e1cc239ec80f06160c3444c8bc111721f1c396472787c60d4a161c811101a1d3c5968849270500c600e801b00320b0c49f86f509aa50ec00891230e9e0d94018821a8587007400d801921760b0c01289f90c6e1c9c161801b003a006401289f9163e4444886817d0c6e0ad4487892b0ae6162c28b88b1128a31b446488ad0e1200e41c18d47211e10d46288b490f651c9e00e801900364d72119c22706be1d3c396880f067e0cec0d386ff0e623ec411980fb01fe30fc57d8fdb1ed10b0e26a943b103233dc7a5801b003a006401289f9163e443406b86370ae61354a1d804319ea00c46688b491c621fd40ed87d1027a1e6c2fa85eb09b613f428d851f1f36183a15cc2031be6204a144c78b1025085e28c917718d9061626a8b352875004626a943b003a006c00c801106b61c9c4d440118e4e40d415c8b710021005e32a821680230ae40088b5d11f2005c92684d5287621a442586630cde02d616192348023005c926801b003a006402480970f7200443fa87bb10761d9c39e401196ba23e426a943b002e49344348727206a0c1c6e587b9003a006400d8185016a24e449b90d7009224ac021890f0072025c14483cf060a24bc4aa883b002233dc3e282731b9e22d40fc8327077231b428391f092ab470410b4289962a48d44278663058502d626a943b10d20c1c86b801d00360064495803915da3a141ea8c7b17561ee46e58ba715b602d446588c110763dd48ae822b073235cc153828885731c9c81a83070032006c00e804319ea025c71882b906f20eb4193832903f2035c137841d02751c9e5ae88f909aa50ec00b924d10d2007400d801912aa4f7215cc01b003a006415c89991c620de45ff8b5d11f21354a1d8017249a21a46e483cf002e49345ae88f9060e1354a1d886906760cf400e801b003224ac01c884d179a2e9c3dc8e87016a031c41d872710250ae65ae88f909aa50ec00b924d10d20ae44aac3cf26910ae600b924d16ba23e426a943b10d2007400d8019125600e49ee9035060e387c15c8939041e) (q (ReplayFast.packedGroup 6 0x16bc6b8496d837e25b293bc71f027139865528e61155939fe4458d8084eb39fc13a4219843201ec820526d94a2303e93b8a4c86ff4d4c1bf85f11ead0dfe40a9353024304e43b58f4706fe0094090888b060a429c93686210c4a27b46078183003606dc304535382721dac40a802506f6222c18289ed26a64da4978926d214e18943108d85181e10b40db801aa6d33d5c37385fca6a704e44f6893d060a222c1bd8f570ed617a42f68bf5214e016400d880316ee1a7c39b93530c494d8e0128121105632242da536189321ce2351c85b17961a8c9aec3fd0035093e174824ea6b728ec4ca8aa2a6b3286c52f8a33132a299a15dc30305761ed29a4c6a519dd4d0e5108a4f28be28e299dc6691b254ce65318ec3143543a65cb90e89cef39dc5574da5869a0d2c6d2801f04951b8637091a8a62b196458352fb85fa33f26afcd5f00354bce41e837707f20d3490bc1bd242d4b8e2b98a98a51f15cc54b528b8ae628e293dc07b00ee19740eb5235952615e45505215946228644ca8a4aa10f293c54b8a3913ba2882598c0a1013e1fba024d087166230e40245211861228ca8f8ca41146a4bcc51b40d581aa0262598cc7322ee43fa08ac01b0d561f7c5984045822a0112806c3d526853f467e88a9695f30bac57c4fdb8a9e3f6a207c879081d3dde4f589b301213cae1f9801a9a27076c447842e8283027c0a04b91987248521e6c2fd07e210b21a8c3f32362006a085c3551cb60d9c50b83cd1476042c908886b10d2044c5228a4706a233ec694927a82170f341b38a171cb60d540858a39172228cc77e83ef1e560fbc51d85951eee29148f88cfa97230f3451d8e5b07c60d541b38a171d2e28dc2e4810b1472487c148c0ef2289042e1e68367142e396c1aa80251dfa28cc1f1810b079a28ec0128a471cb63bf451983e306aa0d9c50b8e97146e19bc806923524ae0e8c0b28d1314824a3c984928b06060a4400d8b9b284e2e441c492e310094a3e0128a471b2628fa945d309069609141505235879a28ec0128efd14660eb41e191331489107e402841f1001488e52087a5147940361e680251dfa28cc72d83e3201a29141aa8367142e3a5c51b8a47147626ac8ef500d910a4bea689cd8f1206509a626d17910b1042e085834c879b48d41aa8e5b06ce0d6c4478a1703b631348d492672446006c2b283cd022628dc806807b00ee0c0c32f842d004a0f3c5238d13202140368d48a4525fa28e4945900d08514a2e1e783ef173a291a8d4d1a908350f3650b81db189a18b452283cd08520f8c6338a32879b285c0ed92672446006c2b28c4d079a0f3c1f78407148e344c98b43cd832a285c0ed83cd0859488e50b8c4d03b60fb4087928b085210b40ca83cd857e0f32626c1db24ce4a3c626801b07da043c214842d057e488c2fa8e1d027606441e6d21f0799488e0ed8f8f2445313652281db12d6278c2b286f30dde17ac331868b0d2e28dc7a68a39148e18dc308860f106e2e743fa850d03463132947c1db24ce4a2c00d85650de61bbc2f585470a9e3d3494c8429078628cc8d1879b061229045a48813147e1bdc3ae8a3ca46b0d9c50b81db1cb60d544319235148e219452292672516006c2b2928f257346a420d92b90ddd46a61e491a8a57315942a7932708364a6641f8407229d4a3e1aa8e5b06ce285c91a8a4703b6218c9338865148a4a2c00d856508522bdc1e18659205228cc8e686ef0bd628d433185470a9e28dc7a6879b234629048a88a3f0eba48c451e528b83b60fb457b86590ad64664377526785fa4a6291ac1db10c60fbc21682fd242b45dc6045211947621ac4348a45148e33ec1f791f1a23a1f742ae834ca39b076c2fa86f283d31c0440981e90e5d47260a583929ceb39d426951c1837e1aaa8d0c4b9257145de34b9176a2f3153c35551778d32006a8b2c54b037a006a891c37324cd444e5388e6f1d0539fe0118e7ea20b1f4c3ea801aa20747247744e09952a219c5504b05960a1e723f1c7e31c1143b642b88591ab6434e0df801aa1770db45e943f587ea440a859c6a700353d561838f5481b715cc2ed910d0b16456407180db222542663d788370db61ec49085071853a0ea258cd13b1e8a46fc3cd879d00364acc84c8b1926f2064c8d049d5911e2752750c6ff1d4100c61f983f1006140d624c8ff38b621a447edc5b7262a16c22e7cfa1151e28ac2e78a7e96d32da49d34f9b9a4222a27b4d2651456176c53f4ccf81461f8c6674e47956e2a8c3348a969b7f1f9400d4d4987ce006a680c07d0cba0bfc9cd49d98b7616d4249860291a306fc6a4409b8ece0c1413840998132026a04ec8d10395026e04e809b0035168e31392d085f71d9c1828e3105f634cc52e87cf15922014680821d0e7211cc29f856f02123c7451789d915260d8407d8dbf0b4538c63e788050a361e6a17dc88f0ece1f3c72382fb1c623d2e8a9801a9d5315ac4004e319c8e0c043b387cf0f36200428d8e311dad391e3b387cf100538d690383e7085538c68e491ce9c531f3c6bec7671b01351e0ed85f51c1934ce11f8d018ece408267bc37d0be220b267ac5f1022616dc75485b499e71d8c84a88171c521f3c76b879b1002112c9134c518c6e2a725cdc7db0fb2006a5b8c6ef0dda15b43004b5d86de34cc1a64b1f8cf22a7a57bc887160e10a256ac7d910fa) (ReplayFast.packedGroup 6 0x35548cd81689aab466c5248d5524661b9c9ac523386e226328cdc13914c6299c1988a690ae61bd468c4d55827235548cd8a68a3cb292476381689aab04e453185731aaa02cc31b91e5212a286a8f2ccbf14c233b475b8a649aab297c5338d550ba617045328ced14c1355609c8a63102a29bc31b8d5514bd466e5318a670dea29c484a8a5f0e9210cc53085f11eae40dc59e4199833229ba8adc203241640f2438ca6b1032299c37b887122b60cc41a1515b804a298c893c5731a3141262e1897313d629246a69048a1c7076c1b7842ca1c345dc5e58c8723a5437e3b88800a0032d8c5344f8387fe45dc5e5915b10b53b2e8988a1a833325cc2b9862f0b1a20dc0be858b0a2e27ac15a8c6d1192184405e815103321b0a61fc3ef06da109a61cc573168d2c4e5378a6d14360d842ca937513d626cc4328cb30d061a044cc8adb07b6438c16a884c933329b450d897313d62c4c4cc8a66962715c42e18b0111ca3e0a580c64b248126665368a1b06c216549ba833112e627ac4d9881914de3534472931b19660ee41dd86830d022bfc86f49479332474c0e981c1272e112c4a349998a8a251e310862d19a1004e1578a6d2506251c53789eb13662f7c8bf8012928f0abc53681a70d0632ca009c3cf055e29b40b487f5059e0b5c331867914c6251c1aa84af03b610a42168999057e004a4a3c2af0fea19e45318663058a206c38482af14da29bc472857102d225cc4f589b3041e22b40348947160218b431084db106a36743d98797101e1c0c8004b0191ca170c2b888370b1a3bec18e8d9d0f664d3c44c48e58c92145c9b2420f85461eb4535913b2206083a43cc5190b1520964b989eb1eee30fc472822f1ac1208e3d786db16010d0e0b48a49187245dc42d885708021f748e942af855e292440a8a6f0c6e298c09c893d0c5a05a4444876305860ddc2fb882c85871d8c444881700ae4d6482585f30ada3b2c24886e9184206cc8e942afa1c21654981881714ce42545898a5e82d30b0c5368a4902d20abc43c834307de21648cd9178855f0fbc41182af069a20ac41285b50d4e4792157c11b09a2474a0b4c2af105e0b0c53693e514ca29245388867252a29849cc837124660d341a59339023604e4123824523a6046434d912702d148ce1e7884f0cc619a453181392466491441385b0a7330ddc5b585f102263a5c09c85b71d4a152c0df86aea52b29c44338bcd079e32fc50d8377069a45a60778f0e839343640e44bc58cea436436144398cea45a2161c2af105e3ac45328a49058610e45e290cd82461754320881d105e206c25780e50b1a204499c859319b6354c05b4bc5903a20bc5ae881a88732074417881b08722d763b08bc48873175450d843914e238544d991df14c2479c08983cf07d62d745bf820f0f722f947018a62978b0be48b942c394660d9415782c3149111b6664910c858729942ea882f1d6228cc32089eb13660b0c40885732606373c531846d1436039466d85930a2e300a236c02514e20dbc70a811316ba0d3c3dc8bc5219a11b45f242c38baa190477d858d0b16145c161443986de00941f78a631d2e0d341488a60858719042c5921312e627ac4d9883707720c7463688b11026251421c9294855f29945248a6f103220545338a6d0baa0b0c51990370eaa0d949058e6924260d943aa938f12e627ac4d99393272a0394130c45708b64e3c905897313d626cc130903d20b9098615a82af064e455c130539586ca3bdc19782b520b94e4e1b287550e264b1c75682b51dc10b0e53782c314e221bc008cc39223a0db41f78c090fba0d340de8010858729bc40a8a6d14ca206453389eb13660db4442830524aa2bc45318d53058629849c991e7069a109c216811b079607729c9c88507d60fb46fe801a85872064533881514da27ac4d9925514d22bc4531836d10d23c3c8b180ef14d627841a683ed22760b0a9c8c31f10254e3e18680df0655482e40688110aad3a7643884e789ce3a747f9d17710b50f4e1878899112a22e41e9920a9b47179c7f94af580562bd22c0c35b0b01325e2e190488d43170c35040038006368a5cccb99192d42be2ca90aea153207402d4daf860e36ba6c1c815215125463a78d388cdb16fc336416782c225420adc68f1b0502660ad809882c3058404c411982320262074c0e9013103ae0b38098817302e404c4021804203aa0b5c02102d5007e00f816a823f007c08f538d944244445164fc58bba3f129c3c21104de09c43bb8058a6f719ec0808cb2a6f32a7c555866515214dde14d82eea6df21e46db8beb1cca1a9c26a50afa15e4f1c2d08c5301f62872273ce9d0802139a3f4c87710b621643f49176a6d74c8c5564ccf89f2333a881d2fd220505760ae8098a50b16d42dd85e7093d4a0e2b885c3173d1bae0ed85f50dd52fde2f38bf6a0a7204479ac5d50b193356942928286bf0cac2c78d411ea10a661af823319aa414c080880d101e0a6479a8dcb11713ce60bc81810b6537461dc8dd0876b18cc33285790b9235b441b86710c6216cc1da8e7a8317387479c818a9d8f044c76353698dea2cea912c37d10f20fbc1a5885b10b238542a78cc49c3305345804af58c22183c0b8843515e92dae1bb85f11d4a2b5c5b58e1924492dae2f88ad709363a940df8b6aa46749141f6873f1f360d249195225a44a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x98453880631d621a5e64386df2196215c34b80308dbf1f747d4406380c629841308a71004a298c2bc86d514d214de40c88711c42299a130c01310c6018c53082af14da25cc4f589b310ca21a45378a65103215b453393030b8600d451981999aaa4734316841b207a0a8c82f40358ada3faa009c06314c21b5453482af14da27ac4d9801314de206453393030dea1d1c2e187250332466c104871308ba00d4073826083330abc53686d514d214dc538801314de2064533806314c21c9448793030dea170c409830d061626445248f330332128c51986df104a1f9c8ba85f51435243e3e39477254d1b7e1578a6d12e626cc0e181db143603947e2812d08ae1b7a3f3c36d110e46b43f391d323320fb4378856715ed1f9e5da8d7a8e4b004c53782af14da018c53086d514d2206453381990dea4c0c4c888871492170c409853714e212bc1b283190bea38540ed8a330b1e46b422787e71a6d004e8bf81990daa29a4031853714c2223c9818a71105e243c1578a6d0b86213c425859d00261c944ce490f8daa29a40318a61033214dc538882f121e223c98182af14da3ccc2b6897313d626cc33186790d06298c7bb88b515b624346ed8a1b1332334447283df0c5a31b48ae8b3513aa0a8c53587b92565243e3e3884d07b6223c009453780c629840128a63240a018c530802514c615e40cc86d514d21bd44c8834390f60d0a0ccc06314c21b5453482af14da29942e4853714e2009453186651792066229bc2af14da29940b483310cde1fd482440638daa29a425182af14da25cc4f589b30b2a243c538806314ca05a44348331212214dc53387471a9a1bd46e48be31026456c2ba91f31cba3e04397453782d20cc41578a6d14ca21a44b989eb1366206485c8d4d14de4f948668efb22fe20dc6e48ef3077214dc1ed8c99142a463a29bce871669018e447806321221b54534890f14e214dc40c8a6f055e29b42f388650ada368c2da8ddb0de203bc50d81c3200d368e33186910d2a364c8e9904714d530ae0ed888f0c1114de03183310bce1b545348a670dea353429b8a6f18562cec5314b4f9ec2106a29bca670bce223c2b687a51b4629ac88281d3169d018e2f382af14da018c1aa91e5095d018e52485e70daa29a41578a6d13d626cc6648a1b00c6299c37a853714de30ac4438a6301ca17742b98cd1102618b431c830d12b63c5419745378daa29a41578a6d1492018c53387470dea243c53889eb1366219436d87a514d6368c3dc91051096213439581970a6e2f7a6d1c56d1a7b223c40040638bce332450d82af14da206453785dd01ca443453180630d122ee4247848b0236322482391d299930dbc763493b911e3e42487c93b121e1a4c2d885b510fe3f1a487c93b1a7a0094531890f17920abc53690b914ca15cc537863312e627ac4d98cc90b192f260b4833114ca0abc536897313d620bc40c8d4d14ce42e41ad85730c5e162c2c68b4908ba039c885490f855e29b4431890f1d6124ee0128a630b7a179c2f78a651276286a487cd290062243c42d493b8c5e315a36ac6d51626299457585ef127629c4012933895d72f242498fdb15d524ee36a8b1312762f24249873f043a1ee42f78169055e29b450d83611096198c4ec80ef161124ee53282af14da21a449d8a709627124c6d146d5855e29b453086d50662390453892411626218c4328a6f103215b46a68a672606170c90e8a331aaa2d1c8e68a6b0f9e4692848c2af06b629b2589d2411c8229c436a8a61055e29b484888190b862c4c372509194c20abc53685c324d6299a387c70f2121417e858858b1df6417a935d2411c8229c436a833114c21b949358b1394de15b444782af12e627ac4d98b131bb64734347862d08da298a935cd4d227a1bdc53587cf234549067208a7114c20abc5368a650b9221a43378f8708e62fcc71950e190fe25648704e4190fa39043eb921b0e3548161578a6d12e627ac4d98a67103229bc2e18e9d8c6e11b236ac169149229841578a6d0b861b54537881924823854372494787d64c22438c16914923a7443846d5949205a4935882f14c21b544a38a710ada223c372801303a6213c33186f09f07069c427494790fe3e0a372c56d111e30845cd871a8dab05a453085bd0bea4c0c52484c71466355453782af14da286c92080e524d6163431b8a63004a29c4826844f0c5a015c90283cf00261b54372862509a61b2c6b893af128d481659a884f0f72198c8c6873b0e7248143128245091a4e5a935c2af14da218c4328f8314e1490653093031492131c5198d55055e206a6aaca1b055e29b44f589b3103212bc53380e51aaa33428cdc0e50b1a355682685150069131e11f917306da33a2165c371059512f62a391c0855f0abc6aa876311163d5c4168817206e0df41b88a1b1eaa2922157c2af098e17cc2fc85ed097a2992263ca5f233617dc2f88a61098e299440a8a6f08b64532919cb89230a30ba8cdca1b14be03941578971098d36660dd811e855f0abc35a926a855f35543b18a650c5a0abc53085e9102a29bc31b8a6305862ee2415c11902360b82161c6890bd222349f786ec855f0b0c8cd85f7055e286c02c85951aaa29246a6835901f6205c41593591b3209d28cdc2c31e8e2234416881706f64d62161c62d1aaa3d1c97882c2855f0cc41574d55902e) (ReplayFast.packedGroup 6 0x20bc43288350fe112a643285cd10961fd4427882f1d96371c86c83dd034e1b1c93e85a51ade12ac2548f771562261c5578a670f5a242c57f803311c623cc81392229eef1e943d8898f28453b2e6d18ab10f6239e26d1c7ad0f4a39322a8c88f0aca1544345901109d6368a763c5950cde512a720c88f28c640446d1c07d25fa27526c3d21910d651226b0c5f51f1d35563d287b1140e208c55c4cc98d0645f219bcd55244633241ab836524fa4bb444583370ec62c4670a8b9b1002463439c853f00350cde6aa8cc924460d94976888b06ae49f484a94351c3a1cd409c90c71aa218dc5888a89155e170423e8337244a4b92588c7a508b62c445464cf59cc6326a39acfd90e6a489467a4d55999240fc55a8a45282e0d9497690951d7a2a0269bc3eb07da006a674c7dd2195332666491ff06c6488a664ca4506c628b2642c30300f9316e8bb885c979321f43eb88010a824af257bc76521ed248e43e8d86921f19a471247e58fca06d400f47e5a7d606d40b54343a36a0986a179176841f2f843e290fc83333e4c84c406399d20d2a009c2af14da25cc4f589b30026297c2ec887100c62064533875308b605a42c5858f01be146410789b313d625cc0098a5f055e29b42ec887100c62064533845b02d2162c28c882f04161ea48b68a6b0dea0ad4534939312c60662107cc6d20f64e44389416988b61d4c2ec880d0e26082410582031d82228c63685190a26164c25b80e5009d018e1578a6d14de05a44318eb110ca0984031416994de21c41578a6d0026297c2ec897313d626cc1078efb106e0ee40b491590b1622b44588451113225146ce416994de0abc40d820f02d22924536801314be17641ad8343143620dc1dc8efb1a9a21c44d985730aea4c0c531802514e2387c84d87e50a261eac535890f14ca1b247798a14921f1a242f58bb90b620444705844b27da1c1a3f2c02514e2286c43882af14da004c52f85d912e627ac4d988ad1932226453281df0d1217ac5dc85b1259e1c1a1a1c871055e29b40098a5f0bb227ac4d980e51eaa164c886858d03f2113c22c8a630e3a300c4874169841e0abc40d8a6f10e229b40098a5f0bb225cc4f589b31df605a450d84af01ca16342c9910d102215d4227845914c6336c0fc8f51124505a61988169068629842c1c5eb19910d0e1578a6d0026297c2ec8a6f041e0dbc70a883707723bec198816910e225cc4f589b30ae232846529159063a11444568c6d227a2264464891f0e021c145348a6b21c229c494184e5211e298c6fc83432612474a107caf706620abc31693e514de18dc531858301ca286c3f28a610b0a037c0128a710c9221c4536801314be17644b989eb1366083c45688b1118a25145e48d9d11312f2623a901521ea040a107c02514e20a8c3d68a6b041e4f6448187d522063aac3ce8c5b05c621141a94af7855e18b49f28a6f0c6e298c2c180e514361f94530802514e219244388a6d12e627ac4d98a491a9a0d6c9418e1f21362b6c6e88afe8fcb004c9fb8689226217ac3128bb9190a16c40da839d0a8a474c64493eb0fca316a4ccd0d90395160e537863714c60abc40d8a6d0026297c2ec88350b0615dc186858f065a0ca422781f906ca248e38e890f946623fe3b08d528b0729bc41a890f27ca0abc40d887114da004c52f85d912e627ac4d9858314d6242c47f832910220c2c2c78451113123fe1578a6d06ca12bc5198773111e0c140ed8e151bfa46b48e9458394de18dc531862d120620d432493e510e2004c52f897313d626cc47f84510b06243c4918999115a2264185881303ca0cb24ccc2a30566440c197910527da0d543ce884523a20d32491c871055e29b44b989eb1366286c257931b22ae085a487c2af121e29b247fc2af14da004c52f85d91892163c50d8811260644c4194835b14910986157826114d921c607382af14da21c4533881914de0eec8bf8eb111fe243e5248d4d267d23fe53782af14da218c4328b9114e121c61578a6d0026297c2ec845b11fe21c40b448ff81ce0d6c18391610b2521c6157801314be116c0738a6d0bb229242c785930ae64c0c0c08a63238a3b2a412c35b060e387a3f3c7c516c91c9643e87d110b2215c3cd854700611b7e1b78d128dab1f3c34bd0210d3a262229bc767060a3604402888f1e510d0e1f583ed23a5098643290e114e106665198d331491004e00981990eca29a20ccc01303321df4519419980261d140cc82af14da0d943b88a670dea094c81b87130a2e1c7c6a98a6304c20cc40b4834314e23e4c052897313d626cc29b818510220c2c186845711321cf4491867f1b26213c2728e668a6f0abc0098771105e206a130c013055e29b41b287451492353458782271612069c12989b30ee2299c81b86f523de4a9c6b080a504b214e438a4199855e29b4130869714d2066453288690a6e29c234bc76500250666130881900261d14157871f1aa6298c3be8a33206e066453085e7055e29b41b285731032299c37a882f12e626cc409915b0e264e3c6a684571992226450d88ff01ca334419786392139066613082af14da004c3be8a330ada1c7c6a98a630ae62064533886312e627ac4d985c3033114de15780130e3e354c53185730a6d09864318013055e29b45378eb110ca1d94031ca710d2e29a2009c2af14da1b54534801310c6)) (q (ReplayFast.packedGroup 6 0x9d2121c82f25da219402d9222808b50d402281af8fb22792022d4351aea49e42608765105e011424687390f721f5c97281af200e412c1238056835f20bc24687650e721f5c97287b9115235d493c92ed035e47fc237824327f111be4328c94848712343b28d7524f215b42fa84cf089e4d94316932a835f20bc24687650e721f5c9728d7524f21ee4260812300ae26c49fc86fb089e4132022d4350eca06bc0228b9b0486006a022c4c1008a015c8ff8d7524f220bc2378d3d25da174429686fb089e2e4a296cd75105e130419b92230eca14b43d289c114d514b69fc92790ba220bc60b852c9a7b412c15785cb87fe4fe2237c765193a0fdc0b3426990ca26120d7d435035e01161b780451a6e0d32123c88906ee3cfa0d7d43523fe06bc6ba927904d24fe20d7c4c100ae47fc417856d035e091c9768bfb0be6222400d905103664a7423742478cc615b423980451aea49e441787650ba2172c400886310f64b94427859d079e15e41a990c7048e1a3c00d41af8ada130402b882f0eca06bc9768d3d0b97011441787b90fae1cdc9728461a3060d4a0d7c56d0be6222473a40459aea49e441784c10eca01142398491091a06bc8ff80570d96118497685cb17f617cc2b6888922ca39d697590508b9703bc93c882f27f215742e58fb3218e19942bc859e88c303bc2e89124835f043c1708844808b35d493c882f09821d9464e8e75021e06bc0dd81bd008a015c39c873f0f721f5c1a392e508c2401e9fc8ec710ce212a230c765209615b437d888f08c210a45b8880b057e481c7e44e75973638ca6bac765092632746ba811b200d35d641784c10eca124c78f805723fe16ec2db86630b7a179c2f693f925da21ac32086bf0aa6039473a4b8588262012260c36d047e47b43b28d75170a06ec00d8b9b05be08ec26091089f73128c432884d10960f3c3318fd1259643147dc888f03a628f4304836d047e016494b50c582ca0b3497e86249f73219440e805b14cd367e3d287af139e281c4c78d9f14d5171e41790c71b224fe42f591ff0c6e15cc2c5845b0b8d3d3e7b192489d2321f4a0e4d9d8d3e1a6c00d4cf5905e1ad41ff92ed1b0e3c92625c8031bfa1fba1ffc3ff0ec620bc6ce833724460ecc1848cd7177a062c8ff43ff905e367419b86b519ea20bc19b92231896222c67b9279105e009486383ff1c232f244a587d7243536764178d9d171e4b926cec77b105e009443a90c70c660c146fe922d00360fcc2b98eb71bae47fa67acbbd23fd10064178d87106d0ffe9fc863307fe50d484a8cbf23fd0ffe4e089a5155d09363b1887507fe1f5c6178b89100210042a0824c98974fe474892e488db312c8ff837d08d9312e60093f918964b2475b4c4ba7f220bc947802502de219c9724c0198021d8c708909c9803324409c928f1802268c4094c01905e04e48638637251e062c8ff8371131a50f462548b3972249f22e3c5db251e312a236c82f03161d8c2d685bd0bee4fe4445846d10ce4b943eb923288db4b244ff8987138e20bc0b7846d218d16b63b1888b1059062e40e85ad0b8e20bc97283770272431c5579095286a062c2199278831722cc089818b18de404c43a9398916716f42fb85f10bf204e467a45c790ea04e49478aaf15624bcc90482ae8b5b20bc9768139251e2abc55889a3169105be012850906fe3bf4157410395621eb44ff89870c66171c8a285790b66066c7dc8611119222cc7a7816f076a040a296c9ff15621eac4c387ad105e361c9fc8d6d18da14b425485ad25ca154c43e8c00982f19bc731802525c914b655887ab0f5a27fc4c3882f1ada01a4636892d0b5a15642968531251249422d6c9ff138e2ac441786bf0d8e18cc0e290c7004a4b9477c89b08a1716b4417909d1c224bb42b5888f1b02200c181807d15621eb43d589ff130e05b4458894524f215b4a1a85cd105e0cdc636856b032e223c4e385710a16367457e8a6712460f9c90392e5203a2194877830721363b2a57ec3b306124d3c57e83288a17142c60b8a66a13b223c5cd91531295142e93c882f12464b9443285c50ae22ac43d587ad13fe261c4e380e5160216340348c6d106a18dc9418927188631246648ecb0a16203c77c879721230b3c4264e118b5a223c7a391ff1c2250d49789081131a15b460b880b055e105c6f04e11a4f220bc25186e7182e0abc2848981218d305e7cb92228b5b223c4178fdb1c22126c24c894b03a6412408881bb0b5a47fc37886ed0ad6305c976882d06aa4d8c072865f265a307c58d82ae982f223c708849b1296124ca1a90491056044460b5049905e2ea440d502787e648ea708c82f1fb6384497685bb1f8616c4a1a85eb182e046c64e900797364d8408c4fdb911e1a4434a894a982f47fc7ed8c17111e06f4348894a982f223c60b882f24fa252c0d788d1200e3094182842b13460eb4621494b9736252c00d4fdb8b5e3f6a803c0ef06c220bc0dd923b25ca34244a98e8514cd20ae24c849b10553f6e8ff882f24fa252482b8d0995621eb44ff8987138e20bc863928f0c6e036c188c3111a113e061b98f809f3716dc2d881111f353f1e291856e821b126424d810c9f532e6c4024f8182262e1274dc5cd10ca3b1c9fc884f0fea3bcc74d90c51ada3b2a7bbc305100912a62e688651d8e4fe49e18d6d1d363ddc77984a89eef) (ReplayFast.packedGroup 6 0x49f4972886507ce006c294847917360f3c42783b7038a2cd43e18da30f4a198c1c484c127f24b2c323849b106e16ec0be80ef20a60cf2260c5650aa2151472044798ece20bc19b809302f6248c97283e71736006c43283cf109e0edc022927d0e3e281c1648242876f20bc022927d1ad619fc6e49279218e4fe424d855085932194123c307213505ee1e78767244620bc19b8093008a49f438f930b061e05ec4e78a07048e2eac11182c925ca21948fd42c995621ec41e781c5105e00941f990c7003614a473c83b72391091e55887b1131e4c2c1e7882f24fa07140cb8403004a431c0a6808d061e0e4c1cc8bab067a20d41db81e701fa06a4309861108823df20bdc82f24fa4c2c18783cf038a05ec972802507e6431c00d8529048e053419e8393073206a441a878f0c25091e3d289ff130e271c3d6830f1d462eac111821f1b4621b41db839282f70c3c1e7884110ca100c0cb8ffb174e426c1db8da2812720bc3b38337008a49f438f81c5058a024c1e783e507e24b944328ba726160c3c70f8ecb00ba0edc7fd824281ab21945d3884f038a19d4765805d1f7a313c1214093858a1d94a1a882f0ece488c3a2881d008a49f40e2809325ca219406a92790592198c23c90c7048e4fe433a817b0953370c7654247813e028c9d8856b048e0e7464484ff0b6a1b743104479859220bc04992e510ca0b143b3881d008a071433e86690cfe3b2c9fc863d048e20dc1db8870859320bc3b3874501264b9443282c50eca50d4911881d008a49f40e2884f1c4a0f74009824727f2177c6b6817b1d95091e17e888f276215ac0ac920703b60e048ed409385fa1f6c3b29435105e1d9c19b8745008a49f4012887d2476248ca1790c70cc6154c04989390db249e421585cd0af20eb46a68813127e3b8482281e516ae0ca47f28fa30b3a16845588a67017611e408083d2812720bc9fc8d870bbe024a121c9cf23f505ee2ef8865010602243398b4310964cc43e087b1156103564178767066e21941628765286a488c022927d038a12a46b593b10ad602e47658681111e219417e8e2510963aec3e091ff14d6076c0ac40b990ca370a022c82f008a090c05c927901aa4b948498337048e4bb42e68865095205ec0cb8683109e33240d385790b4a431c23985511d5e006a123c371128e091a0bdc2c9105e011412180b92126488c93c80d525ca0cc40e2886502f61304296d17f1d95130640e84790d022e9c7b2805b07be2314484417b8eb221942e681c5009a038476584790a6212d2070c3bb01c220dc0bd8c1c859320bc02282430172424c19b922324f2035497282c5048e4bb443282c909521fd43318679218e13048ff8e15003642742a885650a8a0e2472044c18b9a15c458042478172090c02284a30ec60dc44458801105a1ce429f801b048e38542fe42c9811e021c04092790662071441788650eb212a444787f50cc619e48638f19005a0acc1048c6d15623be459a83cf1cda0b241698a6704be01348ff901d03b6187a0e2c7af0f562ac20bbc509218d0356121911c8173090c417852d01724b94430833119ce32a205cc82f02ee046c06a81c5093214b40bb811b06a608fc9118d71069a02e41b8882f00b6059c9864177817214b40e2849b08e601144178cb500360d4c1a582c501de20ac08983550e8a1d8c3b391ff25da488c2f2804d10ca480425a812b1ee2144c2988176817314b40e2849b08e6011441780b9196a006c1a9834b058a03bc415811306aa1d143b1876723fe4bb491185e5009a219490084b5174e213c09585131db605de0bb8eca817320bc08d80b901ab219c43293f917524bb205cc52d02360d341b881c5093214b408d8353047e488c6b880b909360114417884f0cc618c44a98161218e035433480d709824fe2318c82f25da14b408d8353047e488c022821d108238548ff8d15206e4124994452da48a0712260c11b0b6a16f40cb8595066220bc35a8fcb175247fc9769201020e23148868ba7109e24cc342446d87fe0aba13ac6910d2a006a0e2c243193e0114417827501de046c089811923fe4d8484987431d5e1d143b19223066e08741a3834900364bb402685290bca097c094812b05e2070c0bb842d084a218c447887d075a4fe49728837038a146435d84618fea3b2a13ac243105e16ec2db827527f211841e78d3707de150434d92e5218e2dfc97687631959118612185bb0b6e09d49fc85bd0cc620bc7578d9d218e11b400d86a725ca219c0cb8045105e496470a925f069a488c8ff821d06e24bb468a884b041235b475d8ab10fea1182236c2430b7616dc13a93f9105e3abc6ce90c70c6616f433180450a521a94972886724b20d341a99223066e0dc41b7821d25da47fc0268d15041235b455887f5254611863188da284eb1a5434886d32762006a121cb9b048649e408d846d27f21a542dd882f0fae4b9413a92ed1736090c93c811b0f721cdc230446d905e1f5c972827525da21945cd824324f2046c3dc8d91218e2dec39b8b5f109909d65cd824324f2046c5d493f907fe0abc1fb83710699090e02284a30486091c41787d725ca1ee480342478ec620bc23686e71e8e1e9419b932e848720bc3eb92e50b2a2e6c3dc804509464bb44328fb90f4a26c4426898510964fe41e790c70cc6431453582430ece08fc891836d00b2))) (q (q (ReplayFast.packedGroup 6 0x714425884f0fea405c30781a30a6a1104765450b8cc6223c40e8093008a20bc0128d530d1e1a2c972801b05fa140e5f9880289ab076c447881d012601144178ddb098200949728d5309aa01ec1818c4b100605643dc82ed2616438c576927c89ab1304012882f25ca50d42ec80451e9e2f5497e86ef0dda15ac2f5807d24f24a7c97a816d0ae24a0c6648d54898350d42ec882f008a324486391110ae6443418e881281270114648882f10c6024c97688651b0e4b9401290c716760c1c4594093906201144178139218e15cc0499095031650d422d83ff27f2174c84143ff88b642541be857318de387485280d70b21024e04991fe82ef48b49a4907d09a9024e41780450272431c2b9883101263adc9fc4093980220bc41983a124fa0dc44c694350dce26549114045905e011493e809325da1d8c0bb87d725ca0ffc419886727f23d1c1d091fe87ff0ffc417804524fa05dc3eb92e50f72024c9768aed08c3142415743ff905e011493e81770fae4b945cd81970f720714863884b109a19f41ed852c82ef20bc04992ed111620bc23092e501264bb43b188010aa60ffc15784c127f2219c0bb816f218e3afc417809325da17c4827927882ef20bc97291ff27f220bc04992ed0a0650d42f0809502ed140e9fc882f008a49f404992ed25f249e47638d06898320bc04992ed07fe0abc3b188010ada1424a1a90c7098247fc2ed9138898320bc04992ed09531d8c7a343ff905e024c976876307fe4fe42548f4723fd12a6417804524fa11e61ac8bbc87ff20bc04983ff25d91186417809325da1d8c43a880108c24fe423688750d4615048764461905e024c97683b78ec621d440182dd01a90ed643d82c99ab603568bb885681731d4c25b409381264fe441780d50fae4b943dc80b9008a49f44328197038a212c59a867307b605ee6e78eca812720bc06a87d725ca02e4049804524fa074c44788650f72065c0e2882f15da212c59a930b0cc60f6c0ad86ef0de2202c31685bd060620dc97e90c7221a19f40be8eca82b7074c44787f90ad638d206ac0b9032e024c417804524fa1c7c06a93f9111e36044008803066e142c2b583030f4a01f44e78a0702064b9443282c923f60f3c1ea930b240e2c82081c699204d035605c8093105e21ac0bd80d525ca009443e9027218e200433186331d1d0356320882f0206431c43586b50172056c41b80d5075a0e261f38de682b702e40508093105e011493e833706c20c148ff880502123ca42b785231dd1040e0bd882f008a49f4334863310d635b4779839c8173024c022909d020602e40ad9278817302e400d809317e902e65cd8093213a4fe40bd882f02064b9405c90c705fa20142a9809482f717242ef92791e3a50d2081c87d1792252a05cc093213a011401280b92616040c93c882f004a4b940bd8b9b0e72126c121c9ed00350356417804524fa4c2c18783d51b0e4fe438f80d482f720bc022927d26160c3c1ea8d8727f21c7c19b80d5a1360352081c82f25ca361c9fc8bed24f902e60128093213a2e6c417804524fa02e41f2801b0a522fd493c8103286a158c5c28af681730094049909d173601140ad927901720e94903841f0ad23ca4291862882b720bc93e835b25ca361c9fc81c51d8e17242378b831b9235b43fa883b094a3b2c45585391562392c3d88c98820720bc9728ec71b0e4fe474d8647073902e65cd936101d62fd41704093905e011493e81c50ece0cdc0498103004a4b9443282c907120ed405c8a070712198c417804524fa1d9c19b8103004a4b94164886502f61c7c0cb824307aa49bc98540b98712198c417804524fa1d9c19b8103004a4b94164886502f620740e287a5076e065c05c8ecb0ce61a043e093f924f2280444781d302b6187c2148111070102e6417802501724b921dbc389105e011493e8767066e024c081802525ca0b2443281c5076b2e6c00d8529076e12a21c4c82f008a49f43b383370206009497282c910ca0714425884f07ba0e243d687a50f82370c7264389905e011493e8103004a4b944328767066e024c42783dd10960b2438f89cf140e0e2400d852918790e26081882f004a4b94022927d10ca1d9c712930b02f620740b28baf2841040e0bd882f0eca50d4049881d008a49f4863838900360ed423092e50fae21f491d892318b61a9c98593f91b0e49e498384a5020511861da80930712006c0cb882f218e1d94a1a81c510ca1fd442584411d9614c429c87c11a562ac2220c05d0c7a20dc0b986130c22110429a878709ca273c76643b581260e2400d8197105e431c0bd8767066e011493e81c50cc648ec97288650cfa0b242544389905e431c0bd838927f20ed4331866924764b921dac38927f220bc6c38765286a177c86386331f3214a40bd804524fa35b41ce92e52476248c352930b24f2040e4aa8103076a1e944c7439d838a372423043898fb214a441790c702f61d94a1a8093008a49f40e2888f18b64b9443283890fea213c1ee8ecb0c7a20dc0b986130c22136c2bc908924f10e262b280a1105e431c022927d0cc619e493c839d2112140c28f86e90b7a17ac8ff93571a1105ee4178093008a0f3c0bd892307ce4b945cd801b10ca213c33184790f4a0e247238fd1111e15941ce9089100e140c208851f0ddd0e263b3882f066e024c0bd8923008a) (ReplayFast.packedGroup 6 0xdc9fc9435109e37241e781a724fa35bc1b78e9724f1038e0228c910a7205e47b18093105e00dc9fc94350bbe500440e8bd504c21e9419980e325ca071c4258d6d109e1ee46aa839d079e367c86c843924fa1b1c71685531aa6107c400880507460c0c17e8423138a0a820e3c0930a7205e47b1882f006e4fe4a1a85df04c2038c97286db0f4a0ccc50380451922500440e8bd50cd219d48638d551aa6191c0e38fbd106e1b240be855303c21ee4402830524460cdc60d41e1a8021cac42684ab17662f7a071c093006e05e4a1a85391ec64fe42ef882f04c21e9419987b1038a009443e90c701c6198c335824126163ef40f08e790fba21741e783ef24fa0d841168baa81c7024c01b93f9004a05e4a1a85df1c5a20dc43e86bf0aa6038c120946a86674fe429c8045192220bc3f3847b0aaa4b9439580250a7638b435f4261808a324429c81791ec6024c417803727f250d42ef940117aa2ac43d6819925ca00948638633106e0ccc130808d0cce41fa199cab1012614e40bc8f63105e00dc9fc943503324b9401290c70c6620dc1d6887d2396464c911927d060a30fa130cab1012614e40bc8f63105e00dc9fc94350bbe06649728025218e18cc41b87ad008a3244a008bd504c22de43614261905e024c01b93f902f250d429c8f6303324b940e28025218e21f4331866b04823b2c7de930a83332ac43d689ff0a7201146488bd5038a1f9c9748c8f13e2364c8ae8d9105a611dc81d89e91f7a33820bcc03727f2024c29c8045192220bc251819925ca09840bc87471562271c4ff8b9717c6364c8ae86690cea0ccc8ff8e1b08020b4c1678bad0b2e1e5a200c1c51d9622d4323908a866700dc9fc882f03324b9429c81790e8e2ac40498d930cea2f8c022806b0e8a098493c81c5062e1b3c4d1927d1b9e426c6d143178bde01548338cd3039e3a94727801a82f3066441792e5094600dc9fc80930a7201146488bd5038a50045f18179156227fc3d68d93191e45744f8867505a640ec4508fbd123a0ccc5ef4179806e4fe4417819925ca024c29c8be309462f540e287a50f62281c200831721b2208c3238179106d100601b85d527f10c5e36d8be3062e19d441188b50c8e24a485643179ada0c5a130c199105e4b94251803727f2024c29c804519222f540e285c91d8e09846b68fc10fea26c42528ecb25d243643d883179fae1b1a130c037105e06649728ec7012614e43a382d0833300dc9fc8093008a32445ea81c5105e0094863819924f2031633286330189066643e81992692078643e85390062216a0ccc03727f220bc01290c70c6621f404985390cc6038c2a985410062066493c80e105fa10041d686c50855066633185c90d7d038e331803727f220bc01290c70c66024c0228c9117aa0714a1780e124f2031641b82b50189038635290b2818b17242bc85a11e7216cc7cc88130c22066c0628c6d071a49ca01bc03701c215b41308045111e03842b68093105e00dc331881d03c24b92070c03709aa47fca1a85e501c6038418280370cc6024ca1a84d523fe179441780e325ca213c1e7884b0f72038444793170db214b2071c6630a7220bc0128693218e344493c4037905e00dc01290c709aa45c48ff4037911e20740498539008a324441792e50332488c0359401041e0384a1a856d006e0c0c808880b0f72354c425884d0e5a2cb48638317044a038c02e863d1f762f7a01bc19901c250d42b6804500d6024c4178c9125ca14e4107922309aa47fc447881d0bba00dc071831703c3212c22081e0862f20740d5867f109a078686387b91aa62002071c045192214e4a008bd5038a3b2c6aa91cb156100de417816d00fa038c5808571221a49e486385e7006d0386022806b012620bc19b8c9125ca14e41079401244613548ff888f0d6a20745ea81c509461794026878101c20bc418182fd13ea097c0f08227044a142c40087b9109621345c0872b03563b2c02e8eeb117e2f7c18b88808a170acc2a9856b0aca3b7403e801b0e2205b40cb8e4c81c313548ff85e501260114648882f25ca14e4107888f038a200c62587b9058a212c42681ab01c23b2a0ccc88f0a720c1428581d30a622edc7b183cf060a20bc972888f103a024c29c804519222f54a00884d109e45743dc92e9140e360498b8d530aca431c00d867f07ca51ac0cc45318a1607640e98305105e4b9426a888f0d6a024c29c804519222f540e285310ad615b42b2807d286a016400d82a31e9e0b14a00820f0a8a281c5588551075a0eec2138d5506da209493e455181260114648882f25ca14e41079401103a2f542c08d53218e42642a88d768b030c1457c827304ee07e41b6896324f9154641792e5012614e45ea909907ba0f6493e930b06da12822a2c7a51b261eec8ae89f113fe2e040d5903b117e18f46e64539808a4cca298c305105e4b9426a91ff111e20740498045038a4c5c40587b91aa61df442590c7286a19f4134867f0bca213493c85c70dd218b441b83ad084e0db493e83db07763b2a285c305111e20bc285852d885610b41b6927d09aa47fc1d683071885142e1e78305105e4b9426a91ff111e2074049804519222f544268ba70f724ba46c093170f4a354c2b28a071572431c69b858124f9135626a8663012620bc28590c7098215b42fa834325ca11062b986370126)) (q (ReplayFast.packedGroup 6 0x99a076c02515962b245569301219e29c4635822881a30094068933d1f590346068815d03260d546208da701da21548348d3681a305740c98355188203b469b80250b964ac41aa815d03263104076818f01a103b60768021108a0d320c7c0250b96034c2a08f7681a71dd46a940d182ba02841f180d1004a172c95881930c56034c28f853d1ad201f20aec0250b960d5440c8817159223fc99e8367145e3854182826702ba20142918661032a063c0c484251a6e14f42a0862a82bb206401288171592172c182835511fe4cf41b38a2f1c2a099c8538aad220a05742058c2d069e08a469b88550a92382a0aec0250b96205c47f835515920d9c5178819267a385413385c70e3a0844662854f0a9215343158ae502ba4fac131834c84cf0c1497e888f20ca36046fe8cc484c700942e583550426098c133807d0276105484245cb8316291c1b28ac88b8f14942278025159619841828195031e109469b92d102260c5c34d8d59185116ce3ae8d52845300945658509159221ac8bf802515961424564886b26461754562899b13b6181495b8efb106e1eb42d185a1045239bc1aa933d06ce44d451745a3863a414a114c0250a122b245658ac526461eb44cd8605256e1eac636891b123e22ec2ea80371df61ad44ed85a1101a39bc2ba8ec103be08a436b83e502be03ac1d1827b05c60a3403e846509de1134239848b09322a0c55f874d235e1cbc523822b185a2972114c1df0712009456283830c0a367400d85290b460f3c1f18a5d067608a4143822b0f9a31f22d1c3a5074603ac150902b15cd16862c588130a2e3fc22ced13b1e8a006c1f385979bc207fa2a8c3651df61d5410487b12416154438545818ece354a2b3cde10381157646f820c8aab08fc138455190220c2c82e858a8a8b227c45688cf113210d48474531a6124fec1a6452d98ce29c2160c2c1032201f2285c7d50f3a0a3c959446d8ace119c26c418b8a1611b40c589cd155a04e45ba909500da28ba285c18b25f2062c84a846d155a28bc40a8acb1cde01b20c5c18b08da205440b85a31595062e40b846d102a4dac5568a830ba6142c313818b10c633dc3b181390a59062e236881526d6189c5658aad1506174c0c5852d96ea162a0c5c509031511b629688170ec611b47a389108a5b2afc2368a47102e2adc3138d348a17205c48844d582222ea2266c1d31c6911b63bc85f31e8e0b2c23644c18ed217cc2b69095102e132402b86e5091a1364611932a88db28bc52e8a47102e277455b42bf9e8e0df40ed842d08524aac15f807d032a064437990a5099a3872235d1a70e7111865fd801a81f303e407a8adc888721648c288568883151c3d142d58bd23d6c2f884410a120abc22182d5144628ec5aa881706c60ecc66b92c888873d6c2208509055e20bc9b593df1dfa219c5118a3b13ba205c96444419eb6205c9a942d58bd23d6c08e893d105e4dac43382d51eb510e63e7879c88471f543ce440f87720acc82244018d22006a1ffc633120d0fee2b98e82876f2f742f784931c7a1d7c08885b10a9e498a1cec85710b20fec0704361a2ee066216acefd08c1010e40b8042859318f4456404380861f5c164803701650b263e88042808b0bb49c5404390ee0b2415782d5004a21041db8045102a33b4059885910ae39bc1d983cf0cc6010c37a89cb1316280c54c92ad0885010e4208042808b21dc1648d4d008a0c2415742d585aa1fa440e8c0123ed0b561f883f305a90cde3ee801a808b21dc022433388b628d216ac01b10ee45dc67742d1977a289a130ca291f2e290206dc63701b5078640b8036838f039451041c590ce37244554199a6ba216a0bdd0390fdd05e61d28147202d038e34a8caa81271cbc16a872a808b11ac8bb883c806f20bc01b92ed008a04e486386370126038c972817927f205ec0c5cc67055d05ee445846b22ee09020bcc82f006e4bb407192e5008a04e486385731116324435a8cf5055e103c23583e904821f740bb81150aba06e4798899124f9038e417803725da011409c90c70ae618dc07180930a7221040bc93f902f61de4a1a85d3194e0b420bdc82f006e4bb40228139218e038c445809310961ee44008553012a16f42eb882d06fa47fa0bcc82f006e4bb40bd817902fb4bc4373417b905e00dc9768c01008a04e48638637212a0ffca1a4179a44620bc01b92ed1802011444591ff00ae2654a1a87790ada2fec2f990811002393c3f740e3905e00dc97680450cc6038c9728139218e19a431b93f918024204a1a86e707fe488c4ca91fe81c720bc01b92ed0cc6222c12082af01c647fc01290c70c6e15cc0bc93f918024204a1a85db194d05e6417803725da198c445824108d9038e4178025218e00dc9768045212a062ca1a863707fe172a01bc0930a7201146488bd5038a20bc01b93f901c6198c0bd87b902f2009443e90c710ba0314018934924f105e6071817b0a76024c29c8179105e00dc9fc94350bbe01140e292e5172e1b6c33a8ecb0c8e20dc0be8d2282f7038c0228c910a7205e47b18093105e00dc9fc9435038a1cac23d81c725ca066436d867502f5038e049817901c6071e01284c081c714e40bc8f63105e50d40228c9125ca1f9c049853902f23d8c417803727f250d42ef8d6d25ca06640228c9128022f546aa80e323fe024c29c8179105e) (ReplayFast.packedGroup 6 0x84c1d98309106e1ec45b380370a32394c31e89830fa222b44c189c3223a29441ad89631dc20ae2114c2b3247e08a2220c44110ad00762cb801d076614442d0818b15424444431877b06f620b22d0c597102e20bc0218ee318ce00dc43187d110b20f3c38c4511803a205c2cb8511006e4dbc00e88170b2e144441780431dc6319c01b886317d61f44220c859079e06fc71186ab04f61102288c5bd15422dd42888637155a3adc2c58a2f0bf2189a2cbc817003a00941bf818a8a5b34844b645118bd217dc31b8c9289533c8c5188359142d09860458152803b00741308b8f1e790986445826102721d8c384801d0952219c288837f147514461d98309138208247c68355144620b484a85bd14ee20c478d44a9876620bc1c187f108f31f3c34b879c803b2234130813904260c2425484790ec63d1c41685bd0be617a42888967134e007450e8a1f0ae232948ac858f1026192c06f906e8a2312a4446830907661d8c41685e90be616f440b80e51f1a1b9c7a68ec5146911e6130813909521d8c446881707660c247a3882d144a17cc23c818d1f1a016452981f91eda28f2254c3b306120d541bd837d0652175c0728f2c84c3210441782611dc614b463388671386260c2b985410b41098628883b30612171c254826106aa0dec2eb88170b2d175e1d983090652270475a42618a22171c254888d07660c241c188170b2e15cc4c687630dce204c37b82610f9e3b5c36a87a31d52473a2e3c4a907660c2451084791f1a293c49e8a388a2314442e38f788a5b20bc771852c8b8f14441d9911110ce16861d98309102e2a8c2cbd11110c6165c5298371131a29e43738a3d1c3a3e3451285f70e6a409454480d70b8244322cbc3a1144a0df484a8c6f1c3a28f485283571b551446288898b13962a6497185418f4a1ebc3d8821307660c24741903d0df21c3443693cd1e8246ca288c84107660c2437a88131aa215cc288928b1eae0b542f4852d9c12319a288c2090e961e441964485990e44146db80d4886f21ac5b3426786ca0d6c1b389e313ce277c18283ef21c5084e1d983090426319c1338a0b10ca21ac50992b713f615cc4098437060227fc2b98813133e020c040807f00c2257c02e805f0ee21d744f78a110bb23a845a487011df61ecc44c8942886f1c2c40f8ee08603020c040807f00c2017402f8c87213a28443928b491cf1099e109830113ee15cc13389fb00da277c84a89ef1aae3ffa133c30113ee15cc041808100fe018402e805f0612099c50888130dea3ffa133c3b306121d8c7a389df1f1a099a180c21318ce181409c92b710ce0c044fd42138c8218dc4fd89f70426282c09c83018602035c07289df1ffe17dc63789e313820d541ab89e7214a50fc16543018272020c040807f00c2017402f83b306120ca4196830113be205c726820913c61dac7a3430182720d8c133c47913c624f44f342138c6e27dc32089fb07660c2462189df042615c42c289f3065244c4131c35b13cd084e10989e306120ecc31b8c4313be20744fb864113f6204c13180df06520cb41ad81f90e1a279c4ff913111fe27cc38e85c31da9098e1848813010201fc02e8263119a23ac0a989a1230d098e184881313c6267c4af805f076623741148d4506b6279c13388990e0240f413142678df21bfc131c9ff16ba280a114c70d2009084e31b92b710ca2074040807f00ba0ecc184836500b60ca47118b8d01be16140a98813119e23b44d04201804a26fa0ffc4371e1107be17e888f03b6353c216418f80f601dc32f415d8946342c70e8d0481db175477d858b24264172069c93d0271034640b815d25fa03b406980d10602063c4318dfd10160db469b86e30859063e069815d004a20640c78aca82bb206401280d10c5a2ab49808025159614b40128acb106e0eb40f740ed804a206456580ed155a4c04068862d106e0eb40ae81ef84523d1489d924d07ee165a0aed301268903b601292fd01a6206456580d10c5a03b4538864d076607bc43183031bfa34dc0ae41ef804a20648518aca82bb2b2c41b88630606438c9c040eda5fa034c068888f06060f8c1df901a81a71d7406940d1804a057406980d11f4d034e0128d5301a6062a068c02502ba205c564882f01a218b430292b701da218c98092fd060637f440588030ada1b3436e87b9150617640f78a4704261c742278be7194a16c454941ef957e29744cd89db04663bc47bf8a9281db00940c78aad14ba0c1c417815d157e1c24316899b13b6181495b85d5219e3bec538917f01da3d1489d801b032e0f9c0ff86630c32367435f86c31c1e1e845498e6f25a21444091827b0cda314c7fb8d410a6639ec56f8485040207ba076c82f103a03b20c7c62d004a4bf4327888f0606200c4058dfd0dc614b40ad815900350576012815d14ba009440b8ac9103228bc183862d0b66098c97e888f031e0c0c4058a47176e1b74109871d185240d46494263804a205c564881915960c1c55680ed219e310c53883ad0b3905760128a5d060e18b40ae818b148e2b2440c85b3031e4c049a280ed0f9e26f458c418f804a2b2c068862d1336276c30292b725fa223c15183031006202c84e87cf02b615b45628a711506176477d8b411dce16843d58c0282bb206440b876106f218b401282fb060a03b497e888f03b6084c216871d10a6)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec1968393230e0a94736432d8c7618f400e89d302fe084c184860b029e0cb452187730ece2acc55d820b15dd0cb64e9802d04123d44559875d1d422aea154c88f0aca0aa4196861f003a28ac4e9852901420ecc18488310a562a74353814b0a821ebc55987731f1a290a353c17f005a084c1d983090726461c42383d907ae078c67586108a8305fc159801d13a600b410985408c3f00744e98529014205fc0168213076620dc28c82b30a562a7431e85419cda187c5608f11220a0824403830514850cb600e832d0a5716cc6a98df9006d0aa62b280a1111e05fc0fc801d07660e0c1548865106e18b46fe880106061f4c2a785490a9a00dc4ea871d00fa11942338e07065a188c63293eb0b750cb643283b3105e0c24621938c85531594447801d07660c245158f8d1f22290a130c565127505fe335801d076620bc1848d45065a0d5406b817f10c64c041308ac90a820aa4515835906c6296452183050ee61a9a154c5410cd6007418483b31a8a0cb406b817f04c22b244e9882f2602218c01583550426076c1548a430e320d5c52c8eb924ce043c54780190a5215c440987350b661dc43ae8a9d18a229fc55d86130cf2183c2e086ff0e02143429584e48e6b2a3c2b888130aca274c6fe83030df629fc2e091590d46381c97e8a9d0a2220043e98ac08d47159435146fb8aca376c351c54f10010aa6417866b003a05fc98081db0a820c241d98d45065a035c1308ac910c600ac10983050ee618246fe83cf1c462e340b880bd03da0064176880283db09ec0ed860913a606fc0dd8ddb244229fc2de85eb151e15c4409915903da0aa444c86ff269e2aec21c8ac085530aa445645418cd6007418483b31a8a0cb406b817f04c22b244e9882f2602218c015835507062acc2a08a591ae60d5c1ac8171017a290c515830503b610b49b686a3032e06fc0dd8ddb244216f42f59291151e15c46528813207a18dc37c8e808d4728ac0ed8305085a2acc00c80a705da1a8c5158ccb14fe2acc8dc8b3c8d471bd455d876712951506184801d0cd60ecc6a2832d01ae05fc1308ab31592274c417930110c600ac1aa86a314860d8c51581db1d72499c38c810f0032159437d87a51582441480885408e3304ec09f85f51c39150697e8a9d1aa2150237dc1db239a1bcc37785bd0d164a446a88c510b151a8e335801d06120ecc6a2832d01ae05fc13086a30df51a9e6fe86a5860a34dc21681d31f56006402c823a8d470074335817f060a094c19883090766351419680d704c2274c417930110c600ac09186d306d60f3c69b88f7171a37f405e87450efa41ec59e8a7e84c320bc980886306ca0d9c432810b267a28bc1828eb90da634dc6fe85810ee61d9c91a8ab717b62afa0bfc30907660cb40158213106e14640bf82610e121a94353889f1e22233c409878d07220e5c0d180bd0d451bee0728a2a8d4f0c241d9832d106e05fc6a2866b003a0aa47c58397034602f431b818d02a6233447486fb15920f5435346fb86120ecc196883702fe0aa41cb80bd1f16068c31b81531196063432083cf0f5a0a8c1308d450cd6084c417836502161dcc37286fb145e288c514938d2276411c88180188df70f3c3698641079e20bc5568aa7138634cc7c493b723ce3ccc9e046e586ca042c1ad8a5118564eb2369c3050d8b223c87146a780b60daa352c30907660cb42c2883684c30c241d9832d106e16141304685a20a1e72130c309102600dc3c183b3065a20dc0bf851900563514335801d0426098455989c7156e3c441b286cf05523e2c0858d33072e2abc05e87010dfe226c44e88cf11de44443424261876620dc0bf85190056084c18487b1207a227c45888cf11de4f3431b917f076620dc184858501be204c0a981a304c11a161eb83d913424b32130ce23171a09844d04597876620dc31e851904260c242cb86848d4744440a94697a012388a342c229102519fe349887f201621fc7328c870035144638287ad0a2119b637a8a888cd719ac3ee87df00360fcc33582b90fbe21ec7f946138c262a7216ec9d313262b72118c80110061cec39c85650ada0b7411882488cd70ae443d866790b2215c1f89176890b040c84e444190f6121215cc3b30612110415c8aa70fa21e7413d83910baf0f3c86542b987660c2400e844115520ae451d8365168207f474a85d71306270c01285e104261eac2888b3a8573110415c8aa30bae218c3b983050cce0fcc1f88dfd11f1199e417801d0bae0ae42208aa31552218c1d983090cce0ca418287731b0237f43ef88f91bae2c8a333c86306b6004414946318ee6360230fc01d1326274c1098e23171a0a0c0a58e188883007401285d70bc221ac4c989d310c6084c184844115821eac30f852919d20f3c7118b8d0506052c0a693888c272a3c3098aba8c3f36b442d8b89157621643ef8e51151e184e2bc8b488883175c43588630881178654e886b1529175e01283b30b8f20bc2d0cee3106d1446751878d0a21165e3058df303c6461a15cc025003a0ecc15c8a9d23ba2a5215cc7090572218c2cb886b006e11063e888590fa200746d693490881165e417801d05722aa48318a3b060a260c4e188630e12084c1d98309006e1ec43d787d1223a360440382930efa1d9c794835b154a1e7c5a08ea104f6080c288c86d072d0ae60128709003a) (ReplayFast.packedGroup 6 0x141c983cf185602c60728a2e8117276c01685810ee61d9c5508ab7157e3a8479740858cd6001400e83b3105e0c24042886326020c14045832918f605c451789210725022e3358005003a0214182882f2602218c5648367267a28bc36983cf1a6e2e346fe814b0b022a82042c66b000a007456483b3061220dc7de81751b822ab41c98367267a0f3c3698a2e80330ecc41b817f1c462e340f1860b000d00160bf802d03f219ac00e8213105e0c241c182a9000a0214431930103b60064521830506f2182468983cf2556388c5c681e3054a022c0588ab3041a1dcc46d88df19b20b244588517026e032c3248590826f076c304830506f21dcc1388dfd014e06fc0cb88c904f2344c41781ed02a6064409b86050cbe1bb2164c9d302922bec38e843108d102c600e81db148618241e78b8d06f20c140bf81f9105e0c2438482c9016205b40a58a9d25da1c3429588131bfa09c4401826d1a6e01143e792211882358a164c3cf1c4609ec5c6801d0612032c40986f7186e2d6a058c17f003a076c5218609079e388c15281e3171a19ac4e9821306120e0c16480b1032e04f2136c5eb261d02c60ed8a430c120ba418289d3014e100c6fe80b10a5609b44488fd9065b3544409408b82fe00740ed8a430c120f3c71182a503c62e3433581f9005a084c184838301ae05c405e808b15660b24174832d0692311a196cab313a6351c91085bd0bd64a445478ca50ae21924836881285930074521837902fe07e418289d304260c24138852b153a053409ec7af0afd022e05e817101ae076c3048379060a1dcc0f68dfd014e09c200cc82f0cd60074042930110c600144e982a902fe00b410983b30612082410281fd05920d541b7832914b235cc1ea8171017a388c00c8a7f027a16f42f58a8f0ae2456444f88b118da3d4446788ef15fa07fc804832d011618dc0a9413d84a60ecc109801d02fe00b41548005010a218c417866b26020824102830905920d5419480d706de29646b9817107aa388c00c8e1d14fe09ec0ed813d0a1e2b042248a9d0a823c42224c52b0f3a112488245418ae645642e08a8f02221a12287c9d30f561e3460188128893094c70e813d14fe082455981f9022206f454786ed0c5a1c74227832d0f561124560432d83fa08144e9802d0b8251d200ccab303b6274c2b68ddb0bea1dc437d8f8f0cc618b440582fd0606006497e8695153a35443078c3b0a1a3c42164c01d0cd60aa4002882f010a4c0412981db07660c241648a5906ae0ca406b871901de3a12164c01d0cd605fc1548005105e0214980825304122acc0fe820503b6218c4e9802d04260ecc184838324ce0b2454785410a561dc43ae8a9d1c3a2aec30985790cf21554750850f0a523e241968b8d0c1e1434436454187660aa400e8005010a218c417866b2602094c0bf82091566076c93382c9005a084c18483830a82387439a855583b6499c69b80190d8a10a40878303206204ea2a0c1db105e17d437d8f8f1a6e1b1421483031f910b267ec8e1d1bb61dc437d86950031021600e800513a60aa40bf802d04260ecc41b82b30a3202141648e2303c615041048f110f1a05fc01683b3106e1464159821318da0c246304541876620dc28c817f056600b410988ad003a274c18482290b2e001c40942c982fe00b41d988370a320acc10982a9000a021444f88fb003a048c18483d500b608a41b586a6810b00741d9882f06120e0c0b6864702ea3704554839306aa223c0ed83cf1ce10016154817f03f200741d9830910ca20dc1598519000a191c31e81751b82187c1c9918706aa042c1e781e3060a1b9436289c3152a160474b827919b21504543804b14ee2b4c92785551546083438e88df089e249488b400590ca0ecc41b851902fe0acc01682130612227c45688b1119e2374477857b0012094c1148813000a0b24003800b03c60e441cb83d902a5001e0bf82b3076620dc28c8213005a22c447788ad11ba227c4678309041a1e949e680cb02a6022c0d18696800b001404280071386083421b87a50fc115ee0bf802d10ca0ecc41b85190566084c44f88cf18da0aa4184888f03b6187c11487751026042c30483cf1c462e340f180cb0c16054c0428ec08aab0acc01687a50e1a4f3440988ef0afa15ec44e42a9855215541d9801d105e4b742d045558552007441792dd0aaa00241d9883702fe07e42c087870e3a113c35247878aaa0ecc00e882f05524b7441b817f25921c44352c6411892288a2aac01d05522e3c554454186da1552154c01d07660c243c38ffd003a1e1c51585410552290c3528a5906b21f32352c88f06da1a923e6c7870f2300745de8a2a8aff00b444f88ad0452233c44c88130afe054a3c3c54105520ecc43288370c3e1e1c6e087748f0f223c1aa93ad0d4a042a3bac309042605fc01683b3106e146411486a79c72204a30fc17f10ca0acc1d988370a3200b410983090d4d15060bf802d04260ecc184854110ca20dc28c82b30c3e1a9e83190a906ca37047fd8f108c3f219400e8ff9134e285c164858114410b260bf82b3076620dc28c802d0426165c164454182fe00b400e821307660c244e98a2b0a562a747cb8a430ee61d9c5598abb0416080c75086f510261ebc6f9886d11d61e949e6452b8b6616049738ab2865b00744e9817f005a084c1d983090c7a)) (q (ReplayFast.packedGroup 6 0x284c2b288652572283a07bc9ef0ea60c8a05dc8690cde1b1a056c2bd14160d9405682bd141627cc11089df0ba203940f140ad855201fc040805f0106017403080f7142202ec3dd8a070f7202b405482bd14161d3c1148a0f04be089c4f3821d000627ac1f18e370f3a1e6c92f835302320a6c27b801a844301fc040805f0106017403080f7142202b405482bd14161d3c1148a0f04be089c4f3836f044227cc89a82db800627aa110c2a9057a282c1148a0f10ca01fc040805f0106017403080f714221d3c16d884f0cc61654337822113f50b6e03f808100be020c02e806101ee284405680a9057a282c3a782a904be02ec394822713ce08741e7884924e23fdc4f940bb80fe020402f808300ba018407b8a11057a282c3a782a90452283c432884b0cc60b6c2ca846f13f602ec4ef8221911e376c2e18cba817701fc040805f0106017403080f714220af4505874f055208a450782db1086219442580ad0152097c110899f0156257c2e881e3025602ec2cd8afb0e5627c44a086f50f650b6e154807f0102017c041805d00c203dc50882bd14161d3c1148a0f166a0f3c05680a904be089c4f3821d13e649c44ef85dd00fe020402f808300ba018407b8a11015a02a415e8a0b0e9e097c11389e7043a02ac82d812a84530af41148a0a85530af450583650552283c50992b705b627ec31782bd1416175403f808100be020c02e806101ee28443a780ad015202ac057825f0d82089c3318cfb13cd0b6e1548a0f142621bc03f808100be020c02e806101ee284415e8a0b0e9e094c02488191cb63f92154ca1300fe020402f808300ba018407b8a11057a282c3a780ad01520d9400182a904be27ac4f3821d07f20d4c43e921704810b260728cb6857b01fc040805f0106017403080f71422094c40b8e4d0e960af44f7909513be0d8c7f242bd80fe020402f808300ba018407b8f4314210aa603f808100be020c02e806101ee284405680a906ae4b6a12bc9f30b8251ea0f6c2bd042904de40c8a0e81ef017c04180610102017403f81371cf207b4505836504ae283c3d289ff0eba084c4f580f70eb227bc1548e330f722e6c3eb8a1310ca2cd442583cf0cc60b2493789f68593198c33c866913e63f0c4fd42a9842627ac2398491091a124c4f985c31f0e198c16d89f70cca0aa416442db92a6415c17080ea85933e1c2b89111221a36f4332831d14260c044fd40f7826e1d7405680a904be087439f91c30b0e11cc3dc8b9b0fae284c432884b0cc603dc4f7848d0926254c4f9867913ed0aa64fd856d10c6219450987d70206096e610871a84af07b450583650453017c04180610102017403f88191c9a08243aa8e7c83db07b410cc815141d07b602f808300c2020402e807f026e39e4041808100fe018402e88171b45078e05480ab06d204b20c5c5d502ff19047cc41758b7a27ec50993c31f3219bc16a89f2829f03ec095413782ea053c09b87cf0872062c0bf89ff0e3a470c76b83450f362b640fa851d2342473c402859d06060a7a0ddc8b70fc9062e0ba81370106020403f806100ba017c0c5817f1c99062e3e7871d1dae2b648d0841e82ff04dc810821d041202b4054825704b60d941b187571416277c84a89ee82eb094c4dc843882a72054505414f826e221409ec7cf0f3a1e6c40188010d3a0b6c29e851b00362c1c03e883f03122c5c36a41378e8a1d743b193f5141504862e189f281ef1764068c0a9015e12d2065c84d109606ac06580d115b627dc4c289f281a326fc4c289ba81971a0433e8a848163000c538408ba22a1b0a042c1d30dc6441498b40198baa2ab2003c085000e17cc00c4085902e001c0428a930bd20062042c627000e062c637904d145d001e00380199eae062a003c007102a2b2c2fc8a2f0bda39bc0368aac800f001c2f88a9303162a0c40a888b02422b2c72b89b519e62afa003c059102e062c002c37b11160c143bd8b7704f207c410c40038cd6001400385cb1dce0ecc184866b000a001c00e8ac9148e418c0bf81fd1d9e20bc99489db005a084c0018019115a37cc40985111e210066302888f0a2e18ec2868b752702183c2c586630bb2376c541400387660c243358005000e00745648a4720c62adc417932902fe07e455085b30006141c068888f0f561c7456290472276240c00d84690d1e376c9c040038cd6001400e8ac9000e291c1d983090b960ca40bf8ecf13b6084c01688b1128a31b40fe8ec101be204c0018f50800f022c04282530cd600740028ac902fe00b410983b3105e0c245569301086e20dc1598519113e08a446788130032001c00581e31f09022e3358005060a021400e8ac902fe084c184888f01620d9c99e8a2f0da634dc1e78dfd1c462e342c081e3054a2a840a7808a816319ac00283b306120ca4058866b000a032c55b8773076605fc0fc830906523eac54180d7111e0c140428253005a084c0ed8379185637f413883cf014e388c0dd81e3054a04fc10685bd0bd6237c73791591161032e3358005076605fc0fc801d06120ca406580bd111e0c1404282130416080c04580f7145e0de46158dfd04e20f3c69b821d0676297207bc30904260074335817f000a021410183b30652032c05e820b011607e47d5830504a6276c091805904f209cc1b6821d14ba2c2407b813c81970ecc18483290cd6) (ReplayFast.packedGroup 6 0x45c37b80bb13ce207409b8a0f110a0f0c21383790172267458489ef13e603bc5fa83a3006a276400d82bb054104de02f806100fe0204041805d01a2393404c90a08243026408b8a1300be018403f8081010601740688e4d01ee087443e892307d2284444992a6822f017c030807f0102020c02e80d11c9a39e437b80f7043a02ec4f381e313d60c3c50288130ae64ada04cc1e300be018403f8081010601740688e4d01ee087405d89e70132284495387b9022e27ac5028bab0bae284a08bc05f00c201fc040808300ba034472680f7043a026450892a70f7202ec71b909704a1026607b821d0176279c0f1809913d628145d58a13079e21f45c44099815a278c3b383051c623b5c3e780f7047208f48df920700fa04844fd846913e64d8491b809907ce073408b85668243223c0ec88091c6a0af2081c3cf258103460908137015a278c090830510c603443b980f71426062c501823d0fae040c15e8808831702b44f180d114263eac4f792b70ae602ec041808100fe018402e805f0e9a095c33f8361163a39e2090c0d1015a278c3b980f7043a02ec4f381e3015202ac182888f186a048450289eb240e4e6c191412181a202b44f1888f060a4adc7d5881913de283c2ec910d22220eb49cd80e513bd03464fd80d1024222140c58a0e824327ec05689e3060a2064507812101a211a44f9877301ee37f46c08af91016410466282db1b3a1ed413189f685b7304c608920705b50486068846913e602b44f1877301ee087405d89e703c6200c57c880b0ad214844f7871d0bbe084425282510cc61cdc1838db481ef11244f780f7017227fc09080d113f504861a48a1301ee11244f780b913fe048443181e306c227ac05689e3060a20645078bbd13be076c1bc8c2b079a37f4795434981ee11244f780b913fe04de4328136867b15946ff86e8824311244f780ad13c6020c040807f00c2017402f87731c9a02e62ec80b881ef0cf44ef812101ee27ec22489ef015a278c2ec80b9092227fa19ec44913de078c05480ab0bca439215ec5650035048622489ef0bb201fc040805f010601740308a11069204841e782bc824302ec4f380f713f611bc509836113d60c3c09089f30d2611244f7874d015e02a40f184b508e634bc19e446f81ee27ec05689e3111e0af41e78dfb10990af60f180a901ee27ec05689e3015630ac15e434980fe020402f808300ba018422489ef015a278c3b98348824311244f785cd0b2a02b44f180a90106020403f806100ba02bc02f81211c9a1d4c65d84b508e6430a090c44913de173407b89fb015a278c05480af0242277c23784b50e9a280c248d281220e1ee4509884d079e30aa237c0ad13c611cc23e9261140503de22489ef0bbe03dc4ff80af01561b24320813681ef112407b44698b920c0425243b5815a3eac4f1436190f60ed46ad87dd06c111260f180ad13c602a405582130647277c2ee90e484270c1410942a9815a278c4348fab13f509862b2931684270de4665414f813201f2090c0bb13ce078c05480ab029d02ee05689e3042627cc09080bb13f60c04252886310d621a45078a13256e0c141918ec313bd03464358136817704840f180a901560af4090821313e602ec05689e304c227bc0688a030ec20be436940d18e9a11f4068426183b60db42fa87771a8e01546f6923d021e11b403e81910326322c00d85611c9e1baa090c121042709844fd85d5015a278c1b681e3015202ac1548a0f042627ac5e99135086d0aa613089fb055209844fd88691426099e69480e119f5098605689e306da098413380ad13c6078c05480ab069a479c21bc0ef22bd099e1338261817602b44f18d370ee6098220fc88f1bf902ee20f80bb0242099e05689e323ce099a05dc41f00be018403f80810106017472680bb13f60f8c69b89eb086e284437a85651d061124348868b13e615e44fb44498b7a46d41334437815a49544f1441f80be018403f80810106017472680bb13f602b44f18fab01ed0af687289de82ff0db41e18bfe817717540f180a9015602bc0bf80ef0256277c08989f3228a02ec95b417f82fe283c05689e306da0af45be8a12857b21a4154c0ab015e107c4ef82a9057a1b1a20fc1e3015202ac2f190e482ff02b44f1836d03c602a4055817f13be178c10989eb1fc604aa0bfc86b057a05fa1a4c0b91c990c06332866f256d02e605480af08b602e2133c5dd13bd078e0f189fb015a278c182836706b6277c4f38267141e2214180886914260c8e60483ef1a5221646eb80e122f10c060f189fb06ce277c1ad89e704ce283c18082a98106020403f806100ba02bc02f866319f6284c33789f302263a9440c85bb0bde39342398d2b13dd099e1ad89e706ce277c0f189fb06aa21ac1338a13064619bc4f991350c8227ac1d982a88647078c4fd836713be0d6c4f3886b0603129415ec0ad13c6177c15e877d13dd0af605689e30b92177c4f9831713dd0aa6435883684cf02b44f18305108221f461f92b704c70eb45b341e383c6098a114c56b111e0f341f98e910035078e0f1836713bd08863b98c3483c7078c1aa881d015a278c041808100fe018402e805f060a223c6158d1304ce0f3c1f18d37075a284c4f58dfd06121dcc3b385811c9a28444fb86f51d060e4c306884e83c70d540ed80ad13c6218c61582671a6e))) (q (q (ReplayFast.packedGroup 6 0x276c04a803f008221740a9c7b90e65045e01f803d079e0d02044c7d1022d021e07b8089010e00fc01d80410e9e097412f872f0e620aac17986fd0f96246c478412b81ee276c1f789c30bc602541b3803b007a0db4182842d038604aa09bc85710b23aac070412193c2038208bce650062216207bc0f7135e0d6c01f80f7135e040e01e8b0881ef045c05689bb01a204844e18103079e03dc8f389aa82431a447e54103824226dc3a6804113e2273c5bf913b137d03de081836501ed045e09b8117135504de09089b70e9a040c04a803f0076010425a8bd70e62154c4e387b921f1048606880ad137617bc56b848f022e26ac69b91e6822f040c06880ad137603dc1aa8d371d2d040e08185d51385040e06881030b7a02b44dd811317ee045c071801a822f034405689bb0206044c5fb80951a6e0bf487141158ada437a081c5d9136d03de3a78095007e00ec020825f17ae1cc417889c70f72200c4038771136e154c25a40d1934e17741b3803b007a400a04ac09510fa276a04ac88b13a600fc0208bad01a21d1c4e3881913ae000c4d9801113ae218c8bf89cf13a6255c44789c30baa190441b82b5075a3c442ce8513012a26fa068c0111116274c020803f175a218c4ab8bd72802271c406881913ae45fc44789c30baa190441b858b056a3c4a057c6f51ef502b605789bf0af200f402080ad13a6169c05dc6790cca001c02189c2817320644eb40afa4ee274c056c03d008244a2055c5950b824aa2054c5c3149902660088cb301fe4a0c42787f5066a3f7204bc5c30bb229ca041c29d052a05840ab84f100f9005e40a888512f2020c55d80990dea025c41f87250c5a2b2405480170a3e1964764879b155215cc3e98669078a37dc0bc40a9910a25e40418099012e20fc054879b0f4244140568af301560e2415d84c31c16304a056c885102a25e40418099012e02a43cd91050f422aec41f86f51d9202b4181927b05760214217842b1f5630141f68380815b15cc316841b155202b44c88a58815b385475b8a2a8153020c40a8abb110a25e404c80970e4a2b2441f862d09b602a476491cf0ae602b420d8aa90cd2183a056c885102a25e40418099012e20fc181927b010a15b498b842b220a0f3c0df88d107da30144fe40a9910a25e40418099012e20fc57986572276142c05586190606006c60883891826130a041c88501061f3c3cd80a9107e147c0568df915e619442b79010815b1f3c3cd8885015220fc28f8815010614dc521879d14fe25e48e78743132a07d41718a2b04923854a1d84f70a7a2114808921f131102a604187cf0f3614dc70e881514861e7453f8979110a0f0c58383c90796262427884ed0a36201c3a182fd082e10744ca849d053e006c5158c41022204ea04cc815110a026441f80a91aa6195457986511ed502a640a8885013220fc764857301520c1c1848a5914da495c7a283e30312363c0bf87e5224102ae44288151aa63d8457940a997b62aea04cc815078629b458380171d9215cc7b78aba812f205440c8ab3102a2c1c1e18a6d002e3b242b98309012e204a041c8850105025e44288150dea1bdc55d8ac101071d9409e40818ed61f3c73f407f963e2a42030c01d055d01767448a9126f23e1a01ac8630086216c42b83fd0fba0452008c03514160264008813913ed00460548a0f0c6e004402e8cbf13e5004601a8a0b015a278c4ef801118de27ea008c05d13e600d45058099027227dc00880af209d017e3178d5680bb00d450580ad13c601742f48f5680bb02b44f1803514161dec7ab888b19ee17b440b80590009004601a8a0b0432218c03f808100be020c02e80610132284401a8a0b015a278c05589fb10ce284c0bb89f300220c044f389b51a0e025a055c035141602b405589e2813300d450580ad13c60264055c81702f902660558099006a282c4fd8867043102ae0548a0f006a282c05589f70a1200744f540ab815627cc0548a0f015a278c01a8a0b0ed602bc31b8cbf13be3d1c82789fa815700d450580ab13f617a40548a0f017218b431b89f71772142416140b9806a282c05689e30ed602ac4fd80bb1626277c05c89ee817700d450580ad18de278a055c0990152283c420803514161ad40ba80aa817300d45058083010201fc030805d00be205c8b38e4c815700d450580ad1eae278a054c03502a502665098035141602b44f1876b10ea384201ac0ad13c6020c040807f00c2017402f80f701a2393401a87450ea61d1c4f78a03013227ec0548863055221ac5098a0f0fae34745c48305243637fc05340a9813227ec02f806100fe0204041805d01a2393401a874714061d4c4f781e3015202ac23489f30926175425286630b6216ec2f784368133017c030807f0102020c02e80d11c9a00d43a983b513dd00d601a805f00c201fc040808300ba034472680f7015a278c182809914264adc01280bb13f621ac507927b017215cc31789ef19a21df44ef910f19b102ee04c8a13006a218c07b80bb05d20d4205dc0ad13c600d4431809914263eac4f7805f00c201fc040808300ba2e246158ba514223e84a3d4099806a017c030807f0102020c02e80d11c9a0aa405c89ee806b03dc10e81e30176279c08180ad13c603dc10e81e300be018403f8081010601740688e4d013239e40908c8f14061d9c11c823d060a) (ReplayFast.packedGroup 6 0x6a3b5c2d5152a22240ddc37117a60f8c0dd92568e7b205440b90c68e6f1e9454f473582fa28e440b8a9709821d8c53a8f470e672654510472982fa28e440b8a970eae1d2c53a84c115311c962e98ca685ab20747648725150a1ad472b8a9f05aa293c40b8a971a0e288484a8d5d22991c9616a8a4f02fa28e440b8a97060e08241ab837b15321bd43a5855686f7222c0be88170ec633dc84342d58d6a05f451c8817152e0b549cc8a21132a29d41b88f3a85ab001c54286b502fa205454f88671dfa0abc1b8916917a505f640e8ec902fa3b8c0218a9f06f62a1416a8f5686f705f4771837b25e229d21bdc17d1dc6205c54b8c6f20c228820bec817152e05f4510888b1b5229d422d837b152a174c80985f125190dee0be8c6f144105f640a8a9f02fa0eb41d982af06f62a7c40b80370ef60c144458d81084e1c6e1f3910482fb205454f871b06b2205c0be8a968e37205454f80e50652205c54b830702fb20dc3d292d702fa382238ac9b9229113461fc88590a9e134466681bd03723cc225ec859097a1e6a386c7731eb21e6a37dc0a3013e1aaa375d26700351b065a582628d4f028404f849f00460942352c06912291a860df916a89cb139447382988d2f2fd45cd918d00351a1e051836d1a6e2f0a336c66d0035081610283b912c51a164cd898b0f76263a33fd0e9155d19b61fb8c188c8f2b041ad8a568c7b1e9c0c2463b9d3e0d3a30fc87d10bd18663d687ab03c5184e5548a8f27c619940128a9c8c1b396c521835714b1034643380d08c170a9c13145f99532314c53a45d78576233a2e8c66d1515172e14f81e28b93097c0f142dda40e109a04cca4510ce28ea01dc03b0131004600882dc8b8b004478840ed807600440764551807600442a84545807600442a24169807600440b445b38076004474e40f98076004407c45a78076004487345a1802200ec82f41c5807600440e243d3807600441e9459f80224e4a2cec01100764e522cdc03b00222f7a2cbc0110076208a2c8c03b00222bd21afc03b00220d7a2c3c01100763d422c0c03b00223baa06dc03b0022036a119c03b002208ca2bfc01100761cf22bdc03b002241722b3c0110076256a10bc011042d06160088184807300ec008803884ff004401d827e8ac3004464b44b180760044258455b8076004434345558076004435045418022242a29dc01123c514ce01d85328a73004475640dd80220372295c03b0e29148601d801118b91466008803b117d1446008803b0ab5143e008803b28e9142e008803b23f50e56008803b072913c601d801110d9130e01d907a896b00ec0088ef8894b00448f9449d8076004487544918076477a237c01100762bc2234c03b0022399a224c01113d110de01d801118e90ff6008903a879b00ec72e43c580763b021dac0111da10e260088f4886a300ec0088efe8693004401d8f04868300ec0088f88867f00ec0088c028647004401d8e6c860300ec0088c9885d300ec50a42db8076004478042c38076004474342bd8076227215dc03b11350aae01d88948553004401d8e8c854f00ec44c429f80762bea14cc03b00222b6a131c03b002222e212fc011007622d212ec03b0022228212bc03b002222ba048c03b0022024211ec011113d086600888b080d300440344201802222b20f7c01115fd078e0088c6c83a300445e041cd802200ec455418ba20a1e6a0bfc751170105e60e888890bee050c41687f3037a1bc20bbcd431d4e28f20bac7a502e72ad40abd03f213e1c4a0a9c5f5205d04ae1a78d9906950486008803b0b9a11f414c41179c7e29b2081c7e31b7d01062f7804081ef073c088813e807b21f49a4803c8187004401d830f15da38941ea8e852136387c29d8e870122031c06188ef102635cc1cc82a70f25034601d87f5139102e601191d4815b42c4548409587220e640b98f74810f15cc3178f34808315b48da81ef04e900fe0ed8d60807b384c00d403b807e274c0688087139600f44d580f7015626dc01d89c706f224ac056403b807e274c2ec803b00820252056c9af015a20ea057c767047e424c17c9123173502b601f835b13a500f601e89a7017202b201ec0af007e274c3ac89b7010e272c01e8041238e4a6a07bc03f253e274a05dce15173648a205cc03f06ca274a057c03f13a64a7c01f89d306ca040c4d78fe9015a269c89b89b3000602e2056c03f13a600ec01e85dd200502ae3b684930bde3e6a04ac7531e4100fe01e8041007e26ec05589c30ae216fc04a40ab807e26ec04389cb015626dc3b492a90b8a3d1c4d340ab807e02ac4dd40958b3e3c3c05d820113b500fe04389cb102e00fc40a80810a72275a01fc9ab010e272c97c89b7102e271c3ab803f134e0d8c7f4403f810e272c445803f007a2dac2f889af060e02544d58357067d02563b58db0810f021c04a80ad137602bc07b89c70e921d2c4db89ab0bda35fa057c087015e500207bc817010f274c05689bb01ee276c04389a7022e20ec1b783ef1d2d045e08b83651355045e05689bb012a045c1ad89ae822f044c0908c08820700fc081408793a6025407b89db015a26ec0438117269200c208bc0ad1376025404489cf0dfa00fc02081531271021e05689bb012a03dc4ed8089139e1bf41b3803f007a021c4d5812b135e045c0ab80e11ab628344d9415781ee)) (q (ReplayFast.packedGroup 6 0x5e43bc856d02ea4204264854b170d05e600285f3237a420434a8460803b0dc41f181bb069a0d2c1e087e528260fd41254005902e007400240359ab64d240708198803b007443a80370fa204da002c817006a05e400e802502fa15cc0028a4d0ba22642002c1a3102e00d40bc801d004a05f400282bf134a19046ab8aae857f0afc84a8a7a857f4254012817d0ae629e47108a4a849b1a9422f41a383460074012817d1d8600120d1c179006a0074012817d0ae628645138e211e5905e60bc801d10ea2e220bcc01d10ea00743b188170a5a349c01b4035803a093401a417190b646646264035803a00d400e82b9055d00d643a84d11079007601a8331000a001c4338641003a0abc284817d0ae619a44278171109505ce334884f0fea2f8c30881a30b3505c63fa860f0c22068c29a859a82df1f3c01b408181ca287201ac8170069018605e817102a100d601a806102fa0204003800510ce19a442587b90ae619047f38c0d1aae4ba2040c03511161d8c01b80810f9e40844008af91e5209240fa879e80c3001c002886702dd00d640b8005006a04e40be85730c8242540308eb7144901860028035212a04e40be85730c82018475b8a2680c342540028035027205f42b986411c4232ba01ac8170ed200d4002800710ce3bf41578c5f006d00d6002800700c214240be86690efe219c182888b0a05001600280350bda1de440b8aeb154604e455286f502fa15cc0ab888b000a00d43bc85ed06e220b20abc99114a100d65438005006a42549624035813205f4002909516464432002c88b102e2ba45518005006a17c467b8f570ec628ec69a8aa4806b05cc53b8e89150e00d40ab8763223e3e1a0b9c81727f1055e0ab8aa4800b205c02c8a2314ee00149ad4157950e00d44da40b38c5e329a02ec0b302e6017440b8ab5212a222c51692f901ca2a440ba92d502f22914a0b836320d6296c195880f061229bc284815682f301740b992f9016605d496a8aab15224254516893d1a0e296a0bad2f1098105ce02e8779102e2ad40b990950be628b40728f5705962cfa0b9c13901662aac77181790ae6017475b90951459055e05981790ae63a0c1978a6f01f70eb40dd40d388e6366c425407f82c20e9202ec05d01f60ddc0b98e1d00fe17c40898e9715ae3a941a781b122d501fe0ab80d3150202cc5658a9100fe17044da8f87157a11cc9a6417380ba24f455e80fb01a6017454080b318de2aac8ec89b527322a420abca81102e2ad40ab8a450eae2b0ca0b817482af017449e805d06ea205c05980d302f22a0455a8acb157a4c4c3a48433152203ec089863a81f72a0440b80b301a605e42b9909f1e0e28b2069c05d1502205c55a80d3148a505c3ab815701f605cc413813901f6223402e8371102e034c70e85092472076c70a82bf0286490c7018d3682e7205c02e80d31e8e48e207dc1390166205c02e80d30a120abc91c8efd10c61d8c3e790210d3a463470a8245199e006a02ec05d0a120abc09c85ad0e6a17c42fb8817156a2a0407d8a450eae02cca0b8efd02e6218c3e787630daa3b5c85b87a280bb16b439a85f7016617c496a8a91102e2ad454080fb148a1d5c02e89b508e62af43b194171dae05ca07dc8170e6e016400287370b5a16f440b85e901f60dfc54f40fb945a296c54880fb0166455456547378b5a17dc2f885bd102e427c9be881706fe3b8c2c545ad8e6e1cd41be85ac8e6f296c059813902f215cc40b8ab51c422af239aca5b145a205c55a89dd148a0dfc40b8a81145a039405985db213e2d140bc411d896a078a053c54b069e06fc05340b3816621d408e45fd8e761e7417192de823b384408e876901650d5e2398bd8823b2a040218aab0ba600947718817263d00d60f0866317d6395c01a811d0a120abc0408efc8483061c3f240e781be039c2e540998a12018201ac241006a395c04c881706fd02664178241006a395c003886701320d5c84a850914460abc5aa83b31f190d5e12080351cae1cd4431813906ae49b41b8882d162217f21abc241006a001c433882f0132395c1ab8509102e3cdc1574735848200d472b8763027100d612088630cc600d46178a8b10b6215c3ee8030806b218c331885b0482198c01a82af07de49b41878beb004a05f43328aa70af21cd45a48aa48e6b198c1f883f30036218c5e54241905e198c3098241260119ae1f98dd68483218c41782410cd63ac2399ca771fa62a92394c77d0ad21362211c00314c90dee128848708450bc6001801285ab2314131417d902a2a7c0bc817d1536114c33582ae82fb205c54b88150e6d05e616a8a950e520b5454a81790e6a2a620bcc179055e20747648a9f076605f451c8817152e082416a8a950dea1ccc5278371131a08c659e8a7482f308c490382d5152a22341d6873d02fa28e440b8a9705e20dec20b81791d5238dc3b1873305fa092c8fe8a4e8e6708241838357064d05e60be898d1c3a29d451c8817152e44140bc873286f715ac446817d1472205c54b8209262e44140e98cf1085a0df49a142f187ce0f942039105099908c639e82f126fe08c2178c2d5152a222439e91050f9e0f9c0e98a9908560bc43ba423182fa1dac16a8a9511121334178877515321d8c1bd82308eeb05f451c876b149e0d5c16a8a950e52205c8398a96899b4c5c2b2856b099a) (q (ReplayFast.packedGroup 6 0x2a84432917f12fe20dc19783271eb6192415f80d70b0a03940e3830b11863ae40738a8508fe332495d409d8006298c0be8a9d154221948bf83b9106e0acc3168f5b065e035c2c281c71d72081c01f81db06de2a140ae8a7480a32a6418380511ba205f454e8aa110ca0c1c84d882522fe25fc082822b013a0a6415f8efb05b50276082809d12fe05f454e8aa1051628e44328307213620948bf820f17c62e9c40681e5152a0f3c0748c2b14410276115821d12fe05f454e8aa1051628e44328825060e45fc3a687230e4229d459a881304260ce425283c5038e28840938be3013904164bf817d153a2a841458a3910ca0c1c84d882522fe2c24082892f17c61d3454a8fab14e9041612f829904ae078c15f88c711ca3bec28b8d2d02090a2e4328307213620948bf80030e9e08141138d39125e0a6446082bf05163bec8d782da80a305f454e8aa110ca0c1c84d8825153217642ee84a914721d3c113892f04be228c47880511f6912a60be8a9d1542219441283072136170c2ea85a7079e17745108c2b152911c655f80251531118654b8025156d09560d58cb283d721945cf88e50b910796432833903d6213c5d3825f06a2078c472851881d30c1c0728f550b1a04a412a81e480bb0de4074813a800b001402e440187d610aa1bfc2110ec246421becbc51de6166a1bbc3df0b3624347ae88d903910dd65e280d086e31d3465c434f8dee1ada062c6331d160312172c6f50d6d0b2e4068fe6849b31346044001801a000412642bf8c6e25fc32481ee83cb192c324858f06560ca438781e5077244041004207860a223c1f1836d0da6109c51081c7075a481c793832f0ace088454b406f86ce039466d806f065e0c2c14f83b903c502de4bf817d153a03941038a9706ce20442ba85771b8a0cac15f8459016e161c3b98a38857f05f454e80e50bb2163c2c988352389081e2ec845b0b1e25c4325816883ef28840e3856d0ad649d43168a7512e23b4a0ddc5e709261d9464e9035023216da0d8c2090c86167c2c4859c83470fc41f9801b080e3a420c7c3f107e6006c43d91b082873eac61586008273137431a860e81f70de470040ed8f72210440a88851ebe050c31680fb03ee03b40ed818f02ea106c8d481b1266e0a8c181835506de303421581bb14aa0f3c18381a281db050c0fb862d102a3d7c44287b91082398443480ed060a0de46d98807085e30342a981c30bbe1b22076c8151ebe050c3dc80fb0c5a03b440c806a81db20547af88411cc24cdc342836510322e5c10481390f52456c90580ec83ef20547af87b910822c1c1e185230cb22f9467e8e61060a47e20a1c8151ebe22143dc884102861eec41f8b07040e0c146c08db3100e354c2a9856b153639849b981f70cd221a492e4143910a050c9298207902a3d7c4428841107e0f0c5f291f91cc2076c0c79028828720547af88850f72210418284ad160e201c2b58e6110d2050a0fbc8151ebe210473088850f7207dc99b83050c120f3c4018d5316fe2a6a0fbc8151ebe21047308869110a094c41f83c300122f920ddc1db031e06ec0f0d02924e906ee0ed88850f76196420d91a9160e0c0c1b7842b14ae0f3c95f41b18ada46947c741a390821a140d18a990bb2064c59d41a38f762c3c52b4193901a162c2c681ff08b2039c38287011571063e3dc818f08361b74993418f8bd617d40ed88151ebe210444286850f7249d4283856b107e468c67e86ef075a0f0c6a983050cc62f946a8933706120d947418d4506523b3c0f293410e06039a0bac3052735050e442881d0d6a1ee4420883f07862f9477e83091b021dcc6a98c9125c6204a09cc46f153503ee4428d5324562bca04cc88f0c61010e51f8d931481001600281e0803b03945144005902e03ec002809910c605d44178043003a17dc09c8e1d06fa42947a381db0286063c0de81b103ee100200ec17501f620bc04c8043027205f42b98e770c6e218c00e943d144a0394860401d8326287451a83630412336c09c801c8327116c0c98d35142d0076184801c8327116c09c817d0ae6068a00ec2af060e007490a4043832603ec04c886302ea001402180070f9e1d8c8108739105a11cc34e85bd0bee17a40dd8b37131214240be8dbd13a106ee3b78206832703ec3e7876306e217f20bcd105006d02660028175102e02640bc8e1d037606c20c7c1450ff61bc40c781931ba906c644485f71e8e076c1be8143057e0b2c0d881bd085a1ffc8da42cb86fa076c44486eb0d710afe2fb81db06fa050c85288890142159435c91b50de6151c2a5847103261134620884483770014444817502f2387404c881709aa06ec15f837d214a07dc127c01b0aca1a4496c41f783b6044c17e8d13085a330c0c8824f05ca07dc010c0210e0d0afe002809902ea05e470e85f7180d06ee002809909aa22243b1819997ea252a0bcc09918de001207dc17501f502660ba8817013203ee37380048133205c0ba8005033202640be85730c6e45fc3d887af111203ec2549215060e06ec4b38a1703c6082419580df098605e20ddccdb04121c4451a81a38bb6162a0ccc817144a03940ba943d105e0014446819902fa4a3c8604199902e04e4284876308f200da07dc17d0c6e319c88880fb055d05e601b878322fe05e44c8921482f3261ca1e85c50a2e162a0bac817000a) (ReplayFast.packedGroup 6 0x4a34192803d013b05f454e81e500de2a542ea871f00a20272261c8130b1a1c0437f80e68983168c41b447b87b6450a01ec87d007a3d4c070403d90fa41e401e441390d2458a208ca9b00de2a540be8a9d096a346a202d2a5152d0cbe0c3801e85bf298c7128a4e857306e42d44241848209564918a62848301bc12082b9153d09061f7822990de2e22110c1a704a905be3d487a703c505762f28c1a819709041d5409986de14c2037c06f0c5a032c53a8fab02ba05bc54f817d153a032c53a856d01321ee486885f50686198c5508865109505760be8a9d14720d942b68a2100ae071c66885dd0b2620446a8844f19b6179c26c82090ee22a5a037c221153208a40658a750ada223c8e6816f153e3eac51c800314c6057451081c700dd05760b78a9f02fa2a740658a750ada223c04c87b90bce0574a0c86e880df05f454e85dd06ca02643dc897f150a354442190b100e2192432580f50b0e01ba110c16f153e05f454e80cb14ea15b444780990f720882114c0cb14ea15b4447816f153e3eac51c80990f7205f454e874f153208863eb8b9b1542074c4328bbb0ddd05be0658a751f5628e42b6888f02de20fc8e683ad078628847ca8a6282df032c53a8fab147215b4447862d08360f24181880b0e8a1dc43b28a9715321bd4104817d153a0d9404c87b9241633445968a210dbe293a065c17d153a032c54b8753065e2a6437a816f18e228e20b7c0cb02de2a7c2088a97111e0b7c41f83ad0786298c11083091856071c1944221819605bc54f888f152e0b7c41f83c324ea0c1404c82ed082608840fb8405045206fc20142df82fa2a7431682df1442116c90642218132032c0b78a9f08222a5c44781d30812441441f82211535104e065816f153e104454b888f013234dc3e9854f1536088441f840903ed1046447817d153a0d6c1b28367149e28e451086d303b60b7c69b929903ed0cbe04c817d153a2e6c197835b06ca0d9c5278a3914420fb4369432f81321f3c54d80cb02de2a7c54b888f044220fc93a83ad078615ac531921d174628e2110c17d153a1d4c4bf862d08360a8c2ec845b22b61e9c28741f7911e377c93a416f82fa2a7454b875301321ee435a81f715422194425822102de2a62110cb35035621943a986f51a761b6c107851883ef02643eb87d1153207dc54d40cb911e02640be8a9d01961d143ac874d14722a6418288191736202c54f815b0515032e0658e6a833b0c1411040cb833a2a6c44780990f7205f454e86b512fe07940fb8a990fae1d7484e8aa1032e074c432884b0cc6000c3d68a6307ce056c37786f1101618b4182883714721eac1d683bb03de10a446981cb059228841b785eb149e091c06541f78dfa02643dc817d153a1ad40018a6319722e543958a8508f60574432884b109a06ac1698518833b1c2444780990f7205f454e897f0f0620643e89105153e2a840e988651096198c0018a6307ce056c377862d106e0eb41dd83b90b8a10a421585070606467c03e409983ee0cbc54f819d01322a6c001814f14c502662098a9903ee0674208809914720cbc54f888f02fa2a740018a6309522a8442e8c5b285e1b6467144a98e9e472c37e8865041e34e48ae8d930356166a209c1f7033a10441978a9f111e1d7484e88011006074c2b58303085201f4001919f14c510461978a9f006e0cbc54f81f70006298c0ce814f8746363c0a7879a881b020c3cd43e59bb201f20cec32f153e06742b59207051506761d6832f153e079444781f702fa2a7440088070e8a0c1420e82fd1472316c5508865106e18b437786f30cc609d42de8a8507ca067454b43e582fa2a74427874512fe1dc43ae8a75153217e46b78fa317c211f4406857d034e0744397432f9da607dc1f2832f06360f96447817d153a0eb41e18b0714c615ac4038305204628e219cc88f06722c1c32c856b0dde1074403433986360cbe2b5888f234649d43ff94548637223c18d414f874a020e14d82950106006c27690c9029d098677b83c483ef05f454e81f706b60d945278a3904c234da16fc8870cb6106c32c83c91a010986182826083ef07dc54f82df0aca0bdc14542df85be4c5a0fbc2df262e0f3c2b28d37149e07dc2b58b0683ef0c1c443856d14ea468c41f862d065e2a645878a3902ea07da197c17d153a17643ae8767152e28e41048f1a85ef0f946a442df85ee0b7c2b287ff0036468c1f3828b153d0bde17b82df22ee2a84331840708260f3c0be8a9d17422a7c18dd1a5107d0bde1828a3908221034209817d153a25fc37886ef0b7a1b843168a9f05ee2a84432800322fe298c2a883e310022a5c527875d00a10bde1f4828a85b721fc4ac8c870cce1fac00d408b925a022a15fcd8525c10aee316852683cb05f454e836714420d6c527835503ca44d414542b384ea3f2a0f2c1e502fa2a741b28a3906b6293c1b38a210da60f8c145c00314c5081e1828d1283cb20bc771817d0bc22a140be8a9d106e0c84858415d954221ec01a40e98576235a05bc31b064a20d40018a6302fa2a74550886522fe25fc77d815d0b1a164c84685750a2e44dc1008a21122602dc22f409d949e02740018a63271e03a441a815d226e071c17b832a82bb05f454e8aa110ca45fc4bf8a851aa24a344728ca104020c7440981ff020b1c0415340e982fa2a749c78a4f013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c54f800314c6014454c8a390362248c55041b1804e2a7c0be806f0bc2000c5318a97011206fc0cb80a10cc6014454c8a9512fe21043d786a90f62373c42581e30f72104418287671c624d8490381ac829f2a5c04481bd037e198c0be806f004e2a7c2f0805115322a5454e897f0eaa1d4c51c8a7518c6293c0018a6312462a84354884b1db2071454d40898cc601bc04e8aa10d5e14a40448a9700a205f40378027153e178454a897f109e212c16b87b10f5e373c10c894d0f4a1f22044c06f013a1abc2a7808900a22a6424d8b02813b009c54f800300a2095454c408980de009c54f805115321aa40018254804f014454c806f152a05f454e802710c621a426a8aa11aa2090468e83b517121f5c5278a6307e61aac2a58ad51606101454d402780a22a64037802701122a14099809d0146389a04ec81900a22a640138089150a04cc0be8a9d00de2a5c442814f15361bdc04e86af173605a451c875504122bdc1184169860a1d9c6ff409d910a014454c802701122a140998aa1013a06fc0d98169060a1ed421683c306da0b7a0b4c0511532009c0448a85026601bc77e816914c5053e44280511532009c0448a85026601bc3e7879b1afa151c77e89f914c60f9c1e1814e82d30f0c6f04133a0ea0382044c06f004e1654354887300a22a6404483cf171102260be8a9d00de014454c80270b2a1aa41208a4f06b60c1c19d821d01120fcca0f86aa811301bc0288a99004e165411486a8804f02241988027150a014454c8d1d1542049c04e806f152a04cc4088309179a1fd46648b9f0b3504ce0be8a9d00a22a640138a851a3a2a8404e8ff708e604cc54d913d10961bdc3dc8b03152d04ce0448051153234740378d330f9e1e6c77e8c9f0f3a298c04189648113293c0288a991a3a2a840138a8500de2a540be8a9d1b9202744bf8d51103200ec54b402780a22a6468e8aa1024e02740be8a9d06a204cc5278e2514c6022454d884b104a1f04013413382fa2a740288a99024e3474550809d105e01bc54a897f026628e477e8a63226e20640e38a971982204418690531cd206c2099c051153249a411f884f02d22d7c02c81331d4902760288a9900de2a540be8a9d0cc634745508e5706a221a404e435180a22a640be8a9d06b60d941b38a4f1472288411f811324e249142dd416980a22a64081c36d047e4a5a04ec0511532198c093806f1a3a395c54a8aa10ce619d404e8a9b004f3b4c0be8a9d00a22a640378a9512fe1bdc08181691472293c183909b10260a641e68203004e45b40e380ab14e905a60be8a9d00a22a640378a9512fe1bdc0818a39006649a45318a751dce05a474141038dee08243aa920b0e264e3c8ad87a9242615ea04ec66300a22a64037809d06ae395a04ec66300a22a64037835715420d4404e8a4f14c6040c004435790e6349a1a8c30700a21e0c331806f152a2a84044867514c60f5484d850a824f01bc54a817d0baa2a72081c23f0fc634dc8b9409d80a22a640378a951cb2198c0be8a9d0112293c019809d226e28e45108365103227640e38a9701de049c6608cbd0d76168a044c3c300a22a640be8a9d060e0d6c0448103093612640d6410386b616ec0778b09043a1d0c6c48102835b363c1d283a302c20a6c4fc4089879e0bdc5f787e280a305f454e806f152a25fc0288a9f011217540d684d506ae0f3c1f483e305ee2a845278529060e0d6c19d822b045a339433a84a524260d448f78ed286af014454f81ad09aa02241e1817d153a221401e84b30cc620641d283a3152e09ec3a386f50892363c41f808303121e6c3f287b906ae16ea224caa100de2a543398a9b0f76213476f879713e22e54169843b09c6239c22444b3835a014454f8089007a2a8444284d5078605f454e8d93153620646c7883f152e0e941d181890e8e020c3f2879b0f7244145ec8de116d906b60d6817d153a01bc0288a9f01120ed472b8a8512fe0f3c1f182f7149e14a4183835b1fee11fc29d41ad80de014454f8089076a2a141e181ad074a0e8c2598d8f220a1032259c17d153a01bc54a8aa108262a6a0d6c051153e02241e183a5032e05f454e806f00a22a7c04483b51542395c4428a8507861c7c4bf81ad085610a41828355103228e40358ff7152e082423f84810dea15fc2ab43b5910a0f0c1f490ff10b245e40dc8b0c865b1cb439886ff090502262648a970112116c0378a9502fa2a742ef86f50e8e298c4bf8b3d0416080c02788a3114a0f141da858a809f1d1c37a8b3d0412116c196804f06ce3f1463d8168865b1d1c37a8b3d0406082c22d85df096e12cc28984770a1e039c32181690b1d0226531830909922a5c37a832d02fa2a740378a9509862a6c53a84c9152e1bd43a38a6300a22a7c2ca84d501122a8477e8e83233a371c5f1857504ba24744428483194636ca044c8730111130e3c184c914c60c2438f913f02fa2a740378a9509922a5c3a38a630612354426a84c309a113560378a9502fa2a7443484d1807a2a82264c0511cd5130e3dd86fd10261cac6c9919d1b8e2f8c360843c89830b4c2cd40b78f363ca4402409d80de2a540be8a9d0bc62b3c89b8a2080a313240be8a9d00de2a542f081e50c8213042ea871f12fe20dc1dc84c31aa200f4028809d016e293a264c17d153a01bc54a86410baa178441b85170b26) (ReplayFast.packedGroup 6 0x126437804885f7009417d4547a49e0bca29dd01f055d14d685c809c895f12bc04e45199a4a0b0a285ce550515030606082b88a131b3c13545039a1a0272280d33d000d13b697f82e289bb391400344d9935a0b92223c4472341042e085830e89ab2fe417244d188c62382264cb9b2125130e3108026897b188c01344bb8c56009a16ac74d08fa3efc7b287c50f8e0b52259c5bb0a7e304c24f44ab85fa2012002c0051ebd050e002814288d700143234453800a1832224c0050c25036600280d8822f001408b4411800a2762008c005002109b6002826c881b0014781440b800a2dc217dc00505f5101600289a887d300142e74395800a3da21c6c00516d10e2e0029290870b0014a0a4381800a2b421b9c00526010d5e002934a86a300149944337800a4dc2197c0052709016e002805a861f001452142f3800a2aa2172c00513250b8e0028ac085bf00141c042cb800a2962161c005158d0ae60028a7e855f00145474297800a1802149c0050c050a460028a2a8517001455d426b800a2aca12cc0050f010696139837900b1053e4f08efc826f113c65240c98c1e18540d280c881ab1bd470b402581aa009401e87d10882343c0a740d590de11043e88b27026e12f2012c45301aa11043e88025004e447401e828b04d62a945288a8715460964532426b851600f43e8911d01aa0094013826b14c229245348c3314cd09ae1458441007a1f4488e80d5004a009c4208ee31cde0a4c1488ee326f2398c332897b04d62a2a149ce550526320c90c4291804a009c1488abd14b6388455a42918c220b2c5b3838d10250a2e01e887d08821f4495e8ad524361aaa135c6f50baa162c899881308ba115c1c5838d070a0e5212cc30f05c905f66a68bdb164903560be887b0fa2096475580d484b305f443d8b0a830f113c9b2417d8fa243c43e8879b09b6198c40c8025004e3b8c2b9860e829f00140128027151e15e43098ac71ca6183a065c0050196206a070c00525d9032e002814f20860fe4065835305c605f46d0834d030e0094420836105163d6c11f826b06e61c745b4844f01c239bc2c5414f87f2032c1a9814f03ea0b8c1cf8c18829f0eb406581872176096401a8863030e0d841d6814e84b30d841fc835304b20a2c17586fb225d09661b083f90756009412c81b9107a218c0a7428b84961f5c581875d225e152c8eb91ea829f00942e340e181c216d489785bb09761f745f340cb87f200940a780cb0745053e0a783f9004a0a2c17382e3228e0a4420583a48523001401283f9029e0a2c173912f0146061c01393eb0fca01e428083610df616bc089844d1eb62da42278fa48517306415080770fc9053e1fc802505160a5c0a7428ba55e09620a7c27b06c2053c897828b02360cda145c187029e44bc41e886304620094148919705150a463dc80ef004a009c72f9145154e0a2c30387970dfa1f5c552428b906e0eb45e787dd036a006a118c0051599053e01283f9029e31dc0de80e103cb0dbc08f4187800a0fe40128027158e08c40c3912f03ca096414b81f522ee03841a98aab26220a4454841e587f207941a9828b20663062145c187225e051c1b08663004a009c771901683cb00140778187225e198c56381e5000a2b1c01280270d26044c5558a2d04ab0394043418784620fe412a828b030e2ec460c4187804a1f9403b81871aca410a145c3f906a61f74662425584620fe4012825504b30e8c19783aa84ab08c4173833684630fe401280a1013e08c40de81b5225e2cac33683a5029e102a118c3f906a608c489791d7037245ea118c00507f20d4c10e8ac715861ee41188167046e35c45228abd0e9e2e52120c7150e3908c60508023057221f4595422f800a206a0f9c40d0f39079e12e894e83cb32cc54841c78fbe006a099c1331a3905c61f7817110b6071c1a582eb01c1071e42b8c1501c1001640a80048367009401341b1838a26c20bec1f32569053e0fa80cb1b41049e050809f0cd902761578a6c800f001c564408d89c213742e5400f845e079c0078c7c81132e9c18780c300160b0a037c3c51025014618682a6804f014454c8089004e4af45504027804e2a7c04e8a9b02fa01bc2f08a9d03ca014454c80890006298c420808d0f861fd41238b351cae293c1e780330f4a2a5c3ae8697184e046c6b88166811b01bc54a817d004e2a7c2f08a9d03ca014454c8127013a373c4bf8a9b0f561eb4034892d043223d410088e303de000c53182f3029e065c04686751b9243644278a4f0d8e069c019855914721e943ac8e93152e12ac3ae85a50d2e2a120a7c1ad0ce60a6204ec06f004e3b8c0a78051153202240138a9f02fa01bc2f081e5024e000c531809d0f9e2a546e78aa112fe2f1441b8ef3056a0eb43cd879d03de0a7414c808324ae091c527414f80a22a640138a9f0f9e141c3d78a970eba11aa04ec3e9250d0226044809d154102260138a9f051601bc42086a9004e02240cb866302fa2a7c2f08a9512fe053c54d81ad839a212a0a7c14f00a22a643ae8089037e06e4a0987cf1db21e6c2fd853710721c720a7c089037e065c050866302fa01bc0138a9f0bc207940288a99152a2a744bf8a97029e000c53181b10f4a082454d809d15421aa43d7884f1e321ec46e7884b04321ee447a890d05e60f7c12c8963043a0eb492d81ac8363)) (q (ReplayFast.packedGroup 6 0x1eb4172917f03de45745f18dc907b60a62271c01104d6210417983b110320b0c26dc641065d10f6171843196c60a2a1a8c841002209ac1a883b190320dca1a8c351061e0b8c1458005006a0ec45a48d9306620bcc33a86730862166c8ae44318aee0b9417986730aea19d40e8909108621d446474431975a15d42bb82e5087a24648d782aa87f34c8415743b1859600441d883db07ba0a2c17182f305ca47dc3208dcd0c322f8c12f43b1800a21321a8c01104d620644208350870f17941c3431581d60eaa01ac0350612027201ac3b1006a0bcc1b783e307f206cc003831506990fe6008826b103200d489b823105ca0b0c06583730b650ec618382ca86471d143ae8322806b00d41618291102201b4179403592f20046179870901c2004404e8035102222141e186450c5a0c1c165839706de3adc148439787c60e8c8fe91db084e368415b43878bb601f2191cd3905150a162de8ea5046100d638480e10022027417186f716760a142b882af006a05261e7812f910a0f0c32290bd074a17942ed895d02ca178403e8e2b20ee0c0c00d80eb084e10ac24a81dd025e16ea01ac2850ae20abc17186f70e120384008809d167600d416588850786191489b896507c617942ed8d8528b100d61428035000e0524002828b05c60bcc191867310a10d5e442830502c6312a191c2f3064619d442843238dee2cec17284a50ae215d43d38bad191e1d242418919123a239c1e6825d09c60a045974285968e0b8a0a4c2e318720b8c37b8149227a0aba0a4c70901c2004404e82e30dee22141e18149050a0ae408e8ebd061d0a1678e858917360bdc0c6c1650749052632285e50bb601f418183c3110a07e41048e2b061e068408e839d1be230445cd414783421f6c8c6411d910a0f0c1ce921d107e1f647e3407985e60e342e991c70571004638482e3006a001c07087a90f4e1bdc1798309031a198c22486690cea19cc03c838705c60b94008839106460ec408e401187060b8c1728283050a0a640f7816d07620d5c0a381490bda12ec00885db086201f427f8d8b0a7a4c9a1c3c3d5070e0b2a03cc44905e6001c17186f705ca00141cb83d5108e0b2c03c8efc872f19cc33a86690cc60c8c141828507170a641e6881286470e643cb814709b612ea0c6c2e30e12038401a8309031a0e5a0d0c5cf0a8a006a0c6c0070f521e9c17982e5031a0fe43e087c307160abc1188571242632c40f78323053206841cc438b8f721bdc384839d061e082478e82b907161d5c38943f987f2001c2df885105e60e1c2b9862f0b223b0c1484387879e01e41878e990522265415c87650d2e173c08d8410831b0fe400385a9070e06342dfd247055d06361e78079061e082474c818d052116a63c48851000d164678f872505710fe600387a90f4e0b2c1ea83f90f1221421fcc2cb07aa0b9442887b90f821f0c1ce830f08a608247a081ef05323bb41cc439d910a35f21cbc2e3006a001c1458397201a0b2a1cbc70901c20b8c37b8035000e00141458e8305ca1ea43d38571055e0e741e281e307f20e5c18743f984123d021cec397061e1d2c7d8439790a201e61b68305110a0f3c6c1842d00f2479c1a6811b03b90c5607781131e1e0aba06cc3970722052c19140bf872e1e3c30b4035806a00f4118403583661c242b982e301c221bc37b8315017e0abc133803501b10c56437905905e606cc317857310de1ea43d386f705ca0fe4157839d062a02721fcc2f3036618bc2b9886f0f521e9c37b82e50b2a216430e828b1c420b2c18a83f9013902fe17981b30c5e16fc17187a90f4e1bdc2ca84490fbe1f7400d81b30af20b8c1728813062a32842c59017013a02fc2c8814703be16a230ec2f3036618bc4378d1d04521bec0df801b0b12329c15c4315862a138430743159026405c18a84f088871d74221461b80be06ca189c6fd0f7a2d92064c31116920c4c04680c88c2b03fc15546138e0a1c0c6508ca50272405c05e85328c1b4eb46158452818b21ac2bc87ab0189181e3ee861e8c0b0d9c25780031459018e12280628c070a7400d46018d063e0c6b7435f8ae20d7a2aac3070aa9032640880c88bfb0dcc98245f98fa61c320f9ce3703e5161e67c8586876b00f41da45f78c0a1aca2f9c6050cbd17c6302865c803f181400f416b8c0a05aa27ec60509f914163028504804f18a401345ed8c4a009a2f4d397004d03ae075802689eb13d401345e58cae009a2f1c61d004d178630d802682bf057c013416582ca009a277c4ef004d176e32a80268b9f1a7c01345cb8d1e009a2e4c68b004d171e34480268b5f194c01345ad8ca2009a2d2c64f004d13e627c80268a8b1a6c01344eb89d6009a27dc4fb004d13ce2798026805700ac2a2427f861209fa10bcbe9042d091e1ad824687030e0449a424d87de0932056c0ad058502ee3b280ba8b3f0dbc6af44cf832a2c6a1b4d34105c505761b99344827315cc09c415386d20572073c02b01cd04960a984ce81f3049407c43178efa0c5a2c3d2b119a900b601685868af7221c8d441098eda0422017c02f0af514ce01785328b3b0fac8ca43b586c20ed204ccd37013116263ec8af68b0b21f45c8457d8eee48f2132c75f04c90be63b082f88acf1df483342f580f60bd22acc1bb0e810a762f391bc81070a7404145519ece0b92054c0a90595) (ReplayFast.packedGroup 6 0xbf4362880b0d9a047c17041b18516223c050809f0d32172c34a8b31000e0abc08a82b91c0a167c1f4418da13a14b404f81b9037a35c48cc8c191c2a0d543c8809c82a3385419b412b8aca275208fc011111e026c1f1864501c2047c095818d24ae0e8c0af815100fa0c0c14684cd0036153c08b415187c604ac1d1818d111e15ac173801b0b9213ac261412b8c8a032c1f1888f240e15ac09583ab02ca06c436585c702a2130c13684eb003506c62b5888f069a0d4c20b841904da0bbc377419d911e067208fc6450136038400881b10c8a032c447811f16ba1dcc182859d1895047e903856b0c8a0b0c4478291023e054413682750dd216f489c426d85fa0bac4034151a40e15ac1f1888f23fa0d4c20c90290b561bba08fd2070ad619140658007111e0a4415785790cf2047c17e93b1186a0a2c3b8826c823f0a441878363240e15ac32280cb111e0d1c37781c303a6106420e8151023e2f4a1a3d20707c6223c177841717a636940de83238eba4272177c56b186a201c8a7875d0fdd04ae903856b077e0f8c44782e705420bbc0fa812b06a6106408f81bd0ddd0b9e17e82e7100d0bbe1df82a104ea07d4377841923f906c6008809b0c8a03841f1888f05220b8c92b83a303620c0c17e82a11b420e5c1a98421036a1b2c00d827516c106c61f1888f085607640e9801f036109b675982b883630f8c447842706da0c3c1aa842b03a607640e1815103624c5c2b5807d051a0e9c177816b043a0d1c36c88030eba1dc414582b90dfa415425982ae8363028c66282e706a60e9c0b593ea82a30c3c1f1888f099a006c3ec85430a9e37f412586e90ee20d4c2de82b901de3dca08bc5490985026e00881170136054444782cb060e0a0c13685a50b5e481c03e830306461d743b9828b061e089c0d8833a8647223c6fe880b05ee5152136c2cb013606cc0038011022e054440c82c302da0b8c13683cf06460e4c1d08290889705942e585ec8727223c0ed83590726006c2e5818d0dde15ac9034393807e0ae40ed888f05fa05642b59029186a4ec42f58745051632e415743598aca17243774323813606cc00382cb04da0f741ed83cf0022045c0a888190586223c17182e5075a0eec30c825f0a520c8c0ed8ce3031a006a191c88f0646006c21881d305be10a2191c1b305fa109c16f89ed07f109b6008811702a2026c40c82c305060b2c0d9800702da0b8c136883310990a0e44782cb08a60d643b98305052237f417b8c2a84db0c1c447881905861eac3d683a106520a440ed815b132215c413682af0b8e1bb20adc7030505054604d8117002203840a6c5ad0c89026e04d814d0585036e44383c3107e106c18191a3101637f40ad86e30193338c00d409b8ae6045c1c182cb00220b8c17280370f5a18dc1c9800701360c3c225861911920c8c06d81d3213a032206dc2e30596045c1c18573006e1eb431b8393000e026c187844b05ca186446483230022131c84e81970622036c14884ef055e19e4308860f02a21e2c88c44efa13a20bc7ed853c81b70b9427780db057105860b081c08a7b0f9c44792d90bd615ac37684cf0be513fe1ed825e89df18dc58984e3997e0aba263c2e305960e0c2b9863705ca0326064828a894315b467f4485872a1632225c09b0596114c18383b187763b920b6c011111e00dc17182e50f7200143ae909d100620040cb83030ad612d403e816d0c31026e1d882af006e1dcc08b8011013627b45fa801b08631dcc447830503a630d471a409b806e1dcc1c981170022223c1828fab186a312c9038ce3013607646a543b187260b8c00386790c6e15cc1658289860e0a243074393822e0d8400843518b7a345c1ca4117822e0c521a1c35905210c5616182e1800602720c1c44b1e19045e008888f022e0b842068b3b0b5a20fc93a83cb102615c415785c703ee130c2f6840909de13ac7ea818306721f6c94242f98ada17d41a142e1905e47d2141c70501cd08e600182c2829b20642b982cb081a26420a5c393072205340a587890506078c428867d04bd06c61e7842b084e076c16f409b911e05d43b983050c62016462582eb04e500d63ae8484802b1adc1574011802a001c1718035002210c40d94011802a001c008826b0eba21f4708407985e60e342e98231076e0ae200ac351002209ac3ae82e3006a005404d809d03622fd403c8573028e0bdc0ef81650b9e084625d85ed0a3e2f420efc01b05c20d1418a41c58cc6173c0d086bf1736154c2554147984a051c613407984d61d740d88bf505e601e48fb87ad0f560bdc320806d0b161634148844f076e090415c81df08a2039a0d8c26b10820ec415784490ae2069640987851095026e008826b10820ec400a800880bb075402e4015802209ac42083b1002209ac1a8876105e60b8c172801501360abc8fb84c703620b2a04dc3cf13da1d845fa804700360b2c1ea809d013608e40b38c19093206d40dc85ba81371d845a6873f0932026c108816681370c140d2809a802b09ac4f6876123ee10f45fa81c500360b2c17c823f0236005221ec449109d071617982e5038a21321fcc7731896200c1768dee86a300441358819002209ac01a8351087a0b8c145884107620fe427182f3058613fc16583e306da0d342508c55023604640d08c19003613d40af8495098636ec22644ff8f56))) (q (q (ReplayFast.packedGroup 6 0xc422983051a26294443485df06ce25bc212842f079e221452d8bcd174e2f1442680030f5e1ec46e780370a760c043dc8a490b2e0b1471b83e714aa48dc3b3873880630b2c28493ad08a60eb4025876714aa1bd40b58a510dca076c0188501031a296c43290a3111e076c0ca86630ff61bbc2f5856510520bdc68c419585962194672418d911e2c1c1e193150ad64db46a790d303ed00c60188565034505ae52a813701820b2c35a818d078629240b5886914ba00f429d926d136905ae09b80c102d6186c52e416b859604dc0608a5512de2f8c6e3919d04be228c027404b8a1204dc06082cb0ea6114c1aa8305032a3fac58383c90aa615ac8c08a510096177c0b5419588a60c141658a5b031a2944372888f1bfa0bdc0bd418d94b60eb4165886b0f4a11ac0018837149218b4319920709e6009c0b2839f220a1e7a0b5c45b096d0086620802082a313e43cd413785964eb409b8a5102a21404434845306aa05ac2be817f0efa084c02a830504f207c43188805110a158c2b48a5b22de042403e8d6303aa10941e0922e82d7114c16593ad02fe0d543be821300aa0c1413c81f1230247a44ae816a82ff084c3be830505d61ac43ec810882d705ac1098055060a1df413c81f11ad2158c0848d6314b60e8c0bdc003149105b63be83050146158c7d486b082d7084c02a83050efa09e40f8888517fe10bc6d98d63039e2e6a0a8c2cb275a114c182877d042621f43358c0b198a360209bc2cb275a114c30690d1126e1a84109412d82be009a08fc3650215045e17b83a481c316b426140d98c5a42d42d6409b81360b8a05fc1b506a5026e6c9828a80f701ec03b85f2808f1d7434b4011817e0044447809b008e036441f82c301c21bbc2b28d3708520d541b782ee81c3011c00880d903b6047c04e888f107e08e206cc0470022223c04d82e30c5a03642d6841b0cb615cc18180e1022e074c0ed86e305220c6c5cd812d084e0d541b6830f01ca12143b8826b04120cac184809d12ca42f400f816b051a092c9f58726825b074c5cd828b0dfa0f8c1fd809c822f004406c841b060616b42b9809b008e223c171842b07c634dc04e816d24120a2a070c88f101637f4371826c81b318b402380bf0022223c04d80e101b205b43ae909d1a6e074c970842906de0a4427181d30eba223c0dd811b184e35c461481ed0e3903660708047017e0044447809b01b20ae408b8585025a04dc4058c4b0dc6100209bc305060638740a58fd905220e5409b412d8ee638747ec8291072a04b4181814b026f44e4161412d8ee60c3c15c8e1d1fb20a440268395111e03941b18239013a0f8c21581c30259045e171828b0dfa0abc2e08137022e1dcc18781510f7205fa0a8c88f0c3e40440038e05029716942d7807c826f223c2b585650dc634dc21583030ff201f430f85af1c0a001a08bc28b055e0b8c37e888f1016200418287b902fe0c3a06cc0e1017e0044447809b0ada1dc408a90d110160bf406c82af066e045c2c287ee822f3eac2b6862d0a9a04dc09240d98ee2223c2b6880b05fa3eac8688057022a16142f3817a808f02fc008888f01360364023931501c2045c2b687710bce202c20e86f0822f4c541618117077e0b8208bc195022e38747ec839505224c54161807d2272169208bcfcb06da1dcc7d5819d00b237ac03e40478136036405f8011111e045c0a8814b03761a5c1f681d30236011c3778d71184e15ac0f6902c8297054406c80bf0022223c04d8585031a052c7e5836d060a09667d580590476312a0c6c3eb080e312a0a5c0d901363a6408f814a82a3045c06c83ad0022026c3b98771061e38747ec8291023e3e5404e414b813a0a4418783ad1f29045e04d80d9017e004444780e104d62c1c0fb856b03a6076c2048419083a1ba41488339101616f42f380e517360ae412c805918aa3b148f4857304de045c66240d9817e004444780d90aca05440a583850dde0384204841d160e365419c93a50a92149a0a8c011017e036405081510136181c00382af032a05b414580050646063498a80e0864715944478dfd10020c14181854d00fa16942928679024a06c64da82b8831b1dcc3b8830f02fe0ae20b6c0110aca223c3ec91a510021d74070415185c6103437e83230515036605f809b00220b8c06c840d0dfa1bdc3818705051605b431691f70eba0abc3d687ab213a05440738ca082db1d74447909d03a6385420540d9855e15c404d80110b0a03620a5c88f0dde0e1420e8cfe81b3001c15780bf01360044741809d240e03641488cc7023d03662b5888f0132076c602828b0dde0ae421985a4817f004404d82e305ca05b4070826b00921e9c3d4800703620abc2b88347075a0f0c04e8309031a02fc00d8e1523320a441aa8c44817f198c29485c901b2052c1c780be868f223c41f841b0da21b348d283030a9e09b669b842a8363223c13a83eb05fa06348d5883e831b0fac17e86c50522039444783ad07862c1c04e856b04da4c649af416d9032004404d85850022026c0c687710eba0a2c0d883eb05fa1b141ca809b058606343b8875d05161dcc18781b102da00442e383eb05fa1b14148836305de18b462b42ef8522047c5de809c82db001c0b682b905c61bf40bf82ae83630ae4331801104ea26d4157418d8136004444786a31a6e0b0c0c681b10036) (ReplayFast.packedGroup 6 0x171c07085ed1f3a25d41bf85bb0bd625221e4c5591496294c52b845b0dee1d4c2b985d90b1e1c4c18f8b3a877f292c2198a4c874f18d4073439f8ae620821cdca5d10422b121c9ccd1145d0e3e0d584c086ff171c2d843778c9a204a1bac5c70b690d3637a9112869715c44268cc9133a13021a1c64d168d0ce637c80e68603039c19542d78cc62d42160c0e701ba3282147c5731f890a0e00d81650bd909c62b9845d1f99079e0f387c881c3171c070426b88a2138423a844480a30c2c028400d801a10ec234402789e605ec01342458af219e48a84235946e484435b42078f52078a0f2c985109619a454341c9a20a1e6c3ce84f7051e006a0dbc6650cd22a4a0c6ce610e6504360248ac48213213c3e082d71992166a07bc0ed1095034627c84c2808b0f8c122834b03ca0d4a018c023014613a4150401589e61e82002c453021a0724182804501a2001474481090efa084c358823506f60042002c1c9008a03442248015036614042298305021a00c4084877d04261ac40bc823510c6212c1bd80048063072402280d1089200540d9850108a60c1408680310f7209ac07b9104826f073c182880b2082182429181bf036e12f207bc85110960f3c4318dd68063072400880d1002a06cc0e4801706e60b0c022844905e6140415782e5021a048c018845306721dcc28487af1ada1ec409b8bcc81a307241aa8453021a081c0ed8015036630ac0c682c301ee223c2d292ab06b20bda00ac1c9002a0b0c00b826a802b0114229830500620724183810d024600542808003013a09c414180d102121df410986b1051608d437e837b05c50a0e0e4810d08a60d541038c2b05060e6c17b8b05081903461578679105e0bcc1b98e890c6637240684271839200c402282af0af2264200ac305004a21f433580fb0ee6103400a4045839201140eac025002101160ea8453060a0724086835504d6005c16183010686081c02293170ad603de90382e0808b17ac6158207060a44143e980450d2a0f9c07b85b925b24aac16086a70fe609c21a1c1c908a604340ea826b06020a2c00b82c30a020b9401882f306e60d0c19c87730a122f8c3d78dcf069a372414c87b103dd0d9627d879a869b0f6c5e34339860a0ce44024343802e0dcc17982c30f7244143e98003039e044404e82f7068607040b2866908090d0e1b9866308090ce600b82c3060a3ca419c855f05c20c1417b879b220a1fdc6eb43399e5241043fb879a86030c143b3830106473b5c7188e731a7d0c063b38305185646ec20f8b9b008a1a5487d403783b600dc17fc18d18550bbe442840926da100c41f8fc71a9d075622981c9021a04240bf8213090e1e7400840218efa15f403e81d500410a3658282950ffa0bdc2f18e4284f3190c31f83bd047a2402137cd970e5a1cac116858084db17ac0da426b83920042121c2ff077e0a546e9404b89f21ff40254239a1aa38dc3cd84f909f613cc17b801b0377481c03f416d83761e6a067c1db0bea033a084c109014205b20e4c35b0061071e3cd91bf037713cc03e41b584ea2ca20bdc165220a07ca0bcc17f1b6505ae44385ad107d05469418d6b053105164258c810d7d04de1ed83dd0601043601893ad0685033e02a8ded1c1a0dfc067848d09a103060868f9a804317bc02a80c1026e051400d80210322322a09bc111018317bc706403188a60b2c9d68031060a1dcc0608a5d10fa19ac07dc87d060a36046fe81c68183114c0188773060a04dc4b780fb14b605ac35a80c10f7220140bc8a5502a2090c2b781971c620734235417982d61ad409b845300621dcc18280c10f72201479487bb0f3611aa0a8c45300621dcc18280c10f720542060c2cb02d603ec52d845306aa03048c1817882a3201429f858681830b2c07d8a5b166a0b2c9d681cf026e03040b585df01f6296c432836702a2006c16280031b9e0ddc33a884a82a30b2c0b580fb14b6219422980310ee6054452a8bf5192a14ea0a8c13701820b2c0b585df01f6296c43283670e9a36440018dcf109606ac1bb82d3191e11ac3e9815082f30c1421283ad0d6a0b2c52d886527be20da0b5c2cb01f6296c2298031060a4eb41aa8a511a260674903817a81f72064018404b829613e42e484c2806f221c9cd82ff1af100c601882cb0a124eb42298355060a00dc52e802510fa19ac23580fb084e0fc400d87dd24fe06cc68984ad19fa148c2f8403785964eb41aa803108a60c146898037095a296c0b593df009505ae1658367275a0d540188453060a344c52881370182177c4348037095a296c0d181cf03aa05e40b541a38cd218cc1ba416b8a120b2c09b80c1275a0d540188453060a344c5288869006e12b452d85df06ce373c3d7896f0f6207bc46981c91eba068c0b58ce483471424165813701824eb41aa803108a60c146898a5110d200dc2568a5b000629242ef83671b9e1ebc4b787b103de234c0e48f5d03c622f40b586c7109e1fd42a983df100a069c3b38a551b2635bc235853b07460a5414d807d0342065627984c282d725bc16586630cea130c2cb853714a900de28482cb026e03049d683550062114c1828d1314a221a42ef896f0c5a012c0e181cf1eba1b0c36486750aa605ac5ff8a5b0f62373c01b8597220a2fc452a416b88a60c141e7841518b22132025c509059604dc06093ad06aa)) (q (ReplayFast.packedGroup 6 0x2ccc00d853f19f903de6c8818a81ab492c98e80ed007a20bc06a818110d203dc5578ab1140205248ae40f790d203b406a924b000a2dbc07b884d0cea0f3c09780131a9a2bb41eb838b14a906065b7800515462a945538a7715d229445ec87a90f4e456c183847701ce143c0c0832881ab364406a413380be0042070c31702f1017e0328081015600f40708133032a2ab455b805f15050656055808100ca04cc07080170f060782099c0e106f200f4182888500ee04cc0d08195160e12b42178bff070e073c17781c9220a044c2598cfc83c34c740a091370256062e5518aa516aa4da20a0c12b01ab0354551412b90d20fda06acaa501aa2942032c081015600f403280e1060a1df44428d95160e36cc625883f16620bb44b440e1860a1df44428d95160e36cc7f5910518221ed46094065807a221403280071506189c517920d06ce0394316849c80cb0204149838d015604ac070801100ca22141b68445028206842da85b112ea130c25d85e51fa90196055924b000a2dbc040818b15462abc5298ab1144a268c97488691eaa0e8486b919315da01920c5c0ab24962dbc6488081000a221420c81a102c63534009881322b6155c77383c5041605bc0f18aa7003a18fc84640e18256020407080108257020414980ab025604cc0d085b50b62106408d8975031504ce3ea93b31e524bea095c017010203862b9838d098e11bc53b8b231d89020604081db06f217ac2bd81e081033eac01e888501020384517825506ce03942d6849c81c31354003408182663eac0558305110a02041b684a5026e0a3c2d680e10bda25d42dd859d073a3f54095801a851f020405581331f560e5406c888506da0e741478309095d0e761e18396851f15cc1b68fab0022492c6488b6f051e2abc5588c8f1d0608748fe8a66851f00442b98fab090e09c42b9915b1d060fec103864514d103662b9913e810302ac7d5813319220e541ee85731026268c6a686450c5a03642c5845b010104ce7d580ab060a07dc09983dc84ab189c1478a2e83ef0c14442836d0b3a04dc882801b0aca33f209bc1d307da10b2099c395110a0474099910519fa1e6c2b5856509fa25d493a85ff0dba16da099c0a106fe449a08ec005101a203c24680e507a60ca2055c1f70ece0c14442811d0156124c6ca8b0702662e6c40491090ac6006a099cc110f6a104208ec1f709c60c143b384e509be04cc44282551fd604741ce8f291a9a1ee45cd813707922adc562839f14b90f261e48aa314a6299c434890e879315cc5a38d91154d095698e83050ece139426f829304aa137c1e4425589322a8c12a8a24893315cc2748e1714a2095450c43c98ece27b497b81a1093210444a4821083ef138c18287671f56139426f89ed17ea09d400d81d306a209b427583c9144a03940fb44f1878613be17b842a83ef03640fb44eb83a616b40fb43c98ae613a470b83c889d31bdc24344e586da3e0402c8c3089c7004426fc8851c5113562208010898f2a8c2638a2489a32a9451384c78c5e33421dec5d5080909e61b3900280cb0ac441782791de6097c47e8941077a01943db44c19a6e14c225ec3e3217911161b683c307c625946c290bd0d0e1c5c62a82a086930c2477380e518860ebc1a44435a596389203bc3c300ed03460d080d0852b2774514403b8ae2372401d4283848e0e2a03bc29526fe03440d08de122f201dc0e340d181a20a0a20cc5b10b6a25d44a484ba825b16547128aed07aa198c20c4077878601dc0af812d088a13e421a42958bca176c03e828d852a0a3225bc7e305ed038e2de8337072a038c30144a58b3a09d2246ca27144a388450c44379dde204a1bfc88705ee12320c1c8870b5a03842e3837f0dd2146c0c143d381b23c521ccc19b07123fba067c379019d0d0618486791d064d3c2008ecf02721c1421b81ef09e2137c3ca834107310d6e1ad867907aa0c1c188934f080204e4428937b08aa12c43e083af07a5127635e883e891b377420d942c890f00747628a7c8303060406e44858b3a006a23aca53133a2a22235c5cb032a49d222ac0ff22a903a602681530252072c07a80e8811b147427e402b8ae616342c58efb011a1154015408d8ae63bec2c682a7011a2334847446980c23bec2eb41059d4204144094453863e295a21acde10d550fde31781fb8cd215cc5e2849d03f6162c30787f51f2610d427243f5887227b44b043a982f60ea42ed802687530fd490183a507520fdc14a801b00fa13e42f2812c888b06542f685e500f910ee2ea8a5087171bd43a38be322b60e2a213c6630cea17b47cf912a884b0ea42f285db28d907ee31f81fa80c315cc03044218baa2a9a18fc16f0f521bdc8ad83c510260c34017858f063e4b1a030c58d00c2405a20fcaa71b262a92033c4a500cd1066742808901de048c20841958bb6065220ad1ef0a710f1e8df816d0bca0f1c0af85ed0dae0682206c4d512f503f607e825e8813082c073426b86261bf42b9847d04d626d49ce867b03a1101e3d387a91dce0f140f14405841215cc37b8b4706160c343d48713080200ba143cf1726c9081e3dd87470ae6204c8ad87a90802081c1868c8f011a22ec1438b2e840f10041388206880315cc31c920e87f718b420d80d90b160a8c22b80e687e33a0c53043eb8f72045460643df8ae648c21eec8830b5a) (ReplayFast.packedGroup 6 0x259425e8d8f01060a6c3cd8cdd220a092c92f40ab81562adc556864d003246da055c78301562a8c5328b551dfa15cc017931d1db22f6c55240aba3f214d409540a78f0601dc1338065006e20bc0098efd023e02040178ab713362ab4037ca4709ba08249058e6900dd00be184811f10d22a8c51d87550412482c81e881306563b3c773938f0df200bc43c80e6810316f41c6828515ae044c1b780a71d3101de442807701020f0c1f18965097a0e741b786cb1b0a0d4c671842b03ea0ada040c08100ee01945678885066200dc05583ef18e644741268b890ae61ee43ee8197192201ac2cf84c709a213644098d1f24220c34421918b16a60742055c0b301562adc5498ac50c9a0d3a059caa3154e2a1c5aa834e81572b3c01b8869036e3bf45358a610af204240f2408180ee019401b81b3009e004c77e8309010221a425f408195462a9c88d8b4680ef01944428037004a01dc02f83c307c6259425e8d8f01061e6c66e910512fa02fa02fc573159e017c55b8aad0c9a18bc385405f806e0184532805f1df90186567803710d23bf40308a6080ef00943c18065159e221401b882f0752004c77e811f00be2adc549899b155a39bc5238209050e1174037d2131d9e14e202fc309006e047c4348aa314762a1c88d8209050e07fc22e903d1d9e0c02027c88507860f8c4b2839d02be05941b781dd0c8a10ac1818386806f206402f804f00de01dc01b8a93149a110416d83071cde44fa01bc07700de013c0408579006e031c1da808985b6353489f40379f56005c220803704a90206037804f00be06cc23080f7029a39bc044407780de013c02481f70102017c549857924aa2afc56280ab0c9a2d22037c04f00be01bc03b8a93149a06cc0128eef1c2d01de027806f00ee02cc2bc888500be03641da8d4d227e3474114816923810366037804f00ee02cc063c57907362ada059c88500be009417d8aad157e18bc0db8c93136a05e4541407780de013c182888500be06cc230800713362ab452e80051cde01dc562808902c60364059811d157d02ce2aa8747232502261a18ac480ef06cc556899b000e0bec03b847114e2155411683d1175501be027830500be0db40598a93009e017c182836d01664954037857901123244055857906ed02ce4428cfb07de36e41264089860a221400b802501662ab4882862f07da375c1c9406fa4aa02ac027805f036611841a68470809f017c4208065009e01bc0448fab006e0fa400280c70706053406d8573192203844bd8a89151a081c54540db8ece036a070c67907d242ba063c04f01123eac4208037000a017c03780651a9a03844bd8a89149a2a345308eef14e6287c3a9881318f63a1486b8573018e1e9c8ad857504fd038607086790af201bc0448fab00be2104027803707d2353440981330dee24c2099d3cf14ad03860378841009e022401b8fab060a221402f85ad1a9a0a5c5b9876713da0cf400d80d58b9613aa030c67910d218bc5ce8bc50fea01841be88cb02a1022602780e100de0194182888500be02240b180d51516036408ec7d91af903661e184f105ee378c00d40d580ca013c03780e101aa1d9c2b880d315462a9c37b804f02ad034e337886901a63fda06acc91133a2952044cd4d0026022406c84371a9a204c37b8a5701aa2a9a06ccaa314a621a421a4089800a2b3c88d882901b221a41ea897b1512389433a867315da426c1a4808881c301bc38f8c9100ca017c567804f10820014070840d023a0d5c3a2877d25ea06340999213063e2a32099c71f10820634337841306d10476002840d1022446c414857110d22a2484d8825071503864208d4d0026204c88d882901b221a47248aec80df013c0328841110a017c26f80e1151629542e1813301ee385c037811c8267017c26f8a8b0b861e0c55292d310d23894534812b00ed038602784df00ca017c0708fab24962dbc07b83bf026605061bf86450aca1f4c8d241338ae600146a68013102628142e8822d0cf2158207bc5ad02d6075c23583cb220a05b2070c4df0f06013c032805f159e0504032805f009e001403b8d4d0026038488d882901b221a44bd8a891c4a19d414140e180ee004c0278d4d00ca017c26f8305110a03843be8d9502f22c1c41f862d02fa0f5465740e1959e204c37a92cb1935036688d882901ab19bc4348e24809f02ac06a9255009e020407080d914d1038606a925500be013c0408573192202ac1f880d524aa013c7d58081015610cc52f80d986120362040c885060a0db409b8fab00be16b42ce801b0aca17241c2404f80ca035402f8acf24aa210404080e1009e2e5c0768e490f7615c4243408180be02ac00992551922132c545404f8e3e324402f80ab1082004c070808114e62a1c4bd8a891a3e45b44098203009e0f3445240818e3e492c648808127a503862ce8305110a1df462540d586da0c1444280b3220a0fb42cc842c816707dc1828885100e36cc794879a81570db41e183e317fd02063378d1a80df076c17f817480cb005c008405f90320204055803d060a2214032805f1922038406a8aad000e2adc5418627263a492c037811313c205242b980b280df2b144cd8a5d060e1ea459e87a70406143c321806f02dd0356040888500ca038409980ab00be03b418280d5022644dc4f080f7029306842dd8e1523ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1d140358177173615b412d40498dee456c2038e828077007c000804f007601244c3816b003e053400986b5105e0eb4583850706123b3c7738327065207f406e80e7067e3c2a027c037023d012600f814d002608246a283ad02d500ee2d685bd03060cdc01f80968003007c01b8001009200ec52383b505b615cc908913e8093000400f8ab70ae60ed402480888077000400f803b060e0e7c562857305b644fa01dc01f0076043452b403b8eaa007c20285dd0b86013c01d836114ba160c549404f943201245174001806e013c0008a3d073e2902000c04f0662001400f8887006e017c4c38ab1134615cc0008a67078601840ed8ce301062a242e18679227e01bc0bb8a7916761c0c382840102724dec22a90ef09620aac0168299064e088c1564061803e0f0c19889a3110e00dc16f91db227e00bc2b287d9063500be17b801b03a610a2000c987003e2544557800100de29e42ec8b3b0e0a1c0c1ea802f08023b3c22c8bbf140a3a1410081e3044603f41534001930e007c35a80011449017e0278331000a007c443882f00c2076c02f83830786338c1048307010615cc41087ed131e09c40c2408383b6221c2f5826d0aca2ed418d405f803e013c0308331000a353402f8a6b0ae60204276806f227d020610485730eaa456c74182711d9e0ce4195406f910e00fc2b68765169d01861cf829480bf0cc46a68c38809f007c01b804f03b6017c51e8a4114621bdc1b7857b007e38747ec86450469017e00f804f03b6221c01b805f130e2ac4529836f0ae615ec01f8e1d14f23f642ec8a8906820e74533405f803e013c0ed88870eaa017c1e18ce300c201bc2028a5680df16f42ec80a9036a0a74525406186de0e5a02fc01f009e076c443803700be295c535811f04120dbc184857b007e387453e8fd908b62cec1438eee80bf013c01dc01f007630e42ec85c31a9a0c2452f8d1f06de0102027c03700be28f452086f70ae6204c9088037009e285a02fc037023e007c02f8061156229ac7e78a2880c3007c02f8061144a0f7c50d4061803e017c01b811f0d6a01844c38a6700030c2407285dd0ae6334431c86351d46163c767832b071200b44698fdf000203c40e582c880bf01bc02f8a2880df221c02f8a2514321d5425e840524ca038c2b682e680c31d542ee840480bf15cc027ccd10c5a191201dc7550809007e00f80170022007e40c801e805f15cc1888ea30b1e162c76783a6803f221400f8005006e00bc0d9805f00761e0c027806100263bf44348ab71526266c5238ecf041220bc143845708ba1482030c3c302f61094322404f80be2b3c0178885003e001401b8aa3130628ec5438a51223608243aa830722b60c9c1d6883f0c5a0e1c15185a08077017c01781b3003e001401b882f00762adc4cd8a5d148e39bc562830704124a9431e403b803e017c5678037005e06cc02788690aa200ec5448ab114a60e049658571196219c423a8247087e0c4407f92830c1500ee01b803b0eaa29045189293146d00ee0028acf0aa200dc01d806124260c7a01dc869151a295c337803a80c33d34104920a80bf00bc0d9801f000a00dc02f8019071a4c7421d91c700c202046a685351dfa0f5443491e10675018601b84210baa2a8c51d90f31549017e01781b3003e001401b882f00be1e0c030808100263bf44348ab7133601ba040c3c70e3604ba030c05f110a007c0028037154628ec52882090eaa0c1c9058557064e1bd41d68aa5107e3b643168ae90b15017e01781b3003e001401b882f00be2adc4cd8a5d148e1374562830704121bdc9058e830c79017e01b801f005e06cc0278595110a21a477e80130786017c09782f70a8a126c0d785b10b760a4c0988135085e0c0c1c3864480bf00142a8803700d63244030805f1026484c183845280bf20442ab805f25dd0186648867e80bf15d42bb886922b6482c18f87a70f520aac10486430a1e246451f8ef308b6120c4f8404f800a2a8c51d8a51154e08243aa83070dee155a017c01f000a00bc5678573009e017c1da80251a9a44fc68e82290fae0f3c1f986ab0a52152c31788131dde4d9c944821d17320cec529405f809e00bc442801f000a00dc4178061156e2a4c4cd8a5d148e0c1c104862f26ca017c22e838303090186027802f0ae6018443483c30c8a18b486d404f805e2b3c442801f000a00dc551898314762a1c5288755041210141838557154e456c37c9045004a4dec1d68aad00be20fc33c83830c5a11a2017c04f005e01961c691c7263900be027802f007a00dc04084dd00ca18bc2b98ed90c4e162a040c02f007a007c01b88691dfa04ac2a8807790d219a442587c10fea2dfc3178573010e0df480b860f178a0c4405e84e10c15013e01785d5003e001401e802f009e1e0c01b806b105e2dbc03b8ab714ba0c1c2008271082901de01e802f009e1e0c095404f806e01ac0278065956e2b141de8a46809f00dc03588690cd236440438043172e03b41de801c805f00f400f803715462944183802f154a30e455380ab0f9e43541e18e3703e6092425b83a4805f15cc86e801f9032221403b8083005e0f0c1f18965097a44dc0278d8519c610ac18182a11b42497c00f84cf0c8900be041807704ce019401b801301023bf4017811f06122adc5628a4709ba1bdc10d408380ee00dc05383c307c6) (ReplayFast.packedGroup 6 0x239494185b301b6294406c8e61154e1bf43d68b49069608047d7805081b733248bf847b133a103c0f540d987c605ec03d83ab0f721e6407e884a811705b4033823100160e0c182804f0ee61c2404580d903ae038c05a40d982da08c420687830256036409a811d02f201cc0a48bcd0fea0cd42b040d98c8220dc0a283ad0cc6003a045c00b00ce05b4118840d07060cc41f180bd03ae190424888371de60ad45458a8d075a0eec0e787ab25c201a43a681c3011502f61f18783025601ec0bd87b915c2212c27980fc80cf05b40058067017a2a9c730898302662a94027841f166a06ac06c917f0f561eb411e81e311ae072c06d8a51060e11ec5a483fd078a08ac5d640db870644dc85d80b31646452a06cc383060a1dcc2ee931d071a02cc1bc86b102fe028c2558569004102f60338133154a013c3b980bd0062294423d882500be03462ca817b0b4e0f3c03d87d503420344083800e80f705eca09879d0f36071c1b2829b09f20f0406d403184860f8c03d80911fda2c140189206817b0e0c18285dd263a0e3405986b102fe425a033c595060a013c3b98709017a055c09a8be301b2053437e8d932676457433a83cf022e0524183909b00ce204c12e8c8f175a15d448e874d0905045e03d80911fda481c27a849508ca113206cc5d50f0604ac0bd80d90cc6003c2f681078976147c90340d9909605143dc862d01b21e7205ec5d507060c140718641106e05141d68663001e024405ac641106e0ad42ea8ef3178a2e2c8bf85a303c2025437e87bb22ba2d240db81f70b3615d448f82cf18f902562ea8b8b0c82171452b8517231e11ec2c980e505d102461f191370179003e0bd84bb09f2045a005c00f0016014c0b682310612000c09a811d02f23e1c05a884a80a704142488a60801f108c099400b809e1c24029825302da02540018135029a05bc37e85d517c6371c8ce915d15da003c048825704c6058c3a688df118e229c005812e812b05b40b481050a6a25cc5348a6b178a1bf40db81ad0ce607dc41b915d039e245c12f85a30e9a0b4c356881280a705b40278783060a1dcc38480130612000c09a85d502562f8c6e3919d0122095c13188df119e231c453809506da002c05b87d3220a34dc681400b84a6128c029800a812b05240b18e8515da2d6404a400b861216541298331062e04f4621827919b60ebc083800b041907de6e78618836f373c0db41f5954a2a9c2548a3a83e7053469c81ce83cb295c2548a3083c3373c55c8a55036f1eb43d581b703c50776334863316fe1fd41be41d782da04d40bc8d930299073e8ae8d93071e323a0e6d1bf07c9072625a825f07b621320dbcdc9039a212c426867309fd01ee85d859d23110006000807a836b00042f9419580021812065c001019506360009460815b0004056418b80024df20c2c0012645060e000835c8303000428c417d8002142a0bcc00125a905de00085fc82df0004989416d80020dca0b5c00126a905a600093e482bb00040ae416380024ea20afc001274101ce000807282af00044cb414d80022b0a0a4c00114b5050600082c2827b0004516413580022af2099c001155504c60008aca825f0004540411d80022a42086c0010cc104260008a44820b0004537410380020c52078c88f01e1038e33480e281fb198c25d40f9834212ea007c001157a083c13188e304ba249c56193132676003c64740f780020c241838a6f14b6139c06540f1a62e13342b58a0881ab223c88288011006159406a40ed94c200cc52640c181820dd2071c633028903862bc8679130a2e7c66487f503cd036e03f801a8077076401d40d98536034206ac2fd0035031e2f481c0817f15cc08240bd857e495a059ca23226e2992055c10300b208fc26483ed2245029e1c683170461024e320831920a502260008a6f0066296a042c88f03b6499c159408386120c1c04e9137059502063248459241901be1b385d922fe45646688fc510261144185830d00a20a7c10083b9042d01ae2ec857122b24ff423e917f06ce3f1407a8451053e03e40f1840f0125018666481ea80bf15442d9404f800208ba024c5c71f8500ee1e084ee806f223c182836d026e132200fcf610295005e0b2844b059a052a000c819003e221c01b8001088203dc00b8141009e01ac01d8a3d242215cc02f862d262a106c0248cd10606285c042842b1d56100c04187b5146e4344199936480bf007c07b85730282004c443883f24ea0eb4283915b1d06351419486f9081100ee00f88870002110400b804f0282004c07b805f156e15cc01d862d262a106c0248cd105460c0c5298a25010a10ac755840301061ed454490d126ca42c453c845908a2039c10f8a048077007c2208ab7110e0504009801701ee20fc93a803b075a141c030406b802e00dc3a2813d00d501862de85730612261c74184011a8a3b3c1948f8d040207f406f8a25054e17ac21f8dbd1511017e000801f0282017c009404988360c0c98a8887010a10ac02483ed0dba441418d405f803e005c07b8441110e00dc1c18309010216f401d931508360c0c042842f08563aac024936d08060b7c13687b521a2025a024c887068e1bc42b28d368077221c41f92750ad640a437481d3098a10748a7801a8003004400f8887006e00040a6801301aa017c01d8a3d1482042c4b5804880bf)) (q (ReplayFast.packedGroup 6 0x19e44787710ada035425081d30b960c0c033406d9f5601b2033c14b0ddd016e027800b00c2016c0338157026a04bc082816f029a1bf43a683091d0615d42bb872d0fce08740398e1d021205ac0e88fd907b204f4428819f059101ce030888f0b8e1dcc182807303b617ac1bc86ed20ca052a039c059027a337c1394067809e002c030805b00ce01b60018a69146612a45354067860a013c3b9800b111e360462582ed05d630ac02c827704e60db40fc80031a9a336c50d405b809e002c03085c70d6a016c4328157026a04bc082874d0bb23b9c0338e1d02123b3c71d81491fb204f4164804d04f203bc0cd85bb039611cc4698ef508b207ba033c1050612223c3b983050bf2411c06a880b03a609b409e80e519b60ca40fc83ad0e3a10ac22388d080b7013c00580610b2a1ad41788135025e04148ce80651c3a042471d805b0292169c7ec90d9059204f2032c88f0ee60c146c080d50f72074c42683cf02c60db42164061911e171c7ce84a10606052a022c135025e04740b78371029900ce3a780298e9a28d2011c305033a223c90383f88033000c5348a5f14c22f941b88a6a8017008c005816d009e00a4011801905e6001c0a0804f00161d740b6830500f2038a00cc023009e002c0b6801900533bf404e8027811a004200cc04f00320042011c00b02da009c01189830266013c03385b28047009c55689830266013c005875d02da0194001917f14ca00a40468095154e2a1c88d87ad199207ac16282470fea294433183e300462e6c022801b1606029460c402382ca049c0118210805304cc032800314ca45fc4c1875d003200cc553806d14a21eb4543911b048e0182013c00b02da013c0138157026200a433485d5010e18bc07281fb027a01dc1c18009109e02bc0b14029804e04c40ab804f00161d740b6806500523bf4082808d012a053408e8179031601cc9418bcd0fea3324131859b060e0c4407f934f054d00a60b6813102ae1d7400c814d005202240828247060e01b408e818b00e64d3c0a8809186221852036c9ed034201b2014cdc70052034c08e4029825a2d740a4402780161c7c0b6804f004e019c014899b0b65009e027800b004e0244046875d02da019404a80b3030a2b14737858d106e1eac18e82b502b6204a059c065017e013c0598551016a2f1405e40bf89222a3205ec1b7181e06b205ad3df036e4d42059c75d07c6190441b83ad24ae0e8c0b283451736011400d8b03014b125c075409597ea051c17b81df013e173c036406580ca08c2046c75d0f9e10e411c879b13721dbc38e8ad9011902460b680271dfa004a014c6330cd2068c42587f5178a3bcc01481ad03cd009e027800b0eba05b40338027030a0bec633883722fe0ee42d18ac514e21eac01989ed14ba025402f8090812b266c7378a930d1a0c449a784b0812305b40e2806c804f013c03383050eba038c00c8027070600cc2a88641092227b40a2866300da2a340db80ec80db2fd417b801b02ca12ec2f684cf0a3e0432013cbfd16ba009a00cc3050eba1f3c69f801904720fd438e84b918d1019e118931d076e0e32013c003149206dc53540198eba0c8a005c16d00163bf400c80070022027417981410c820a2c0108027001e0abc21e80bf1361009e2b9866910961ee47f3400f82f6003c1e09207038e13cc3ea80f8801f003c0484021866203642b98172801f003c17e81a08033002c0b6804f0e12008455f8131155a266c0c28a4702ba00643a7917f106e0ad41d685a300ce2b143d58b49239618640f783c5067e23cc807402182da002c77e8027154a04cc4c18a6514761d3c8bf81f5004216cc06c8a5123c211ec4128205125e034412f81e311ca2a1a010caa514761d3c09982310bba17640598a5123c211ec4128205125e0082013c16d00163bf40138177026a04245f1874f03e61d3c2ea8be302ae1e0c05e812b029205ec18382272706209484d8b09079e097c14c825d04ae01ec478891d118e1ee47da82331f62212c398832d079a129c7e28426804f05b40058efd009e1c240138641106e0eb415a84910baa2e2c3848dcf00ce02545458ab9147e078489b8619144e0394130806c812b190441b85a31b9e0ad42ea8ef3178a1c2405280b516c60252052cdcf0c8220dc1d682b50baa3bcc2488b8b06624a844dc80a50b16164c04591371e9a12a454640a58e12113c28b871d0b8a1d140e7408b81ca00742548a16804f05b42ea8641106e0ad47798bc517163bf451981830e9e12a46e785c50a2e463c2c58593101a039419280a505d1008612f852b01e5002e0b6800b000e013c010808b00220c1417981410ee6023c165830701c6009c224843d109602fe1e787b900f5029e3208144804f02441d69207064e009c0fc85250e3902460bd800f20e215140d0837b05ee1f549bb408f860a0bcc0a086410ee600c4224814481170bcc26d814080430c1417987730b7a08c42e9838d05720de41098cd900aa029c0f88251014600842338728801705b4027870900162afc0988aad1336061400c90cf1df629c48bf8837056a0eb42d18067158a1bf430c8541169222f448f83c5017e15d4737809114ba08ac19d8b09034e0f8404787bf050231f2033c7830b8a144c28b86bf0b16198c2b9800e801705b4005838300ce08c4206808b154a04cc543911b22fe) (ReplayFast.packedGroup 6 0x179c447819d060a35ec0da81d9176a00ea000c1030002019a00bc1d3111e15b40304001802e002c0e9888f032e028400786b5009e1c2402d83090006055c09a8573008e04bc12285d91676047438086fd0d2a0534200806f027a17ac08886ed0b7200044ba80b9093d01be0728fc519b60ca422c82b103de086446988df03960b2410640478006223c0e9856d00c2060408e813502ae011c3168ca1197e035c09e8fab022a17d486881090f7206f4119813f06de0522023c88f03a615b4030811d0ee200fc7c786ef008e04f40df904d0286113c02b84d30e3a38bc646405b83a6223c082897310ca016c2b6806114c201b62e185b280c31a542f386f0802f005c08140498f220502022c0d50021005e007800b009e0114316801705e204c409a8105025e0c2402488630ae6176459d86ff0e021bf40a6858b0b1a441422c863101ce3b3c0844049826a04bc122811d020a0c2431685730bb22cec668858d0e0204f406b80c31d72052200bc00b009e1dc400b806101aa0414184804880c3018403340178016013c0368a7102620ecc447935f01ca28bc00b90d080db002c027800f00c204142b98309026a1dc406a806996920532030c00b009e1dc406a806c808b003c022806100ce01a4035c135023a09140974069800629a4530824514bd01860338045001e002c35a804f00c2055c09a8105025e0c242b985d916761bf40a6840101aa1dcc70e81091c7605247ec813d01ca3f14026815308b20e6413c4061808a003c432800300b725cc28185b2808b0114005804f0ee2003c06a803f008f011c025c13114e22ef45174047808e0c240018049826a0474990814c808f04145308be504d10116027800b003f179c2b6888f0dd2005e13a82fd0941003e005804f001e005c081804f001e002c00f8017808a0f9c00b4045911e1d745cd804503b2011a022c88f0eba2e6c02280479002200c2b58c84808b223c2d783c106b20322014c88f033a481c0ba401f80ce003c00586b5009e008c01482f102ae0474082814d0316060400f812f008a04f40238109015605240b18df4808f03941848cd1269e370477b917501d10116178804f005204740118105003e04bc0c0818b061205340ab86b5008604249a78e831dce3b3c38290ef008e18b406e8459008a163c0a480df1d0a2814155810104460a62023d0b1194a11640ad404586de076c44783590981010e082804f0046053408e8157111e1c2412980ab02ea05240b183ad1b5e0c249a783111a8a0e4415e82a50ab9007e447875d0ada06bc610801b03a6172c00f86ee8053013c17881050086058c027804302921d740148309009204bc2e386b51d0a2814077821d06ea16ec8e180730bd611cc3dc8b9b021204f442881970eb20134111852f0a21010e3ae8bf50b8e00dc0238d37028e074c08d8d71018d00a602485bd01820e52011c88f0eba11e2007c00f00b6002c0258010801f016c005804f001e2afc35a870900962b1401186fd148e1d3c0148a931cde170c5a4830b061a472c5a98043150626d42ad81a91a15010e7378a9302621ad4251806f145e324c072904d0c9201d4299855b1a8100a63a7804b158a266c35a806100f22a0c1ca8a2f01ca013477b91cb06260b24094819b0a220a641318477079a01445a4400f80b60e0c00586b5009e1c240258023001e262c09a8ab9147e21940148a8b0ae223942e1928322fe1eb466481ef03c601a40f588d3119212d40e489150396055459a8a55059e010c70e8a7b0eb20b2478c8a2703fa01c40779015019a0a7a021c4a300de289c8268b3908be1c0c3cb4029826a21940258ab913161ad4030807914f6289c8bf87ab0f5a0222007c04f0016016c0258023001e010c0228e1d0706219420680290e9e12a453e8a8d024215c423e93fd250607940f480ef00e201ac514407187c6223c0ed836f1fea499c09d8429049606446204029805247c2021c05b009e002c0258023001e1c24251806f066e010c09e811d031604240b7814d01ca1d3c37e80ad1026057c77b830d108614542994043809e002c02d804b004601bc00783370ada128c1c1888f0e12022c021874f1dee12a45468a290ae22394650904d0c5a01c407a853307d6210a021c865081a010c99b8a371e9a29043418681166a036c2c786fd0b362ce4167879680df223c86881db007e17242e5814b05ea006a025c04b05ee01ec882844b0b4a0a340a5400f80b60e0c00586b5009e171c030800f00f20e54011806f029a04f4084812f009a1d3c4f88d3104f101be432917f268e022c03783290772020499b8a351482021c3a686fd104a4464137408190ca12a453e8a290102022616481ef11a62662043ca3514821d3437e820f039d01be43293471022163431684c312ea16ec077806f095229f49008a2880df20444078a3500de285a03cc5c7111e076c96c85eb0dda15ac2b2814b240e0bdc80c400f8b8e05ec0078ae10b4a17b202dc05b00cf02c4098405b80b6040a032c88f0ee60c1409b80d480b7002c02d8067012e1ad402782f102ae04d4097811d031604140c6874d1d063f8477386ff0e0201144da90ef0d0601944238079075e037407380ac80f33b9c18481571a8a0b04152839080cb04140ab919d00ca0a640848ecf03dd019e02d800b009e0bc409a818b020a019c03bd2090299))) (q (q (ReplayFast.packedGroup 6 0x1dcc21880fa803b35345a4857900062982005c013000221f401281b3009e15cc0058149029a0c1c5a481350fae110a005c00f000200940d9801d1246002a00ec04f0e1200040d98025001e00740098acf003e05f402f401f8ae62b3c00f90bf14a1007e435805e803b2b3c553898f151a18cc43586650af235b41ff860f0a1a171200bca6b003a307a009c001004a0044000912d000206cc0078573004a032c009813500ee0412009c585004a032c00581b2801f00f4000400d89163792005c00317fa29945358a610cca0312000c00f002e0034098863719260034098800f002e004c52e8307000e2a4c2e183b10c6e266c00f8383009e00040058029011a2b1459d87050f5a00aa006c01f0706004c00b80010e3e003c011800d02820a444c082ae801b00340138865108e047409e906b0291003619b8573005e154433c8b9f01c233245ce87f522aa36f4006859b01220a62011c01f0026003c00b80010016013c014808d002215cc02787090046055c08e8181029204240a683070cf200b40978b3b0e061c14200813926f61154877835f02b60aac14c8dcb04460f6c163827d05b100b633c8307094600fc31686132279008e432805f03b615cc2de809701521fb47c790d10c5a198c144401f8026005c000871f001e008c00f804b066e35342b9802d005e19e40d280e0805b21940164023809e002c00080230026003c00b803700ce35342b9803900760504172809d055e0b2c17183b307aa18dc33c82a8807715cc04b803b02ae041408e814906b6053201dc86500bd00e68688663002215cc01c8157020a04740c080408073219402f88650152170c7128a60806f002c0008013001e005c0338573006e040c02780cf10ca010a01bc04f0046004402780cf0ae6025c02f8042805f15cc157811d2282287a009c017009e00043ae800f0016223c01b802f0076074c1f68039052e004c02284cf036a15ac29286f1048206f46b8404583a6223c814840b03722b8201cc04f0016000400b888f005e00ec1f6803700ae1d742b68265002602340b38d7100c61b2c92b889715c1004e005804f000200dc0178017001e008c025801300920cdc2b9803902ae0474020c14d0682042201cc337007100ee3ae8b9b24524634581801b092e489c400402f911e076c1b79267005e028404c402f8eba2e6c7a54027804e21941838148805b04c40b1802790ca047409e8b150291007e024809c802f013c000800b003e00b400b829102822ef404e8431004d005e027800b001e000400f802d002e01040984017809e007c34a81d3013e223c3ae8bf5002e0bdc2188047184e0234282803b05be00bc1d692070ad64c9415d8045215604f2022c865106d00ee08d8d7102c1005e027801f002e1d7401d812f0bb215cc0828309005a04f40728c7f0b1d00ee34a83510073219400189730b6500b604f875d17ea09b200fc88f0eba0662000c02d0516001c000800f0016013c00f82af0cf206c40a08637055e00e465f82908073223c86881db005200e40dc801107ce1dc4a0981ed0e3a119c23181ba80731dc4022401f801600b414581410002003c027801f00720a441ca91388073020c5b182e31e8a093c1f38046805b0004007800b0d6a013c01d8abf133600b45498579009a065c2188a470e9e01445418e1d08fa17340908a5d0cee342c077803900e228ba028c579026215b43b886370b864d94668844f145e049416b90d0809b2a4c2bc899b02622afc0288a831a1603bc31b90b11926035c0ed80290e32291c1b7812114b900e601c804d044a3edc3984051826218dc64981310c6e1dc42b68a9321a200a42fb854b030e0492016c03b02620004007800b005a0f9c0238041a2e228ba016c03b009e002c0078001003e2a0c098888f0c6e15cc2ec8cd1145e44dc0ed8029049e10048ac8efb0b1629745238ce308a20c1c1d6802d064d00ee007803b008201ac432809700a2016c12289770b65016e4bd85b280a3262c2d9404180760004007800b0d6a013c3848041032e10c41f3804700b604f40ab812f021203942b98cd11f8a18e42288ef700a20b22023c69503a6223c2f5811125b21bb40e0856b031206d2020c03b0002003c00586b5009e1c240208157026a04bc3a685730bb210040238059027a03947e2845100c20424164804d1dee09e40cd8051839601bc02888d480c31dcc18280d5029a2d246478307043a05241b68276808f44dc014824f02d6028c023404180760004007800b10ca010402dc39510ca4d1c2d94047a20a006c17b82fd01e1010644785eb03b6093c17e8ce302b20eb485190288077002c44780010706003c027856d0ee200ec0ab8135003e04740c08679008203547d58115032e04243dc874f1f7e3ec4421847308d20494316844f007e057a020c04f003e047433c81810ae604d40ab816f029a3eac084874f169236f4240847f0afe0884428401f802e007a01dc00b009e0004007803b00160f9c027843103a621943b8888f22220eb4215811506062cc46c7807f042a118c38e403b90ca007c01d898b00da2a2a01dc01f0ee2035443284a3111e0e0c7d583eb130a2a342548a36803f1dc4447801f008e00ec02b804100b6481c20b90848077007c2f387710ada223c26b846d091e06d400d82fd0075016e44790d103b6338c13a4047803e) (ReplayFast.packedGroup 5 0x3450f8a23145e19bc0008367027a047c3b98305014d00360008009000a003c00a801306ce0cc400683e30032005c0bc811d026a04bc0c5915080332a1c2a38aa514ee2a9c7308cb8802f2b3c0b6801709222a2a00bc64100322b8c206883704f60c84858858d0b262a345398e49101a15d422c81f70f2e2f8c6f44015809e003c0008005023e1dcc1828015016d003e00080050012013c0078017002704c455f8aad1cde004c562401780020014004804f001e075c000811f000a159c1098237009e15f4004800f054201543b98acf02da005c1f18019074630649038165091203aa00bc009002e000c53440178002000c5328a6b2606004e0498b48801f2b3c0b6800f02620074033400f823e1dcc1828cd900aa084c2be8acf02da003c099813500260e0c00b862f0041004e3c18237131204ac009400f959e05b4007801d802e006620685b2802f0f8c03d80159c2a4412009c015191a01f427d884500b9003e001805314c9003600c8acf02da05e408e8135025e180416a400980120034000800506aa02141488363061e013c0328010801b0024000800506aa223c042811f060a002e027877300ca0962004c001000a002c027800905220d8c187800d00620042006c00b05e605b4027800900260004002829106c60c3c1798141003a3c942574009809e002c0038001000a00241798141226e31e404e400986aa001c0b69137001a0274007800880270504319832e801b044c0b69137029e0272005c00b0002004c08f8305009e1dcc0b68367145e288c09e838d01c5002e0008355000a013c009811f060a007c3b9800b00b20a4c11d81a10b6216d408d933480170004002811f06aa0c1400f80170016046c08c800d09ea121200fc237270d002e00581a10b7500761f18116802f122c2478d371fd9004e0008005226e044c005804f02da0d5408f8317263a003c0098133130616ca009d31d002604c409a8d910f7604aa009d31d00020014198816d00060774538400f860a1dcc08981a10b763a5c6b38d36801700144f0811e800300040ea800f0002002c009811d002e0b6c09a4017836615e443e80f7004a01a2009c00b0002013c01a800b001e004c0008025036615cc00b801d003e4504513401f8ae6007c85f91411431007e8a08a28803b06cc012801d13162ae45458a550b8618dc18382f914f62cec3d68192803b06cc2b9801d05f200cc5a4830d060e25bc5268a4b04d628c200ec025131e2a3452b8023060e43443319177058a158200bc00b001e004c00080250366013c00f8d4d004e005c00e82d12001009e0c78c2a80472ae44c78a8d14ae29f40908a40803f)) (q (ReplayFast.packedGroup 3 0x499c00483e300e210a408783c1003644140e6400f800200141aa8007009e0034008877121a2466406a400d800e000408f8009111e0c140028355001a06740ca83e305b900360008367023e00240028a2506ce04f41aa888f023e0c1409b81950f4a0f8c514910501e100264478305000200146158d371bfa1dcc0274007801200340a082f3055e001c14892c301ca3632003c009001a1124157828b0362013c004800d08920bcc1458007028205b40008005001e3bf404e809b0c820082007c4a30e12048c003814102da0cc4129821306d608c410e88fb120a1d6c64782e3011e0b82006c009159e00040b68367009e) (q (ReplayFast.packedGroup 2 0x42c1b18291009e0044001875d0002001492a87cf087226e438e879b017617ea003c0030002001492a811e8007001c00180010b0a0012003c003000200141aa887d02e1000e000800506aa001c006800305220d8c1878305111e002a001c00d0282001c004800f1c3a000c04e8011111e00041aa800503b6) (ReplayFast.packedGroup 0 0xe0004001800524aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268583 : (runProg 6 (evenMask 217) (s2268583,get4 s2268583 0) p2268583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h61 h96 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2268583 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 (R Z2906 u118 118) 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z850 26),Z4002,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1579,(R Z2273 u106 106)⟩,⟨⟨(R u7 Z286 7),(R u120 Z3301 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z4111,Z1017,Z1017⟩,Z1763,Z2399⟩,⟨⟨Z493,Z3602,Z493,Z493⟩,(R u120 Z1202 120),(R Z1902 u69 69),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3922,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1425 u90 90),(R u57 Z2083 57),Z2697⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u122 Z3089 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4023,Z902,Z902⟩,(R u96 Z1630 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z4139,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1798,Z2422⟩,⟨⟨Z526,Z3663,Z526,Z526⟩,(R u26 Z1281 26),(R u70 Z1944 70),Z2598⟩,⟨⟨(R u7 Z697 7),Z3940,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R (R Z2193 u59 59) u171 171),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4043,Z935,Z935⟩,(R u1 Z1658 1),(R u42 Z2341 42)⟩,⟨⟨(R u1 Z377 1),Z3422,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1100 70),Z4159,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1832,(R Z2457 u176 176)⟩,⟨⟨Z577,Z3810,Z577,Z577⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),(R Z2645 u123 123)⟩,⟨⟨Z735,Z3962,Z735,Z735⟩,(R u96 Z1510 96),(R u42 Z2225 42),Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3263 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u148 148),Z4080,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1720,(R Z2381 u106 106)⟩,⟨⟨(R u26 Z433 26),Z3500,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1146 71),Z1869,Z2474⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1385,Z2042,Z2677⟩,⟨⟨(R u1 Z795 1),Z3980,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1558 u32 32),Z2241,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2910 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z860 26),Z4006,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u96 Z1616 96),Z2280⟩,⟨⟨(R u7 Z294 7),(R u120 Z3307 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z4125,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,Z2409⟩,⟨⟨Z501,Z3609,Z501,Z501⟩,(R u57 (R u26 Z1223 26) 57),(R u6 Z1909 6),Z2541⟩,⟨⟨(R u70 Z668 70),Z3926,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,(R u42 Z2135 42),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 Z3093 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z909,Z4027,Z909,Z909⟩,(R u96 Z1636 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4144,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1805,Z2429⟩,⟨⟨(R Z551 u140 140),Z3689,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1958,Z2613⟩,⟨⟨(R u7 Z704 7),Z3944,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1479 u89 89) u125 125),Z2201,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z4063,Z945,Z945⟩,(R u65 Z1673 65),(R u42 Z2346 42)⟩,⟨⟨(R u1 Z385 1),Z3441,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1839,(R Z2461 u176 176)⟩,⟨⟨Z586,Z3818,Z586,Z586⟩,Z1365,(R u71 Z2000 71),Z2650⟩,⟨⟨(R Z760 u32 32),Z3966,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1522 96),Z2229,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3270,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z4084,Z984,Z984⟩,(R Z1741 u106 106),Z2385⟩,⟨⟨Z448,Z3519,Z448,Z448⟩,(R u71 Z1153 71),Z1879,Z2482⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R u120 Z2049 120),Z2681⟩,⟨⟨(R u1 Z806 1),Z3986,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1564 96),Z2255,Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2928 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4012,Z875,Z875⟩,(R u96 Z1621 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4130,Z1035,Z1035⟩,Z1778,Z2413⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,(R u57 Z1231 57),(R u6 Z1920 6),(R u54 Z2560 54)⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u54 Z3172 54),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4033,Z921,Z921⟩,Z1640,Z2331⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4148,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1822 u164 164),Z2433⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,Z1322,(R u7 Z1968 7),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3950,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1487 26),(R (R Z2217 u105 105) u123 123),(R u54 Z2771 54)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3237 u59 59) u61 61) u191 191),Z163,Z163⟩,⟨Z950,Z4069,Z950,Z950⟩,(R u42 Z1695 42),Z2358⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z1847,Z2465⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),Z2005,Z2657⟩,⟨⟨Z772,Z3970,Z772,Z772⟩,Z1545,Z2233,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3293,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,Z4089,Z999,Z999⟩,(R Z1745 u106 106),Z2389⟩,⟨⟨Z475,Z3545,Z475,Z475⟩,Z1163,Z1884,Z2486⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1408 96),(R u57 (R u42 Z2067 42) 57),(R u120 Z2685 120)⟩,⟨⟨(R u65 Z821 65),Z3992,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1569 96),Z2259,(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u90 90),Z4017,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u96 Z1625 96),Z2304⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,Z1786,Z2418⟩,⟨⟨Z516,Z3644,Z516,Z516⟩,(R u26 Z1272 26),(R u54 (R u6 Z1925 6) 54),Z2583⟩,⟨⟨(R u7 Z688 7),Z3936,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1454 u61 61) u157 157),Z2185,Z2742⟩⟩,⟨⟨⟨Z88,(R u122 Z3196 122),Z88,Z88⟩,⟨Z928,Z4039,Z928,Z928⟩,(R u1 Z1650 1),(R u42 Z2336 42)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2437⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,Z1339,(R u7 Z1977 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z727 71),Z3956,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1499 26),(R Z2221 u123 123),Z2806⟩⟩,⟨⟨⟨Z189,(R (R Z3259 u123 123) u125 125),Z189,Z189⟩,⟨(R Z973 u148 148),Z4074,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u42 Z1704 42),Z2369⟩,⟨⟨(R u26 Z424 26),Z3473,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1132 u151 151),Z1851,Z2470⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,(R u26 Z1378 26),(R Z2034 u56 56),Z2667⟩,⟨⟨(R u96 Z781 96),Z3976,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1550,(R u42 Z2237 42),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z3297 96),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1751,Z2394⟩,⟨⟨Z481,Z3583,Z481,Z481⟩,(R u96 Z1194 96),Z1892,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3916,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1418 96),(R u57 Z2076 57),(R u120 Z2690 120)⟩,⟨⟨Z845,Z3998,Z845,Z845⟩,Z1573,Z2269,(R u120 Z2895 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 (R Z2907 u118 118) 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z854 26),Z4003,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1586,(R Z2275 u106 106)⟩,⟨⟨(R u7 Z287 7),(R u120 Z3304 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4112,Z1019,Z1019⟩,Z1768,Z2401⟩,⟨⟨Z495,Z3603,Z495,Z495⟩,(R u120 (R u96 Z1204 96) 120),(R Z1903 u69 69),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3923,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u42 Z2122 42),Z2700⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 Z3090 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z4024,Z903,Z903⟩,(R u96 Z1631 96),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4140,Z1057,Z1057⟩,Z1799,Z2424⟩,⟨⟨Z527,Z3665,Z527,Z527⟩,(R u26 Z1283 26),(R u70 Z1946 70),Z2601⟩,⟨⟨(R u7 Z700 7),Z3941,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3219,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4045,Z937,Z937⟩,(R u1 Z1659 1),(R u42 Z2342 42)⟩,⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1105 u118 118),Z4160,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1833,(R Z2458 u176 176)⟩,⟨⟨Z578,Z3813,Z578,Z578⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1994 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3963,Z739,Z739⟩,(R u96 Z1511 96),(R u42 Z2226 42),Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3264,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z4081,Z978,Z978⟩,Z1722,Z2382⟩,⟨⟨(R u42 Z434 42),Z3501,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1148 71),(R Z1874 u5 5),Z2476⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,(R u26 Z1389 26),(R u120 Z2043 120),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z798 1),Z3981,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1561 96),Z2242,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 (R Z2911 u118 118) 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z863 26),Z4009,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u96 Z1617 96),Z2283⟩,⟨⟨(R u7 Z295 7),(R u120 (R u96 Z3308 96) 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1028 u5 5),Z4126,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1774,Z2410⟩,⟨⟨Z503,Z3610,Z503,Z503⟩,(R u57 (R u26 Z1225 26) 57),(R u6 Z1912 6),(R u54 Z2547 54)⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,(R (R (R u42 Z2138 42) u58 58) u170 170),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3094 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z4029,Z913,Z913⟩,(R u96 Z1637 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4145,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1806,Z2430⟩,⟨⟨(R Z552 u140 140),Z3694,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1962 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1480 u89 89) u125 125),Z2203,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3232 u59 59) u61 61) u191 191),Z141,Z141⟩,⟨Z947,Z4065,Z947,Z947⟩,(R u65 Z1679 65),(R u42 Z2348 42)⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1842,Z2462⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2002 71),Z2651⟩,⟨⟨(R Z763 u32 32),Z3967,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1523 96),Z2230,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3276,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4085,Z986,Z986⟩,Z1742,Z2386⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3521,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u71 Z1155 71),Z1880,Z2483⟩,⟨⟨(R Z628 u69 69),Z3905,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1400 u32 32),(R u120 Z2051 120),Z2682⟩,⟨⟨(R u1 Z808 1),Z3987,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1565 96),Z2256,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4013,Z884,Z884⟩,(R u96 Z1622 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4131,Z1037,Z1037⟩,Z1780,Z2414⟩,⟨⟨Z510,Z3635,Z510,Z510⟩,(R u57 Z1232 57),(R u54 (R u6 Z1921 6) 54),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3933,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u54 Z3173 54),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z4034,Z924,Z924⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4150,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1823 u164 164),Z2434⟩,⟨⟨Z562,Z3753,Z562,Z562⟩,Z1333,(R u7 Z1971 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3951,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1488 26),(R Z2218 u105 105),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨Z164,Z3247,Z164,Z164⟩,⟨Z951,Z4070,Z951,Z951⟩,Z1696,Z2359⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1848,Z2466⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2011,Z2661⟩,⟨⟨(R u96 Z775 96),Z3973,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1546,(R u42 Z2234 42),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u96 Z3294 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,Z4103,Z1000,Z1000⟩,Z1746,Z2390⟩,⟨⟨Z477,Z3546,Z477,Z477⟩,(R (R Z1187 u32 32) u56 56),Z1886,Z2487⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,(R u57 (R u42 Z2070 42) 57),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z824 65),Z3995,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1570 96),Z2266,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u90 90),Z4018,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u96 Z1626 96),Z2306⟩,⟨⟨(R u71 Z309 71),Z3323,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4135,Z1045,Z1045⟩,Z1789,Z2419⟩,⟨⟨Z519,Z3645,Z519,Z519⟩,(R u26 Z1274 26),(R u70 Z1935 70),(R u122 Z2587 122)⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,Z2188,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3197 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z4040,Z929,Z929⟩,(R u1 Z1653 1),Z2337⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4155,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,Z2439⟩,⟨⟨Z574,Z3757,Z574,Z574⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1500 26),(R (R Z2222 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨Z190,(R (R Z3260 u123 123) u125 125),Z190,Z190⟩,⟨(R Z974 u148 148),Z4075,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u42 Z1707 42),Z2371⟩,⟨⟨(R u42 Z425 42),Z3488,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1139 71),Z1852,Z2471⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,(R u26 Z1379 26),(R Z2035 u56 56),(R Z2673 u56 56)⟩,⟨⟨(R u96 Z784 96),Z3977,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1552,(R u42 Z2238 42),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3298 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4107,Z1004,Z1004⟩,Z1752,Z2395⟩,⟨⟨Z484,Z3585,Z484,Z484⟩,(R u120 Z1196 120),Z1895,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3919,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1419 96),(R u57 Z2078 57),(R u120 Z2691 120)⟩,⟨⟨Z846,Z3999,Z846,Z846⟩,Z1575,(R Z2270 u106 106),(R u120 Z2902 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 (R Z2908 u118 118) 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z856 26),Z4004,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u96 Z1614 96),Z2276⟩,⟨⟨(R u7 Z292 7),(R u120 (R u96 Z3305 96) 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z4123,Z1022,Z1022⟩,Z1769,Z2404⟩,⟨⟨Z496,Z3606,Z496,Z496⟩,(R u120 (R u96 Z1207 96) 120),(R Z1904 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3924,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1429,(R u42 Z2124 42),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3091 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4025,Z905,Z905⟩,(R u96 Z1634 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1063 6),Z4141,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1800,Z2425⟩,⟨⟨Z537,Z3666,Z537,Z537⟩,(R u26 Z1286 26),(R u70 Z1949 70),Z2606⟩,⟨⟨(R u7 Z701 7),Z3942,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2195 u59 59) u171 171),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3220,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z4046,Z939,Z939⟩,(R Z1661 u161 161),Z2343⟩,⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z4161,Z1110,Z1110⟩,Z1837,(R Z2459 u176 176)⟩,⟨⟨Z579,Z3816,Z579,Z579⟩,Z1354,(R u71 Z1997 71),Z2647⟩,⟨⟨Z746,Z3964,Z746,Z746⟩,Z1516,(R u42 Z2227 42),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3265,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z4082,Z979,Z979⟩,Z1725,Z2383⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3505,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u71 Z1150 71),(R Z1875 u5 5),Z2478⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,(R u26 Z1390 26),(R u120 Z2045 120),(R u120 Z2679 120)⟩,⟨⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1562 96),Z2243,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2926 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z4010,Z868,Z868⟩,(R u96 Z1618 96),Z2289⟩,⟨⟨(R u7 Z296 7),(R u96 Z3309 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4127,Z1032,Z1032⟩,Z1775,Z2411⟩,⟨⟨Z504,Z3611,Z504,Z504⟩,(R u57 (R u26 Z1226 26) 57),(R u54 (R u6 Z1915 6) 54),(R u54 Z2548 54)⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,(R (R (R u42 Z2140 42) u58 58) u170 170),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z4030,Z916,Z916⟩,(R u96 Z1638 96),Z2329⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4146,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1812,Z2431⟩,⟨⟨(R Z553 u140 140),Z3696,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1965 7),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3946,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2205,(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3233 u59 59) u61 61) u191 191),Z161,Z161⟩,⟨Z948,Z4067,Z948,Z948⟩,(R (R Z1687 u105 105) u113 113),Z2353⟩,⟨⟨(R Z391 u137 137),Z3445,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1122 7),Z1844,Z2463⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2003 71),Z2655⟩,⟨⟨(R u96 Z768 96),Z3968,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1532 u90 90),Z2231,(R Z2831 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3291,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z4087,Z987,Z987⟩,(R Z1743 u106 106),Z2387⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3522,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u71 Z1156 71),Z1881,Z2484⟩,⟨⟨Z633,Z3906,Z633,Z633⟩,(R u96 Z1406 96),(R u120 Z2054 120),Z2683⟩,⟨⟨(R u1 Z811 1),Z3988,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1566 96),Z2257,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u90 90),Z4014,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u96 Z1623 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4132,Z1039,Z1039⟩,Z1783,Z2415⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R u122 Z2581 122)⟩,⟨⟨(R u70 Z679 70),Z3934,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1452 u61 61) u157 157),Z2170,Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u54 Z3178 54),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4036,Z925,Z925⟩,(R u1 Z1647 1),(R u42 Z2334 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4151,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R Z1824 u164 164),Z2435⟩,⟨⟨Z563,Z3754,Z563,Z563⟩,Z1334,(R u7 Z1974 7),Z2630⟩,⟨⟨(R u71 Z723 71),Z3952,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,(R (R Z2219 u105 105) u123 123),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨Z187,Z3257,Z187,Z187⟩,⟨Z954,Z4071,Z954,Z954⟩,(R u42 Z1698 42),Z2363⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3471,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1849,Z2467⟩,⟨⟨(R Z604 u5 5),Z3868,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1375,Z2016,Z2662⟩,⟨⟨(R u96 Z777 96),Z3974,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1547,(R u42 Z2235 42),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3295 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z4104,Z1001,Z1001⟩,Z1748,Z2392⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,(R u96 Z1191 96),Z1889,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3912,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1410,(R u57 (R u42 Z2072 42) 57),Z2688⟩,⟨⟨(R u65 Z830 65),Z3996,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,Z2267,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4020,Z898,Z898⟩,(R u96 Z1627 96),Z2311⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4137,Z1048,Z1048⟩,Z1794,Z2420⟩,⟨⟨Z521,Z3651,Z521,Z521⟩,(R u26 Z1275 26),(R u70 Z1938 70),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,(R (R Z2191 u59 59) u171 171),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 Z3203 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4041,Z931,Z931⟩,(R u1 Z1655 1),Z2339⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4156,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,Z2449⟩,⟨⟨Z575,Z3773,Z575,Z575⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),Z2223,Z2818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3261 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u148 148),Z4076,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u42 Z1710 42),(R Z2377 u106 106)⟩,⟨⟨(R u42 Z428 42),Z3491,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1142 71),Z1860,Z2472⟩,⟨⟨Z613,Z3898,Z613,Z613⟩,Z1383,Z2038,(R u120 Z2674 120)⟩,⟨⟨Z787,Z3978,Z787,Z787⟩,Z1553,(R u42 Z2239 42),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 (R u96 Z3299 96) 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1008,Z4108,Z1008,Z1008⟩,Z1754,Z2396⟩,⟨⟨Z486,Z3598,Z486,Z486⟩,(R u120 (R u96 Z1198 96) 120),(R Z1900 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3920,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1420 96),(R u57 Z2080 57),(R u120 Z2692 120)⟩,⟨⟨(R u26 Z847 26),Z4000,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1576,(R Z2271 u106 106),(R u120 Z2903 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 (R Z2909 u118 118) 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z4005,Z858,Z858⟩,(R u96 Z1615 96),Z2278⟩,⟨⟨(R u7 Z293 7),(R u96 Z3306 96),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z4124,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1772,Z2406⟩,⟨⟨Z500,Z3608,Z500,Z500⟩,(R u57 (R u26 Z1220 26) 57),Z1905,Z2511⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1430,(R u42 Z2126 42),(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z35,(R u122 Z3092 122),Z35,Z35⟩,⟨Z907,Z4026,Z907,Z907⟩,(R u96 Z1635 96),(R Z2326 u125 125)⟩,⟨⟨Z315,Z3353,Z315,Z315⟩,⟨(R u6 Z1065 6),Z4142,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1803,Z2427⟩,⟨⟨(R Z550 u140 140),Z3670,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R Z1952 u118 118),Z2607⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R (R Z2196 u59 59) u171 171),(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3221,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z4047,Z942,Z942⟩,(R u65 Z1670 65),Z2345⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1116 7),Z4165,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1838,(R Z2460 u176 176)⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,Z1356,(R u71 Z1999 71),Z2649⟩,⟨⟨Z752,Z3965,Z752,Z752⟩,Z1517,Z2228,Z2824⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3267,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z4083,Z980,Z980⟩,Z1731,Z2384⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3517,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u71 Z1152 71),(R Z1876 u5 5),Z2479⟩,⟨⟨Z625,Z3903,Z625,Z625⟩,(R u26 Z1391 26),Z2048,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z804 1),Z3985,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1563 96),Z2254,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2927 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z4011,Z872,Z872⟩,(R u96 Z1620 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z297 7),(R u120 (R u96 Z3310 96) 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4129,Z1034,Z1034⟩,Z1777,Z2412⟩,⟨⟨Z506,Z3613,Z506,Z506⟩,(R u57 Z1229 57),(R u6 Z1918 6),Z2551⟩,⟨⟨(R u70 Z674 70),Z3929,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,(R (R (R u42 Z2141 42) u58 58) u170 170),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3158,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z4031,Z919,Z919⟩,(R u96 Z1639 96),(R u42 Z2330 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4147,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1820 u164 164),Z2432⟩,⟨⟨Z559,Z3746,Z559,Z559⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u7 Z1967 7),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3949,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1486 26),Z2214,(R u54 Z2770 54)⟩⟩,⟨⟨⟨Z162,(R (R (R Z3234 u59 59) u61 61) u191 191),Z162,Z162⟩,⟨Z949,Z4068,Z949,Z949⟩,Z1693,Z2357⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),Z1846,Z2464⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2004 71),Z2656⟩,⟨⟨(R u96 Z771 96),Z3969,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1534,Z2232,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3292 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z4088,Z998,Z998⟩,(R Z1744 u106 106),Z2388⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,Z1158,Z1883,Z2485⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1407 96),Z2059,(R u120 Z2684 120)⟩,⟨⟨(R Z814 u145 145),Z3991,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1567 96),Z2258,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z895 u90 90),Z4015,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u96 Z1624 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4133,Z1041,Z1041⟩,Z1784,Z2416⟩,⟨⟨Z513,Z3642,Z513,Z513⟩,(R u57 Z1235 57),(R u54 (R u6 Z1924 6) 54),(R u122 Z2582 122)⟩,⟨⟨Z686,Z3935,Z686,Z686⟩,(R (R Z1453 u61 61) u157 157),Z2181,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z4038,Z926,Z926⟩,(R u1 Z1649 1),(R u42 Z2335 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4152,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1825 u164 164),Z2436⟩,⟨⟨Z568,Z3755,Z568,Z568⟩,Z1336,(R u7 Z1976 7),Z2639⟩,⟨⟨(R u71 Z726 71),Z3955,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,(R (R Z2220 u105 105) u123 123),(R (R u54 Z2779 54) u56 56)⟩⟩,⟨⟨⟨Z188,(R (R Z3258 u123 123) u125 125),Z188,Z188⟩,⟨(R Z972 u148 148),Z4072,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u42 Z1701 42),Z2365⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,(R u7 Z1130 7),Z1850,Z2468⟩,⟨⟨Z609,Z3895,Z609,Z609⟩,(R u26 Z1377 26),Z2022,Z2663⟩,⟨⟨Z778,Z3975,Z778,Z778⟩,Z1549,(R u42 Z2236 42),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3296,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1749,Z2393⟩,⟨⟨Z480,Z3581,Z480,Z480⟩,(R u120 Z1193 120),Z1890,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3915,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,(R u57 (R u42 Z2074 42) 57),Z2689⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3997,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1572,Z2268,(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z4022,Z900,Z900⟩,(R u96 Z1628 96),Z2317⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1795,Z2421⟩,⟨⟨Z522,Z3661,Z522,Z522⟩,(R u26 Z1277 26),(R u70 Z1940 70),Z2594⟩,⟨⟨(R u7 Z695 7),Z3939,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,(R Z2192 u171 171),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3208 u118 118) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z4042,Z933,Z933⟩,(R u1 Z1656 1),(R u42 Z2340 42)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4157,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1830,(R Z2456 u176 176)⟩,⟨⟨Z576,Z3797,Z576,Z576⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1509 96),(R u42 Z2224 42),Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3262 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u148 148),Z4078,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1716,(R Z2380 u106 106)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3495,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1144 71),Z1866,Z2473⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,Z1384,(R u120 Z2040 120),Z2676⟩,⟨⟨Z792,Z3979,Z792,Z792⟩,(R Z1555 u32 32),Z2240,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u96 Z3300 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4110,Z1013,Z1013⟩,Z1760,Z2398⟩,⟨⟨Z490,Z3601,Z490,Z490⟩,(R u96 Z1200 96),(R Z1901 u69 69),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3921,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R u57 Z2081 57),Z2693⟩,⟨⟨Z849,Z4001,Z849,Z849⟩,Z1578,(R Z2272 u106 106),(R u120 Z2904 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268583 ok2268583)
