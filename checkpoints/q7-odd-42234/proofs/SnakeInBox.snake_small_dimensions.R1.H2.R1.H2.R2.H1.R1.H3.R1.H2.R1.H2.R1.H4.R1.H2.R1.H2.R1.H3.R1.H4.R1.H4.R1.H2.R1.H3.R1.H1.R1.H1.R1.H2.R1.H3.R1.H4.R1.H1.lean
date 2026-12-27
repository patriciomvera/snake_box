import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2312438 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123155503644696) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 125358017413317) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 5167996997) (lf 130857723322570)) (node (lf 1302559) (lf 279256166205636634) (lf 47834326425623) (lf 8389492796)) (node (lf 125355601207458) (lf 140200686117023) (lf 16980386013) (lf 3260687))) (node (node (node (lf 630829) (lf 1376296) (lf 630829) (lf 630829)) (lf 11611234469) (lf 118211393151171) (lf 495453140528185382)) (node (node (lf 18143619768329) (lf 136354743648356) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 15906480325) (lf 139104127639757)) (node (lf 14966579351) (lf 68723839311931) (lf 8120901719) (lf 8523726910)) (node (lf 127005338443943) (lf 292766964886405152) (lf 12913288357932668928030) (lf 3309861))) (node (node (node (lf 1812111379) (lf 105565599039546) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 3837319128084159954952) (lf 66527500755017)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 13893198023) (lf 131407411994799)) (node (lf 106113677893785) (lf 139100906021037) (lf 136904298930391) (lf 141304358772929)) (node (lf 3837174991453258285064) (lf 9445602264933327044768) (lf 9371954918370892693662) (lf 3195205))) (node (node (node (lf 237589) (lf 128655746220096) (lf 237589) (lf 237589)) (lf 35737416622121) (lf 8560262142083443769480) (lf 1117020816129425608)) (node (lf 4093911069) (lf 106115288719529) (lf 123159329751240) (lf 2072805)) (node (lf 11476983971) (lf 69823350956079) (lf 14966939803) (lf 3285391)) (node (lf 8560081976655523119240) (lf 4899512387) (lf 9445746397716005126304) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 56630151028807) (lf 486445941139210276)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 4094058533) (lf 7315529805) (lf 130857655943338)) (node (lf 6375596059) (lf 105016045559963) (lf 423386749323493398) (lf 17249050861)) (node (lf 56627600613411) (lf 140200551866543) (lf 139103322218701) (lf 3227927))) (node (node (node (lf 1679533) (lf 102266795671606) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 963883583378350274) (lf 128108608413863)) (node (node (lf 3246879176145877762056) (lf 1884262) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 279253966913847318) (lf 5436465223) (lf 1067481769849749676)) (node (lf 53328528793625) (lf 68723570860077) (lf 66526426882121) (lf 141304358887615)) (node (lf 127005875298467) (lf 141300197744825) (lf 15101321375) (lf 3309863))) (node (node (node (lf 3025491222364862709779) (lf 125356808634426) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702699) (lf 128107132035271) (lf 66527500738601)) (node (lf 102814874558611) (lf 66524816023607) (lf 16040714439) (lf 140203773452463)) (node (lf 864779649745649816) (lf 864795044787617948) (lf 136903762043033) (lf 141303956119745)) (node (lf 128104447402149) (lf 5033730115) (lf 436900847076180048) (lf 3211591))) (node (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1486246156383649867) (lf 1117020815994978472)) (node (lf 6241624093) (lf 136901614297257) (lf 5839151171) (lf 17249018073)) (node (lf 3020202019) (lf 69823216705567) (lf 14765605018) (lf 3211529)) (node (lf 1400875) (lf 5167980613) (lf 7181475939) (lf 3342701)))) (node (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 12027664488512367419458) (lf 15638241445)) (node (node (lf 118209782145171) (lf 128657893703776) (lf 118209782145171) (lf 118209782145171)) (lf 4093943829) (lf 14027432139) (lf 59930565189677)) (node (lf 10805829787) (lf 104466222637210) (lf 122060287959238) (lf 141304224522429)) (node (lf 56628540137507) (lf 7084410014100092207262) (lf 53332690001999) (lf 3244315))) (node (node (node (lf 647215) (lf 123157516910646) (lf 647215) (lf 647215)) (lf 15906349229) (lf 1035945575865442498) (lf 1071984270166769830)) (node (node (lf 119309428007063) (lf 1917034) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168998) (lf 7449731147) (lf 61030076833839)) (node (lf 53330676293661) (lf 68723839311917) (lf 8120967257) (lf 140754602934462)) (node (lf 1035927981531660455) (lf 141300197728417) (lf 140202833862815) (lf 3309867))) (node (node (node (lf 84672462880915) (lf 136351925076026) (lf 84672462880915) (lf 84672462880915)) (lf 11745452199) (lf 128107132035269) (lf 128108608659657)) (node (lf 10671579283) (lf 8120705081) (lf 53331750395977) (lf 1144045712696787118)) (node (lf 2617548835) (lf 1135012671898615964) (lf 136903761928345) (lf 1157564758855778496)) (node (lf 128104447402121) (lf 5570617411) (lf 436899747296051232) (lf 3293515))) (node (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 97318457409704) (lf 129206375243971) (lf 61030076801067)) (node (lf 14832345243) (lf 136902151184537) (lf 5570600981) (lf 16711884985)) (node (lf 6778331173) (lf 106115691405495) (lf 8389402717) (lf 3195149)) (node (lf 102816082665643) (lf 112713432342723) (lf 6913024067) (lf 3187075)))) (node (node (node (node (lf 110512261243017) (lf 123156577386536) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 127007083520195) (lf 61029808136231)) (node (node (lf 963870386419859607) (lf 139653010145376) (lf 963870386419859607) (lf 963870386419859607)) (lf 32988704571412) (lf 14027432133) (lf 13429720636300764741676)) (node (lf 10671579287) (lf 1548349) (lf 122060220711062) (lf 1153060608667254972)) (node (lf 96218610196643) (lf 35738356260897) (lf 69825498701855) (lf 3277089))) (node (node (node (lf 1695919) (lf 1490998) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 57729259970569) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 2031736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465886920854) (lf 14027448523) (lf 69826438291503)) (node (lf 10625756967207516225564) (lf 95509714830349899919622172) (lf 8120901657) (lf 141304359002337)) (node (lf 57727649128487) (lf 7121298999747529801888) (lf 17114587343) (lf 3277117))) (node (node (node (lf 172051) (lf 117660629778496) (lf 172051) (lf 172051)) (lf 16040452263) (lf 8560262142083443769540) (lf 128108608430249)) (node (lf 1286173) (lf 35737953443865) (lf 123709085573321) (lf 679987)) (node (lf 3422871587) (lf 69823350956091) (lf 1117015867454455960) (lf 3195139)) (node (lf 128105521225897) (lf 13624713411) (lf 141302345441441) (lf 3277149))) (node (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 483379) (lf 15772278987) (lf 495454789460115498)) (node (lf 12684861589) (lf 1116998273120665752) (lf 48384015106068) (lf 1153058409375531192)) (node (lf 125905424130211) (lf 106115691372719) (lf 8389369933) (lf 3326221)) (node (lf 129205167038635) (lf 112163609419970) (lf 106993846205060452603936802) (lf 102264782405656))))) (node (node (node (node (node (lf 548883) (lf 125354526933016) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 1630279) (lf 486445941139456068)) (node (node (lf 100615582834835) (lf 128657222615126) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 7315497035) (lf 130857723322538)) (node (lf 2214846487) (lf 279256166205571098) (lf 423386749323591750) (lf 8389361724)) (node (lf 125355869642914) (lf 105015911309487) (lf 15101304989) (lf 3293455))) (node (node (node (lf 147339658756124) (lf 136350717116456) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 127007486173379) (lf 495452590436827174)) (node (node (lf 3246879176145877778452) (lf 138553766936676) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 279253966913945638) (lf 15906611405) (lf 139104127639725)) (node (lf 14966841503) (lf 4094124077) (lf 5973401625) (lf 8523595838)) (node (lf 127005875314855) (lf 106115691421881) (lf 15101321431) (lf 3162407))) (node (node (node (lf 3422724115) (lf 109963645616186) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 119310502125765) (lf 66527500754985)) (node (node (lf 1270031589472165906) (lf 139654889193596) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8120639543) (lf 14966972619) (lf 140203773485263)) (node (lf 123705863938201) (lf 139100906021021) (lf 123709622509721) (lf 141304224751841)) (node (lf 3837174995301750325256) (lf 9445602263833815416992) (lf 1843297) (lf 3227973))) (node (node (node (lf 86321931657363) (lf 1572928) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 8560262142083443753096) (lf 1117020816129425576)) (node (lf 6241394717) (lf 106115288719513) (lf 712787) (lf 16913465572)) (node (lf 93469629776035) (lf 69823350956063) (lf 14899970250) (lf 3326211)) (node (lf 8560118005452542083208) (lf 5167947843) (lf 9445746397715736690848) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 56630687899719) (lf 15906709733)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 4094058517) (lf 6241755205) (lf 1941613)) (node (lf 4228112407) (lf 103916399583387) (lf 423386199232135190) (lf 17249050845)) (node (lf 30239724216359) (lf 140200551866527) (lf 139103322218653) (lf 3277079))) (node (node (node (lf 13691617436) (lf 105565330604086) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 1035941177416278210) (lf 131407143297191)) (node (node (lf 88520954929289) (lf 136354877866086) (lf 88520954929289) (lf 88520954929289)) (lf 105015777091735) (lf 6376005711) (lf 1135037413527748780)) (node (lf 53330676293663) (lf 4362575917) (lf 48934106505241) (lf 141304358756543)) (node (lf 127005875364007) (lf 141300197744817) (lf 123710025162959) (lf 3162411))) (node (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 114912455614601) (lf 57731139051561)) (node (lf 10537361555) (lf 66524279136297) (lf 16040845519) (lf 1144045712696983758)) (node (lf 1008894837821505688) (lf 1135012671898730668) (lf 136904298930377) (lf 1157564759124410592)) (node (lf 97318121824393) (lf 5570601027) (lf 436900847076180000) (lf 3227975))) (node (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 13893214411) (lf 1925227)) (node (lf 10805813403) (lf 136901614297241) (lf 5839151123) (lf 17249018041)) (node (lf 6778298403) (lf 69823216672815) (lf 14899822746) (lf 3227913)) (node (lf 58827831861283) (lf 6778593349) (lf 6778806339) (lf 3285391)))) (node (node (node (node (lf 145138219417609) (lf 105564391079976) (lf 145138219417609) (lf 145138219417609)) (lf 3288703013) (lf 12027736546106405347394) (lf 128108474179749)) (node (node (lf 118209782210711) (lf 1835104) (lf 118209782210711) (lf 118209782210711)) (lf 32989107339300) (lf 13758980293) (lf 68726792478797)) (node (lf 10805829783) (lf 855787295844155546) (lf 122060287959190) (lf 16980484317)) (node (lf 56628540203047) (lf 9371810785588483047582) (lf 69825498701911) (lf 3277083))) (node (node (node (lf 148439304618014) (lf 125356540198966) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 1646665) (lf 127558852591782)) (node (node (lf 119309428007061) (lf 136355146301546) (lf 119309428007061) (lf 119309428007061)) (lf 104465954168982) (lf 6375989319) (lf 69826438324303)) (node (lf 53330676293657) (lf 68723839311901) (lf 6510288921) (lf 1153061708313116862)) (node (lf 1035927981531652258) (lf 141300197695665) (lf 14967038159) (lf 3178801))) (node (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 128107668906181) (lf 128108608659625)) (node (lf 12550660251) (lf 3825541145) (lf 1513254010252525640) (lf 1144045712428351662)) (node (lf 2885984291) (lf 1564735) (lf 1117015867454570696) (lf 1157563659344150720)) (node (lf 128104984289445) (lf 6644359235) (lf 123710025113761) (lf 3178833))) (node (node (node (lf 47832447000599) (lf 128656283091016) (lf 47832447000599) (lf 47832447000599)) (lf 105564995961004) (lf 15772262603) (lf 495455339820105802)) (node (lf 10805813397) (lf 136901614182553) (lf 6241689621) (lf 141303956185305)) (node (lf 6778363941) (lf 106115691405487) (lf 6510321693) (lf 3244301)) (node (lf 129204361732267) (lf 125907571876035) (lf 6913024035) (lf 3219847)))) (node (node (node (node (lf 11275534473) (lf 125355600674856) (lf 11275534473) (lf 11275534473)) (lf 7315234853) (lf 118211393167559) (lf 495453140528414790)) (node (node (lf 963870386419851410) (lf 126459138850916) (lf 963870386419851410) (lf 963870386419851410)) (lf 32989107224596) (lf 14832771277) (lf 13429788191944845393964)) (node (lf 12819095707) (lf 4362575931) (lf 1777753) (lf 2089087)) (node (lf 100616656707747) (lf 292768064666533936) (lf 69825364418639) (lf 3326241))) (node (node (node (lf 13825851550) (lf 136351656640566) (lf 13825851550) (lf 13825851550)) (lf 7449485359) (lf 3837319128084159971396) (lf 66527500755045)) (node (node (lf 7969822186296669536392) (lf 2064508) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 14027448519) (lf 13503516619794991923246)) (node (lf 106113677910169) (lf 106115557187757) (lf 66526963769369) (lf 141304359002305)) (node (lf 26940786647049) (lf 9445602264933595545776) (lf 17114587295) (lf 3277119))) (node (node (node (lf 1946361877) (lf 123158187999296) (lf 1946361877) (lf 1946361877)) (lf 16040583343) (lf 7969930299079227113608) (lf 136904835899561)) (node (lf 1946378261) (lf 66524816023593) (lf 123709085556937) (lf 6577340466)) (node (lf 6644129827) (lf 35738356211759) (lf 14967087307) (lf 3219847)) (node (lf 128104984289417) (lf 13624729795) (lf 9445746397716005191888) (lf 3342685))) (node (node (node (lf 10256632915856673923090) (lf 139651399532616) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 417827) (lf 15772246211) (lf 131407546245323)) (node (lf 14832345237) (lf 1531963) (lf 50583441014804) (lf 2072701)) (node (lf 125905692565667) (lf 106115691372703) (lf 8389369885) (lf 3162383)) (node (lf 102816082649251) (lf 1026932878649893058) (lf 1876069) (lf 105563317338136))))) (node (node (node (node (node (lf 548899) (lf 126454038577176) (lf 548899) (lf 548899)) (lf 1053937981860438178) (lf 47833655337027) (lf 486445941139456036)) (node (node (lf 118207768879251) (lf 1753174) (lf 118207768879251) (lf 118207768879251)) (lf 3959840803) (lf 5436448837) (lf 1071986469458493610)) (node (lf 4228128799) (lf 270248416591036442) (lf 423386749323591702) (lf 68726725247036)) (node (lf 125355869667493) (lf 105015911309471) (lf 16980353229) (lf 3326223))) (node (node (node (lf 1417373) (lf 138549740404776) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 127008023044291) (lf 131407277777095)) (node (node (lf 3246879172297385738248) (lf 139653278580836) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 279253966913945622) (lf 8707854109071898132676) (lf 1135037413930598604)) (node (lf 8191210140627843104918) (lf 4094124061) (lf 53332287348809) (lf 69826371108926)) (node (lf 100617059360931) (lf 141300197744829) (lf 15101321423) (lf 3211559))) (node (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 128106595147973) (lf 57731273269289)) (node (lf 102815008792731) (lf 35737953558569) (lf 16040714443) (lf 140203773485231)) (node (lf 123708011454621) (lf 139101174472877) (lf 136903762043081) (lf 141304224751809)) (node (lf 3837174995301750308872) (lf 1597507) (lf 53332690051153) (lf 3342661))) (node (node (node (lf 10470203538) (lf 136352327729216) (lf 10470203538) (lf 10470203538)) (lf 1369121227842879528) (lf 1663051) (lf 1049465172316979368)) (node (lf 4093878293) (lf 136902151184567) (lf 680003) (lf 2039929)) (node (lf 1351717) (lf 69823216705591) (lf 122060556288154) (lf 3350935)) (node (lf 8560118009301034123400) (lf 55530505150531) (lf 9445746396616225063072) (lf 3309923)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 56630687883331) (lf 130307766132933)) (node (node (lf 100615985488019) (lf 125359358771296) (lf 100615985488019) (lf 100615985488019)) (lf 3422855189) (lf 7315497029) (lf 68726792478821)) (node (lf 6375596055) (lf 105015911211163) (lf 122610110881991) (lf 17249050813)) (node (lf 56628003282983) (lf 140200551833775) (lf 1135030266232406172) (lf 3162395))) (node (node (node (lf 385055) (lf 109963377180726) (lf 385055) (lf 385055)) (lf 12684992677) (lf 1035945575462789314) (lf 130857454854342)) (node (node (lf 119307817394327) (lf 138553901154406) (lf 119307817394327) (lf 119307817394327)) (lf 101717107859607) (lf 7449747535) (lf 1957999)) (node (lf 35736342732825) (lf 4362575901) (lf 66526426882073) (lf 140754603065566)) (node (lf 819750800968704162) (lf 141300197744801) (lf 140202833862871) (lf 3195179))) (node (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 128107668906183) (lf 66527500509225)) (node (lf 12550643867) (lf 4362543145) (lf 8781650092566125297862) (lf 1144045712696983726)) (node (lf 1008911880453079196) (lf 1135012671898730652) (lf 123709622395033) (lf 1157564759124410560)) (node (lf 128104984289447) (lf 6644342851) (lf 436900847076114464) (lf 3162443))) (node (node (node (lf 47830433718291) (lf 123158724870216) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 129206509478091) (lf 61030211084331)) (node (lf 10537361557) (lf 106115288604825) (lf 6241804357) (lf 16712016089)) (node (lf 3020234789) (lf 69823216672799) (lf 1810525) (lf 3326217)) (node (lf 10994520702001000833058) (lf 6778626117) (lf 6778806307) (lf 3309935)))) (node (node (node (node (lf 145140366901257) (lf 109962437656616) (lf 145140366901257) (lf 145140366901257)) (lf 4094042157) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 819742003801809042) (lf 136354475212896) (lf 819742003801809042) (lf 819742003801809042)) (lf 32989107339284) (lf 14832738507) (lf 68726792478765)) (node (lf 12819112095) (lf 103366643761306) (lf 118761685827734) (lf 16980484285)) (node (lf 10846928735012546469922) (lf 9371806279240076607646) (lf 53332690001951) (lf 3178785))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352037526) (lf 7449731143) (lf 69826438324271)) (node (lf 10625612834976808796184) (lf 8389107757) (lf 8120901705) (lf 140203706269886)) (node (lf 1384489) (lf 141300197695649) (lf 17114587351) (lf 3211569))) (node (node (node (lf 1677893651) (lf 139650460008506) (lf 1677893651) (lf 1677893651)) (lf 16040452267) (lf 128106595131529) (lf 136904835915977)) (node (lf 12550627475) (lf 8120639529) (lf 1513262256791076940) (lf 811091)) (node (lf 6644080675) (lf 35738356244535) (lf 1008925627905540248) (lf 3162371)) (node (lf 101716168319113) (lf 3615931174303144902723) (lf 141302345474265) (lf 3211601))) (node (node (node (lf 47830836371475) (lf 1638472) (lf 47830836371475) (lf 47830836371475)) (lf 105564995961000) (lf 13893198019) (lf 495455339820105770)) (node (lf 12684894365) (lf 1116998273120780456) (lf 50583441129540) (lf 141303956185273)) (node (lf 10773348923201055662114) (lf 106115691405471) (lf 68725987057741) (lf 3260685)) (node (lf 102815948431523) (lf 125907840311491) (lf 7181459523) (lf 92369177608216)))) (node (node (node (node (lf 13423018121) (lf 126455112319016) (lf 13423018121) (lf 13423018121)) (lf 7315365933) (lf 127007486189767) (lf 495453140528414758)) (node (node (lf 1253401) (lf 128658162139236) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 15906513101) (lf 130307900350669)) (node (lf 14966579355) (lf 35738222026797) (lf 6510288983) (lf 69826438225983)) (node (lf 127004935774371) (lf 292768064666533920) (lf 69825364418591) (lf 3178789))) (node (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 3837319124235667931144) (lf 57731273498697)) (node (node (lf 7969822190145161576584) (lf 2080894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543159) (lf 14966989007) (lf 140203773485287)) (node (lf 123705863954585) (lf 106115557187741) (lf 66526426767385) (lf 141304358969569)) (node (lf 2066251531580122365960) (lf 9445602264933595545760) (lf 140202699579599) (lf 3309887))) (node (node (node (lf 1946361877) (lf 125357211287616) (lf 1946361877) (lf 1946361877)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 128108474212521)) (node (lf 6241361947) (lf 66524816023577) (lf 114912791199944) (lf 2072825)) (node (lf 11208532131) (lf 35738356211743) (lf 14967087259) (lf 3227907)) (node (lf 6789194545579406164104) (lf 111063963566275) (lf 8302034753247350751392) (lf 3162463))) (node (node (node (lf 10256777031044749778962) (lf 123159664394326) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 417811) (lf 1053955576194228418) (lf 130307900137643)) (node (lf 14832607389) (lf 2287666513556575436826) (lf 1761367) (lf 68726792364093)) (node (lf 125905692598437) (lf 140200686117047) (lf 12839492374438441746460) (lf 3211535)) (node (lf 129204361715875) (lf 125357748953282) (lf 59930162520133) (lf 109961363914776))))) (node (node (node (node (node (lf 141841429446674) (lf 1245208) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064430763) (lf 47834058006599) (lf 468429893160960036)) (node (node (lf 100615985504407) (lf 136353804124246) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 6241787981) (lf 129758144315562)) (node (lf 6375612447) (lf 279255615845777434) (lf 396364601467912214) (lf 68726725247036)) (node (lf 1368103) (lf 140200551866551) (lf 16980353181) (lf 3211543))) (node (node (node (lf 1679517) (lf 139649252048936) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 3246879176145877778440) (lf 128658296356966) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 252231819058266134) (lf 1695823) (lf 1135037413930598572)) (node (lf 1318945) (lf 8389107771) (lf 66526963769431) (lf 141304358887647)) (node (lf 127005338427555) (lf 106115691389089) (lf 17114603743) (lf 3227943))) (node (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 110514274869385) (lf 66527500738633)) (node (lf 10671595675) (lf 35737953558553) (lf 14966972615) (lf 140203773452495)) (node (lf 123708011454617) (lf 139101174472861) (lf 119311441666201) (lf 141304224555201)) (node (lf 97318121824421) (lf 4765294659) (lf 53332555735073) (lf 3162439))) (node (node (node (lf 10470228117) (lf 138551351017536) (lf 10470228117) (lf 10470228117)) (lf 1369129474381430828) (lf 1486230763086635074) (lf 1117020816129196200)) (node (lf 6241361941) (lf 101717107875993) (lf 679955) (lf 17249018089)) (node (lf 2751766563) (lf 69823216705583) (lf 14899970202) (lf 3178761)) (node (lf 8560118009301034107016) (lf 6778560579) (lf 6913040483) (lf 3309933)))) (node (node (node (node (lf 13020446866) (lf 100066832859176) (lf 13020446866) (lf 13020446866)) (lf 4094009387) (lf 56630687948871) (lf 15638241477)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 3825508373) (lf 7315628109) (lf 59930565189709)) (node (lf 6375858207) (lf 104466222637226) (lf 122609976533143) (lf 141304224653533)) (node (lf 56628540153895) (lf 140200551833759) (lf 1826911) (lf 3195163))) (node (node (node (lf 647199) (lf 117659958689846) (lf 647199) (lf 647199)) (lf 15906218149) (lf 1035945575865450695) (lf 130857454854310)) (node (node (lf 101715094462601) (lf 139653412798566) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 6375989323) (lf 69826438324327)) (node (lf 53328528777241) (lf 8389140541) (lf 6510288969) (lf 140754603065534)) (node (lf 1035923583082487970) (lf 141300197728441) (lf 123710025162911) (lf 3244331))) (node (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 119310502125705) (lf 136904835916005)) (node (lf 102815008776339) (lf 4362543129) (lf 53331750412361) (lf 1076488969238724782)) (node (lf 1335331) (lf 1135011022429847708) (lf 136904298930329) (lf 1157564759124213952)) (node (lf 128105521160359) (lf 5033746499) (lf 436900846807679008) (lf 3195211))) (node (node (node (lf 30238650343447) (lf 125357748158536) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 13758980291) (lf 59930565173291)) (node (lf 12684861595) (lf 136902151184553) (lf 6241804309) (lf 16712016057)) (node (lf 55528357437477) (lf 96111964126363120197550110) (lf 6510321741) (lf 3178765)) (node (lf 10994736874783114616866) (lf 11953940561512800755778) (lf 7181492323) (lf 3252619)))) (node (node (node (node (lf 145140367032329) (lf 117659019165736) (lf 145140367032329) (lf 145140367032329)) (lf 7315267629) (lf 118210990497987) (lf 1892455)) (node (node (lf 963857191877664914) (lf 138553498501216) (lf 963857191877664914) (lf 963857191877664914)) (lf 30789681315860) (lf 15906480331) (lf 68726792429613)) (node (lf 14966595743) (lf 104466155389082) (lf 999917878962077846) (lf 16980353213)) (node (lf 10847144907794660253730) (lf 1581121) (lf 69825498701903) (lf 3211553))) (node (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 48933166964805) (lf 130857387475110)) (node (node (lf 7969714099905612644488) (lf 139653681234026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552431766) (lf 7449862223) (lf 69826438291535)) (node (lf 10625756950164884652056) (lf 8389107741) (lf 5973286937) (lf 141304359002361)) (node (lf 26940786663461) (lf 141300197630113) (lf 14967038111) (lf 3244337))) (node (node (node (lf 1677893651) (lf 109964048269376) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 128107668971721) (lf 136904835915945)) (node (lf 837756402579759250) (lf 8120639513) (lf 114912858317001) (lf 811059)) (node (lf 2886000675) (lf 35738356244511) (lf 1117015867454570648) (lf 3187075)) (node (lf 128105521160357) (lf 13356277955) (lf 141302345474209) (lf 3342673))) (node (node (node (lf 47832446984211) (lf 136352864600136) (lf 47832446984211) (lf 47832446984211)) (lf 450611) (lf 129206509461699) (lf 486447590205374506)) (node (lf 14832378013) (lf 1116994424628641944) (lf 50583441129492) (lf 141303956054201)) (node (lf 95119098552483) (lf 140200686117051) (lf 68725987057693) (lf 3293453)) (node (lf 129204227498147) (lf 125907840344261) (lf 7181459491) (lf 100065759117336)))) (node (node (node (node (lf 13423149193) (lf 128654135607336) (lf 13423149193) (lf 13423149193)) (lf 11879686315) (lf 127008023060679) (lf 468430992672604198)) (node (node (lf 18143619768341) (lf 1867876) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 14832738501) (lf 130307900350637)) (node (lf 12819095703) (lf 35738222026781) (lf 5973401673) (lf 8523726942)) (node (lf 100617059377319) (lf 292768064398032928) (lf 12913153249393488019486) (lf 3227941))) (node (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 3837319128084159971336) (lf 57731273498665)) (node (node (lf 7969822190145161560200) (lf 138555109113976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 16040730831) (lf 131407411994831)) (node (lf 123708011454623) (lf 139101174472891) (lf 123709622509769) (lf 141304358969537)) (node (lf 3837174995301750325284) (lf 9445602264933595480224) (lf 140202699579551) (lf 3350935))) (node (node (node (lf 204821) (lf 126456722931776) (lf 204821) (lf 204821)) (lf 1450033) (lf 8560262138234951729288) (lf 136904835670185)) (node (lf 2214830101) (lf 66524279021593) (lf 123159329751244) (lf 2040037)) (node (lf 11476967587) (lf 69823350956087) (lf 14832722075) (lf 3260675)) (node (lf 8560118009301034123428) (lf 1613893) (lf 9445746397716005191840) (lf 3277151))) (node (node (node (lf 10256777044239291965458) (lf 125358687682646) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959873587) (lf 1679437) (lf 131407411765419)) (node (lf 8117414157133615939732) (lf 279256166205636650) (lf 52232641470535) (lf 8389492828)) (node (lf 94569275629730) (lf 140200686117039) (lf 15101305037) (lf 3244303)) (node (lf 129205167055019) (lf 125358017388738) (lf 59930162520101) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p2312438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd42550c01901792a7e2138636953b11e43404a9b82820f0a4c5c98b0c5d2a6623c86bf0d012a5e23c84cc952b0b044864a93883e1462548c53f0a212a3e00c80be950b19f42b4477d81d60ef23b8c5770d6600cc3be87f30ee22a1434a869300452a361f983dc951704741884a8983f20c3a3bdc77b00652a1e2d3873094af102c52b49fb881627ea2bbc577066e1c0a542c7010dfe0cdc19a857500452a0e123824505452a061b68a7f8b321c8a02dc05b066e0a5253ec277058629ee19b870301ce0a522cfc59f00651dde01187e10eed29e607d85dc8eb31d6400347c38fde1f0a53bc1a10c6529d60ff830e8f831fcc3e04a738cbe154437c45098d5a1c742844a71809a03b403245098a12100c3184a6f82be060a536c161061d29ae35e873494d306442f9861c94cf197c2a286f894cb1abc38f47d389a61f4c0194a6384020c3a530c5b50e69297e08880eb0295295e52b861a94bb0c643804a5b8cbe1be252cc47707b9295e36a85068d4f0c5c18780ef12011a9635280290d4d1f1e3f887c694ab068c1584a5383462682528c27f06ca0c02527c8e30e4229361ac882a949706a415c4a4988161422523c5770e0603842e5452b8b3a1c8a1d7c0730a56141a0eac1d703aa118a1d2c3af074a0ac21a4c02700520d22522c51d13b5290e31d861e94830dec04382b2947f17bc36d4a3d909a0c844304a3b8bce1fb221bc355054510d621b84350b9128e61c78730946f09e413b8828946b179c2f488a68ef71fc43bd4a3387b211f2518c2c9054928be39a872d06ee1d4a516c03300f61e043f5878a945709e41494a298a4a138c4ee4a278ada1bfa512c5ef0d5e2482511c27705860a92510c3530e41273e005804f139d287e02f84fa943b0fac21d4a1b8016109404a851894331af43964a17830e268250ac6ad0d05284e1f584fa942306743174a0f8d5a1c82506c4030a05282e1ac8720941317a43024a07854a246c151477f8efe00ca502c40b0a0d280e39d89929403002c06a89ce93ff0cbc38349fd8da61a024fdc5ef0c3527e613b829287330e642e549f782e224da4fac68b0c0527ce02f829693e305c414949ef81160b8c05e49ed8a7226aa4f5c31b060127a627189ae93cf05c414b49ad8a4626b24f2c06913c1278e29089e189c614124efc0730a0927761f584f493b7138c27a49d98c8e24e24ebc4e309ed04a609485ce93ab06a431b49d3835218ca4e8c47d0ac5273e23e856a939b1abc30d49cb8b261c7a4e4c6af0c39271e27284e711e127162f4868f07da180a4e1c68d0e01270613f86da921309dc15347598fe61d623adc75b07ce242247dc8fb006526fe03982a6937b19e433a848308cd26ee35789889373016c14a495780be255a4dbc2d104f20c6c149476f8ede008a4dac3270e0526ce34686fe936315c437f48f58c8e1fb23abc75711e926be2058502935b138c4d5c05f09ed26a634586fe934f0cbc38149a580be0a523f6c3eb0c051aee01986bb0f061f843f647cd8fe21f321a6c3d909260ffa1a5c34d004a0d2a4d1c1a303c90d161a3834493430b84158458b828a162c2ef499f893e0fe24cec49f07fd266e1698999802202a24cbc99710e2192c40e49978c7a18fc40a49078b0e241a4cac42107b9264e1be873093231074316498f8d5a1c7a4c6c4030c6d262e0c382a293130d7c390496b86be1c8a3ddc03306de1e043f587ba8fbf061c31047dd8816186a3c2c4ab12d51d963f887dc8ec300cc3b287848b3f1e043b087df0b3d261e1938300930b035418b49838d6e1c7a4c0c41f0a2925fe2f386da92fb179c30d497b8bce187a4bcc371056525de0d1862e92eb1b1c3964973883e18b24b8c257007525be201861a92db165c2e7896b895a1c7a4b4c53f0a25259e2d1851292cb16b439849638d5e188a4b0c27f05451e363f8878c92bf1c8c25b87208f1f1fcc3c7495d8b261c8a4adc503096a1c7a4acc5ef0c39255e27184f892ab0c8438149538b6611e42b54951867e0c424a7c58f0e3d25360d182b4929716dc28c494985d20ad24a3c47b0ad50d161a2802a928b16d428c47a78fde1e9a4a0c03312821df24a1c40f0a0612dc30d49418eb61e3c061493f883e18ca3e5c7ef0f9524f613c8327052524ee13b82bf052d24e61f58606926f179c30249358992249a499c6c91263132401d492f84021a22496c19d0cae18ca495c5e90d1a19ca494c68d11c1249e12d803a924b17a433c4923892e15a2490c18f0c39247e2628562923b07c4189491b80f201dc48cc1910326236646c8006922f1b844464915871616fc39a491381fa0c42488c0d50acd243e1f38602921b01cc152490b831e0a8a484c759000d23be003817311dd241e2c2802a920b0e2418b4903868623a2480c6830d1208c424b802a91ff095c0b148fd82ca058a47dc77d11f3008c3ad877091ef1d5c02c88f58eaa001a479c47b0d0d23c600388ef80461d543f8876e91db1cdc39647d38fa61dea475c225061d1f4e3f887d291d31a8c350802a91cf11e4472c5b90ac5238e1b2872091c30cbc38048df883e144246ec41511b711d41ee48d980661d643f9877c91af1df401948d580a60142469c3d90d0123460458514919f068c31948cd85b6203a465c2c305a220aa464c8b9113e18ec45448c5918a231e298852110f92316443851d1129) (q (ReplayFast.packedGroup 6 0xa5c02c805f10022b6439187210b1e12dc597887d148620c4570810d05492cbe25b84e30b3a1b6c2f685eb1669290e52082e30116146415982b508060de40c38b2f1486223a56cc8950c920d4c1b4836506ce20c417183bb04be06fc0c382b700d2022c462887d09c6141428386db0b360f4c56c41bd837a22ea5a3c359154d2d1658689ab168713942738758968305841014b3f85e21524520808b0a260acc2d9837900752ca659d89b68b8b2bcc58e816716762ca41b483670e3a1e420c4c189002a07020dec1bd0b892a9e18d8aa6967b138c44545c5904e171436e88c08bf321a41aa883e8b8b0b5456e86e1114906f636e81bd0bf2208c56986e1167a1c8c40d82d70fea14c42c78593102e022c28c85130806151c40a864707d610ec2e284f509f61b541478938967b0b5c3fa853105760d4c15980690116205c57cc59313c117e60de82bb0dba0afc16a82cd05a6219457c883b101217e43914b2f964a14644c0c5b3007522ce2a389808bf3163c2c985f9110e0de41bd808b0a3224d439082b5164a22ac0d786af0076058445984790d112c96213803a95f3202441d83530bf22be41598069011627844434af995ea231256bc3eb09f117e62c98af5110d06f636e8279164a0e5c41085f9117214c458e8af3052e016402f8add0f1e0da41b387910b2e164c593877b11ae00143b387950f661dbc58681350ba2134400a8267037a07140c38af90c721b8443f889b127e21ba3c8c531165e04d456b478f84f214c414b805f00b22bcc58e87210e4616642cb8791164e1dec46b87670f2a1ecc3b7878f161a04d406185d1060e13440ab801504ce06f23c8c23b048209140de8307037e030c32687910ed6005259bc0c10acd17e61cb827902e2059c0b68b370a622c745948b3b0e3a0da41b38ad7165e04d402f8b270f0a260c35985c90ade2c143bb83cd8db613e41e685f8964f14c45934b3b8a621c8c2cb85990e422c740b38279167605b40b3817104f215bc5868b050eee235c36d86b50d7209042fc83cd05fe0a4427c4b3b96562cd427284f516730f3436d4b358ebe1d743c9877f01862cd259bc6e111412cd6120830696671dec46b876f161a0fb427d4b298a622c7438f87210b32165c1b38b278ef61dfc46b876f161a0f8c595875c964b1b745938b2510ca2ca456ec53104f205c43248b0915b92cc62988af3163a09e43908a4f06ce1dec3bf88d70f2a1dbc58683e316561d740b3829700be1fec09a808b0ba2144c268854710ad2cae273805909ed0f8e27283e309e92c9636e8b2706b21c8418d8b2b0b2e166413c8b2495c30a945418ae100f92cae13c872306d20d9c1ac88650a622c745798ad7165e2cac09a4b2f8f2a1e5c3bd8b0d165b1e142e44b2b80be0a5c0b88b298dc22172593c27910260d6418d87210e4616642cb8b25963a0a5418082ff00b22c4a591c1f70d052c8618d8b1f82560e7258ec279064a2c6e0308294963300440e14ae78bd21ad45734b1782e228aa304c1710c112c5602080db162709044a04b11898628ca4a7c6ad129d2c3e2f885f311b12c362b9856f11f12c2e16a8af384f22bca584c297160f1b542788606960b059c0b689c69607139427387569603022c05c49ab8a6626aa57fc05f0fe92bf61ac87228d371a6c01187e895f7022c2894af9831a062446c4af785c62bd604582b295e70c8c0b6829295e3147428f886c95df0d941524aed899210a2575c9df10712ba6327862c95cf181446b868f11f12b963c3807a800f0fbc00387c495c709e436d4ae18f121dfa56fc1350ec61e6256ec2790db60a5c51585eb0bda018402c83230eae1dbc56dc56f07da13d256cc5ed11b12b5e2e5896d0ade23ea56ac2d105aa204a569c2d50586203a3e8c31b0fa12b462de85bf00752b3e25e84c708c12b3610086a6959720dc34688329593095412c8162958f069c31b4ac59076214455488c0958700e426186890442080a560c4c709860f7204cc12101312afe25e84e0939317bc4e44a4d812a14524b5ca4d12d52af61ac8365105529363918aa914992ade55b8abb916e1a344524ab9823a035a55bc8b71562229255aca3515671a34301496b908225ac4144ab18bd2180a557c8b10d1a227a554c3650e4527c626586d312a300d42e047ef8242025a296c7ef10fa14b4400493d81220aca3f9c3270e011fc6138822b043e1a0a3f7c5270a761ffa3f5c02701ad140636d861f0a020a9a3f2c68104421aaa0bfc15f02fd1f860b8893c8fa309e416689f0844b11ec1ee42218d020894344417f844205fa162c27f06aa0b1448547cf8a3e27a23dfc37112a11eb61248aa880471efc01140078f7e001a3cdc7bf0f351db63df876c80671f8401947ab8fc21f423bac7eb0ee91d8e3f587628ebf1fac3af475d8fde1d723cfc7ef0f3d1e263f787888ed71fbc3b547a38fe61f3a3c1c7f30f591e063f887aa8ef31fc43d145f98fca17e2019c78300651dd63c0803280471de401147738ee6008a3b1c7750045001e3b180068ebf1d7c003475d8eba001a524c529149128ee31e8a3a9487179c52149638bde258a539c2f314e529061718a4093ef18fc4fb458b8e8e162a537c22114dd28ce2498a32955b15042884aab8bce17c42f98755800e05d43aa87f10f392aa610f8272954f04cc167839c954b03f42c68aa38052) (ReplayFast.packedGroup 6 0x2082182c15502e901fe03f8057060a2dec5bc8a410a9e201c16987e69483163c3f382cd05a6218c4038749028e2dac2ef47e7864e26d438085790af62bcc3bb87e7148209e45ba4b7b8e462de61a9836506b220e443182e50e921b7c158889f0fc20b4c403814707820ef41258b6f845209c2182c07f060a2dba5bac2ff0cda1c82182c8b9060a1c844af82d5163a0c9c1e64b6f96de01fa580c14716012dbe45c83050e452dae2b689b4962f14845964b0185c62c02583c2cf134927be25c84dc8f1311141eb83fa8eb71e2446b410987b61304214407f96622084084875b16d601fc02b48f7820604e2407c3e908751e2648b86da80ff09e445c88bb05aa01fc2c788f7110a1b8444f8171052e1e242a1805f100d1e2617d8b0680ff22e416a8875072e007c2e1872315521c7c1b4836710722c5c44289ef100e26e429e880f0ef61dfc3ca8789027201fa4f7c1470a8627ba58bc71f0d5a21d445c852909c6140c201840b16ea22a23adc75b16de22ea583c58b0b022ddc2b3813f01ae013c4b3475b917222ec16a8397086609e458586e1113e05c4324829700be2c1c02c875b0ed21ed400a81c1838a070411b826691ef0b5413c84e30b021b8444f81710c922c5c18c87190db61a2c2f585ed0c120fb447b4b778b02168c2ef4b7180461f5a59fc279064a2cfa47bc27915e62c7414b88f70edd2dae02b8b6b021304245b94b158a862bea084cb7104f2218c1ac831b052a0c0417f895f0e42042458a4b758c5a1b843344b7395fa218a5b8c2d5059a21925b7c8b905aa218c18d8b170dc2227a5b6c05f09f1237e29f88de96d71d1c45d4b6984361c025b3c6950e01028605081c296c304cc1cf4b5787b2124c1fd440586b22d8202bc05716ae015c46186dd08092b763b58772880b015c413889911820b542028add1149101602b86e1118507be20284e880fb00fc03e415b82b607ba02bc05711252d8e2718a0c80af2cbc02b4b4f85a62692274c4e90a05015e02b8b318dba22ea596c4e30a050f4e1e9841296531a0438785629627151446f4b058976137a562c4c108f925064a0856280af015c5628b2f11292b1602b8ac510322d3c182c36906ce0c12562cb2f00ad01fe008899b014e015403f498d830e26324a0c11d0ad104d609a87750f31208e2e784870b95203e326801116c51fd60d586368f230694158405780ae224a2e2c65112e50f3613c829506020bfc02c8109162509061f48412837b0c9414a4057837a090441085c50ae615bc45c805f0a660b4c391836706d21c7c13c8b0b052e05c40b380570eee260c3598b05079917162b988b90e460d641b3836916161e42120c56d04f2163c2cc85970b8a208c2b380c1101e1fd416b805f052a0c8c5868b650481203e2cb8599101e090639083070602083c1208b0d11ad203e1b28941101d171659685c48f1f123c47c45c59172165c5858b0d16ca17120dec2fb037a2ca45548ac5101e2cc43c74b2984f216642cb85931652208c407853115a60d944718b2b15c22584541805f1356235c14b815116852ca65948b2d9172165c2cc805706ce2cb2594c8b915ee171616a8b290b892bde1b28838837b06f457b882116631c8c1b38369166222e259dc167052d2cc62998ad900ad2bde57b8820937309e419289b895ef2bdc45c8b2d80be0b4c13c8b3b052d2bde1698b1d0b320d9c02f853305a609e45958af3052e059c596405780be0b4c13c8b0b052e059c02b41bd837a20824a0c593102e0d4c1ac8af7102506f60de88b90f1f1c8c1ac836706d22c2c5b4879084c31c2c2b341bd8b1e06f43c78b3104c21c823c7c51b0a622d9c46242618d5a164c2c7827904c20c945b482ff060222fc404888703d2030404585670ad61464387858507b61304341847c84c3165c2cc82790f1e0c6c166839b0602098459589408f1f22e42e2c2d50b8a1e3a5b4c2d516392cc62c98b3111092d9e289808b10112cc65b382bb16620b8c4034b318e3a0d642cb85990b1e2cc44324b6786a62bd4403432986521c0410882fe96cb0da41b388d6899f133c203843e96c71e1425a843e95df09fc5774b6182660e725afc10b020a029a5aec10f0b22235a5adc03f09d6141256fc8f911ae165c56c87850aea2b7c2e741ef8cde07ba5acca2b15e6059c4784a418fc21a620dec1bd14822d5e597889896ab1b7c4524a41837a29045978b4f84f20c9c38082ff0e421a2c33681e90d5a1a0c44846718ce207ba59fc06105312cd62a48afa948306f41a9836906ca0d9c1ac8b35165e2064418885b169e0b4c4008b3f10620c9c36f888d136a15b42bc857b1002216c172870113861a5c448876f0ef6129c15982b11482020c2e0856308f62d4e00781a500752d462a886550df12d3e40c86df0fc222324adc59b12b52d3625a85029697166c4c14b498dbe200a59acb35165e206259ac36706d22cbc44a830585aa09e419389b50e022c2c5158b1d052a123c0b3805909de1dbc3b9875d0db61e343c085f5018607bc1824b2f8ae226d2596c3e315b3165c59643e38ef60f8c46b40578a621dec46b8b0d00ae2d0c27b405780ba015c1f1c76f07c61d62521c41f0c6d1d6e48b86db0c0e0a143ad49178bda17ac3ac41bd837a225c44c88191486216c18d82cd162e245a521c6dd0dc222340b88279112a0b5458b8319064a))) (q (ReplayFast.packedGroup 6 0x1b7c36e856b0ac6046402780f1154a035c4988c590836105c66e803a98b31b7c44f88a9147621d2498caaf197231644984cdd801e0e2466dc1fb061d336666b856b0ac603c424d858c99af12e424884de99ab0d342b5856301e2127c2c64cd3833e0ac260dc05f059e306a668c1ff0d4d333e07c8350999b09dc665c5e7182133261c68cc2998f0e041c588670636214a2dec5bd198b1b0c3964cc38d8a1cba660c9f7104932fe12d86ce997b106c2884cbb8fa22092543c73d150d16b639e85ad12c932e63458681155d16b62a085ad0a261cb42888cb7823e24d265ac38f19670e3401d4cb18032079a657c25900752e7e049851280ff06d403f4ab58cd62ad2366c691173d1b2e36580390d991fa636b87e880ff1c6c03f49a585ba2692292c2cf1349133e29284ce9587132c56149cd8bde27325dcc6bd0c6d08461708bb882b708440ad4b4184a22d02644c4c119112dee0278b7a995b117c25d846299570b343f04991932200ea49cc04f127132a62fa8b58994f0c644fc405580aa0a5a652c3870561328e00580d69943017c1608294993f165c4c14c9d86be31124b7c96f08b5326e10086829933066c1584c97801201921d0c561062108e61ce83a10472099264ac37d13412a5613b8a9499271a2c3024c91891e12242e84215842a0992647c59906c61c8a646c5e70c392be628e8af89917179c31f892099130f6c2154c8781c60e7252ec68b14b93216391810b0a09320e1998c818af61c0a63fc3310e02085c1d0490d8af20fa427a42c7858e09dc4864c7d98920e7263dc7610fc6168263cc21b184531de1f7875d008613e263ac0710b3a14125a6c4b7169931ce1b08c718d721c82637c3210e0124361af890c98db11ec2b14c6b802e02a2467c653119d04de3ca813698d3085c1cd41cf8572073c1594c6781aa0c525b8c68d0c09037e06f8b7109a526be29489ae98cb03542b44c6394da06b2606c52118192cee13d8b3a98c302fc05e804b01352e4e2308b9308c5317e21883db0d01317634084c907b90d1e1a388e893bb14d44ee4c5b84021a1a47fc67b045e23fc3534c5987121b1439a4c5784b60e5401b86d098ab16dc068856698a7128c07e802a98a306843174c4f87021cc2626c73b18971b241bf872e98931c844af8c030476235a5fac53517e91fa65fb82810eb91a6601187e90d31311e2ff8b8c92ff09dc4bf4c4584ee0af41514c43826215cc2e544e9878e13a2620c4e3187f09dc36d4b4580be04cc615832b01522d143b48016987b03f40788312987703bc06b4c39841208ca61bc0f7029527e616189f8986b16741b187249867164c2e448ef87da0f9c4774c318a0e12cc2824c2f89c613e40b88c2b07ce0a5c14d86d704fa2ef4302875d043a1dca616c2e106e22952615c16b04f60a5a614c05f0c952ed63608bb4984f1af439749398232025a325c64b12710cae1958173053530962db851282df098c0b781be9847017c14d47e78e361f9a5f3cbe7035d30861018682983f017c5094be784b22f9a4f3c74b077924e60b889e70dae24e260ec6af0e41306e09980a298331d9c0094c178ae2291260ac36311f5304e2b889da95e7195c5794c1189c61b6a607c5710e05303627185069817158c604c4cb0d01301e36185b90e69301614d827b036a05d2601c105020e1c8a139c24d04e53006171808b12f12ffe045854312cd2ff61c3873497f70b8c0a383b8846f090c11b4bf982b205441494237846e0e6a5fbc28309ce1b6a5fac3eb11ea1b5427c4bf387120c3a5f8c32b0526084e109839a97df17cc36d4635834218d2024c05900912fb6196813107392b7656e801297d712cc30d4be98ae2269a5f3c2510d052f9612d8392920b07fc4824be3865e0e6a5f0c20506292f7e13b82bd06ba01e41524b1b865a2c6a203c59b080e140a5eec7630fb215f25d9cbb30e45269619789a4942714dc509493b80be05c449d4bdb835a18da5ecc56d0e052f5e359877a97ab0db4152810d0e451ee61b6806f05490ce619c87630f7129061f58b948963153c520446789620f261e4846697a701e42824bd181a6159a5e7c277147d2f361bb8bcb867e0c3a5e4c3770e612c86127827094ff0d5c590436986d229fa5e3c2d713492f1629089d681c30e7c070839a97871ce43964bc1890a121c4ed4bbf977a0e7407180df13ad2ef607480e513ad2eee2a3851293df051c2ef85e10a9a27ba5dcc19f06f20ada5dbc36b15061c825dac1ff0d052ece4af859e8bfb17f437f4a098c9228222fec6db0bfa13d2504c17114110f364af83cc976317ac2f68756975f15e447849df89c6148c4ef4b0588be2c142314bad8caa10a25d5c3770e7e1cc25d4c061174f0fb41f388f0974b04642b34ba382360e425d0c11702992e7e0b98a08973b1a7c34e802a9737063c2f882a700ee1d721d7c40b075d2e66206840f11b12e5e0668568972b138c2918b6c97270f5c2184b918622088c18b4b8f8222177211ec23d02ae07b25c6c6d705252e2e08b814897130e1c1874b878ace15ac07e8495005523be0b588ee8d2f0cd434b8700970b17b413d86da970723e45bc4b818db60a9415185f100d601bc48c4b7f8b7a1b1c39a4b7d8e8225925bdc11901292de6259810f11ad2dd61528243054d2bce0d182e903c529060a380be933714dc4cd47e780fe) (q (ReplayFast.packedGroup 6 0x1faa6f4c451093210026f3c44507ae0ff26f2c35307be18e46ed4dc58e4622f21fcc50d0851098e55788ba836306c40068dc504c6184c6ef8de30076034c0918565146611cc10083f90d0619443694de384ae37860fd81629bbf0e2444ec38b0075098e6e281b1001a0f7c1a683fd088a158c091826300762b1c44e4ddd8b1e376e3918dbe913b048c01d838903f625c444e48fd861215a244ec35318b623f444e4dc58c1e37126eccdaf0e45375e12d82530d05371600683ff069a009c6e2489d946a18e4303889d114937166e28dd58246046c2b24dc5801237126e9c057109d374607680d69b9f09e44c341b18c1e06c2079c0bb017a03cc0324dcd911e212c42f8aa71009372e427886311262a9c4034be389c622121bec37d17c5372627188449b8f114c2228510836306c401b834d001200341ff80271b8b035c2b44dc3916e230c55a88a49b83181c55a8171103d36fe55b88c2913b28d43908607113a1abc44d4dbd918636d444c48ab915a223c455888107330e6469d4cf7917a22a4458889f110a367c67b4dbb918622242c988969b5f22f44428593112506c66d786df036136e645e88a9139222c26cfc8a9081621d20d8cdaf1b3e003431c83ff069a0ff40148499088a195432f81b11b6528d651a889d0bde226a0d8c5a518b615a41868185007206c26dbc8990a3a222a0d8c163030e06c41b886dd1b46230c45a89c9115936be3078dae9b6b15c427a4db398b61b2c2664db19162208444f8a09117136be6cf800d07be0ffc1a683fd004e114c22a8c5b0012158c2b485b30b4a0c244628da70e3201943a883ad075202fc6d6c80712ae22126d3cda7117536ae2b8888c9b5317a43034da7955e26c44494da59b4a147429188009b4b21f429987fe9b3f183c6cf4da3955e368647086ff0ae2216a6cfc5b91b3b0d342b14d9b8c1e0ffa5c0c34300552c3e5c086db06d62c3a6ccc11f02320c5a6cbc119009e026a1a7c02700520d3a6cac63b191906360c686b10c39364e13683790781364614386da9aeb06746ba4add8c5a18dc32981ac811f023c28c4131826204cc56e4d8f8ca618ba6c6c38f0b621cd26c5c11d062e2a2c11182049b130abc31b4d87871e00ea6c2c19f056d360e1738d82811b0e3c04682b89b070e3c04382b69b0310940074d7f812631226bec5390a6a1ff26bdc4271af30e0c1c2803a9aef32bc3194d758ca618ca6b9c4250c6d35c6170894c9adf0dc418842638996048c49341c58426098c0e24d6d812214626b5c6c10d7e00ea315c79f0ee516fe2df80930c5614626b4c47b0405359e3a987309acb25541808b378ada2cda6b1c2df00220292693c1ab071a0ac2624c6c70d9200ea5f1c7530e59176605d80b501d605342ec872c97af16a46934bc1849609c24aec2ef07760ef413780f70055203e35a8bd68f3b2f04407452785c625e21ccc5270b2615c4381839912b91e3e2b38563019a08de239802a836f0cbc11b839b05262fc40db81970f3a05d2071c32f17c60e7447089a7042e3124071878e95130d045444b8b8bca2e2c2ed4aed8c5e2bb431941fd83fa00ea6b0c6370c5e19442144d5f8d921cba6aec5ef15c5356e19e833b0055356632889909aaf0d0c1a0802a9aab0dc41584d538e42257c35d4c69843a31a2109c219042535460fa830e9a9f1cbc39882551a9b132c01d48a19a9a228c36e88a09a9b1b8436f88be9a970c3c18881f91a9303340154d478c7605cc49b821d052528162f3863b0c0514a62948a0496e317a45b84d45845a060a6a1c5b90b7600ea6a0c72f195e0ae269fc8bd06be218a04cc50f013134f62ef85e30936137269dc5931a73138c2938571139615dc2e589ed15b21c8c6018247026934de47486829a6b144428c8547012932de15a8633196e18ba699c4c51a6315ac4a285631a5f03c46714a8b82462a2a696c2590359080e343868104aa080a695c3551a530b245034477801a11dc1024d2788e600ac2c180c70acd349632b862e927f196449f4d2381220ae20bcc1791591348601a80390852002c04b4d1f8d921cd2671c11919c5287629a864714393476328862e9a37033418a4d198b5632f268bc1231a2b046c2b3479d8ef21e72689c1e9046534462f486da9a1f138c4e04d0d811e003a685c11f00a126a62b889a886cf0d9c6384d0985e62a3a683c081001d341637686e70bb5340e0908123056534060cf89a099ff15146444cfd811e03440284cfb835618ba67cc571136533de357897c99eb11ec23980cd01aa00ac47f800e99e71abc6454ab38bd22aca678c47b085133be205897c99db102c31ec63d12f9339624a847c99bf047c1c84c598ad6158c07880d692631b7c36e85110a2633843738cd519b224c42608c8907b6118c6728735023e25c465a803b04a6093462c80850032003c0b18185005208bc66f847c98b314441ed84c10a26338437586e70dbe1b7462c801b16f600240ef856703061254675c0250b1933a62b8870499cb1b74288851319c224c41ed84c10e7e2cc43948ce5006a046436785670cfe15b418b8ce7936a213a672c03b0d8a095423e8027005212541a88567061e338e02780d699c31cc465b872c99bf1cd4341811f04a600ea66ec2530d11316601d800f18b2025265cc08500ca02fa223c4470896129262cccb50f2124c6289873f1662) (ReplayFast.packedGroup 6 0x69415c4d9d8196003a610c57110f92e3e1dd83bf05da297a54bcc0f11252676431835510711d3627c80e709e90fee01d8ac7001d07ce4ce81f3006e250451984731b3507ce1fd81f28097012c00743fb933a0d3471e856283e726740d88d9d0b1e07cc2d385a50b4628cc2b483fb08a3198c7288e6a87f7163c1ff803b004e338c71a8e6a83e726746ce858f036207cc331834d0ad2393c2dc85b51ca20ede51b8a350747304444241f383e60ff4111c6591ba507ce0f9899d1b3a16e42da8a330ad238dc1ef83ff07fa00ec013845308aa3134671814d016e23146d642038ae2223a0f9c223133a07cc2d483fb0ace114c2288b8e83e70e8c1118a97036207cc2c785a50406198c01d8e6d04a239ac4d08e6e876b1a0412a86868407080c1d141f38746088c54b899d03620f7c31c83fb1c66158c2b3845308a21d3423c84730bba03ac1da83b1076e00ac671803b056607cc34182330d5a1b040b28c209ca70b0c16b87f6984322f4729884911c620ca54bc99d0b4e239c1fd85630ace114c22884730bba0444075803b13e339640154223874606c41018cd5152e27c401b80350242045c3698e7118421d2c2c786830446087c1df8e6e984300d46104e718b1e2c8c3418b41057239aa737c8bd1ccb218c57e884e93e30e8c1018cd5152e39944f88a9d0b8139b673186829ccb0e8c1018661088a114c66a8a970a2a163c73280911cd722f4734c8391ccf2aa44274e658746335454b85b30b1e003c7208e638d5a1c7c45e4e6183e639840074e3d933a0ffc1a68027005238f254bccd50746080c3308451088a2a5c2dd834d0d021b1401d4e618332058a72fc83905860a5272ec17702c5396e01a86d31c7139663628e5783e61a0a72ac0d1001d394e30385e71151080e54c899d07fe0d340148687128207f41014e519c9600ea727c8bd1c9b0d2438f4e4b833e0ac415c82e70e55392636481a10c6d391e39a8e450ac536d613183df069a158c2d388c51c2a22ec6d5860315621b546da889095672acc45e4e45898a28ca721c84106be20a2720c1fd0d0538fe0fb86869c7b15a455c8009040538e606380d11c7200aa71dc11901a20ae40b0800e9c6f158c71b85689c732c8c0074b5396a60ac271bc11d0099376e20685029567376c5598aca9c6b06ac15c4895912a14cc4044acb90a60d9441e4ab395960d945594e3388a611442ed4ab395662122565cacb10652ace559884c959720dc5658ab096af21241ac885c87f72d5c1fd849f0ac538a667181ce9c37214c1ac886699470d5442e49819c361c0c4d98a3c8363183c0d8434991521abc45841b1869238a46518981036215b436e8e049c3b169426649818c1e26026a6c253049a08ca5f0c38317c126061a48e291302328e1ec86871bae234c186856b024635324c0c1b1093e10042298de91c520f5c1ec83490ada0f7c65186e30b02387471986cb1302385c71a8373007616cc2664e35920e0d041c982530a22157418a49818706260470b4e339c56385a70ece171c3a1442718c1f90d0d328e0918ca29c5f2dec28b4981870a26042884e2d8b6a38ac49a872c952f16e43618a969c5716d42884e298362389e307899c9c4b375c0fc8e238d0637ee34384790da50d263078348918323047048dfb111538862ad868109961b4a485c2cb12153836005847b1c19387e2c1802a9c3b048c2d989710076096c31b4395806e0e52707c25b0e59380e46280571b9213d21d3c3a70752178a561c163001d1ffe29c85210ffd0d261a481b11c1e156c7018123133a0034561803a9c3721244aa885c872b00e41ca4e1990a620f443388ad058a2092709c6371469328e01b811b146615aa1a4c1b107be0d344ce800b0692384c2b58ca30b0215b42da86dd1c2f231470ac9db1109384e70381b09c23098c37f4e0f83620d344ce800b1c1b0d242b54e0b911222fc704c4e30a4213d2703c56d1c0b098c6eac6ff11750d26078811b01ad06c630781b106920d34343830d0ad106c6307834903620d346ea8e0300762b0c2b14e0384b61a021a4c60f069137964888de50ac52fe601d84c318c906de5fc81b69c0322d441e88ad144a20926ffc5190a2215245bd4ddd8a26377428848c190a21f9c4604dfd90a61f9c4614dfb8fce2112285c8851b3e142a28fc87b0a3e222a6fcc87b111627a445749eb84f227aa4d2c279134937de01c83909bcb0f640074ddd812223f6210800e8e57013c04b43ad916a1abc45643a3909e22ec55787f286930d341a48ddd11fa1b9c1a4834d1bba158c47e8de51baa0f7c395837107461d1c1d6856914e200ec2d98d97118a36b405c84530aa51cae2b188fd0e5637543a885a5007537d60c0823291fb23f438c4bdb8cae2f6a6f7c52f10f937766ee8de586920d341a983890ac6163c6e2483b919620ec15e886486930d341a48de51946158a1d1c3a907461c626f2c34d1baa37926eec34d1baa0d4c1ef86391bde37742b14def869a3796472803a9ba309e46084349869a15a46f285630692328e2c783531b890d2601a837f0e561c641a480ef19460ffa026c04d1ba137961a685631bde163c6f24def84ae096c2d383df0c7237bc6f9ca351be322ec5578603136222326f7cde70c6d37b655787009477229443d88c3115e2aec51d4deb8a6a21ca65dccbb10cd1fae1fe84010016)))) (q (q (ReplayFast.packedGroup 6 0x132c2d98ab10cbe196c32b8cf69563003455882e50562183c0d788bb0caa100401482051b892ac61eb800d17b6393a3f5c3a107b225042d2803b0a3e06c41118a870ad203343f583d91282169401d8a870ad203342c783df0c72183c6f486ed1b7e39345c58dc28fd7163c1ef863907ea1fac32b8cda8fd70fd413183df0c72227c5588609103d1c9e187824907750fd630983f508ab356c6cd802a88a31fac2b4422387420f640e4856283a30b8471e89a083930e841eb83d9001606c41ef81c903a215a44a0851f1c6e2ae461d80eb0e32183c3f5845308aa088c2dc85b50b4e1c9c01d84510c6e06ac723498f909e149e18d886288a328d43318e51074728dc1d14223928215a43f5845104463ab2228c58f0b4a168c45e84510cb239ca0e8c3a107b2147c0e885b50c72183c6da41d9994621220e8c3a107b215a40e4851f128206c430781d107be163c45d82630c722adc3808723147a2ac45ab41d180162ae40758c3b07be3a0c31c81d10e9607620e8c58f0b4a00ec13683b905c22aca0e4c3a107b215a40668d4900160194307894107ae06c41ef81d10b7216d42d3803b03921b246268e490c6e2e8433481ab08a6115472341c98cc2198c1f8802b068209a438c8727039107461d083d90ad23524307851f12820f5c00681b107be149c01483f10cc239b419f8e85019a2e842c786690cc2002c03281d10b66263a0e8c6690cc2170446285531826068c0e88dac9d0b0e841eb83d90a4e183c1f886610b1e19a44a085a5131f00ec0d088bd131e18da736c30f040a37e612882550c6d149e1d083d90ad203346a4860f0a3e25042c783d7078a00340d883df00561004105834108661c6418781f10076129c26585b30b4a231470a8751117a22e472686170cb218dc0d6888513c6138c03485030a4e104c3ff8b0d0f9137ae3a58b8e9bcb0cec6cd4dc39d361c8a6e0ce7d1c1222126cdc1f11cd9354629a886c93d321cc45388831bd627a20e4c1f1039208ca6a4c60f0dc52c4610f830e8c4f07c4187451f9282302c1da803a892709b431344458a3e37e21d0c3a10926158a1d0c4450dba07cc58883a1088a06c474f8d490c1e3a143738ea1045a0ff432f81849a9311141d08e850b1e0f7c31c860f19b739346e14b11874211140f981b10dba2c446f28d511a912c465888c651282366c2dc800f19b600ea6cdcb1112820f7c31c8e9f14da0c3c0fd803b098e132c2d985a50c6e183c1318cf7146a197c45d86ff1b8236aa1d0c3a103e63aac249c60f06990e860f981b10741111622281f30362366c74c8eab09262f3274cc1b103e611141d0cd9b1d623a640d881f30742366a758cc5b0ac237c25e6ceab0ac237c418b81f903fe00ac07c800f179a2fe2757c3a11d113aae2b4830b0d0d2f3609080508c4f066412e44458c4e183c22281f31d5606c45e68ead8b1e393a723c8c51b592f366a481f5061e0d0419d866307be18e46df83491cba061c0cd88b70e3d11160f98887019a034c75580090c1e189c0d883df0c72198c330845308aa11147158e470b72169c01d81fb1b6a2f340a68065118a39446d6cd97016e36b2755c1f31bca3a7e5888e9998ca003a6a4c5630ace124c6a44de78c723a8c0c38db8916f20ec45b83490e423a644ac883706be218245bc8af116e230c74f89588c4f07cc0d8862715322ed46f382011d5300ec753c0d3062d379e3078de703e5366e2b184931b35379e007834d18c926fe15f89be9b8b0c3c18c8dec9827131c26586368c4f183c0f981b107be18e41ff83fd069a379c014865918ca25042b181850c4e003c752858f0b6616942658c130c6e2754536833f1d363712752cde1034e00ea313c5b9001e378431383fa9d4707d40b14ea18e621cbc2dc8ac90d9d07260e4825c9d1f05c44124a099146209450488b49827304c7474e9f917a1c7474ec0e310c53a6e69f88389d33217c1af88349d2f07d40154e95916225644544df184020c5a609c8c51be217a46094e939122272c4414e91807606946f04e8f918a228c43f8dab13b53a3606985a90ac937866f0803a9d17316c0074e898d020ed43694e8793ce025a4a8c03912a12e2e5c5834f83560ac20f9c1f30c1e0ff432f834f1d0739cc45e49fd876a302c4fe4b8b8dea0bac5c5434f9d060d3a742c64f0caa0ff2741c6dd03e5207644d881d0fa2217a162c81b10ba0b144194e8184ea08ca73fc85f06aa20d21a7c1b103e62a1c1ef860f07fe0ff46f380270052114c32f8e2b1cfe1cfc398872f069e16ec59083bb077e0bc40a54e7f950e39fc6f7cdef108e29144224def9bde39e452288889cff2a1c6de8def0ae232ee65d88a29bdf225c44688191956216a578caf11bde21aa610cc21111139f645d85711125080e10188ac83e7183c0f94e7b810e00ea73cc84f12aa218a73bc5a30ac539d60398aee982722d44418c13112139ce3f3884e9ce3013c00745f98bf221526dec8530ae2211a59ecb3d1b7939be425835910bd279e09081190ac907664f381d9077d302e23c8c0a9cdb09ac11941fd83fa255a604c479181139ae01b8e5b0b6e159a72ccac30b52396c2b34ac388f228ce2d2856292af1a0c6578ac2910f159c2b485b914651ffe43e89571001148e3ff88870a4620224f8c845184226d23bec03b019627c2077c0ef0ef938f60e683b89c67) (q (ReplayFast.packedGroup 6 0x28865fc89108f131e2447241f58dc207d212ec31704ba156e069803a83eb07d45108c090ab6375c091803a8ab73024744847b0ab611cc5e68eae944303dc0fa8a2716422af47458a2108e611e4100817b0d061e3c01586d31bae30f255ec0d5115624442b58e251bae11cc23c802b157a00ea510c0f71441289e51388ba964311ec1ee868109923a22513cad3144e2882569cc5b0402058c23c868304b21b4a513c0d5115624442b58dd70ada11e401d89a706ea218a510ca2108f231740074a219d12265623d800e83eb07d445e43f5882e0f720fac34907ea28840fa48b78ace158c066846f00551026513856283eb184420481f506921b2c31c87c1019a034c01588b7132a0c3c0b18319030e066401d846b0ac615b424d84cd08061c0c31088ac932b0334015847f01a60d24365863903f6058401d84a708d6158c2b6849b1c9e13342018721021e265445689cd116926561a4872108a21c0c4d08337066a20e41b588fa916f033401588ab116e0c3c18c88bb001e11bc4ca48b7819a00ac102830b001e092423785630ada267c6f58451117510260fa865d01ee05f46f38b9101aa034c204831906160cec11488b7001e22ec1a4872b033e00ec23a899597b2158a45bc3490d96097439581cf056200ec00782e708ea265404b472b9d361c82204cb9101a6035431c830f03e2087c45d8409039e00ec00784750ac60f742b683d903621cac5fd8450881303541a4871f06921c840878875115222c400788390bde27244e683c517ee102448c48ab81aa24445c883110ad6267c07e84950b1907d60fa83f58b1e39320fac3f503ea220606987c197221f021fac349144107d630885fb03ea22e21d8c33b14da3a8a0fac667069203dc31c8a2103ea1f04066802b07ea053c455803b1bc23a4438f8235030e29b445d8ad3116e0c643818c0f0e4215b4449810f09b60ec429f88810b3622a44e4861d103e20dc36b8b9b0efd0ec62ed83b10bb922ae1a484d708d612946d9899f0806106c45589cd1d250fd61a48a210f820fd459047c1970e0c421fac23508660d2406a80cd001e00ac1e2847f08de158c1ee899f0806105c1fa88ab07de1f044e68e4d0e4222445ae888296432c84102898483eb18e41a48a210cce1b2c07b81f503e20c3c114825d030e18e474a4b3d8bc2115c2ef41f5869228845c880d5164207d40b181871d292c8601d88dd91ba003a55ec11f01f60142294c4e30a512ae64cf878e94eb375c53a499f8afe387a48ecc890a31230619a8b6684cf1dec3d982668f1311d4007461388ea00ea1ecc02919d50e862988d5084470cc45b341f3845a0d420d8c56b01aa07d40f8800f0842183a07bc223093e0ffc1d080f70446127c2b683df1a9216041ec81f301ee06c41ff87311a921cec1118711120e29ac39a8e450d8e347c30986510ca6267c13a800d1872183e01d80d30ad507ce11181f30b0203dc24f856d07be183c1ecc7890802114c48e41f387fe03dc111849f0ada183c3c48ab903e6002c1ec856b01e2338c06b894b07be100432c88c09573183c111849f0f1203dc2b683df069a1004229851119aa382c2c1802b1c6238421ffc3ff0dba183c111849f01ee0ffc2c0840108a61e242b683df123b144470b43ff8c1e03dc0d88d4907fe2a1c66a43ff923a088c24f860f0802352432f83ff001a002c2298de9069a03dc2b681b107be18e466a856b0b06338c06b8037006a044474481af0bc61bd43a48dbf056e2604700491d8446127c307834d01ee15b466a8583005638c47024913957a17e2440c8171102220c417818f12b1234e4b285d51c551146381832f10c50e863278655080103de1d082230aba127c0d880f70b4616d42d985b708a2197c01d8dd311a6221c48348d392261632228c223093e183c20043d79ab60c4a07bc3a10dba0f5c0d883a1150e088c2ae849f0ada0f7c2c6802501ee03f430784010cbe2ae41888dee87af0e8436e83a10446127c0d8860f07ae25441ff84010b1a003432f8655004a38841028c3d1ba50fc61df86f507710f5e30783a10446156c2c7849f07be18e44398401076a195466d43a187e2234c2da81b104461574228890707422e2c44383d71d5a163c45e8e690e3e1ab43fa48d3844611442c088c50ada0f7c70a488786822472228c3f1044615b43078e0487eb370445c43f18742088c2ad849f07be234c4798c09076a1ab44398b8b007616ec1f88e890c1e100432c856d07be380a1f8c8c50b76163c0fc89070e3e2cf21d0ce2704470e841ec82230dba158c1d083d90a3e088c00581b107be18e41f88451150e183c1fa888695731cfc1df8b210e5d221e4438ab9004e1002285cbe30a1511461f883a107b2147c1118ca319ee183c228865f1ba533de65183d90016183c6f4845108a615a455c80eb0dce1792228c03508a1328e2c788731ba6195c7274b8b8b6616dc01d4ab789961b42439c5a50fd716a401d43f18fd60e841ec851f07e2183c32dcda3117511563738d5e87eb19546f943f18fd60e841ec8569019a25042c7851f044606c41ef86390cb616e42da873f0076357c1fa83f10cbe2bc445d888509c622a4281840b10de2ad443943f187ea00340c0866507e2115232dc7eb07420f642b480cd1282147c11181b10cb60fd46d34ab38ae220c2558c5711121196e2c786390076) (ReplayFast.packedGroup 6 0x115a229c45301bf11cc06f445388a62a147018b211cb2302c61e452d900e224c42782d70a72017c13c86db16120a5427284e702d605cc192875d11de1dcc2b784fa88af0d1461e44538ea231f438c41d38bce01d45fd81d10cc618e42b68585120e1604229852d03a60d14137845683a7179c2c085850ada37cc40389ad03a621645a3884488af2cac22b445397f61614229834503a2198c483826f19b6198407b83f50b0215b42f380750c72003c01e845689af07e46334457900e224c16b853b00be27b436c8b0909f605944778233137207e4427445397f618e46f98a4e80eb01d445c436f84a205840d9407580ea22a20e9c87d1bb2138c1a98ae31702211a076c0d5001d01d60e886630cc22fec0e9871500ea03b42a38daf1c9903b60e886630cc22fec0e9807511621c541cb86390bce29942c78daf06de2bec161883880eb01d41a283470b0a11cc07b80df894a135c74440758e2a01d406f85471b5e1c7a06fc0750e2a224c2f382ed003218e406f86a111d2050405f80bd01da01a41ff861b15f2100c442845b12a6137a06fc5e70c7203dc06f89fd19ae25ba06fc5e70b0a241c1378c8d0c36061c20181dd08b629bc66b84df097e1a1203ac7151126179c21986390d6e1ae42e7851b08ae114c2a38daf110a2f8c06f8adb15f22b8c42785d10d1623a43028a0501b205cc47788f900ea235a2e8c7cb1816352c53a83750075173e35c86b70d5a1c5444985e705da006421986390ba21f4c34588e901b2050405f80530a6218140b98b33140a16641f685ce8fa718e407b8b2113fa1a0c6058cd708e629bc22d840318be187c735818703ba09b401d45d1886615b448386a3164614c407b85d100d22be444283f50f5b021400745d1817602f4029812709f6172c2e883ed0b321f4a38ac2ed003216043a381470a9a2cf45bb85a50b5231846c9803a83a722e40e981d1146a19842198663036a18e41e841d39172074c3d68bfb0c721c5463ec9fd149e11cc6ab4a8590c637bc6ab8e0083a71eb45fd863903a61d4438c88e9079a293e4318c7d0636213a1e6c0cd150a346a0e9c7ad17f607440e9866284d3293c42089891051074e37d86391152218c2f382d107fe074c134802701b237ec3458605140a05cc705884f06b20c6c50583cd16e5382e0a1802501b2170c066878f01fe168c02988850a420fb45ee89d69bf72c846058a151cb2213c61eca75007509a643188e913fa2854239884f005607e4134823283a718e40b28a6f03a626dc49b884f0d16319c479800f1a36336c61e802a98fb22a4431884f0bce0b441ac827916121b6c0b58b4318fa12d23d6cbfb120e1a8c6f98e0284d31a8c3d682691bf634da701c8631c0328544274df3920e1a8c2c28e25170128561ac831b04f228526f7c4db0f950f461a488a910c622c41e8871e9bd7223c29d88048fb71f6c2be4de994de07726f3c5750dfd374e1168a749b831fe43fd8955101536d65f287e49b671bfc3458e249b5b15fc26d85da971f0cfc1b98b8f06210ade1708371056d36463b78bbd960636443ab47d58ede23e43bd87d502562ef26d1cd1b019a366e12983109b2b356c1b983be96132c2436d4ca38ed2328a6b4c2e11aa3326449e800e896b0c6c168839a895b12d42568a1c9a931a2c3f94d0b89f613d403089c699ef00346b44ceb914636ac4da4cdb82ee07dc1194ca380261102643c2ed028e0f0a640c47b044131764258c3f92aa217a421c84312aa215a61ec47318b530ee4558d0b007517362e488f909521f542e64c3981aa22ac4a983170b6e1f5e0ff803a89ff316c53184731ab5134e071836109fd04a601188f90fae235c26981288b9b235c269812b0b990fd623d83f4890b356c6a540df8a6215b427a85c9090a037c35b84a90c35037e2b6890709ee172c2e4820b01bd2e066a58a89170130565448906977b134c2e849f5891e180a199c333190e1c0a4ddc9070f1d1f2e23984a48d5f123437f4337866e32022e7c02311f21f5c46b84d31806173a1ffc63907be27d41ff44ff99063052208c57b177a1c0a1e4c4af07910f463578d95139a30744dd84b306c2043c019877f0f521f2c0ca83d102b21b6a1e8c4b309fe0f442084149822203ae07581488f7b1c7c1b7c9cd0966272436689c5183a043c1218b830066235c58e80610f7a30ac1b78b43187d30261b8830e97f707443714b6b8122105c00741d18dc2074257bc5a90acd07460e888bc8a1715ac0788b9c8107020c00741f58be2186a0e8c1f503a21974739444d97ce2dac0d28e2283fb1464226851283a307440fa8bd915ee213c30586111642199c5fd8353039e01a40fe8c090e3a142a604c8bb17f60d4c38f858f136a15b42b18c0b0ace11cc72d8e5083fb0244049800f03fa11e46048c5897f709e461c4af783a207d45fd8a3715ee30e645d83270fe61a2c50a4bfb83ea213a0e8c1f51ce62fec42783490e3e163c3908a0b06a6073c45d8863136a15b42b38ce3009e046461d80eb03a12fee427834911c620e25fcc0cb0acd10f63b087d70879285617f872103d228525b5c16117cd1356193827905fd10fe5bd8b6b0acd10f621e843f090a13525ecc60d07fd07d630581f4979b356c6b74b9b86921c825c3c2b905620b8c74348eb867623aa5b3c47d18c92d760668350957b1584513c3dd001d))) (q (q (ReplayFast.packedGroup 6 0x345c38b870d0e611c5e06380d100562ad4007425f810201d4483870b0e261c5c0e7873106a6097c427460b8c160c02333c73b0e59035e04080750e5a1cd438587091652159c63688e71a2e11cc3be8e4101ad184624589f48c170b2c305835503b2217c66588588c1720d44198ccb105d0b2e424884b1996211212fc14310ba217c42c85e71ba1050e13c89b7063612d40b282ff04be344a040c8bb0892050c333808100ea213c30582cb19ce15b42b18567098a030465f86cf0fba184452bc8b111522f8c6ae42cb8c72213c3a083cd039e0b2a3eec327146e267418046118a7e07f45ff8e2b01220be420b8791001d182e30587348287050c45d41eb83d636420a1c44900ea213c0a187410e62182e1a98986828701d4224808102861974305861114ae2c8c427834b0fba20e44c3835510c51f7646a87dd098a32fc3678e5104aa093c2b38233133d2c8e42789e7197e1b3c5be8255049e0d2c119899f0ac632247158543150b218c4d2c9a5100d295e39a8353109e261e13c8ce7166e261a513c4c9098a289a46ac037006a1b3a1e6c7411325075e2a18094810311240a1807501020f34305861103ae22ec362803b14621e7413a834b046619fc3eecb710ac51e763a08c4e879b1b0c23c81cd881204464cf85628103050c2248bd900ea18e40da865d0c162a740eb86ad0d8a0204456885310f200ec29a8a3111aa082c2178889044a102c3ee8a850f3a18842f985f10cfe061c72e800f007a1d5c5558b3f0edd020603a81d70d8a050c3058a9d0cba11245ec803b146200a426e88d5085e0894542867f0102159c08880d10e822cf2040c1d700ea050c30586390892197454e86c5007628c45ec88d5085e0894542867f0d5a18442b68b230e621d042eb834b0abe08cc09281cd00d2397400780810a460f3462e870314ae0c9c4224b23870239e246ac5cf12ca2354644856b0ac604642ea896691ab14644698ba483af01d40a1860b153a112439687350d021d046eb847308f62e04429803b03ae09e471c8a31023e331c41d8b23052a23540074b8180ea1cd401d85cf1c7228c408f8567164615b400789b500a221140298bc4953b1b0c54e4a31933e2f5c2b149e7899234ca4e7c04f139e15ac24a85668a170f6423d8c6d0a1633da224c4491175270e421884e85970b2c4544843864e2a5a224ce7d19cd0b2e44288b110720b2c410440988f208820a1c1431175073e0e7873087ff1cc412d8d8686fb11e43f2414380ea050c398872d04b60df401d838108910df636184c504c610220e7c25b0b9e24d4699803a8287050c45688a30bce01d44e1874110ce214c1be8661039e222427188ad0bce2b8c42941f784fe34aa0ebcd8d1965073e45686390a7e38ac289840300d2186c356873506a6173c01d838d107a09fc518414380ea270c3a088a9108601d44e1837d0cc2198c0a187290d5a302c5c0889f0d8a1ab431c85e7191a0ffc30d81870806089401d82b1039e02340eb800f02c619fc0fb899f13cd302e31c853f1c56100c5fdc97d113d2e0644f8b778bce0e8a0a1c07513861d041be873502861cd444f85e7089200ec1c683a2889339e42b68d148287198403a853f0b9e07f4715803b08920e340a18a178ada39e20a1c5670bba338c0a18b7a938722ec4e1826312dd270e45d866106fa01d44e186c50e521ab43a9866311522dc401d884f16ee18e450b4b778ace04640fe4a17913e179c6468a1713812dc62b68ce693832f8c4e08838968f1b3c39a49c386fa01d44e18734967b003c1a58ab582ee058c0e68cda9563046c39a4a858ad638fc72a4a4f84de0ee24e1c75306fe1f361c0803a86fb01d41be87410f9a26ce131851f1175210e131851e86fb1f341318a350cc601d4421837d13661cd4262856b11ca03c4714437d946a098c394837d1367240c4b7ce7d0dfd240e42988891a1e20f2421c7cd04c6198403a81fd083634c428884c50a8e1cd41be8b7b0ace1f6e2b68dd48f9b01d436184790f9a1f943e9c4a30ac51f3623c80750d861a023e5c9ad11111ef61c588ab001d04462b385e1022200ea165c5ef059519de0868c7a8a0312542b542cb8596063c13f850088cf26cc55a89c30d1a2dc4245831901d20864187876f03d21f3433a84670ced1db655888b48e2b217463788488b9f16d408f811b0b9e15aa2e8c9811b7a36ac558868d18de33e442d45cf83fa247229dc3890a5b2b34007451f8fe6238442040d79b3a035a22bc47b0a3d114e2da872c87db0e042dd873287a32224610885912aa21121e6c84310f107462f38b0880eb22f40e8889f00ea22e206fc6d9163501d603a88a881b31db43e240758c72074433080750cc603640da80de83a70b241ae8a0681bf179c1e840d981b20744330866317f601d406f85e70c7210cc0e988e90a5a240c1e640d997f601d406f868b11d203642e186fb0c72201c49b8a0502e614e41f688ef00461f6c59541d3836a241c3518a3508a6074a1e8c43306920f4206fc0df03a228d403a86610866198c31c88a908a70d240da83d187a20e5c40388b105ae1ef206fc0df1151074e40282d70ada241c2c0820b111e37ac02f89ed185613ec5a18b0307da1da43b78017025e02a206fc0f703a219840e980df0c7207443308bfb00ea03dc0e984530bce0d1438c87470a5a302c1a28d4b06ea) (ReplayFast.packedGroup 6 0x7d205dcd970175005e00b80d907dd34c606683169a5f16ec1c58730825f15cc09785ca9a571b74689490587161ef229dc53b01aa24123dec0d31be200d42dd87bd1a3711ec307453b8d8a07fc29d847b0d11344e45d8be990c62fa44494ccf87b224ea658ca8b1722333c0284abb9132230c55d89b081eb053407a8da296af00d406985670ad6125455283d90b1a0c5407d8c3b16ae11f4006820496af11ec100800e96ab153c63041b383ce078c12581b293eb173c45c487f85ce36122e7cd130b9e27d443f884b0bce32c243fc5a70b1e2d5c45485e716aa346c36f887f0f9e21ba68dc7490a961f9c52dc2ef14b52d562f38b5496af169c2c78b57115e39bc3914b578b1e169c2f38b550dbe2d5c3914b9380362e4a675c85d160e200a2e7c9f50dba173c2f386dd1962179c36f8cea99870dfc66149f193e2222268ac4ef052932c636f884882fb09bc0be8cb09a2703ac45c42cd8ede1dcc3ab879f00b20a5414c82cd02e9343e030857309ed1dc635a8770943f14d450f4d098a7a358a498c1231261012613e804899ff1af42294cf98d7a1cf42d3872c968b0b3c5a24ae78d662b9a2ecc04d0bb133de1af89ca99eb1c6c6e14c3b81aa30ea5c7c26d171d1ffe6d287fe987f147461f472786e61c9a677c0351c95338608d8e3a926300d46c5467d8cfa33d247fc5ad12611e7610088fe831b17bc0c6404989ce012229dc6c50a7516c62d8879c99b738346364cc785c2364a580c54316012cee16a8b3a978706ac592491385f6244a240c5a717850f2624083c887f3131c1fc4477807211da629c23118a532c61768cb0963f1dbc59387570b2a376a1abc357163d32ae0308573178930fe030857313ad2f662ca812b0b952e061ea85030b2211a25b5c5ef0c762b6c6a389430ede1dec358819312b12d4e60886e1146903ae36e80ea967f144c67f851895d736945f18885100e36bc5754b358a8a144c5b58510904f0d646e547918f22223a075c6df01d51df62a88d088897153c17986f8858f20a416387f8887f0c6c13c8b06834b1df439a40eb966211240408b810a82069407587490df20aec177882681d703ac42741a58a82144c556873d19c103ae5c08449167e2e042248aad082e106c2a08513010210fc39e8c3f166a2f640488093001e00ec5a981a5049a094c74181e51cba112c4cf85dd01d6159a61fc8bd10c620e44ce89ca887f2e0422485410a26020437c85ad17b23a0c539843e98531d242a782f10df12e065c088a897b30ba474142d385a630a21d7c86f09c60eba292c5250ff124762a2803b0236047c48e856a96ef238c41e4aa78aa2006466a8cd908c5272e15e80e28fa30b3c071420384061f424c9c6ad1395249e55388668fa3212c61f88ac8f23223444c8819112233cc41846458c8a206a0fecaa71005020604086dd03fa22a22e7c84b115a080c4da41fd81021b7c0fe42c58e92153c0a382f11a7a00dc63041fd81022f643c887d10b9e197c0fe85450a22338439f8e1919560b122e7c5cf01011f4644f8b770f232f64040863913261e44663873d0e5a249c32f889f109e20843e88862924f227c356888519de21d23c8c081124e07f42a280910126144420d841719c200ec00786f5071a1e42493c081124e2cf43798731199216f46c34cbb9976214a655c84f104232ac4314cc7981622ea610c8bd10ea0d2431e4bd981023a0c32f863917b22cfc6108c1b198e332e5b888ba998f341456184dc984330841a4889f197f221443a8d9f0c792f660408e830cbe2f643768b3c9967159c2b18c891bfd2e064278be31702227a610cc21114931f63a483ba98f7214c46188971016219c70d8aa68f971f2c405493b89461aaa42ac821113e20e449d8806904f39cc4618855114a1f844134c5f91463a3c49b4c5d84e20f02162c2c51091249e0408b3d0de62cda2e7cb3d0de61cc459b872d0b9e16f44934c2190f60fac6df4c1b88e615fc2b14c0b9cfa39e24c9c73f13252f6644288751b5e1f3a40ec81d10952e966e888889703179c5714b7d82ba003a40bc4e3102d2cf659e8512967f15044b38b3d8a2232245914b378e5a2cdc39843ed91aa0fb259bc9e7197d2c8e2b18d2f0ad52ad60be8232839f1cec39840d798da39542b34081917201d404080d7040e1b840e747dd908e210460d87f889e3131423e42079786160439c8ab4839f035c0408075040e13c439d81cf0fb92ad62b184c5197e1cc23eec84f146a1f72278c0d7040e23543308b2309e2159c2b184c5156a0eda591c0d7040e2354331866100ea13c42b38563098a32fc3678e4b0ac6159c0fe808b00d2338c013847d082e38ac4c7c51b0c1513c610380d7010201d42b6898f118a38544278a3504f22b8c43182d1063613c414a498f8e16073a305c89310c6306c40342078cc2035c04080750e5a1cd439d870b1a2e159c2b180c1040e1df455a898f0c152ad60fe8ce3009e009c69a841708f9081e03a80810e5a1c2c2b185670e6a345c39d80d7146a198412f8613040e27d642787dd97c62b8a103c1fd01220abc671800f004a081c0b18165109e26dc431460b909e28dc305477d806e37da12fc38d0e69035e04080d70dc2198a06bc0810dc2020403a80d70d861b1412f87178e761f34398425f80ea035c36286c30102097c2b38c6d0ac611cc33d867f0076)) (q (ReplayFast.packedGroup 6 0x9ac6ca46658e9230a417881470a9e31840edc66503b60f023e8c2f1028e2d52249c1f9173a1a1a0bbc01d107228ec36583af0c72124c6ad802b0e4e09bc30981e702ee003a249c02908d61f4401d837303f6124a1d7ca3504c60ebc44d87ed10e10ebe4428807069232fc1d7491d8afe356c48a837506e600ec412c35306fa1ab43908824922b267c26b8a6310f513fe4888c6d001e22ec27f8a5d14c523fe13b8ca08f3b24442b18ac30f1e21ec01d879d14ea08b456948a188f631b44cf8c531c6121ee007847b18da15fc20087e5044a289c2174825915e222c43d8ced11491ef617589388f23300c1ce45fd9c4a07e4629831488a7106c06988ab1be2003a20dc035006e346a1f6c0d3070a2e444cf8af680970fb402585b501d616d436e88ff0bfa1ba4229873107120e1c49a841b123917f601b891507161ef446a452f806e2d5a20dc4c511f9012e36e804b08910fd60b88b088583017c14c408f85820a8a025c6e50a5e2f3c36e804b0dbe1e4413189b1115a230c4508825116a33cc41e404b87da17f436e8bcf011e012c2d985b716421b7c01d837303fe33442428caf005211cc0c286871bc212841fa800e8097151428885130836105c02582011b321b7c01d8373149a334447581851591012e007804b18720dcc61d4b218b6e16cc3698c388bfb1b7404783ed164217f25e7c6dd0dbe369c1f68cb3011e1b74590c5b70b66224c01d8bcf06e62c847584cb38dbe1b7465985fd1b4d32ce36f83ed011e1b7429785450cbe32f42898aa716f61f0462dc3750da70dcc01d45fd8dba1b7c04785fd1b26080462d84ff0d0611e41b986d2987b20f413b883d10162f9e16089f2979f224c01d837303fe30e400788f316431a2c53345fd87da3354297808f1966333c590800f187203541ba837312a600ea297c08f06e21b741f682e512f2024c15886df0a5e16cc01d8caf19a2369a297c52f011e0dc436e86df05ca0ac42fe8da68edb0c643b645fd890a00a4239878f0946316c5f3452f87da023c172897901260dc449e852f0bfa326401d800f08ea10842b58563019a1b742c6849b093e133411286ca906b022c1758834967f174463d4835906a2bd2583cd9b062927de40588a3104a0b4c43c474f8a8a0ba4297874f0bfa32f44a4c09300751db638187010eda1a346d548fd9bfe15aa3fec277065e0af436d8d150e051f460c181b28e9f14bc17489490a322cfc159819b0ad60e144b880d511f914be17485fd1715137e29785330ff9126628885131912075222fc85b112e20c4400835f0fa109364d3883c83bb118422f849909bd067e423885b10020c6c583408f917a023c075858f1b86023c74186dd0e9e0fb404780eb0b6e16cc17486df13ee00ec6d3819f056a022c00e82b104a6093412d8dd70d120774117856112452df62b58ce50acd023e04786dd168b1b7c6d34a67936222ea4fbc2e914cd26a6447885f100a207e2998b448de3229c4fb881e8bfb0e0c66941d596f615aa047c1d50dbe2cc437d889307da023c2a28b7d0bfa003c37889a916fa144c65e8c3d011200ec5268ccf0ac619f42b34a4d95a629d44fec22d03091bc61f68545179e333c6c88513197a158c2b380931b15023e0ea86df16621bec44983ed1a5627f4047800f0de229344d4c5b30b6e00ec4d48ce8949b0fb46c98ad3149a06141ec8cb29b27333c2b3856301a611e46c5c67d00752936100844d18b61a0c158847904b61b4a047c3ed0dbe2cc44fe86fb187203544a9842b1af222f4047858f1b85023e1f680d512a632cc0478a4c9a571b7c59886fb11260fb42fe8d2b1b1536462d985b71d22358e117818494e7144464485628bfb1b7c59889fd07d9075659886fb0e9e1b7c1f685fd0a8a29cc53382e913fa2df40078201187a16cc2db803b033239740b18ce90d56127425081d499d3375c7584c3d8a2632f45ab809496fb30e406a89531ac603544a9891116ae29365528ccf187917f659886df0df6224c1f685fd003a27f46c88a4d0de21bb44d4820100122b4c62d868316fa11e4369824f03c9293600483ed19d2333c6c98cb30b6616dc2158a4c9b2708041748d51033635e472e85b30f1d36460078d8b187203544a986f10dda35e40d98a6f1a8a319a4fec6fb08f627f46678c6d0ad22e2c06681ff0d12096c1878d8d84620d426c5c00f187203544a9842b0a22358e2db803b03fe375c6338ccd8462248a2fecb310df61b7c44983ed0a920bcc66685fd1a5726a4674c20118b61a0c23c8c890da6096c7588510999b11ec4fe8ccf18da15a44a08b8b14e203d405c850f044a128420045fd8bfa003a5e7c3ed13fa2f3c1008ad318b61a0c0c284791ba61b4a5e7c00f166a2e2c1c18c3891231c446ab847318c920d64b882b48bfb021406a851512a610aa1f6c8850dbe34ac37289f5106a17f439f83770e620fb439785b9195e1b3c6b182550dba138c666888f11222f3c4184ccd84c60ddc598830f063233a241acd2b0dca27d436e85fd06ee34ca2fecd2b0dba1b7c37289f5117622f444985fd05ca25e40348af88bfb15c4271851d199a226c41a82770bf9333641c8ccd113d358e1728ca49917230c1d688ad11462094645883c9abb14ec482803a92471aac49d892293fb11ec4fe8b21076a388466a4d338a76301c3de803a83eb2e4410240d9881a) (ReplayFast.packedGroup 6 0x12c0078cd509ff108c46d442f885e1b7421684bb8dbe381a0efc2ef034209b40ef442f885a012c16286dd085e333c1d7442f8dba0ebc34e8484885b0b140258911085a0fb4007842f0ac511163b688ba885f00e4262817708d613044ea86571ab6318c31b442d858a1b74488804b0ac6159c069842d007610bc007847d1d4a069c01486df030a268432b817f154e2baa217c7ed116e0cec187442d858a2444636878f06761056531800e8763360428886ed075907ce0f98ea4858b0b1436f804b0dba0ec42b683fb1c090ec636e83b087f72a6460a8cce87631b7c02582c50762196a1f6c039006e184c2b143b192221afc636852c858b1b7436f82c50ada333c1d88e04858b1b7436f82c50cb50ec602583af88a62ed401d43ad8c6618b412c86d0874f195c53b42c59156012c2298c6d001e09ae566825d8d8200ea114c6d117b5076e442889f145221d20b0c62f034e058475441b18c6e0fec0b08ea6833318cc657862c82ff10a4496800e82ef1314260862c81d718bc2648632809705dc59886df0dba012c2d380eb150e1cf43968bab0332152c6ef84d90d86176c2b68863065e05fa0ccc17716621b7c36e804b0b4e1cf439686ad01d62a1c5d585ad1bbe1b0c26282630ac62d542b689fe82ff098c383417780961b940bb85cf0b4603aa0bbc6df0dba012c0bb85a30a822ab4289826b02fe1d240cc8cbd1b5a00ec1b982c48333168c289826b14e632242bf899f1ab606c4187837106e6126401d81470976178a0bfc177009615042d181db197a144c135803b02fe2ab420b86df0dba06641a98be504ba113455c8e250fca00946c6867c833320e42d1851304d600ec455865f001e1b2c51a81fb0452066464587fd10c509ae069811f0f8105fe36e8b350e9e024c6bc8e9102fe265c18741db82ee012c2d18aad0806150436f86dd14e632242bf81db0ad6034c43c8db50cbd076e02581770b462ab4644856b01a61504539899f036215b428986df0dba076c6bc8935055e37741108e5d04c61bfc2fe41db8dba168c5568c890a8229cc4cf81b10ada100c36f830f0cbe0c641318705075905de02583ed0e92076c0bb858f0b4a16a41d3854b107200ec13585d30dde1c9c6ad857f0bca051c4ef43a78da61b7c41c866513bd05de1f6804b0e921b7c36e81770a96296c6d682c506ea0dcc01d84d9074e176c37c856d1726267a162cd5b0f8222ac162830f01a6033436586a507610b16226848482ef1b7c1f681db0dba05dc322801f009620e416288bd075e247420a837509fd05de1f686df0dba012c0bb835306ea10545cd8a3a882b24743ce417780960fb436e86df05de076c3a487c11156034c066866502ee356c015826f18f905de2bf844d02ee158a0edc04b0e920dc41728979056210b443982e506e2012c3a4841503b6051c2a68dad1ab60ef2216c25104960c5c1e081471271076e172837100961d2436f87c1082a29c461481470a9e076c05f44158f8224e415943ed80960fb42c78e4f0dbe16a436e85a5007610bc0ff841519ba33045f2877c882b0c3c18b80cd0aba15846c68c6487db11141f6863d11790fb622283ed06a609721f6c04b0dba0fb422286cb085a1f0445584150dbe1b742fe8263113e218c49486f08bfb098c65f441585d239446778c99082a003a222c6df0dba012c222844d0cbe17f4660825b0efb1aac11887e50cfb19f4583465f889a1f0445580cd1a9622846c681f315a6003a226c0290afe1e3a222c04b089a11146bc8ac30ada36cc4cf444580961b741f6842d0f82033453884450cbe2b0c23c857f133e352c6c68e308cbf00ec0ff8cd1061e32bc650444d80961b741f6842d0a961b7c2268d7909b22b0c23c856d0afe267c3f28e25126a1a2c65f865f08c200643e5444d8dba012c1f6842d0dbe1f045388445197e1a2c22682b90f7a0ac2222c54b0cbe0ba472886f905662b0c2eb877d127110b6025842d0b1e16942d484450076370c726842f870633440ff8caf130a0ae415882eb0fdd10b636e86df117610b451d8263069223845aa442d80961b7436f88a510f610b4217882518d921ee456887b19ba17f4660840103fe1aac1178231044a378c633800e90f722ac659887b0f3a298c5668825195e2f3a456c8ad19ba17f4660840103fe1aac1178231044a319c73048ad915632cc43d879d04022b344cf8825195e3972452c04b0dba1b7c1f6879d0b06267c0fc88251af224544558d8d03e622844ab4825933e07e42c1857f104a11e448a8d8d0d0d09765cd88bc84530974187831704522d7243cc63d115e3084452463d9d362e6a1d6c8c3075a21e4456863d11452e4e31c8c5f0d16389413145d38e92152c52d8c29172509ae26d85d31ab609ac6d1802a876329bc01583b11bca003c20a803a93bf22144ef880698bf1bfc62f88ac99bb15fc2398e8d17ca33741c94c6598ca115c7454cd3915222c4518c5ef0ce917f61c985a901a62f442fe8a309983375c7128393133e16a43c74cbf915a3304451441589b210543098e1c996716a42294ca1915600e4450800f179f37844cbc17f10df34c40f94645932e21bc322889a96ab217c42c885719da2172590c22f03052976313802a949b267c45b4871806a00e412a8caf062e0c3c0f080cd03e52036445883f13be20323f6c91103f607c445b800e84d7))))) (q (q (q (ReplayFast.packedGroup 6 0x3d402580bb0b4a00ec0d3864f0d4a03dc005822f0c520f6c07a804b0176169401d83730b46069c32786550cae007c5c387d1036108be1b98df907ba158423783d6834f012c05d81db085e00ec0f989850452066407a822f001a3a940d38317061e1b7c2ae85611ab61a944fe82ef03ca111c0bf83fd0b461384252422f809602ec0ed842f007607cc4c28199001e08bc20c830f009603d4614831906761b7c0c181df1bda27da116c1f31309076e26384cb0c5903d636e80f4829322145f1850281eb076c05d858f009603d436f81490dde08b406981231a0637c4135422d809602ec0ed80f50dbe052432b858f00763a940fd82c513fa0c3c6bc826a8293052401a80d3024637c43688160829310bc01d8ea503f60b14437814881eb012c0ed80bb045a193c12e80f5058a00ec0698233001e11ec4a08ccf0d0203dc312822481eb0974025822d0c9e02ec35280f71262012c32a8657003e076c05d85c10076092c2868d810a1e035402886ef01ea2c1c07c80bd00cd092e125804a84bb012c116864f03b602ec12e87eb058b2ed436081ff0d1215846668b0684bb02ec2d4804b045a193c0ed858f00760974314826b0dde0e0c158426b9176098c4708cf510d10976116804b0c9e1a9407b824b83b602ec6fc824b130a2af418b424b885a0fea117c5c11b020662116c22d03b602ec025822f049617040cc842f18723602125c22f045a02ec06981230466003c23d8941154a0c42119c121024632c2117c22d03b602ec02583ad045e00d44a881f3085e26146c0422f83b602ec01d80d3024607d60fa8316845b012c0ed80bb0b5210bc3f5822f0dbe08b2117c6c103fe1a244c28994845b012c0ed80bb0b5210bc01d81f31b8a22ea114c24f049618ba0f9c25104aa18ba0edc6dd009602ec26584c715d2304c01c803703e60c240d4839303b507ce02580bb098e132c574862d0986169401c803703e62a643f28ccf0942288427f800e83e7169401c80370d4a03dc27f800f14420f64552820518cd076e536831904c61c0445d41b1913e201c41082d310e9057e37f89f6817702ec0ed81b102be158c25c8d0482bf02ec02581db0dba1b7c0af8e06839b109c55641b183b61b7402580bb02be05dc25d8562830b17a4620415f88f21afc0e6415d801a002401a83750da206c20a4c15d02be18bc216830e817702ec00681db0dba08bc02586df04c62df40698ea50292195c32a8185005213743ed8d04829300345be80d30076069c0fd8ea50dbe1b741d6842f02c2093c1878149045a1d24614818505de079437c844f00390526006849508fa158c2b5858301a607ca05dc1db0dba08bc02582330c9e1a9432b82c50302003c11480bb149a00a46f2833b0076034c5e681488453360455640bb817608ca0a4c2c5001e195c32781810dba1a942b5856707b6267c11481f11a9a0c4a05dc26b0096195432b801f03b61b9c37686ef1a7a0ebc12e8a710176052212ec7c1160e09721d7c3af07e21f02135c04b0caa076c36e849509ba0c64682856d04d50fc61a7855a875f0e0c12ec115007508ce11781db0dba012c1d682c51b02003c1f883db083215b42bf899f0c1e00d421782330dbe1a9412e87491bca356c4ae818084bb012c31786ad04ba0ae415882eb1a4108ce0f8824b03421b7c352818104660c64135c7031175097674d8500845f076c025825d075e195436e826b15721b9c3768d3d022a00ec752822f176909ae229826a875f097410081db0dba012c55c8025075e0d4c21780d30a5a0c521d7c453075e08bc752425d809614bc32a864f03b61b742268ab909ba16b412e891109ae00ec6298bb484bb0974007847b0fc916b655c80250dba00d420d8cb3001e30ec08a80670dce153c2f1452f83b61b74025844d157214bc21788ab075e003c34f847b00761b043f2452f83b61b7455c802503f2106c659800f06a6135c296c9010d5a140639088bc858b03541628910892b009c551445f912e147444440fd87b2163410280fd18cd0c2623c845e83b71b740ed83091689117e35f892e861b131426089d48613012c36f8a9908f2333c2b142c58a0228020edc2c518b61b7402583090c9e195c0ed830d001a012c5ab8ea5030a00a41ec89d0861b012c184864f0cae076c36e804b16ae00ec7528d6317690c2616286dd009610bc1ba8b56849b20ac41e8ab30499076e1628c5b0dba012c29686550c9e0c3445e86a5058a10b432b801f0302125406980cd01aa0c24538803b12e2053400783831a9a18dc37686ef116e360405f856d03b6117a24ac04b058a14b4186842d0dba15ac2b3849507b22a9423e8be107b60fec114430d8096193c36e82c50a5e0354186800f18da333c479452f8096193c36e82c50ad6159c24a847b199e16346eb80fb1876003a296c6dd058a012c297842f833225c449a862e885b096c36843fb84ae18da1f8c5630ace034c0cc83db001d0ec65528312858b012c16286dd11560fc41d88037084e144428c8549012a0b9415886df0dda06a466a8a270c590ec636e86df07f60ec43e080d3007607ec222830e8763012c36e83f111561b7c1d883fb9156012c1d78ccf0ac631b433d852c87e3012c16286dd115610b41ec842f006e00e436f83fb0b5a173c075865704e211141f88c3705e2174e37383ba8b9f1b742228a6c8b5b) (q (ReplayFast.packedGroup 6 0x367c596409b917216d405b809b086623142c78423110a22c443188a9165a10d4449823504fa09ec5cc8bd90dc239f221ac5b517c628fa211c8c511920bd4094ca35046a0e244498be3110a22c4431889f115205246558adb0a0a250c16886cd0b9a04a4034876f045a201c3bd882110fe2f7c41c440989c6344205bc0b70d92026c2da85bb0b720ebc68e89711abe1b843a943af97c622c444f8233909e17a457140b78d920e2439787530dc222e41c4809b0b7616e41198639016d08ce364809b086616d446282350b1e224c5f188851162218c44f814915b6343c16886cd0806173411680f7104108b60b88c2f09e636a207bc6590c6902de05b822d0465026e2da80f701360bd652b884e813716d42c7809b0ada231470a8893036321d421a814881e721d447a889e813716e42da86c901ee026c3a9872f06a6095c31b842907b615a406083fd1126108c20486fd181d026e2ae86e10b6a111c00f85bb0d92154c31783af0356002c04d82f501e606c22aec6e10b6a1b24462858f0cd2068431b8403029103de2dd85b90b6a163c1c480f70d9232bc462855d05722794442455d917220e413b888509c622a451f89e8894b14bc45440f787121cbc3a9855d01ee12922aec9070aba221a252c5b50b1e221445487cf10e903de07b83890e5e1d4c0f9870d061d03de1c485cf07121cbc55f865b01ee174c25285610e1a2c1a2e9cd570ba5196e1c487090e5d18a6314856a8c9f0e2c39a4645871a38ca31ec6491041121624287348c5313041ed8b7c8c4f0bb455046258712189a309c7ed17e5183e45d8327109d183632c8c508bfb22d42f488a28bc7198c00d845c8ba7368c52e45cf8ea61cba2d6c37f0d8a1cca2c1ca610e5a0e043a9455b98da159c2158119128914be32088748a5b2354558435d86ba24621d2c3a5171114061c4873089ff00ec0fd8ddf061d13866e08e79112e249c42943138b6a00e421381a51ada0c4a261c0d116f911562b5846508a912ee39a81a5085d12e639a84b9071a068c01d84c10c6112e622383908943183407b44958d92347c242c72d06fe1d4a22ac263117637b451e892b0e2911364c08cba888f1b2462844458fe6211a211cce71175102628f83fd90a627ac43343fb89fe00ea1f8c1a11b1d0ec6591847d16fa009c67143af8b7216ec135439387b618b20d2c6c7034908261048df486273164309830d001d0c2e49c82b8861316e44ba42e58e7e16ec62742d383b605dc2b542c78d823142162c6bf06f909ae214819884bb068c1748cb714a9092e1638840845f05dc1ed8198834f195c0d182e91a4a18cc49a8a54830311ec62c415d909e258441c40b5817602d42dd814d8716220207ec0d3071603d205ac0bb009605340c080b5070e08bc0d3800b01aa03f44c283110b72353c01d87370a760572117c38703523124652862f0dea1cba0d3c0bb029a02d41c3804b034e08bc2dc803b1a4e1bd46af41a7829a02d405d804b034e16e401d86c919f5053605d804b0e7e0ddc5d58d5f0b7200ea05ac0bb009605342dc80b500760e2422a4161801a00ec21486c9158d02d605d814d0b72012c05b80b500760e2411640b78076377c3648160816b1b7c05d814d0b72012c05a873700760e246af40b5830202ec0a685b50496026c2dc804b00761b241c4853b001e18b439783db0c5e07cc0d0801f016e02d412e40b7876215a205ac0cd14e202dc5d080b484bb098c6d089f6849702ec0a685b9009600ec119c6c9001e1064316414d830202ec02581f501fa053401d86e712e908be025864f030203f402580bb03ea00ec05d804b0d8e003c27f88ed19a903f602580bb03ea002406a8911007615ac363847908d623b407e41f58712347a0a6c6df034e00ec02580bb0d8e18b4213809b01d606744c888ed061205dc0fa8974816b1bdc05a40b7819a29c40a680b683eb098c00f86e90dd6158c079856d02bd069e05d804b001e069c2178d1f0075069e36384230c59060605d804b0e7a169c54389751bbd057624a8aa516cd03d601a81f4817702ec0c0812301a6012c07a8117006a057432b8b910dce1bbc62e415d8dbe02ec0c085b702ba1b742d480370b1e069c117842907b625041ec893b1cc61a02117c0bb030216a42db81a715e2048c069815d1be2012c090858f0c5a1ab4117800f130a014433f8053128215b438f89d7111508be23d83dd035a25020d3c0bb030216dc07a812301a605746f886dd0b5204842c781a7001e01442428b9100a611cc49189410d0215b4356871f111636dc4eb41ad893e10020d3c15d08f602ec0c0804b01ea048c4a0841907ba127c242415d8176060409180d30b6e00d407a804b03ea00d401b86d1001a05745d681608303060436e80bb0096069c32782c5035a0c2401d41ad809602ec07a81810dba069c32782c500761b7432782c50cae304c26184cb153210240d686890fe2248c1b882e50616174a0d3c1db0dbe0b1401d41818dba012c0d3864f0cae03d405d81810dce1bbc11785a51b4d08be01d8ea513fa1c9a0c0c04b034e193c35280f70cae03d405d8181117608bc00780d5046616cc01d876d160d08ce2e08951088a304c6b781ac845f002c27f803b045e36042e041818096069c32b864f03021a9432a80f50176168c2d2803b06e63794119800f085237e44c24233933e) (ReplayFast.packedGroup 6 0x26c44334167806a1b2468f872d071a0dfc37384ba807b00f445c416184fe05761908d64825317441fe403d8252112404d8129007a1b14396815d006a00e43848e4082bb057436287350e5a094c0d88dd682bb00d40c0800e807b04a401c809b007a058459b873b03d6057445888a90bde1b84454825f0d5a232430d8403128a01a4045860a82bb026c01c8129007a058459b873b046a00d444988a9109e218c4588839133a17bc13f82c912161b6c0ae82a5032201a458189450a261ecc0b38b7d085603042a381c5100e09945b041678016059a0fbc84710620d5442d41eb8a360e847158513082e0ec20b0c03d025200d401c809b1a3e1b246268353071a095c1e883b116fa2514060841f0dc2227c4278863116220e443a85e913b209fc16486470db62714180830709ca084c18f81ea807b00f4442412982c20e2401e80350072026c4428a610e6232bc12a8753074a0e2401e853b02c207dc4428a610d5a026c4558035007222ec73e88b1107217bc13b86db0e061bfc19b8319066a1a4c27f876f001e2c0c094852f14d107de04d81f5115105861c4809b0e621c340b04129882e34d201ec09b007a0a0409481f709fa0bd2140c6c5090907de01e81290a7613f446284f2831316545e94129807a026c24a40b78592233204fc5fd120500f601e84fd016e027c431884f0312295a05bc09b013e218c1c481ce813f1b8401e84fd016e27d427188c5046a026c38d88c902521b1412f81dd1152213c41c82c904fe10dc0a8809f0a0505462c8835503ee000c0a8420d89c613f442488290bce2b6c1658bf705021fa45cc83e717010776271888f108e22342ae85e70a0630344a18676825313f401e82f5016f22e437083890a760e5c27e803d118a08d401a8039119228d41ae86ad195e09544c280b70252186c20188b1041a329415c8317012e394405880af0cc607746cf420d872e232c51a84e3025203644a188930b2a20e444f877f0fd20832094c8a711362714094435d87120bf604d8734841b32ac5b54129914e223c44d85950b221b3465588fa816f13f405b8433025107ce06c81f682c3184c3128906813f1034207835d1236141201ec4fd118a08d401a80390136347c0fa86c9189a0e3412b84e307a2358401e885d10b62104432882b04fe027c2018503181a16542c880770eb500f627e86c90136347c12b803503ea0f44462889303e622e42c88595071a0d4c11a8161007a20e40a8c5910b2a0b245df87750ef61e4c061884f04fe25840e281510edd071618e839b041a0bf20a8c0210ade0f8c0a889b682c300e427e86c904ae35841c683530c2e08d401a800f0c6e10bc0a78161080618e4219860d181a071441c4435863a23e20e2c4e3059201dc0398bbf0066235c3bf87a90ed6005421a8961032e071458683e2886b21244088adb038a23e21e8c00b02ce18da0f9c4fd013623142718d1f04ae1b245068636836334dc3878bf882cf0f6c62c409f9772384c36d409b9a8616d404d853b0d8a027c0258167184e1cdc1e88af1086a117c32a81f303610f461e8809b0a76027c0258167184e1cfc39b8c0a87a3026c04f804b02ce309c39b85b50b1e22245b181670096309c39b82250e7e1b1429d8ae91975089632b82c682cf012c36285bb0b7216d412b8253085e2ee4344865519e1027e04d853b0b6a059c0c489f102ce026c29d85b5044a27d41cb88c5046a163c449809f0136059c0c488ba813f15c452389d7165a278c2e485cb0952027a112c167013606242da853b13e2026c0b381890b6a2314362853b0b1e2cb42018bb904a21a0c3458a67088a225a0d8cd490d05062639d8cc282cf163c2da809b0a7606c44fa8167118a1d4c66488a9088e0f44207840d0312216c4208b2f10cd062642781f7107a2acc4aa41678362059c0b4c6e11191059e04d853b0b6a06c44fa88c5046a163c275829d071a154c2e6885b10b2217c2718b2d13c6103c13c840300d219142b0822502ce235c5168b9913da27cc0b48b0c82cf278c0348cab165a103c3e784e3046a040c03888230ff621fc4098b0b11f22c7c3b481670311173604d84eb0b1e14ec2da89f502922214201838d053a08d44f180690c8a224c454840f044a1584293827914fe2f1c51645618576361456a422589c600f45ad800f09f20f7c1124553813614ec42744eb8b1e026c29d85b513ea08d427585530ac22164415885f09c6278c13f807700f22fbc5cc45618aa6163c2da8235013614ec4fa84eb110a22a441c899d081e1034164827f140d15764478831081e10340fb45538b1e16d40a444eb9b92212c42288290a06141403b8079173217cc1408c10836322e404d85b5118a1b1429d858f10c6213c0a4840317721fd40c3899d10720b240ae409b813606c4025873f189506c645c85b5110a16d40d888c509d613ce4588e7d117622a42718a3f13ae0a2e145870289d7163c04d85b503621b8451a89e300d213ac1d1873b06fe16ec2dc8d4089d71cec1bf833f061e095439741b18b6a221445c85b5118a06c404d86c90b7616e42c78b2d080603dc0cc8c4d0ca2098c4b78a088363026c62685b50b1e231444988bb0ae206c460b409f8206027c09a44678c76119a223cb2d07a1026e2da809b016a1b7c1d74435908e14744224423834234921aec4eb0db20b241ae8a06816f))) (q (q (ReplayFast.packedGroup 6 0x271a057c08d013602bc4a28069010a359c1a98a23049902be04280810136132451740858dc20204046809b010a1b0c2de88e7180e02c433389070e221c3c1a9884f0286218a042c081011a026c04280b7140602bc4f38b3714c20d4c14084c1128a022c6e540af813602dc0408387015e2ff205bc081011a20e405b835302c6059c4a241638136132426082810e5902de040808d01362984057c731098a0a02042c081011a2dfc21386c7128a3624046809b0102109c4a283090e7600dc01e81a5010a02543858910810b109c28889450d8e00dc0428547035a19a4316408181360234057803d007602dc4828081033d035e1ef84fa8103023404d803d007602bc05b890501ae058c0e7838114c2062c0c480811996105c62a85671282003c08c80c708e619ec289802b088605ec30a418b920a02240c589450ab6142c21541cf815e035c04d803d011a00ec05b89051ace0d4c66d811f023625142b3842b0ada062c27041938a7214c44004163811a02bc05b809b007a00ec48280d702c60e0453086ad1192064c201819f92960464665856683272fec45441898ab22cf20b1c0d7015e026c01e808d007602dc4828d67023e2514201820302c61ab44648bfa82c702dc046809b007a160c01d40d7815e026c01e808d007602dc35e8582816f1b8404d808d007a00ec05780b702c6336c06b811f128a10ac0c58403071e0e0446481930d5a06220c9c09b007a00ec0f981638dc2023453086ad0136073c06b803d007623240c98093128a100c0b1843303160acc15c82f9030e06d431089a91135064e04d808d039e00f401d8193129614440348089131d064e06b80af013623240468a610d5a073c01e80b70076100c0b18189031702245dd4189946e06240cf81930c36179c42e818b03f9064e73f8dcc831321244be884a82c7035c057808d01361cc401e803b0e16156a06bc09b007a0234057803b14d6064c67f40af815e026c046803d0076036406b844881b3047c08d86291289035e01e808d0076298436780d71afe16fc4a28a4b1a46360206bc09b0e621cec05780d716fa0304431884f133a27aa06bc03d011a298404d86cf0e6200ec212894b0232098205bc9bb0d4607e41a08c6711e6227420a40af807a026c05b803a811b22e4046828b08910236057808d0d86026c23c8b290e59023644286e101b200f46c380af013600f406c815111920a2c0c480810e62035c0ec843106fe023442481dd08e619fc33d8a0310ba1cc4385870d0ace09e418d89b70232031c6758165056600ac1738e80811b1ab450188c519da32340c3808d0572003c03480870aae1f745918cd70cfe0d340b1845902ca26dc42b40d7813600f40a8803b0e62280c06b884b10be207464c843f05ce201206bc70b01ad07762b580c719c223a434341d98e1631b20c4c09b007a361c39a41519b0e29aa06cc6e1013600f438b80af041a1af446488c505161ab4335871b1072218c0ee80d909c606240a888a881b3138c0c4884b108221240ec80d9191a07dc48c82831a5107760ee888e841b0bf404d8667007a0a2c1c881f38e5a064e3858d1682a30b240ec81f712c207cc0c9861902a22cb20fbc35506b6235c3bf87a304190776423885b03ee077413f82c903260a8a1abc387180e114c01d428b851602bc04d8357074b1b0c517435786ae0e2c1bfc03d00750d5e1458d33015d02c636180b10e590a2e057828b0d8600f444e809b007a1cc401d841b01a637c400789bb1122135a145c09b015e00f4396864f007602c623c88e513761c3c0fc8684815f22e444280b1015e22a42718893117615c45e288b1051628fa098ca351192187445440b186ae270c04d80b1015e28bc3638377007a026c0984357815e22ea116c7730ede1d74116807716e905a62fe86da81fb1cd41c784b911c902de07e80d3001a2df2058cd13015f026c05b80af0dc2280c1db873b179102be4588885015e213c05b8a56815f0d5c04d80b706fe22a44628bfd0d5a132425f8169070e27ec4ac8875030e329415c80690c160b9c05780b108c2116c250866286ff026c01e8d87168d0d7613e8c1086af02dc1ab8883106e09dc5a94357910a20e405b81eb83d622a2120c623054610343f441d9881e07620f5c5ef188102de01e809b016e1cec39889750f9902de46280b703d6224c44288b9109e22c45f18863053a185c29382d104f230fc1ab8c11178e17a42fa85f7100e0a5444f830100b220843ac8b590f0e1f242b7807b13b630c412085068603233c0d182911b0624ca148c1a31b1d094e1428bbc845b1dec3ab8077186107ae37080b7110a213c4588839113e09fc20441d98b222cb20c5c1d9106502de04d803d016e2ff41c381ea8263220401d40b78dc2094c1c5803d038a00f41298353071604c421988c50522224c44288b910c622c441c889f1042227405b84a7177e19244e286cd188a08b40c587d4852300f432c89908263094c1a988c510c6224c45c88b117c6227c43a88cb0bd20fac32389d91c2a13e40b88173052215bc1ce85c702621102165c19d01d5061644288b11072061444f41ad8e5a06b4007819d0c6e1304140c70b0ac506b61f681ad07f5099645c863d113d094e04d8735007a07ae44081c58d8e00ea0d8c8b9113e191c43a416780d2288a01ec03d0096026c05a81668303) (ReplayFast.packedGroup 6 0x1cb2024c8b10102021401e8049061222a42f780070b4e0f341d14049810a001c2d38081007a026c3968a17011900f60408049000e169c01e896501b200ea01ec09b010a0204024800701aa00ec426803d0b6220dc13f814310c1035606a80070092218c0a4c5b10075050e1aa80070b4e057206ac0490136020404280070b4e1cc41a980d5021b00f401d40d59072213c4e0832104fe053463740858102012400385a71a5e035404289650e5a00ec49a8e2d098a25142a181d4810b22c40428081000e169c5e48862810b012404d8081010a001c2d380d51a5e170c38d803b094e22145f188a91072148451f85ef059205243f4840d021a141c3f18079053e1d8435881428293320c0a487010dfe0cc42bc877282931a4c34a87728287148427187e904821034150850681ab0e1c398408d800e169c48f40859a5e0622040c149000e1d0404d8049010a218c04680c1000e169c040852d0076279c530835313d6213a040c08d000e1d042d380810076036408c80d1128a36045258142810b001c3a088630292001c024808d01a600ec06a814f010a130473b856d134e026a0a7c0070b4e05a20a4c8b1110a0524003874110c5052604d814900920b440038521109e0c845f186fb0e82170c38d870104c61a4c34a8c830ede1d940a78181094e04340c588a90bde28fc20682528317213c3638291031506061908be3000e169c6c387350d9e06040c5c82104f22b8c14a80591951060618089a4829f213c41c83a3133a09fc0a6c66f05fd0526458819f110a001c3a088630302001c45485ef0b86026c3a0814d094e138c01b80490b4e1c6c6088c83031628843c481eb029e269c41c8579070e2ff423386ad034a1a543b9876f0f861d94086840b081a31da086c1490a0e04342d041a58e02334c18c81e9171106060c0819f8a4222120c0c8b1110a026c00387410302062e2b684508303001c2d3814d0d8e2ff43a088cb0092053401b8a210f12053c04d84e30d8e001c2d3873506a62ff425387410b861c6c41c886303020ccc03c80770316356443a890d04461dcc3b7875d0eca16840f7418b8df6098c47041818a0e2634154414d800e01242d3814d0075026e04d88bb000e169c103818100920626184803a8303001c2d3873102f7160468b4169870e2ff426284c911a639da0b1c31b163a0b3207ec0070b4e120412d87308093001c2d3804902c603f40b3ce0f12c904c642c8c6f108903f602480070b4e058407e813082c700e41ff825e82c31b2439640fd8092001c2d385008093012445c408d800e169c2b386290baa1442024c049000e1ce43a080fd17fe023445d8a85109d023607e8049000e169c12f825904aa2ffc39c87411712329418c82bb117622c44318807011a1a34349869519061dcc3cf82f9178e017c60240fd800e1ce43a080fd02bf22ec0a1c84f133a001c2d3884f10c6058441c40fd9162001c3a087390b4e07d401a8049071222ac04284031176298435688a9107217bc30d86390c8614bc410886307122984127832f04ee2f1c403801910e1021600385a7128a075c2884049810a0bd400385a701fa097c12c8255071a021439c874117120ae418b831900d203040668351041622e445d88850a42138c28388a9009210344588a3f0e060cdc13d8bae826322a445885ef074503f64428839010a07ac458409b800e1ce445d402f89c6148460885f10be608b401781d2811b001c2d387010dfe15b418c8612810b001c39c80350072169c0fa86c91a3e097c12b83d11ac222142718263146e05a43078700807b16ec51c4007800e1b7c003809b0096023435e872d0e7e29ac04280b5007a04c45d18cdf01fa159c28981430de618ba07ec007016a00f404d804b011a29ac35e872d0e7e02140988ba301fa1954317856702870f646678b410d0504c60a8847915321f4c16240fd800e026c025808d0d7a1cb405a8a6b19b603f421486e70c59023600386df011903f605a804b06121cfc0d240cb94e202e205bc18110b502c61ed8428815f195c12e408d800e021404682e5016a26ca046c007016a012c01e80af0e7e0234040803a815f001c025803d013625d401d408d811a001c025803d0e5202bc32a8990815f001c05a803d011a1cfc1c88729010a012c04d8cd507f602bc2b6856301620c3465a40af800e012c01e8085013633541fd8cd9016a023439f83910e5202bc4ea80b100761334007846b0abe163407d8051055e18c432b844c81631a9405a85670ac600ec007846b019600ac05b834b016102de05a804b0cae03f2058c275041102be00380b5010a213c025803d013633541fd8263011a1cfc1c88729085218a42608b23015e021400380b50096026c4a6801f0bb21fcc4fb40af84c60bac174815e811b001c025803d0136071439a40858dba001e00388b8810300dc1894007800e021404d808d0102279c5308353109e261c45d4007810a0204046803d013602bc1ab838717fa22ac3988b7f098a132425f87530ac615ac4a285110ada0334045851b0b1a156423f849f086602c42fd88dd029e201c02f84f71656139400384fa81632ff435685e30262061c64a40af810a020404d83a5010a0204046809b015e0ddc53088ab16fe13142b1856b0ada03342c6847f093e289c0a788a9117622c441c85ef0e0609dc36d8337066a)) (q (ReplayFast.packedGroup 6 0x23e17780090096195c6a28183004a019c67e842f02960ee2017c2ef0cae1d240a6801d015e00bc0f34049801a012c32b85b3084e35b4047403584da00d43a4800d0096195c00380bb0dba02bc02480b6811f001c36e88bb009602ec21381771bfe2dc42b24049809200ec59281db01a901262db80d0806b09b4177800d0096195c00380bb0dba1be40578035009215540b08319011e335466c80d10076107407581cb08b9012602480d100762c9406ac17711f9034600580370985023e0ed85c10246045c1de403585de195c37c800b000e05342a0803503b60fe41d6403584de267c0a6800b0cae04442b3817701a209aa017cd45038d003600380bb009600d40d388bd1a4a061c51b86dd001a202c41e8acb011d003636e82630096195c01780d5000e05fc04b800d006a069c69280bb0c5a106445e81a110e6041400e822903ce04444708862822309bc08842298cae351447088630e92071a082c00701761b7417781050fe6092a0d3c007009600bc0bf8097006a02ec32b86ad034e0e9c0d082290832007445e81e505de09a20d3c04b0cae035400380bb10e61b4401b8c58806b012c32b8007034e25dc01b80350da105fe00686571b020a041d386330346098204bc6dd000e012c05d88bb015e025c0b040b782c2025c2fe8ba510a5025e19387f9108e36f46e489aa805f012c36e82630cae001c05d800f05960674496862f0da2093c2168035005e05fc13a841f012e292c0b08319016e0bbc1dc8a5f16f902de51b80b718f60c9c2924275800e012c32b82cb033a18bc368824f017600740f282ef04e905fe025800f033a195c0bf8541127e259c00e809505d207920bfc04b0cae003c0ce862f0d5a0b2c00380bb02fe025c0a68a4b02bf22f40868720805f012c32b800f0596001c0ce862f0da200d4216858f005e168c0bf8097029a292c67a880c805f163c02586570596001c0ce862f0da200d4216824f0b8200bc0af88bd003a292c0f282ef19e90356003846f01a9058613182831132230c0b086fe8507098c73487011b7509d643188bd104e213a06ac27507260352140c4250c5909d626286d109e200d41174271833a24fa130c2610da200dc50d426195a22ada12fc58906890146028800e83eb151432a841f1626132c0fa425783da1ec43d583c881e3128c62980f084a70ee45888bc1056109360a3854d0bc905662f986db02b2187a0aec15d0c59091e3a387188483132c0424121898e048401d4239801a2bb2116cbd7128108ae195829718560a6c13e832d174d045608a81130571065e2f385ed032d088e3ac83e511f1088634184c50d0d087635f8a9e841b0cbc611420985c225e2078c31111d603c4015420784ee2f9a101c911001d07f6100831483ef109428885ab03eb14540af851083e714e440341eb832622520f4c1db033107666be88090a6e21da0ebc12118c1071e0eb81d9077609b40e381dd8c5e03ac36841d9822a0e5421741d787860ef40e38c570c5d075628c8513083e15620e9c1470a9a189a0e7c747068a0ef20e2c95308f216cc2b180f10d7e2a6411088e9127506b610f8270823f0a440a781a3119e24d408f82b4834b1c7c12387228317195c3f341898d261bfa072c2970526039410e8338830315e44f6417b93061adc259862082f31b6436a864312421c744854169891e31e43b7412d825a08e20b3cad9026a172a0b1c02503f234da0b0c5711185057e28781210331017602e84f682bb34b431941518db20b5c14a414f919e10940d1865301d60a44691800f149605e44a4414d8e92152c52d41498b26001c41f4143863e10d2098c4e310f904362fc89131c85041609888888207068c49f40fd89be21b429b880081b32bec15a82b30b5e16ac4b840d582ee11f204dc1e503c609bc0c1408d92ee233c1bd8934810b001c2e04075800e01d201cc039006a09b40f289710771015616b827d00a9020628980890075012600385b30a1a0eb2017c007005d00f60828103054900be2d9841f0759001e024802f000e169c39e804b06120584086803c809300bc00385a70e7a012c184816105ca00ea01ec02f0dbe001c01780b50b4e012c67c86dd150e1cf40b08ba30e5a1ab422a402f807a00bc024809b10a2001c3618481117e169c396874101aa2192024c02f0092001c2d3803d143203f439687310d8a00ec1c589f4809300bc0038739010a00f42d38081011a01244fa40859aba00f2017c03d000e169c0428cc5007a021401780070b4e16b40a4402f807a02140a1802f01b1050e664810c805f001c2d38a19028603f443188851152213c41c899d04fe0b2401740d9810a036445d414381b2357208dc22b04620efa07ec0070b4e25940b3803b023e046c4b389450ad614fc64440d9800e169c07e8731007605ec0034085807a001c3a08739010a026c42788bb10c60356637868b1539026e23c86c3000e169c4978ab90ad632040764085800e1ce43a0803d0b4e0204042808d0092221442788bb1152218c168827906421c0460885e70be217cc4aa85790526086c0b14049800e169c04d808d1292012204dc6c504bd0236535838d02a1021600385a70a760d5a040c0070e721d0401e8d5d02bd00be1998955065215e40174049800e169c4b389450a7e1754636842a807b22e400385a70102021401e804913ce) (ReplayFast.packedGroup 6 0xec09f80eb04de0f0c6a281e6809b18b41be80b10fc9007e01a80071b5e1b7400388bd015e1c8c05a884f003e2b2a017c0b5109e238c017871e806b013432b8035012e02bc36e8007117a08940618425084e00ec05a85b701ba03ec0be86ad0c5e067472a856b0ace014423981c482fb1b744278b7702b7007c42740fb812e195c01a801d0186109c112803b015e16dc36e80b5109e10941778b7b1a1a159c0ce856d03c605944da8c3c81bb04fc2a087491a79030e32b80af044a24b431686bf0076252c2db80ad96f6251c6864097815e001c04b409b94de2c84341400f801e00aa043c14705c2153432e81d300322a3c0be8087045200ac07c80fb007200ec26c8acf015901fe02f899a80a735ac31b404184de00aa016c007117a00b400f88b8805b1fcc1938703091e026c020827900fe2cbc449833700a600b414786db1cbe2ffc5f1409b803e0c9c13c88b900eb2f1c403405384f2010419387030fe6123c0168d150db5010613c832705321fcc381848f01ce014c44f80410ede13bc02c80c280a70c9c515801f11720b5c40382c3107226dc43182790532001c37d870305f63a0c45e8053057639f40a38b0100ea13bc02c88850db6026c43a812f1152367c2f985f1135e30343ac859d15c9026e04d8a8e81872ec436d40418d2e227a016c21b0c56093a00fc049108600b4025832704f2030c00f8c29100e01043a48279064e007c37c85410a96146c02f821f169e037412e883881bb205c56b8814803f195c00f8b4f1041030e016804b0082062c3a486df064e09e461486f91006152c10f82c1169e0074419816515e6206a020c32704f20aec17782f1052a010402f8b48805b00b44314041864e09e414a87e115fd00b64d383591b9e0374470848f09aa09e4194832704a201043bb876f0f621e3427780c3005a056c36d4251852a0b3c00f424f8bfe0c12125c3cb167108e62f682850db508b61a78e7b0565072e34981ca8453136c1fb8462844735e4187407180e201b446c421f864e23fa106c3e70c0d081619a8b69171907d632c89a283d322cc2a3841f0b8a19440448511099635da0efc5af173d076e30f82450c3507361b1879083971a545328c1d170627320e4c277176d071e2d585af0075071607d858c83430b9c0d041a78a2a144404481e88343022c4a641998b3a32120bfc4270a2103d64c186b717d50086010848f090e03d43048ca280270fac32385350daa181c47a817102e605ac58187670ede123c24484fb0882017c009408f8a86023a0bbcc03027101d6329807482c30b0c13b8bd482bf0de41bd803a829704d4648408f85c6023a0a4cbc509ea2cac5d4413d82161c8a097c1a314a60b8465b410d82d604345c241298af60172091c5790d5e382208cc3630a55045e2cc8c030b950236329808d14a5044613e8059052d043636a86d9161103d648b86050c0605ac11140cf859e0832064c09101e90256299812e801f03240074091819e003a032c091001d018e031800e8017002c032400980120252082c53916d9007e00f880681df0b1c05540eb933e08b206cc5130a3214fc21540d5960e00ea068c4e30a42256a04dc54d0a8e224c04d8884815b051c2a685dc815700ec35f8990809f1b6429884f6805309e442782771072032c3a3837117961efc19f86e10e161c244bc82b1009e046453682510076003c22b82050052087c1dc83ed14be2b0405680ab0802072456740cb86e22f2c3df833f0e4e0eec07781ad043e00ac4bc8c99009e003c10286a1182a115a060c5c30177001c6d740b99aea2b7205bc36b15061c9204fc7c70825026e00385c3117613f400f88b9072e22f46d78d38811f022c06c401f803e012a024c0071179007e0248885003e023c04d88bb0e86027a04dc09b011e007c02488850e92027e28e88928137218c00388bd11c21a2c05d86df109e2854557408f803e023c3a288bb0092001c3a48daf11260bc445e88851cfa305c4eb83df00a61b7c44f83eb10ea154432a8af9165a01a420180b90c5a116409d84bf0331023e5988863000e22f405d8e73015e33dc41c401f800e22f400f80af0135007e5988839003e001c69f8863139622f200fc049110a0bc436f889f0dba2d4443a83eb011e30a432b8821003e0afc25880530c95023e45d8c1711250126003808f009222f404dc0bb1ce5012632b80491852224a047c08f012f20e445e88631a7e0af40718b30811f0bac2a48afb11a2025c49e808e812f1524468842715f6048c41a408f9b02143c525404d8dbe012c047800d038a089401d40498b861b7445d8e7d0176339a01bc239013500be4188149105d003602586570092108c4bb80070176012c32b800d005e00dc01d804d0dba001c16980c1012d013632b82f30a9e112c2d2817705a6158c591804d0bae02e201bc00d05e6012c32b8007006e027c2a7813d0b520eb431481190195027e003800d011e00bc05d86dd000e2aec4b585d11b75025e086812880931ab4024408f8a9202246124049809602bc01780070176057a01ac1f512e500be006804b0cae30a436e8da6801b012c00380bb0dba00bc00680af04c6147c04f400d805e003402580350a82168c4b381cd139d00d636e800701762cfa017c00d0012012c32b800701760bbc01a802f012e012404781e703be007401d85b71625)))) (q (q (ReplayFast.packedGroup 6 0x6c443a89d901e61844109869a838b071454186ba829f194c148814f04b6077206fc0df04d50c162d181b8860322f44318e9b10721c8413b880f17e22c6c3b742fd90ea14d4458889f0bd20be206fc8630b861bec0fa86e110ea14d445881b1113e0fac2f486cd021a271468582f901be2f7217cc6db10ea27641468ad6845b08b45ee424f84f6093a17bcb8501650b9e0668310815f0b9c05742f5917a0d6442742f388ea28ca0f0c25d06de07820ceca55129a19640ce415d8ca2107c0ae42f188f61a02175c22105610ba61b78de885bf151c00c82de84bf1d1c0a0825f049a136c1a242b183f238c462d855f07ad05fe19f817f176a1afc62d82b084df09bc19d81f9156909b60a3823118b608dc19d8a4e846f051c4cf823708e6356c031802a846f0ed401d85a90ac508c623c82a505d104ee5da817f0d7e316c01d813b0112034c092417f976a326c340847908f611cc62d803b1ab6007a0adc2370d0102060e3808082831d1c2c0871880170bac00540ff8b5605fa05ec1470e8e23a41a3815b0e26162c13681c7017902fe0a380bf0d4903e60a0858700c502fe3a382310d52127416c4063819a07f407f806308f615a201cc839058609aa005c54700320bc417980bf0076002c07c803885e70224178c5470c4d08c61378231190d0bbe23c856285d7006432e84d90a9a2a3c5678a78858315b416042e9933e2b0a172c4730ac5075e2c78e68817b02f40eb85de85bf32e4313400b992e002a16cc7470b02179216ac2d510410ae662d8310837316042b141958a320ae40d581c6806300c42f784b3095e27344b18679047a055c1908359032a0b640dc839a85a7282c42742cf81a62bda158c2b10075012e36a84e709ca158c2328679047a055c02542cd86d61dea165c3db15890b262c3802a83bb068c0ee423f831e26fa077c23f01dd0b16244848f186503ee4ad80fa858311942b142bf8e421ad4647895f11ad001646b87a30bd224944de8005079e27344b1863f01550af6028808b1c6a2e2a15acc8f101e1c82158c0d306210abe130851080bb15cc02e4133900e04cc44942ad9042193443a42ab85ae213c016880a8553099401d413d8b3a04f4524425386e2094a013cc9b004d0676155819c81730fc405c42a5804a124a010c48b0041072616181c884a70b8c12942a19cbe09aa094c539025103ce079826a82fb19340be41cf85be073a14fc63b126d02e614880b884e70de4680418d82be0632097c659025d099629f8d18801f080400741f383e609aa057c019015d07d61688862815f19640d181f5015e09cc52a400d801a09920eac00d03a900a60068028836300340d841d9801a07620f5c00d03d50a660068db0852b003441d428f801a148a145c00d05f10a160068750850700342ab4275801a0bda135c00d117109a6006874a84c700343714261801a156212ec00d0cc10946006866883db003446440fb991e06943bd4027804e1a0a05ac0fb0781003636e80b5001903be07781ec825704ac1b1839c81670d745cc40918c76179c1688d47029a05cc13e871d0c0e1d641e3897c80f7017c03d405181162bec28c84251af62bd415c8a4b016601440488bc2823f291c411876e808732446f340338086047a000c95f04fe00cc0008ae0849f09f43ae4249834608740af8a52848f090c3dd422f86d631c201fc03f0eb108b63a680610c0208aa114c521178a0cac27c848b07ce1dbc3ae827d1635089e0498518844b1dec60c843c839f14f44cc41b7865e311413b81b6831b0b8c11641458c8606342f780f5144a3074532810f0f75009e340800f83fe07e4013803b08da11dc00740418e8e0d140e783bb028a010210fc7470e3217840a288e8807b00f409c420f8b1e237a0f3c4db049907960e38b1483c71d7c3cc41c580f20a9408789e2835b256c0d3c12311f506761578cb68317194420f809300ca0fcc11783dc809b045c02640998bce25ec0ed80aa8007000c04c418991ee34220bec2df1631059e0748bdc82b70bb454d414d8c7631a41098936827f15d40c4411f807e0a92005c00b0f59026604c83ee816b02d40ad404b8eba1eba006c0b5000e00346fe401f81220c42006c04b0dbe007c00640fb96de0ef2077c78311ad03ae02c806111e103762108a58818700b442340b1805a213a057c1e3044e0792055c77f0f4e065204dc345048d026601187c480a30ab4028409782da0cd44fc40479ca60a4a022c65901dd00ce13f88e315520d945778bb717aa12dc5708033008e01143d886db14a20c1c107867080cf09240d6404d834a291c0b3403785c2047a01ac659083e151c0d3402f8a4214d44354027840207e404880c508e200aa00fc007044a195c36e80af012e00d400f814d01560134374802f0d5a18b43178419033a026c0138067016a395402880991646159c239858c804f025c00f80070dbe1b740578035005e1ab401380250d5600da04dc13b1a0e189a017c14d005e22f2026c097003e053400380af006a22f432b804d013618b2026c657012e0bbc37c801f029a001c0578035117a113c026809b8d5a00ba026c01f012e1b7432b822501560bbc36f862f033a026c0f3826f006e24ec3558497128100de32b862f0d0602d45a0401f8cae025c177801f0e9230a400e80350dba1b7c1128873006e067460d804d0d7e) (q (ReplayFast.packedGroup 6 0x323c086872104260d4c1b082bd11ae2d0c0e240af883e02bc36086bf1716089c01d409f917a014605d871e8067018444f8617009e19ac03d88bd0d5a027c01980af10ea12b40fa8c8f0d7608d41b0823b03ba2e2c1cf884f00a204ca057ca4312e6107c0d581a9171614646e3809300ca037401d403380c214c4356889f009e185c33588bd0df63a6c41c8295015e061c12286371486100c43a8a1d095a00cc26886bb18d21664621869a815f20e464e88bc80671ab444f843301c200ca04fc6ad00c214c4027866b00f622f437d80bb110a2f8c6e180a7013e0b145968c4303ea100c34d86370436085c0c381a3037e2082053c63912ee003204fc6ad0a62227c30b8adb165a2d3462184030c6e18b40c381a31042094416d843302de23e43e4841307a6243a030c07b112500ce2198bf511ea00cc36a86d7122e1e940be404f84d61b84431807b117a013c1a48a0b03da28d444988b1113e36e44548a6513121c8412180f5191e235c002878302ae024411e404f8dc201ec03088bd10c6224c458889f05ea213c04f868f0d22282c15a82bf0cda1dbc0a18b0d05fe0c0c06d804e813f22f404f889311620bd44278531191e1c8c39082b50b1e1ecc35a889f0bd2224c079841f0a2214642a38069100e04cc16e8405073e0424053831f063a19240dd8ae6813f22f405d8e6480c31b8404f807b117a07d4057889301ee15b444f88631162018434781b5191e0c040d08807183e207a07bc07b013e0a1407b80af117a07d444987190632355c23f889f10c604ac2988c4710c622c403083010342040c40382f900be054207bc09f00f61a2c057c299113e218c0da8893116217a407988f5006a07da04fc6e100f603ec2b685870b0a00ac105889f118e22f430b80af112622140968a45186632ac2c983eb07ce03dc3b7809f162d03ee03d828503fa1c646ab847f113e231c43188bd015e224c44284e3195622c42c9869101f61dba0fec68b015d07de40f8806815f221405784e305f907be366876e838f14fc20f80de80f71b8403d826a81df043c12340df8b46144203dc86305a2218c45e80df00f603bc17a884f09fa170c57e858f11be22a40e38c030401071e39086b9176503be03d810101dd04261cf8215073903de25484ab162d01ee45e826b00f603dc44f886300f603bc08488850cd60464732859b09c6213c45482390d72179c46b86db0f460a1c5cc875907ce0f540e38a04821301ec44280ef0232185c335884f05ea04246a940b391ae1e8c3bf85e709c62e1436d80b3049e0f9c1ea8603038f120c234407b84d601ec431412d891a123c4ed407b81de227c4428be303ea01ec61a80d503da22a42f3861b18e60bda03dc89f110a14845a68b850232035445486b90bce02cc3bd87750efe310436d8c0d0f1608a413e807a81df037c077812d117a218c4278a0b0692213c1078b72825b03bc1d7410791622f8c11940f785a6218a077c8bd01be03bc07b810704d6218c0fa81ed069228d444f88a900c236e44c48721021a31cc0da80f506c602aa083c0df01de03dc17d834903da28d413588631162227c45481f50e3e043450286cd0cea19cc639825681ef03dc14c826b10c62b54030c00d1162227c41086910bd205c408681110c0e2e9c030822a81ef107c29f88df04e219642d781c703ee145407b8e7100ca09545f2831681df221437d85c301be02bc13581f510c609ac27185211162227c348868f170a08b40a440af85f602bc13588bd110a0d2451a88b1113e22a45a58c11053e1c7c13d81730b3a28c40778c1c815f09ac44288631162227c14c85e9036a07d46208c11107209f40578807172a017c1f3822b0656093c14488ef0f6e04b2080c1010b020c1408385a30ace0bbc23d834103f2034c01d80ed061e096c72041018d46041a06fc0df04d503562c080d481bf037c45e40d583fa058c080815b0b5216941a180cd01a9037e06f8862807f14d427181ef13c22b5c11c803e83fb1b0435f87eb03f904062c081fd02c604020fec6c10d7e06e65e8803a80f3167403c89e282b723a40ad4197807607fc1c186a682fb0a8c36d898b032e06d412841078b4604062c081b908e611ec6ab802b040603340fe40df8dc20b442e180df0202213c17a872302fa13f40ee8bb3020e0806293839c83bb0424505417d90ea14d44af8a0b113e0fac391866b0df622145df8e090b3a07742f386bb021308ec25a410181be04041a9836306c22a2408486e110ea170c44f83eb02fa0804109c71f0f0a12cc50e420189fa170c2cf871e838b0414403417d8a6a1bec4428be3080e38243a687750fb215f423f8d5705ce00aa084c3530b021ab438e8acd0dc21ab443a866b113e0fac25686bb140a1f3c34588850b460bc4101410181be071437082d10e4221d435685c3021213f40808bb30d5a08d435c823b048a071c454839b00a20c64403817d1042068c10e8d730076088c1c28201003d042643a889f07d614d433586fb110a2efc704858103ba179c39188a90b1e06e423d810913aa080a0e2c29510721b8433586fb038a1c8427e866b0b861bec35680e11766040608085a30b020c142b382ef08e6033401d88e91cae00aa070c89f10ea08ec54180e10dae1b640ee89dc838b21d444f83eb0a6a22145f18407177e38240ee86d70bce071439041dd913e) (ReplayFast.packedGroup 6 0x290443a40138032224c40382d7113e000401982491152009442789b906ce0da4048400f80660dc43df8a89179607fc00780d3019a00ec474802b0d02132c02740018032004c01c802f1072213c13f88931552166400080528027227c02088b10bd200644498839002600e413b8c11110a2a040298045006a00341fa8820808b227c29881b110ea01ec08686cd138a0fac2b98d0a8083227c00c8839002600e413b802500820034410804502e20744454404591d205fc019404180660cfc07c401d97160072009c855002600640f58893008216642cb8039113e20e445888070bd209dc02f86db039230ac04f40418072227c41c88b1100e09dc05b805f178e1ee44f980950e3e08643598b32802700645758019008228dc00988930096163c2cc804500a700e444f883911520724057404584e22a4c0568044809739a4020c019004b00cc19f8041009629d400e8b8b15160904012816302b5007617781b88027006400e889304c22bac02980770025014e00c889304c2014c2c280130b1e07542888b7b059615aa029c8930026163c2b38b7b03a9004e43a889f100e0bf404a8012803b00645758019003a014c0f5803900b215b4047884f1126045c0008838811f006400e805304c239a403bc58f0931016600c801d00a607ac01c8059109e224c1b4800110661fdc416805f15ae2c74009400189fa2aa447183650b1e000202cc26103ae158c2b38c891c5d014e019833f0082012c38c817f00a60ea41d58c5b05d20882029c25d00660cfc5318a891796060c0d983b303c10096019833f004a03345cb80b308f2036a025c04100661c244748b8f018a2e5c23c803a808300cc2c3858511d200ac0fc82ea805f20e405d8e66803322f43708018804314d443a401980320084019804b005e014c04781d904ca01da017c0330a3609cc02c8147011e00bc12f87130081016628d828f00c20762025c0210a360064025805900a501860ef82a880a700840198747051e0b8c0658e72808300cc17087470bbe179426d84bd02be010200cc01900c2026c0294061833e008200cc0210a360064029806101fe01de03b8e7280c300cc010851b005e0a3c0a38e73006601dc26c82d880a7008403080210a3600cc3a3802f051e051c2c0805303ae177a029c033067e051c3a385810282079c12686a909b2316c08d40198042012c029801880ef00cc3a38c5b1796160405340198066146c017828f0032097c17680bc8097008402580618a36016601987470b020c142d180df0bb61244165404b8a3600cc0178059051d008637088bd00c20084025809b006616040808077018e035442740a7818a1f5a04dc0330e8e160418285a3018e159c239847b13de2dec06c40618042012c029c0330b020c142d180c708e6237c26e8345043d012e45e889f0136008401987471162029c0f68349017e014c36c84e5021a16042d189c50d9a2c0c6dc80eb00c206f402540bf85ae0b544038147198e0792053c8b10b861bec02985a3162a237c40381b110ea017c4e286cd1426059c0a8409b917a029c1a48a3503da008444f8839116200e413b8b0901362fdc086817309ca27143ab8db901d61dbc2c085a300960c9415040a78042227c41c88b1007209dc04d84e50b46237c0d8887507d604344e286cd1606342c075806101d20a8204dcd11113d008645e809b0042029c0198747017e213c019858100ee031c06ac7e704e600ea063c581158502fe019833f06e21efc0658bcb14c60b8c17081ff035e0c2a053c89f10722f8c4bf88a88137061444f8be300a5016605f825e80a700cc458809b0ada344401482e313da201a010c0590042014c053889e80a71604019807700a60b52053c059004200cc3a382bb0196041a010c021113d014e0d18d7114a609cc029815f02420bba010c0590b0200cc5f18885013622c406a8077109e35ac13c80a7021a1b6c58e85eb004221d4097882102e22c2c14b811102922e9c075848f0c11008606a884f163a09e41f58e09172a008427c409b80661d1c2f48d11005209e4170884f001a208419f817119261c6202cc58100b101de04d803280b3016401c88bd113e20e45f1888504ee344403b88b0818b00cc19f83750e320c4406288e880ef00cc44f80d5109e01dc0068045013716a402785670136031c474407788660e5c5718aef1cea01a403b8807122e074c3b487b5104200540b88b0b038101660c280390362227c41c8be3110a21d413b83eb13b613e45ca80e70043016401085c30df603545ee884f02e60c8c14940a58022073c052813900da078a019c0070065036e54580848123179c31d80f5021a02bc3bf8091164d02ce02782c90acd02be2f3863b193e043436d809f9686235a048c173041a093a03dc0610d9a17a40868b030db609f45d384f9051a36a2030c9c503dd0006577800100d202740ea404f8b0a0b92019c26b0dc2218c019807b117a07d4027889303da227c454871f0bce14c430d810d0e4231cc5bc8b430122343c56d8b82809f01ec45e80330d5a013c33581f5112607b444f88a90d6e1ae404f80af16e6018442740af8d721adc2cc871d021a2fb40a68b26813f221464780b280671b84019886280c3058c0ad8587068603342b38b07171500ce030889f009e01ec45e80331416213c04f81f50e5602bc0d8887507d6))) (q (q (ReplayFast.packedGroup 6 0xdc0168653112620e4427806d11620b1c0388b8b0d1604ea001c00300ad0016005899f0afe03c4002400d8d5a0d2466886a7002e07e44cf400b8b46159c066801d05ca2b0c0474003872e22a400a8003104202c417d800b100e00344428095000e22f40a288b1110a22a40138839000e22f45a58371072e2f8c4d68c750ada004c00bc2cf158600ea009c2fb046a33443dd8a0e801b002c40388a900060b5405882fb1042190c01385c3072e017c59d80070b4622f40a288b1002621d4006883904ee063c3dc822f121205ec46b806b16862c3a006c3710019004e02f8b3b066e01fc01a81770f2a1e5c58188f9040a00ca006c969152209940098403082e33440ff80650d5a2b24111861b02ca0c645c6400b9152000c16a80b105f600944108015004e0e5c0a3800b110a2f8c00388bd028a022c458883904a60cf419d8b9d046208da005c09d1152000c16a88210c8602c400a802709fa150c600883904ee063c04b890b14fa2424034810b000e168c45e8517045e05ec201877511ae187c3c588f90daa01f42bc84f6800722a40138397000600e416182d7100e009404384a5005a213c0038c01117a22145a5807700aa22c2001c1b5002a22a401385c3072e00942fd802d109e002c403805f066e001c45e8003001a22145f189ad1696048c5ca856d0042005c320840b005d005e1f780170f8a02a43cd817680430f1420684e90a0e163c034820303360ada001c007117a0cdc40380250bf620e413b822f02c2011c0018641006a00f447d4003840e05841178277066e017c01089830d6e12cc00186d509ce139431181910ea9000e19b805f13da13e436d857900062aaa01ec6b701ea29a436a85f103020142010c7750efe1e643b5803d18d5003617083711aa2018423a82f3084200341ee400b809200b442780251152009c010883904ee01544588a3f17c622a40138025005a213c02a88b10bde0d240108839045e0cdc2d1800b094a072c049405585da051c136869f173a267c19e806280170bb40a3800a8043027400a802d109e00940da88a9004e170c6008087110a2f8c25288751696367c09e8507044a01a435c87df056d00560f98049013a22a402a82d501622084321839700de20e40c78097045e05840bd877f04ce1dac0e1801508660082037cc01033d01560138025033e07cc17681470042002e32e800b05bd009e013805680a31ddc3b987a100a9009e449807b004e01441cb8e53115220e44108807032609dc04b8049031e0a9c035806f1216190c0bd836b161e1dec13381790142047a03dc00700f501560ba80550eb901ee44988bd0162009c02885310aee00944548839045e327c13b806d150222c446b8047005623e2023c3350e02086c023402b88fe15d46ad86ff0d16122413785c90056163c066807a80a3001c02888bd072e224c0538067917a39cc02c806706322a5a028c8bd004a009c1cb8893005a213c053837100c235a42d9847508420294157404d813a0e5c02e80bb0099009e003805711260e5c04e8027117a14c42b88703066a2b6408b89b10aee00942fd88a9107201b4117814b0d31009e00388bd004e014460080bb1c9901460588056804f22f402b80b11802014435680271125029e69d8884804f26c42b8868b0e06009c18c8d6e80a700b40298846814b105c546409f82da0a6a04dc16103922eca04cc3f707e6356c5e68c09019a3a5c076409584ee08fa049c6ff058219ca048c56d059d00be0ac802e811f356c01581f10445022e0cc8337045e310410281ac80f715ac23c82b880a7014c69d884480db15dc460813f00d901de60e8a6501de2722033c371180235bc1878a5f00ce0efa027c04f00e31bfc2b6801c80db1dbc54087710e3e1c842cb82cc80c30824139894880030004155405d800239f202cc00104d1015e00088ba80a70004429404f8d820dcc66840458346011410e8d6b032d012e4228c2d105d011606980930b6e0e1408a812480830d7c0db403f884a032459240358af20fa450f403385ae14d419b890d13da041436d83e104f609f412787570ee60cd40b48700805f14d4271890d0a52102c19b82d7020a01b41f0875700e21dbc10281da805306640d640258002098a00ccb3b07c20292009c53f00c100061358007117a1b84000400f87d213ea006c56d01ad00161588479054900060198001001e0b8c014889f0032224c14e83970df6001400688211ce6015c16a8171067e300412988c70182221409381a50e46208c4b687bb01ca066436a8604800b00cc000800f113e0064449829d036a004c0128005185a041a012c1b511260a740d08004802700cc000800f113e006444980130182221401782e3113e30b40ce884f10ea1c8c068803f16c9004e0da889f053a00cc1248c01011607b4454884f0422179c5c585130a32151c2018369193e21d404c816b13b1003e00c8193100e227c449800100660e5c37d82d7002600344108e7300ae05c400788b105321a3c07286d905ae017403d40138032224c44f8001053a00cc0da82e10052004c45885e90db600140128be2800b22c444f81ed069222a46dc8b9b1c9a327c121810f000a055c0554025802622c440382d70032224c00081030089004e000889f00262214012802f9152179c5f18ae3001e213a012c00100660b84403889f033a) (ReplayFast.packedGroup 5 0x1de43c0877b00621a62002c0011d363a72001c00117d2015a000c26b000e015c000803900060b540468024800322f4002800f002239cc1478003004a17ec00085c3072e2214403882117c6004c4f68b9500be048c09488390ada0dc400a802911f2008c0d287970f8a163c0bb80a300d2292c00583ef078a080a00ac335013d004645e8011000a20e4009c277110a067c5f18a7b188201e41028bb70359004600787e70006000442782e3028e25e40c682531aaa356c0d4857f05e6020a007c8bd001e001400180250ca6067c4428807005a213c616883904ee01cc0b08a950392016c0238909030e142438f859b034d003e45e8005000600940cf802d109e30b441c81c9110a000402a88b111822f8c2088028800b001401c82d5000600dc0124005800a20e445e8277000600942fd84fd0002170c1cb81c70b4600b443a884f0022201c29e80750136017c19b8319066a0d4c1b5836d040e003c3b188f90f32235c00581770f0a20840518653002601a435685190e3e100c25780170029003e2bc800e802f1ab42e187730ec61e7c3cc817502ee05540a980a90cf210e445884fb012235aa00ac1650a7a17ec21d83df04960fa430a80510d16055437f84ed0065004e32980b914220fc4140801f164900462a180df12ce109421380890f5a020462d81fb1d4a0c3c0b28ca68017017c0c4807e800b000c012803700023a0c600880706e200dc41081c7000a21d402f8d0900d206545258e35007d00262e2894f0029000602b8007001200e400182d5185a000400980c28013002400b8aeb0012231c00b802d0006009445e839700160044400881910fa006c43681310ffe0cdc02f81990031006e00188bd00120094016800b002e006c00e4011802e000c45e8009004a231c016800b00360a741cb801d055a201c43a8821017622140088723034a133c5af87ba803b0e5c3288053050602645828463195a335c24d85630ad2047404240179126004e00488c7009a22f2005c29d185a0a440258993108d002600582d50026002c00b8275001203f400180250bf6016445e861711263a0c41c88210aee09dc5db816100da025c6a988b106a6013c3458699176a010c09380b4802f002c03340098026000c012800b00b222f432885c5083e1ab431987210e3e09641a9858f002a09d40ae80b503aa044c0044015883e19444e9818b0a31004e00588bd013a000c0128397002607a44498839074220842bb8277012e2a045db8adf0aea010c56c813480273004739400b917a002c0018025006e00b432985fb112607cc41c884f00da15dc13b88b1008e0b1c038802b0d31002e45e8003004a)) (q (ReplayFast.packedGroup 3 0x2c00081f5004a17ec0018617008220e2002c005000e0004005832f03ea1c0c470848f117a22141cc80d101c607342bd84d306c20032002c00103ea002c197802d0e06001c01288bd109e01740718009000a2ffc1a9882110ea0a2c40382b300be01a4684400b8002218a004c007000601140a74005800600240124003800e09ac45e800300020a540028056800722f402b800103ea002c00185c3000222a44318885065e2d2c09189a70e0215ec269811918e6003663f821b0ef6033c09b400b8002218c19788a9004a17ec14e8003005a038c64189a711c2213c63981cd06a62ffc2bc8807001a033c0b4871f0436) (ReplayFast.packedGroup 0 0x4d6015c00388bd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312438 : (runProg 6 (evenMask 217) (s2312438,get4 s2312438 0) p2312438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h26 h42 h45 h56 h58 h59 h61 h64 h120 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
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
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u109 := (R (R (R Z4136 u45 45) u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2312438 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4024,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,(R (R Z1745 u66 66) u106 106),Z2560⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,(R u57 Z1231 57),(R u6 Z1912 6),(R (R Z2747 u113 113) u125 125)⟩,⟨Z686,(R (R Z1451 u61 61) u157 157),Z2185,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z895 u66 66) u90 90),Z1570,(R u109 Z2358 109),Z3386⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z4044 u56 56) u120 120),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),Z1783,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z532,Z4150,Z532,Z532⟩,Z1336,(R u70 Z1950 70),Z2787⟩,⟨(R u71 Z730 71),Z1485,(R u42 Z2226 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z931,(R (R Z1613 u64 64) u160 160),(R Z2406 u45 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4077,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R Z1825 u164 164),Z2655⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,(R u26 Z1378 26),(R u71 Z1997 71),Z2845⟩,⟨Z777,Z1516,Z2255,Z3300⟩,⟨(R Z975 u148 148),Z1638,Z2433,Z3633⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z4097,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1168,Z1850,(R Z2694 u120 120)⟩,⟨(R u6 Z647 6),Z1406,(R (R Z2062 u72 72) u120 120),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u65 Z830 65),Z1543,(R u109 Z2317 109),Z3324⟩,⟨Z1000,(R u42 Z1695 42),Z2485,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),Z1752,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,(R u26 Z1274 26),(R u6 Z1921 6),(R (R Z2752 u113 113) u125 125)⟩,⟨(R u7 Z701 7),Z1457,(R (R Z2195 u59 59) u171 171),(R u122 Z3195 122)⟩,⟨Z902,Z1575,Z2369,Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4063,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R Z1794 u67 67),Z2630⟩,⟨⟨(R Z553 u140 140),(R (R Z4154 u56 56) u120 120),(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),(R Z2802 u120 120)⟩,⟨Z746,Z1490,Z2231,Z3246⟩,⟨Z939,Z1620,(R u109 Z2412 109),Z3505⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4083,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1139 71),Z1831,Z2662⟩,⟨Z612,Z1382,(R u71 Z2003 71),Z2850⟩,⟨(R Z786 u72 72),(R Z1528 u90 90),Z2259,Z3309⟩,⟨Z981,(R u1 Z1647 1),(R (R Z2456 u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z474,Z4101,Z474,Z474⟩,Z1190,(R (R Z1876 u5 5) u45 45),(R Z2699 u120 120)⟩,⟨(R u6 Z653 6),Z1410,(R u57 Z2078 57),(R u122 Z3090 122)⟩,⟨(R u26 Z850 26),Z1550,(R (R u109 (R Z2327 u105 105) 109) u125 125),Z3352⟩,⟨Z1004,(R u42 Z1704 42),(R u57 Z2493 57),Z3817⟩⟩⟩,⟨⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u6 Z1067 6),(R Z1768 u3 3),(R u122 Z2582 122)⟩,⟨⟨Z516,Z4142,Z516,Z516⟩,(R u26 Z1286 26),(R u70 Z1935 70),Z2760⟩,⟨(R u71 Z714 71),(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z3200⟩,⟨Z913,Z1581,Z2387,Z3445⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4069,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),(R Z1798 u67 67),(R Z2643 u113 113)⟩,⟨⟨Z563,(R (R Z4158 u56 56) u120 120),Z563,Z563⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1974 7),Z2819⟩,⟨Z755,Z1496,(R u42 Z2235 42),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z949 u67 67),Z1629,Z2418,Z3524⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4087,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1148 71),Z1837,Z2676⟩,⟨(R u109 Z619 109),(R u26 Z1388 26),Z2022,(R Z2856 u120 120)⟩,⟨(R u1 Z795 1),(R Z1533 u90 90),Z2269,(R Z3315 u120 120)⟩,⟨Z987,(R u1 Z1655 1),(R (R Z2461 u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨Z481,Z4107,Z481,Z481⟩,(R (R Z1212 u72 72) u120 120),Z1884,Z2713⟩,⟨(R u70 Z668 70),Z1420,(R u42 Z2126 42),(R u122 Z3094 122)⟩,⟨(R u26 Z860 26),Z1561,(R u42 Z2341 42),Z3373⟩,⟨Z1032,Z1720,(R u57 Z2502 57),Z3866⟩⟩⟩,⟨⟨⟨⟨Z187,Z4040,Z187,Z187⟩,(R u6 Z1074 6),Z1775,Z2613⟩,⟨⟨(R Z525 u67 67),Z4146,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u70 Z1944 70),(R Z2776 u56 56)⟩,⟨(R u71 Z723 71),Z1481,(R (R Z2222 u105 105) u123 123),(R Z3208 u125 125)⟩,⟨Z925,Z1590,Z2392,Z3472⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4073 u56 56) u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),Z1815,Z2647⟩,⟨⟨Z576,(R (R Z4162 u56 56) u120 120),Z576,Z576⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1988 71),Z2824⟩,⟨(R Z763 u8 8),Z1505,(R u42 Z2239 42),Z3293⟩,⟨Z958,Z1634,(R u109 Z2422 109),Z3602⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z4092,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1155 71),Z1846,Z2683⟩,⟨Z633,Z1392,Z2042,(R u57 Z2928 57)⟩,⟨(R u1 Z806 1),Z1538,(R Z2275 u106 106),Z3319⟩,⟨Z995,(R u65 Z1673 65),Z2480,Z3746⟩⟩,⟨⟨⟨Z493,Z4111,Z493,Z493⟩,(R u57 (R u26 Z1223 26) 57),(R u109 Z1892 109),(R (R Z2726 u61 61) u181 181)⟩,⟨(R u70 Z676 70),(R Z1427 u90 90),(R (R (R u42 Z2141 42) u58 58) u170 170),(R Z3103 u123 123)⟩,⟨Z875,Z1565,(R u42 Z2346 42),Z3380⟩,⟨Z1039,(R (R Z1741 u66 66) u106 106),Z2511,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4025,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),Z1746,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z503,Z4127,Z503,Z503⟩,(R u57 Z1232 57),(R u6 Z1915 6),(R (R Z2748 u113 113) u125 125)⟩,⟨(R u7 Z691 7),(R (R Z1452 u61 61) u157 157),(R (R Z2191 u59 59) u171 171),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z896 u66 66) u90 90),Z1571,(R u109 Z2359 109),Z3388⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4045,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),Z1784,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z550 u140 140),Z4151,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1951 70),Z2788⟩,⟨(R u71 Z732 71),(R u26 Z1486 26),(R u42 Z2227 42),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z933,Z1614,(R u109 Z2409 109),Z3498⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4078,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),Z1827,Z2656⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4167,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u26 Z1379 26),(R u71 Z1999 71),Z2846⟩,⟨Z778,Z1517,Z2256,Z3302⟩,⟨(R Z976 u148 148),Z1639,Z2435,Z3635⟩⟩,⟨⟨⟨Z448,(R (R Z4098 u56 56) u120 120),Z448,Z448⟩,Z1174,Z1851,(R Z2695 u120 120)⟩,⟨(R u6 Z648 6),Z1407,(R u57 (R u42 Z2067 42) 57),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩,⟨(R (R Z840 u89 89) u113 113),Z1544,(R (R u109 (R Z2323 u105 105) 109) u125 125),Z3327⟩,⟨Z1001,(R u42 Z1698 42),Z2486,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1754,(R u122 Z2578 122)⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,(R u26 Z1275 26),(R u6 Z1923 6),Z2753⟩,⟨(R u7 Z703 7),Z1462,(R (R Z2196 u59 59) u171 171),(R u122 Z3196 122)⟩,⟨Z903,Z1576,Z2371,Z3427⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4064,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R Z1795 u67 67),Z2639⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1354,(R u7 Z1967 7),(R Z2805 u120 120)⟩,⟨Z749,(R u26 Z1492 26),Z2232,Z3247⟩,⟨Z942,Z1622,Z2413,Z3517⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4084,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),Z1832,Z2663⟩,⟨(R u109 Z613 109),Z1384,(R u71 Z2004 71),(R Z2853 u120 120)⟩,⟨(R Z787 u72 72),(R Z1529 u90 90),Z2266,(R Z3311 u120 120)⟩,⟨Z983,(R u1 Z1649 1),(R (R Z2458 u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z477,Z4103,Z477,Z477⟩,Z1191,(R u109 Z1880 109),Z2700⟩,⟨(R u70 Z661 70),Z1411,(R u57 Z2080 57),(R u122 Z3091 122)⟩,⟨(R u26 Z854 26),Z1552,(R (R u109 (R Z2328 u105 105) 109) u125 125),Z3353⟩,⟨Z1022,(R u42 Z1707 42),(R u57 Z2496 57),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4035,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),(R Z1769 u3 3),Z2583⟩,⟨⟨Z519,(R (R Z4143 u56 56) u120 120),Z519,Z519⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u70 Z1938 70),Z2761⟩,⟨(R u71 Z717 71),(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),(R u122 Z3201 122)⟩,⟨Z916,Z1585,Z2388,Z3446⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4070,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,Z1799,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z569,Z4159,Z569,Z569⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1976 7),Z2820⟩,⟨Z758,Z1497,(R u42 Z2236 42),(R Z3261 u125 125)⟩,⟨(R Z950 u67 67),Z1631,(R u109 Z2419 109),Z3545⟩⟩,⟨⟨⟨Z421,Z4088,Z421,Z421⟩,(R u71 Z1150 71),Z1839,Z2677⟩,⟨(R u109 Z622 109),(R u26 Z1389 26),(R (R Z2034 u8 8) u56 56),(R Z2857 u120 120)⟩,⟨(R u1 Z798 1),Z1534,(R Z2270 u106 106),(R Z3316 u120 120)⟩,⟨Z990,(R u1 Z1656 1),Z2470,Z3689⟩⟩,⟨⟨⟨Z484,Z4108,Z484,Z484⟩,(R (R Z1213 u72 72) u120 120),(R u109 Z1886 109),(R (R Z2721 u61 61) u181 181)⟩,⟨(R u70 Z670 70),Z1421,(R u42 Z2135 42),Z3095⟩,⟨(R u26 Z863 26),Z1562,(R u42 Z2342 42),Z3375⟩,⟨Z1034,Z1722,(R u57 Z2503 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4041,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1777,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z526 u67 67),Z4147,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1946 70),(R Z2777 u56 56)⟩,⟨(R u71 Z726 71),(R u26 Z1482 26),Z2223,Z3211⟩,⟨Z926,(R (R Z1609 u64 64) u160 160),Z2399,Z3475⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4074,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1120 7),(R Z1820 u164 164),Z2649⟩,⟨⟨Z577,(R (R Z4163 u56 56) u120 120),Z577,Z577⟩,Z1375,(R u71 Z1991 71),(R Z2829 u56 56)⟩,⟨Z771,Z1509,Z2242,Z3294⟩,⟨Z963,Z1635,(R u109 Z2424 109),Z3610⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4094,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1156 71),Z1847,Z2688⟩,⟨(R u6 Z638 6),Z1393,Z2048,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u1 Z811 1),Z1539,(R u109 Z2304 109),Z3320⟩,⟨Z996,(R u65 Z1679 65),Z2482,Z3749⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4112,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 (R u26 Z1225 26) 57),(R u109 Z1895 109),Z2729⟩,⟨(R u70 Z677 70),Z1428,(R (R (R u42 Z2143 42) u58 58) u170 170),Z3158⟩,⟨Z878,Z1566,(R u42 Z2348 42),Z3382⟩,⟨Z1041,(R Z1742 u66 66),Z2541,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4026,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1053 u69 69),Z1748,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z504,(R (R Z4128 u56 56) u120 120),Z504,Z504⟩,(R u57 Z1234 57),(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨(R u7 Z694 7),(R (R Z1453 u61 61) u157 157),(R (R Z2193 u59 59) u171 171),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R (R Z897 u66 66) u90 90),Z1572,(R u109 Z2363 109),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4046,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1786,Z2626⟩,⟨⟨(R Z551 u140 140),Z4152,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1345 u59 59) u155 155),Z1952,(R Z2800 u120 120)⟩,⟨Z735,(R u26 Z1487 26),Z2228,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z935,Z1617,(R u109 Z2410 109),Z3500⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4080,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),Z1828,Z2657⟩,⟨Z609,Z1380,(R u71 Z2000 71),Z2847⟩,⟨Z781,Z1522,Z2257,Z3303⟩,⟨(R Z977 u148 148),Z1640,Z2437,Z3641⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4099,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R (R Z1186 u8 8) u56 56),Z1852,(R Z2696 u120 120)⟩,⟨(R u6 Z650 6),Z1408,(R u57 (R u42 Z2072 42) 57),Z3052⟩,⟨Z845,Z1547,(R u109 (R Z2324 u105 105) 109),Z3328⟩,⟨Z1002,Z1699,Z2487,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4031,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),Z1760,Z2579⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,(R u26 Z1277 26),(R u6 Z1924 6),Z2758⟩,⟨(R u7 Z704 7),Z1468,Z2201,(R u122 Z3197 122)⟩,⟨Z905,Z1578,(R Z2381 u106 106),Z3441⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4065,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R Z1796 u67 67),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,Z1356,(R u7 Z1968 7),Z2806⟩,⟨Z751,(R u26 Z1493 26),Z2233,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z945 u67 67),Z1623,Z2414,Z3519⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),Z1833,Z2667⟩,⟨(R u109 Z616 109),(R u26 Z1386 26),Z2005,(R Z2854 u120 120)⟩,⟨(R Z789 u72 72),(R Z1530 u90 90),Z2267,(R Z3312 u120 120)⟩,⟨Z984,(R u1 Z1650 1),(R (R Z2459 u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨Z478,Z4105,Z478,Z478⟩,Z1194,Z1881,Z2704⟩,⟨(R u70 Z664 70),Z1418,(R u42 Z2122 42),(R u122 Z3092 122)⟩,⟨(R u26 Z856 26),Z1553,Z2329,Z3359⟩,⟨(R Z1025 u5 5),(R u42 Z1710 42),(R u57 Z2497 57),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4036,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),Z1773,(R Z2590 u113 113)⟩,⟨⟨(R Z521 u67 67),Z4144,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u70 Z1940 70),Z2762⟩,⟨(R u71 Z720 71),(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R u122 Z3202 122)⟩,⟨(R Z919 u3 3),Z1586,Z2389,Z3469⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4071,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1800,(R Z2645 u123 123)⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1977 7),Z2821⟩,⟨(R Z760 u8 8),(R u26 Z1499 26),(R u42 Z2237 42),(R (R Z3263 u123 123) u125 125)⟩,⟨Z951,Z1632,(R u109 Z2420 109),Z3546⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4089,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1152 71),Z1841,Z2681⟩,⟨(R u109 Z625 109),(R u26 Z1390 26),(R (R Z2035 u8 8) u56 56),(R u57 Z2926 57)⟩,⟨(R u1 Z802 1),Z1535,(R Z2271 u106 106),Z3317⟩,⟨Z991,(R Z1661 u161 161),Z2473,Z3690⟩⟩,⟨⟨⟨Z487,(R (R Z4109 u56 56) u120 120),Z487,Z487⟩,(R (R Z1214 u72 72) u120 120),(R u109 Z1889 109),(R (R Z2722 u61 61) u181 181)⟩,⟨(R u70 Z673 70),(R Z1423 u90 90),(R (R (R u42 Z2138 42) u58 58) u170 170),Z3096⟩,⟨(R Z868 u2 2),Z1563,Z2343,Z3376⟩,⟨Z1035,Z1725,(R u57 Z2505 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4042,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1778,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z527,Z4148,Z527,Z527⟩,Z1322,(R u70 Z1947 70),Z2785⟩,⟨(R u71 Z727 71),Z1483,(R u42 Z2224 42),Z3231⟩,⟨Z928,(R (R Z1610 u64 64) u160 160),Z2401,Z3488⟩⟩,⟨⟨⟨Z368,Z4075,Z368,Z368⟩,(R u7 Z1122 7),(R Z1823 u164 164),Z2650⟩,⟨⟨Z578,(R (R Z4164 u56 56) u120 120),Z578,Z578⟩,(R u26 Z1376 26),(R u71 Z1993 71),Z2843⟩,⟨Z772,Z1510,Z2243,Z3296⟩,⟨(R Z972 u148 148),Z1636,Z2425,Z3611⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4095,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1158,Z1848,Z2689⟩,⟨(R u6 Z642 6),Z1394,(R (R Z2060 u72 72) u120 120),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u65 Z821 65),Z1540,(R u109 Z2306 109),Z3321⟩,⟨Z998,(R (R Z1687 u105 105) u113 113),Z2483,Z3750⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4124,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u26 Z1226 26) 57),(R Z1901 u69 69),Z2736⟩,⟨(R u70 Z679 70),(R Z1449 u157 157),Z2170,Z3178⟩,⟨Z884,Z1567,(R Z2353 u45 45),Z3384⟩,⟨Z1043,(R (R Z1743 u66 66) u106 106),Z2547,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4028 u56 56) u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1054 u69 69),Z1751,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z506,Z4129,Z506,Z506⟩,(R u57 Z1235 57),(R u6 Z1920 6),(R (R Z2751 u113 113) u125 125)⟩,⟨(R u7 Z695 7),(R (R Z1454 u61 61) u157 157),(R (R Z2194 u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z898,Z1573,(R u109 Z2365 109),Z3424⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4047,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1789,Z2627⟩,⟨⟨(R Z552 u140 140),Z4153,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R Z1346 u59 59) u155 155),Z1958,(R Z2801 u120 120)⟩,⟨Z739,(R u26 Z1488 26),Z2229,Z3245⟩,⟨Z937,Z1619,(R u109 Z2411 109),Z3501⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4082,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),Z1829,Z2661⟩,⟨(R u109 Z610 109),Z1381,(R u71 Z2002 71),Z2849⟩,⟨Z784,Z1523,Z2258,Z3306⟩,⟨Z978,(R u1 Z1644 1),Z2450,Z3642⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4100,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R (R Z1187 u8 8) u56 56),(R (R Z1874 u5 5) u45 45),(R Z2698 u120 120)⟩,⟨(R u6 Z651 6),Z1409,(R u57 (R u42 Z2074 42) 57),(R u122 Z3089 122)⟩,⟨(R u26 Z847 26),Z1549,(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3351⟩,⟨Z1003,(R u42 Z1701 42),(R u57 Z2490 57),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4033,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1065 6),Z1763,(R u122 Z2581 122)⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,(R u26 Z1283 26),(R u6 Z1925 6),Z2759⟩,⟨(R u7 Z706 7),(R (R Z1476 u89 89) u125 125),Z2214,Z3198⟩,⟨Z907,Z1579,Z2382,Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4067,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R Z1797 u67 67),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z561,Z4157,Z561,Z561⟩,Z1365,(R u7 Z1973 7),Z2817⟩,⟨Z752,(R u26 Z1494 26),(R u42 Z2234 42),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z947 u67 67),Z1626,Z2415,Z3521⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4086 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1834,Z2675⟩,⟨Z618,(R u26 Z1387 26),Z2016,(R Z2855 u120 120)⟩,⟨Z792,(R Z1532 u90 90),Z2268,(R Z3314 u120 120)⟩,⟨Z986,(R u1 Z1653 1),(R (R Z2460 u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z480,Z4106,Z480,Z480⟩,Z1200,(R u109 Z1883 109),Z2707⟩,⟨(R u70 Z667 70),Z1419,(R u42 Z2124 42),(R u122 Z3093 122)⟩,⟨Z858,Z1555,(R u42 Z2340 42),Z3372⟩,⟨(R Z1027 u5 5),(R Z1716 u2 2),(R u57 Z2499 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4038,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),Z1774,Z2594⟩,⟨⟨(R Z522 u67 67),Z4145,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u70 Z1941 70),Z2771⟩,⟨(R u71 Z721 71),(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),(R u122 Z3203 122)⟩,⟨(R Z921 u3 3),Z1587,Z2390,Z3470⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4072,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),Z1801,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,(R Z1373 u123 123),(R u7 Z1978 7),Z2823⟩,⟨(R Z761 u8 8),(R u26 Z1500 26),(R u42 Z2238 42),Z3291⟩,⟨Z952,Z1633,(R u109 Z2421 109),Z3547⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4090,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1153 71),Z1842,Z2682⟩,⟨(R Z627 u69 69),(R u26 Z1391 26),Z2038,(R u57 Z2927 57)⟩,⟨(R u1 Z804 1),Z1537,(R Z2272 u106 106),Z3318⟩,⟨Z992,(R u65 Z1670 65),Z2477,Z3696⟩⟩,⟨⟨⟨Z490,Z4110,Z490,Z490⟩,(R u57 (R u26 Z1220 26) 57),Z1890,(R (R Z2725 u61 61) u181 181)⟩,⟨(R u70 Z674 70),(R Z1425 u90 90),(R (R (R u42 Z2140 42) u58 58) u170 170),Z3097⟩,⟨Z872,Z1564,Z2345,Z3378⟩,⟨Z1037,Z1731,(R u57 Z2506 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4043,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1780,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z528,(R (R Z4149 u56 56) u120 120),Z528,Z528⟩,Z1334,(R u70 Z1949 70),Z2786⟩,⟨(R u71 Z729 71),Z1484,(R u42 Z2225 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z929,(R (R Z1612 u64 64) u160 160),(R Z2404 u45 45),Z3491⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4076,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R Z1824 u164 164),Z2651⟩,⟨⟨Z579,Z4165,Z579,Z579⟩,(R u26 Z1377 26),(R u71 Z1994 71),Z2844⟩,⟨Z775,Z1511,Z2254,Z3297⟩,⟨(R Z973 u148 148),Z1637,Z2427,Z3613⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),Z4096,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1163,Z1849,Z2693⟩,⟨(R u6 Z644 6),Z1395,(R (R Z2061 u72 72) u120 120),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u65 Z824 65),Z1541,(R u109 Z2311 109),Z3323⟩,⟨Z999,Z1693,Z2484,Z3754⟩⟩,⟨⟨⟨(R Z500 u3 3),Z4125,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1229 57),Z1905,Z2742⟩,⟨Z682,(R (R Z1450 u61 61) u157 157),Z2181,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z892 u66 66) u90 90),Z1569,(R u109 Z2357 109),Z3385⟩,⟨Z1045,(R (R Z1744 u66 66) u106 106),Z2548,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312438 ok2312438)
